import TuzaLean.Chains

/-!
# A combinatorial colourful-simplex theorem

For each palette we ask for a clique M in the compatibility graph.
Every compatible set with fewer vertices than colours must have a
common compatible neighbour in M (possibly one of its own vertices).
Each simplex and all *previous* cone points used on its faces then
admit that neighbour as a simultaneous cone point.
-/

noncomputable section
open Finset
open scoped Classical

namespace Tuza.Rainbow

variable {V W : Type*} {f : V → W} {R : V → V → Prop} {S : Finset W} {M T : Finset V}

def Good (f : V → W) (R : V → V → Prop) (S : Finset W) (T : Finset V) : Prop :=
  (∀ x ∈ T, f x ∈ S) ∧ ∀ x ∈ T, ∀ y ∈ T, R x y

lemma Good.mono {S' : Finset W} {T' : Finset V} (h : Good f R S T)
    (ha : S ⊆ S') (hb : T' ⊆ T) : Good f R S' T' :=
  ⟨fun x hx => ha (h.1 x (hb hx)), fun x hx y hy => h.2 x (hb hx) y (hb hy)⟩

lemma Good.image_subset (h : Good f R S T) : T.image f ⊆ S := by
  intro c hc
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
  exact h.1 x hx

def Atlas (f : V → W) (R : V → V → Prop) (S : Finset W) (M : Finset V) : Prop :=
  Good f R S M ∧ ∀ T : Finset V, Good f R S T → T.card < S.card →
    ∃ x ∈ M, ∀ y ∈ T, R x y

lemma Atlas.insert (sym : Symmetric R) (h : Atlas f R S M)
    {x : V} (hx : x ∈ M) (hr : ∀ y ∈ T, R x y)
    {U : Finset V} (hu : Good f R S U) (hi : U ⊆ T ∪ M) :
    Good f R S (insert x U) := by
  have hxu : ∀ y ∈ U, R x y := fun y hy =>
    (mem_union.mp (hi hy)).elim (hr y) (h.1.2 x hx y)
  constructor
  · intro y hy
    rcases mem_insert.mp hy with rfl|hy'
    · exact h.1.1 _ hx
    · exact hu.1 _ hy'
  · intro a ha b hb
    rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
    · exact h.1.2 _ hx _ hx
    · exact hxu _ hb'
    · exact sym (hxu _ ha')
    · exact hu.2 _ ha' _ hb'

def Carry (f : V → W) (R : V → V → Prop) (S : Finset W) (M T : Finset V)
    (z w : Chain V) : Prop :=
  bd z = atom T + w ∧ On (fun U => Good f R S U ∧ U.card = T.card+1 ∧ U ⊆ T ∪ M) z

lemma Atlas.carry (sym : Symmetric R) (h : Atlas f R S M) :
    ∃ H : Finset V → Chain V, ∀ T, Good f R S T → T.card < S.card →
      Carry f R S M T (H T) (facets H T) := by
  let P := fun T : Finset V => Good f R S T ∧ T.card < S.card
  have down : ∀ T, P T → ∀ y ∈ T, P (T.erase y) := by
    intro T hp y hy
    exact ⟨hp.1.mono (Subset.refl _) (erase_subset _ _),
      (card_erase_lt_of_mem hy).trans hp.2⟩
  suffices hx : ∃ H : Finset V → Chain V, ∀ T, P T → T.card < S.card →
      Carry f R S M T (H T) (facets H T) by
    obtain ⟨H,hH⟩ := hx
    exact ⟨H,fun t ht hn => hH _ ⟨ht,hn⟩ hn⟩
  apply build P (Carry f R S M) down
  intro T hp F ih
  obtain ⟨x,hx,hr⟩ := h.2 _ hp.1 hp.2
  let Z := atom T + facets F T
  have hZ : bd Z = 0 := by
    have eq : bd (facets F T) = ∑ y ∈ T, (atom (T.erase y) + facets F (T.erase y)) := by
      rw [facets, map_sum]
      exact sum_congr rfl (fun y hy => (ih y hy).1)
    dsimp only [Z]
    rw [map_add, eq, sum_add_distrib, bd_atom]
    unfold facets
    rw [double_erase, add_zero, twice]
  have hOn : On (fun U => Good f R S U ∧ U.card = T.card ∧ U ⊆ T ∪ M) Z := by
    refine On.add (On.atom ⟨hp.1,rfl,subset_union_left⟩) (On.sum ?_)
    intro y hy
    refine (ih y hy).2.mono ?_
    intro U hu
    exact ⟨hu.1, hu.2.1.trans (card_erase_add_one hy),
      Subset.trans hu.2.2 (union_subset_union (erase_subset _ _) (Subset.refl _))⟩
  refine ⟨cone x Z, ?_, On.cone x hOn ?_⟩
  · rw [cone_homotopy,hZ,map_zero,add_zero]
  · intro U hu hxu
    exact ⟨h.insert sym hx hr hu.1 hu.2.2, by rw [card_insert_of_not_mem hxu,hu.2.1],
      insert_subset (mem_union_right _ hx) hu.2.2⟩

lemma Atlas.fill (sym : Symmetric R) (h : Atlas f R S M)
    {z : Chain V} (hz : On (fun U => Good f R S U ∧ U.card + 1 = S.card) z)
    (hb : bd z = 0) :
    ∃ w, bd w = z ∧ On (fun U => Good f R S U ∧ U.card = S.card) w := by
  obtain ⟨H,hH⟩ := h.carry sym
  refine ⟨extend H z, ?_, On.extend hz ?_⟩
  · rw [extend_identity hz H (fun t ht => (hH t ht.1
      (by have := ht.2; omega)).1), hb, map_zero,add_zero]
  · intro t ht
    exact (hH t ht.1 (by have := ht.2; omega)).2.mono
      (fun _ hu => ⟨hu.1, hu.2.1.trans ht.2⟩)

def MapRule (f : V → W) (R : V → V → Prop) (S : Finset W) (z w : Chain V) : Prop :=
  bd z = w ∧ On (fun U => Good f R S U ∧ U.card = S.card) z ∧ proj f z = atom S

/-- Compatible cone points for each palette suffice to select exactly
one vertex of each colour, all pairwise compatible. -/
theorem colourful (sym : Symmetric R)
    (atlas : ∀ s ⊆ S, s.Nonempty → ∃ M : Finset V, Atlas f R s M) :
    ∃ T : Finset V, Good f R S T ∧ Set.InjOn f ↑T ∧ T.card = S.card := by
  suffices h : ∃ F : Finset W → Chain V, ∀ s, s ⊆ S → s.card < S.card + 1 →
      MapRule f R s (F s) (facets F s) by
    obtain ⟨F,hF⟩ := h
    obtain ⟨_,hG,hp⟩ := hF S (Subset.refl _) (Nat.lt_succ_self _)
    obtain ⟨t,ht,hi⟩ := proj_exists hp
    exact ⟨t,(hG t ht).1,hi,(hG t ht).2⟩
  apply build (fun s => s ⊆ S) (MapRule f R) (fun _ h _ _ => Subset.trans (erase_subset _ _) h)
  intro s hs F ih
  rcases eq_empty_or_nonempty s with rfl|hne
  · refine ⟨atom ∅, ?_, On.atom ⟨?_,rfl⟩, ?_⟩
    · simp [facets]
    · simp [Good]
    · simp
  obtain ⟨M,hM⟩ := atlas s hs hne
  have hb : bd (facets F s) = 0 := by
    rw [facets, map_sum]
    exact (sum_congr rfl fun x hx => (ih x hx).1).trans (double_erase s F)
  have hz : On (fun U => Good f R s U ∧ U.card + 1 = s.card) (facets F s) := by
    refine On.sum ?_
    intro x hx
    refine (ih x hx).2.1.mono ?_
    intro U hu
    exact ⟨hu.1.mono (erase_subset _ _) (Subset.refl _), by rw [hu.2,card_erase_add_one hx]⟩
  obtain ⟨z,hzbd,hgon⟩ := hM.fill sym hz hb
  refine ⟨z,hzbd,hgon,forced_atom hne (proj_singleton ?_) ?_⟩
  · exact hgon.mono fun _ hu => ⟨hu.1.image_subset,hu.2⟩
  · rw [proj_boundary,hzbd,facets,map_sum,bd_atom]
    exact sum_congr rfl (fun x hx => (ih x hx).2.2)

end Tuza.Rainbow

