import TuzaLean.PageCandidate
import TuzaLean.PageMixedContact

/-! Finite choice step in Vuong's page-switch cover. The two independent
constraints are a common-tail unequal-apex constraint and a common-head
forbidden-pair constraint. The graph-geometric hypotheses are separate. -/
noncomputable section
namespace Tuza
open scoped Classical BigOperators

/-- Simultaneously choose one apex per hit source. If both obstructions
occur, choose the common-tail apices first and satisfy the common-head
constraint at a source outside that pair. -/
theorem select_apices {ι V : Type*} (S : Finset ι) (F : ι → Finset V)
    {tail head : Prop} {i j k l : ι} {a b : V}
    (hn : ∀ q ∈ S, (F q).Nonempty)
    (hij : tail → i ≠ j) (hkl : head → k ≠ l)
    (htail : tail → ∃ x ∈ F i, ∃ y ∈ F j, x ≠ y)
    (hhead : head → ∃ x ∈ F k, ∃ y ∈ F l, x ≠ a ∨ y ≠ b)
    (hboth : tail → head →
      (k ≠ i ∧ k ≠ j ∧ ∃ x ∈ F k, x ≠ a) ∨
      (l ≠ i ∧ l ≠ j ∧ ∃ y ∈ F l, y ≠ b))
    (v₀ : V) :
    ∃ f : ι → V, (∀ q ∈ S, f q ∈ F q) ∧
      (tail → f i ≠ f j) ∧ (head → f k ≠ a ∨ f l ≠ b) := by
  let g := fun q => if h : q ∈ S then Classical.choose (hn q h) else v₀
  have hg : ∀ q ∈ S, g q ∈ F q := by
    intro q hq
    unfold g
    rw [dif_pos hq]
    exact Classical.choose_spec (hn q hq)
  have update_mem : ∀ {q : ι} {x : V} {f : ι → V},
      x ∈ F q → (∀ r ∈ S, f r ∈ F r) → ∀ r ∈ S, Function.update f q x r ∈ F r := by
    intro q x f hx hf r hr
    by_cases h : r = q
    · subst r
      simpa using hx
    · simpa [Function.update_of_ne h] using hf r hr
  by_cases hT : tail
  · obtain ⟨x,hx,y,hy,hxy⟩ := htail hT
    let f := Function.update (Function.update g i x) j y
    have hf : ∀ q ∈ S, f q ∈ F q := update_mem hy (update_mem hx hg)
    have hf₁ : f i = x := by simp [f,Function.update_of_ne (hij hT)]
    have hf₂ : f j = y := by simp [f]
    by_cases hH : head
    · rcases hboth hT hH with ⟨hki,hkj,u,hu,hua⟩|⟨hli,hlj,v,hv,hvb⟩
      · refine ⟨Function.update f k u,update_mem hu hf,?_ ,?_⟩
        · intro _
          rw [Function.update_of_ne hki.symm,Function.update_of_ne hkj.symm,hf₁,hf₂]
          exact hxy
        · intro _
          left
          simpa using hua
      · refine ⟨Function.update f l v,update_mem hv hf,?_ ,?_⟩
        · intro _
          rw [Function.update_of_ne hli.symm,Function.update_of_ne hlj.symm,hf₁,hf₂]
          exact hxy
        · intro _
          right
          simpa using hvb
    · exact ⟨f,hf,fun _ => hf₁.symm ▸ hf₂.symm ▸ hxy,fun h => (hH h).elim⟩
  · by_cases hH : head
    · obtain ⟨u,hu,v,hv,huv⟩ := hhead hH
      let f := Function.update (Function.update g k u) l v
      have hf : ∀ q ∈ S, f q ∈ F q := update_mem hv (update_mem hu hg)
      have hf₁ : f k = u := by simp [f,Function.update_of_ne (hkl hH)]
      have hf₂ : f l = v := by simp [f]
      exact ⟨f,hf,fun h => (hT h).elim,fun _ => hf₁.symm ▸ hf₂.symm ▸ huv⟩
    · exact ⟨g,hg,fun h => (hT h).elim,fun h => (hH h).elim⟩

/-- Unequal choices from two nonempty candidate sets are possible if either
has two choices, or if the singleton choices already differ. -/
theorem select_distinct {V : Type*} {X Y : Finset V}
    (hx : X.Nonempty) (hy : Y.Nonempty)
    (hd : 1 < X.card ∨ 1 < Y.card ∨ Disjoint X Y) :
    ∃ x ∈ X, ∃ y ∈ Y, x ≠ y := by
  rcases hd with h|h|h
  · obtain ⟨y,hy⟩ := hy
    have hh : (X.erase y).Nonempty := by
      apply Finset.card_pos.mp
      by_cases hyX : y ∈ X
      · rw [Finset.card_erase_of_mem hyX]
        omega
      · rw [Finset.erase_eq_of_not_mem hyX]
        omega
    obtain ⟨x,hx⟩ := hh
    exact ⟨x,(Finset.mem_erase.mp hx).2,y,hy,(Finset.mem_erase.mp hx).1⟩
  · obtain ⟨x,hx⟩ := hx
    have hh : (Y.erase x).Nonempty := by
      apply Finset.card_pos.mp
      by_cases hxY : x ∈ Y
      · rw [Finset.card_erase_of_mem hxY]
        omega
      · rw [Finset.erase_eq_of_not_mem hxY]
        omega
    obtain ⟨y,hy⟩ := hh
    exact ⟨x,hx,y,(Finset.mem_erase.mp hy).2,(Finset.mem_erase.mp hy).1.symm⟩
  · obtain ⟨x,hx⟩ := hx
    obtain ⟨y,hy⟩ := hy
    exact ⟨x,hx,y,hy,fun hxy => Finset.disjoint_left.mp h hx (hxy.symm ▸ hy)⟩

/-- A forbidden common-head pair can block all choices only if both
candidate sets are singletons at the forbidden values. -/
theorem select_not_forbidden {V : Type*} {X Y : Finset V} {a b : V}
    (hx : X.Nonempty) (hy : Y.Nonempty) (hn : ¬ (X = {a} ∧ Y = {b})) :
    ∃ x ∈ X, ∃ y ∈ Y, x ≠ a ∨ y ≠ b := by
  by_contra! h
  have hX : X ⊆ {a} := by
    intro x hx
    obtain ⟨y,hy⟩ := hy
    exact Finset.mem_singleton.mpr (h x hx y hy).1
  have hY : Y ⊆ {b} := by
    intro y hy
    obtain ⟨x,hx⟩ := hx
    exact Finset.mem_singleton.mpr (h x hx y hy).2
  have hXa : a ∈ X := by
    obtain ⟨x,hx⟩ := hx
    rwa [←Finset.mem_singleton.mp (hX hx)]
  have hYb : b ∈ Y := by
    obtain ⟨y,hy⟩ := hy
    rwa [←Finset.mem_singleton.mp (hY hy)]
  exact hn ⟨Finset.Subset.antisymm hX (Finset.singleton_subset_iff.mpr hXa),
    Finset.Subset.antisymm hY (Finset.singleton_subset_iff.mpr hYb)⟩


variable {V : Type*} {G : SimpleGraph V} {O A P : Finset (Finset V)}
  {J : Finset V} {R : Finset (Finset V)}

structure ApexPool (G : SimpleGraph V) (O A P : Finset (Finset V))
    (J : Finset V) (R : Finset (Finset V)) where
  tail : Finset V → V
  far : Finset V → V
  head : Finset V → V
  opts : Finset V → Finset V
  triangle : G.IsNClique 3 J
  source : ∀ Q ∈ R, Q ∈ P.filter (TwoBlue G O)
  form : ∀ Q ∈ R, Q = {tail Q,far Q,head Q}
  gate : ∀ Q ∈ R, s(tail Q,head Q) ∈ triangleEdges G J
  baseRed : ∀ Q ∈ R, s(tail Q,far Q) ∈ redPart G O Q
  free : ∀ Q ∈ R, ∀ x ∈ opts Q, FreePage G O A P Q {tail Q,far Q,x}

namespace ApexPool

variable (F : ApexPool G O A P J R) {Q U : Finset V} {x : V}

def usable (Q : Finset V) := F.opts Q \ J

theorem gate_in_source (hQ : Q ∈ R) :
    s(F.tail Q,F.head Q) ∈ triangleEdges G Q := by
  refine mem_pair_edges.mpr ⟨(mem_pair_edges.mp (F.gate Q hQ)).1,?_,?_⟩
  · exact Eq.mpr (congrArg (fun T => F.tail Q ∈ T) (F.form Q hQ)) (by simp)
  · exact Eq.mpr (congrArg (fun T => F.head Q ∈ T) (F.form Q hQ)) (by simp)

theorem gate_injective (h : Optimal G O A P) :
    Set.InjOn (fun Q => s(F.tail Q,F.head Q)) R := by
  intro Q hQ U hU hu
  by_contra hn
  have hqd := h.pack.edges_disjoint (Finset.mem_filter.mp (F.source Q hQ)).1
    (Finset.mem_filter.mp (F.source U hU)).1 hn
  change s(F.tail Q,F.head Q) = s(F.tail U,F.head U) at hu
  exact Finset.disjoint_left.mp hqd (F.gate_in_source hQ)
    (Eq.mpr (congrArg (fun e => e ∈ triangleEdges G U) hu) (F.gate_in_source hU))

theorem apex_ne_tail (hQ : Q ∈ R) (hx : x ∈ F.opts Q) : x ≠ F.tail Q :=
  ((SimpleGraph.is3Clique_triple_iff.mp (F.free _ hQ _ hx).1).2.1.ne.symm)

theorem apex_ne_head (hQ : Q ∈ R) (hx : x ∈ F.opts Q) : x ≠ F.head Q := by
  intro he
  have hpage : ({F.tail Q,F.far Q,x} : Finset V) = Q := by
    rw [he,←F.form Q hQ]
  exact (F.free _ hQ _ hx).ne_source (Finset.mem_filter.mp (F.source Q hQ)).1 hpage

theorem apex_tail_edge (hQ : Q ∈ R) (hx : x ∈ F.opts Q) :
    s(F.tail Q,x) ∈ triangleEdges G {F.tail Q,F.far Q,x} := by
  exact mem_pair_edges.mpr ⟨(SimpleGraph.is3Clique_triple_iff.mp
    (F.free _ hQ _ hx).1).2.1,by simp,by simp⟩

theorem apex_tail_avoids_pack (hQ : Q ∈ R) (hx : x ∈ F.opts Q) :
    s(F.tail Q,x) ∉ edges G P := by
  obtain ⟨hab,hax,hbx⟩ := SimpleGraph.is3Clique_triple_iff.mp (F.free _ hQ _ hx).1
  exact (F.free _ hQ _ hx).side_avoids_edge (F.baseRed _ hQ) (F.apex_tail_edge hQ hx)
    (by simp [Sym2.eq_iff,hab.ne,hbx.ne.symm])

/-- At most the third vertex of the missed triangle may be excluded from a
source's fixed candidate set. -/
theorem lost_at_most_one (hQ : Q ∈ R) : (F.opts Q ∩ J).card ≤ 1 := by
  obtain ⟨v,_,_,hJ⟩ := apex_of_edge F.triangle (F.gate Q hQ)
  have hs : F.opts Q ∩ J ⊆ {v} := by
    intro x hx
    obtain ⟨hxO,hxJ⟩ := Finset.mem_inter.mp hx
    rw [hJ] at hxJ
    simp only [Finset.mem_insert,Finset.mem_singleton] at hxJ ⊢
    exact (hxJ.resolve_left (F.apex_ne_tail hQ hxO)).resolve_left (F.apex_ne_head hQ hxO)
  exact (Finset.card_le_card hs).trans (by simp)

theorem usable_nonempty_repeated (hQ : Q ∈ R) (hcard : 1 < (F.opts Q).card) :
    (F.usable Q).Nonempty := by
  have hle := F.lost_at_most_one hQ
  have he := Finset.card_sdiff_add_card_inter (F.opts Q) J
  apply Finset.card_pos.mp
  unfold usable
  omega

/-- Meeting a common-tail neighbor does not remove any candidate: its
only other possible vertex on J would make a free page side occupied. -/
theorem common_tail_keeps (h : Optimal G O A P)
    (hQ : Q ∈ R) (hU : U ∈ R) (hne : Q ≠ U) (hTail : F.tail Q = F.tail U) :
    F.usable Q = F.opts Q := by
  ext x
  constructor
  · exact fun hx => (Finset.mem_sdiff.mp hx).1
  · intro hx
    refine Finset.mem_sdiff.mpr ⟨hx,?_⟩
    intro hxJ
    obtain ⟨v,_,_,hJ⟩ := apex_of_edge F.triangle (F.gate Q hQ)
    have hGateU := F.gate U hU
    have hUJ : F.head U ∈ J := (mem_pair_edges.mp hGateU).2.2
    have hUneq : F.head U ≠ F.head Q := fun heq =>
      hne (F.gate_injective h hQ hU (by
        change s(F.tail Q,F.head Q) = s(F.tail U,F.head U)
        rw [hTail,heq]))
    have hUneTail : F.head U ≠ F.tail Q := by
      rw [hTail]
      exact (mem_pair_edges.mp hGateU).1.ne.symm
    rw [hJ] at hxJ
    have hUJ' := Eq.mp (congrArg (fun T => F.head U ∈ T) hJ) hUJ
    simp only [Finset.mem_insert,Finset.mem_singleton] at hxJ hUJ'
    have hxv := (hxJ.resolve_left (F.apex_ne_tail hQ hx)).resolve_left (F.apex_ne_head hQ hx)
    have hUv := (hUJ'.resolve_left hUneTail).resolve_left hUneq
    have he : s(F.tail Q,x) = s(F.tail U,F.head U) := by rw [hTail,hxv, hUv]
    exact F.apex_tail_avoids_pack hQ hx (he.symm ▸ mem_edges.mpr
      ⟨U,(Finset.mem_filter.mp (F.source U hU)).1,F.gate_in_source hU⟩)

/-- If every edge of J is occupied, no candidate of any hit source is lost. -/
theorem occupied_keeps (hJ : triangleEdges G J ⊆ edges G P) (hQ : Q ∈ R) :
    F.usable Q = F.opts Q := by
  ext x
  constructor
  · exact fun hx => (Finset.mem_sdiff.mp hx).1
  · intro hx
    refine Finset.mem_sdiff.mpr ⟨hx,?_⟩
    intro hxJ
    have hTailJ := (mem_pair_edges.mp (F.gate Q hQ)).2.1
    have he := clique_pair_mem F.triangle hTailJ hxJ (F.apex_ne_tail hQ hx).symm
    exact F.apex_tail_avoids_pack hQ hx (hJ he)

include F in theorem occupied_of_three_sources (h : Optimal G O A P) (hR : R.card = 3) :
    triangleEdges G J ⊆ edges G P := by
  let gates := R.image (fun Q => s(F.tail Q,F.head Q))
  have hs : gates ⊆ triangleEdges G J := by
    intro e he
    obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp he
    exact F.gate Q hQ
  have heq : gates = triangleEdges G J := Finset.eq_of_subset_of_card_le hs (by
    rw [triangleEdges_card_eq_three F.triangle]
    unfold gates
    rw [Finset.card_image_of_injOn (F.gate_injective h),hR])
  rw [←heq]
  intro e he
  obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp he
  exact mem_edges.mpr ⟨_,(Finset.mem_filter.mp (F.source Q hQ)).1,F.gate_in_source hQ⟩

end ApexPool


namespace ApexPool
variable (F : ApexPool G O A P J R) {Q U W T : Finset V}

include F in theorem card_le_three (h : Optimal G O A P) : R.card ≤ 3 := by
  have hs : R.image (fun Q => s(F.tail Q,F.head Q)) ⊆ triangleEdges G J := by
    intro e he
    obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp he
    exact F.gate Q hQ
  have hcard := Finset.card_le_card hs
  rwa [Finset.card_image_of_injOn (F.gate_injective h),
    triangleEdges_card_eq_three F.triangle] at hcard

theorem tail_fiber_le_two (h : Optimal G O A P) (a : V) (ha : a ∈ J) :
    (R.filter (fun Q => F.tail Q = a)).card ≤ 2 := by
  let D := R.filter (fun Q => F.tail Q = a)
  have hi : Set.InjOn F.head D := by
    intro Q hQ U hU he
    obtain ⟨hQR,haQ⟩ := Finset.mem_filter.mp hQ
    obtain ⟨hUR,haU⟩ := Finset.mem_filter.mp hU
    exact F.gate_injective h hQR hUR (by
      change s(F.tail Q,F.head Q) = s(F.tail U,F.head U)
      rw [haQ,haU,he])
  have hs : D.image F.head ⊆ J.erase a := by
    intro b hb
    obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hQR,haQ⟩ := Finset.mem_filter.mp hQ
    obtain ⟨hAdj,_,hm⟩ := mem_pair_edges.mp (F.gate Q hQR)
    exact Finset.mem_erase.mpr ⟨by rw [←haQ]; exact hAdj.ne.symm,hm⟩
  have he := Finset.card_le_card hs
  rw [Finset.card_image_of_injOn hi,Finset.card_erase_of_mem ha,F.triangle.card_eq] at he
  exact he

theorem head_fiber_le_two (h : Optimal G O A P) (a : V) (ha : a ∈ J) :
    (R.filter (fun Q => F.head Q = a)).card ≤ 2 := by
  let D := R.filter (fun Q => F.head Q = a)
  have hi : Set.InjOn F.tail D := by
    intro Q hQ U hU he
    obtain ⟨hQR,haQ⟩ := Finset.mem_filter.mp hQ
    obtain ⟨hUR,haU⟩ := Finset.mem_filter.mp hU
    exact F.gate_injective h hQR hUR (by
      change s(F.tail Q,F.head Q) = s(F.tail U,F.head U)
      rw [haQ,haU,he])
  have hs : D.image F.tail ⊆ J.erase a := by
    intro b hb
    obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hQR,haQ⟩ := Finset.mem_filter.mp hQ
    obtain ⟨hAdj,hm,_⟩ := mem_pair_edges.mp (F.gate Q hQR)
    exact Finset.mem_erase.mpr ⟨by rw [←haQ]; exact hAdj.ne,hm⟩
  have he := Finset.card_le_card hs
  rw [Finset.card_image_of_injOn hi,Finset.card_erase_of_mem ha,F.triangle.card_eq] at he
  exact he

private theorem pair_unique {V I : Type*} [DecidableEq I] {D : Finset I} {g : I → V} {i j k l : I}
    (hc : D.card ≤ 3) (hi : i ∈ D) (hj : j ∈ D) (hk : k ∈ D) (hl : l ∈ D)
    (hij : i ≠ j) (hkl : k ≠ l) (hs : g i = g j) (ht : g k = g l)
    (hF : (D.filter (fun x => g x = g i)).card ≤ 2) :
    ({i,j} : Finset I) = {k,l} := by
  have h₁ : ({i,j} : Finset I).card = 2 := Finset.card_pair hij
  have h₂ : ({k,l} : Finset I).card = 2 := Finset.card_pair hkl
  have hd : ¬ Disjoint ({i,j} : Finset I) {k,l} := by
    intro hd
    have he := Finset.card_le_card (show ({i,j} : Finset I) ∪ {k,l} ⊆ D by
      simp [Finset.union_subset_iff,Finset.insert_subset_iff,hi,hj,hk,hl])
    rw [Finset.card_union_of_disjoint hd,h₁,h₂] at he
    omega
  obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp hd
  have hxi : g x = g i := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · rfl
    · exact hs.symm
  have hxk : g x = g k := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl
    · rfl
    · exact ht.symm
  have heq : g k = g i := hxk.symm.trans hxi
  have h1F : ({i,j} : Finset I) ⊆ D.filter (fun x => g x = g i) := by
    simp [Finset.insert_subset_iff,hi,hj,hs.symm]
  have h2F : ({k,l} : Finset I) ⊆ D.filter (fun x => g x = g i) := by
    simp [Finset.insert_subset_iff,hk,hl,heq,ht.symm.trans heq]
  exact (Finset.eq_of_subset_of_card_le h1F (h₁.symm ▸ hF)).trans
    (Finset.eq_of_subset_of_card_le h2F (h₂.symm ▸ hF)).symm

theorem tail_pair_unique (h : Optimal G O A P)
    (hQ : Q ∈ R) (hU : U ∈ R) (hW : W ∈ R) (hT : T ∈ R)
    (hne : Q ≠ U) (hnt : W ≠ T)
    (hqu : F.tail Q = F.tail U) (hwt : F.tail W = F.tail T) :
    ({Q,U} : Finset (Finset V)) = {W,T} :=
  pair_unique (F.card_le_three h) hQ hU hW hT hne hnt hqu hwt
    (F.tail_fiber_le_two h _ (mem_pair_edges.mp (F.gate Q hQ)).2.1)

theorem head_pair_unique (h : Optimal G O A P)
    (hQ : Q ∈ R) (hU : U ∈ R) (hW : W ∈ R) (hT : T ∈ R)
    (hne : Q ≠ U) (hnt : W ≠ T)
    (hqu : F.head Q = F.head U) (hwt : F.head W = F.head T) :
    ({Q,U} : Finset (Finset V)) = {W,T} :=
  pair_unique (F.card_le_three h) hQ hU hW hT hne hnt hqu hwt
    (F.head_fiber_le_two h _ (mem_pair_edges.mp (F.gate Q hQ)).2.2)

theorem head_pair_not_tail_pair (h : Optimal G O A P)
    (hQ : Q ∈ R) (hU : U ∈ R) (hnu : Q ≠ U)
    (hqu : F.tail Q = F.tail U) (hwt : F.head W = F.head T) :
    ({W,T} : Finset (Finset V)) ≠ {Q,U} := by
  intro he
  have hhead : F.head Q = F.head U := by
    have hmem₁ : Q ∈ ({W,T} : Finset (Finset V)) := he.symm ▸ (by simp)
    have hmem₂ : U ∈ ({W,T} : Finset (Finset V)) := he.symm ▸ (by simp)
    simp only [Finset.mem_insert,Finset.mem_singleton] at hmem₁ hmem₂
    rcases hmem₁ with rfl|rfl <;> rcases hmem₂ with rfl|rfl
    · exact (hnu rfl).elim
    · exact hwt
    · exact hwt.symm
    · exact (hnu rfl).elim
  exact hnu (F.gate_injective h hQ hU (by
    change s(F.tail Q,F.head Q) = s(F.tail U,F.head U)
    rw [hqu,hhead]))

end ApexPool


namespace ApexPool
variable (F : ApexPool G O A P J R)

private theorem pair_order {I : Type*} [DecidableEq I] {i j k l : I}
    (hne : i ≠ j) (he : ({i,j} : Finset I) = {k,l}) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  have hi : i ∈ ({k,l} : Finset I) := he ▸ (by simp)
  have hj : j ∈ ({k,l} : Finset I) := he ▸ (by simp)
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj
  rcases hi with h|h <;> rcases hj with h'|h'
  · exact (hne (h.trans h'.symm)).elim
  · exact Or.inl ⟨h,h'⟩
  · exact Or.inr ⟨h,h'⟩
  · exact (hne (h.trans h'.symm)).elim

private theorem pair_outside {I : Type*} [DecidableEq I] {i j k l : I}
    (hij : i ≠ j) (hkl : k ≠ l) (hn : ({k,l} : Finset I) ≠ {i,j}) :
    (k ≠ i ∧ k ≠ j) ∨ (l ≠ i ∧ l ≠ j) := by
  by_contra! h
  have hs : ({k,l} : Finset I) ⊆ {i,j} := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert, Finset.mem_singleton]
    tauto
  exact hn (Finset.eq_of_subset_of_card_le hs (by simp [Finset.card_pair,hij,hkl]))

private theorem union_two_pairs_lower {I : Type*} [DecidableEq I] {i j k l : I}
    (hij : i ≠ j) (hkl : k ≠ l) (hne : ({k,l} : Finset I) ≠ {i,j}) :
    3 ≤ (({i,j} : Finset I) ∪ {k,l}).card := by
  have hs₁ : ({i,j} : Finset I) ⊆ ({i,j} : Finset I) ∪ {k,l} := Finset.subset_union_left
  have hs₂ : ({k,l} : Finset I) ⊆ ({i,j} : Finset I) ∪ {k,l} := Finset.subset_union_right
  have hn : ({i,j} : Finset I) ≠ ({i,j} : Finset I) ∪ {k,l} := by
    intro he
    rw [←he] at hs₂
    exact hne (Finset.eq_of_subset_of_card_le hs₂ (by simp [Finset.card_pair,hij,hkl]))
  have hl := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs₁,hn⟩)
  rw [Finset.card_pair hij] at hl
  omega

/-- Usable candidate selection. The remaining interfaces are exactly the
three blocking statements: singleton pages cannot be lost, same-tail
singleton pages have different apices, and reciprocal patching prevents
a forced common-head pair. -/
theorem choose_compatible (h : Optimal G O A P)
    (hsize : ∀ Q ∈ R, (F.opts Q).card = 1 ∨ (F.opts Q).card = 2)
    (hsing : ∀ Q ∈ R, (F.opts Q).card = 1 → F.usable Q = F.opts Q)
    (hsing_tail : ∀ Q ∈ R, ∀ U ∈ R, Q ≠ U → F.tail Q = F.tail U →
      (F.opts Q).card = 1 → (F.opts U).card = 1 → Disjoint (F.opts Q) (F.opts U))
    (hforbidden : ∀ Q ∈ R, ∀ U ∈ R, Q ≠ U → F.head Q = F.head U →
      (F.opts Q).card = 2 → (F.opts U).card = 2 →
      ¬ (F.usable Q = {F.far U} ∧ F.usable U = {F.far Q})) :
    ∃ f : Finset V → V, (∀ Q ∈ R, f Q ∈ F.usable Q) ∧
      (∀ Q ∈ R, ∀ U ∈ R, Q ≠ U → F.tail Q = F.tail U → f Q ≠ f U) ∧
      (∀ Q ∈ R, ∀ U ∈ R, Q ≠ U → F.head Q = F.head U →
        (F.opts Q).card = 2 → (F.opts U).card = 2 →
        f Q ≠ F.far U ∨ f U ≠ F.far Q) := by
  let tails := fun Q U => Q ∈ R ∧ U ∈ R ∧ Q ≠ U ∧ F.tail Q = F.tail U
  let heads := fun Q U => Q ∈ R ∧ U ∈ R ∧ Q ≠ U ∧ F.head Q = F.head U ∧
    (F.opts Q).card = 2 ∧ (F.opts U).card = 2
  let t := ∃ Q U, tails Q U
  let u := ∃ Q U, heads Q U
  have ht : ∃ Q U, t → tails Q U := by
    by_cases he : t
    · obtain ⟨Q,U,ht⟩ := he
      exact ⟨Q,U,fun _ => ht⟩
    · exact ⟨∅,∅,fun h => (he h).elim⟩
  have hu : ∃ Q U, u → heads Q U := by
    by_cases he : u
    · obtain ⟨Q,U,hu⟩ := he
      exact ⟨Q,U,fun _ => hu⟩
    · exact ⟨∅,∅,fun h => (he h).elim⟩
  obtain ⟨i,j,ht⟩ := ht
  obtain ⟨k,l,hu⟩ := hu
  have hnon : ∀ Q ∈ R, (F.usable Q).Nonempty := by
    intro Q hQ
    rcases hsize Q hQ with h₁|h₂
    · rw [hsing Q hQ h₁]
      exact Finset.card_pos.mp (by omega)
    · exact F.usable_nonempty_repeated hQ (by omega)
  have htc : t → ∃ x ∈ F.usable i, ∃ y ∈ F.usable j, x ≠ y := by
    intro ht'
    obtain ⟨hi,hj,hne,hcommon⟩ := ht ht'
    have h_i := F.common_tail_keeps h hi hj hne hcommon
    have h_j := F.common_tail_keeps h hj hi hne.symm hcommon.symm
    apply select_distinct (hnon i hi) (hnon j hj)
    rw [h_i,h_j]
    rcases hsize i hi with hi'|hi' <;> rcases hsize j hj with hj'|hj'
    · exact Or.inr (Or.inr (hsing_tail i hi j hj hne hcommon hi' hj'))
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
  have hhc : u → ∃ x ∈ F.usable k, ∃ y ∈ F.usable l, x ≠ F.far l ∨ y ≠ F.far k := by
    intro hu'
    obtain ⟨hk,hl,hne,hcommon,hkc,hlc⟩ := hu hu'
    exact select_not_forbidden (hnon k hk) (hnon l hl)
      (hforbidden k hk l hl hne hcommon hkc hlc)
  have hb : t → u →
      (k ≠ i ∧ k ≠ j ∧ ∃ x ∈ F.usable k, x ≠ F.far l) ∨
      (l ≠ i ∧ l ≠ j ∧ ∃ y ∈ F.usable l, y ≠ F.far k) := by
    intro ht' hu'
    obtain ⟨hi,hj,hij,hcommonT⟩ := ht ht'
    obtain ⟨hk,hl,hkl,hcommonH,hkc,hlc⟩ := hu hu'
    have hne := F.head_pair_not_tail_pair h hi hj hij hcommonT hcommonH
    have hCard : R.card = 3 := by
      have hsub : ({i,j} : Finset (Finset V)) ∪ {k,l} ⊆ R := by
        simp [Finset.union_subset_iff,Finset.insert_subset_iff,hi,hj,hk,hl]
      have hle := Finset.card_le_card hsub
      have hl := union_two_pairs_lower hij hkl hne
      have hr := F.card_le_three h
      omega
    have hOcc := F.occupied_of_three_sources h hCard
    have hAvoidOne {Q U : Finset V} (hQ : Q ∈ R) (hcard : (F.opts Q).card = 2) :
        ∃ x ∈ F.usable Q, x ≠ F.far U := by
      have hKeep := F.occupied_keeps hOcc hQ
      have hleft : ((F.opts Q).erase (F.far U)).Nonempty := by
        apply Finset.card_pos.mp
        by_cases hf : F.far U ∈ F.opts Q
        · rw [Finset.card_erase_of_mem hf,hcard]; decide
        · rw [Finset.erase_eq_of_not_mem hf,hcard]; decide
      obtain ⟨x,hx⟩ := hleft
      exact ⟨x,hKeep.symm ▸ (Finset.mem_erase.mp hx).2,(Finset.mem_erase.mp hx).1⟩
    rcases pair_outside hij hkl hne with ⟨hki,hkj⟩|⟨hli,hlj⟩
    · exact Or.inl ⟨hki,hkj,hAvoidOne (U := l) hk hkc⟩
    · exact Or.inr ⟨hli,hlj,hAvoidOne (U := k) hl hlc⟩
  have hJPos : J.Nonempty := Finset.card_pos.mp (by rw [F.triangle.card_eq]; decide)
  obtain ⟨v,_⟩ := hJPos
  obtain ⟨f,hmem,htf,huf⟩ := select_apices R F.usable
    hnon (fun h => (ht h).2.2.1) (fun h => (hu h).2.2.1) htc hhc hb v
  refine ⟨f,hmem,?_,?_⟩
  · intro Q hQ U hU hne hcommon
    have ht' : t := ⟨Q,U,hQ,hU,hne,hcommon⟩
    obtain ⟨hi,hj,hij,hcommonT⟩ := ht ht'
    have heq := F.tail_pair_unique h hQ hU hi hj hne hij hcommon hcommonT
    rcases pair_order hne heq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact htf ht'
    · exact (htf ht').symm
  · intro Q hQ U hU hne hcommon hQc hUc
    have hu' : u := ⟨Q,U,hQ,hU,hne,hcommon,hQc,hUc⟩
    obtain ⟨hk,hl,hkl,hcommonH,_,_⟩ := hu hu'
    have heq := F.head_pair_unique h hQ hU hk hl hne hkl hcommon hcommonH
    rcases pair_order hne heq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact huf hu'
    · exact (huf hu').symm

end ApexPool

namespace ApexPool
variable (F : ApexPool G O A P J R)

/-- Three finite-choice conditions suffice for the lexicographic
contradiction. They describe only singleton and reciprocal-pair rules,
not arbitrary assumptions about colorings or the cover number. -/
theorem no_missed_triangle (h : Optimal G O A P)
    (ha : Disjoint (triangleEdges G J) (edges G A))
    (hrest : Disjoint (triangleEdges G J) (edges G (P \ R)))
    (hbaseN : ∀ Q ∈ R, s(F.tail Q,F.far Q) ∉ triangleEdges G J)
    (hsize : ∀ Q ∈ R, (F.opts Q).card = 1 ∨ (F.opts Q).card = 2)
    (hsing : ∀ Q ∈ R, (F.opts Q).card = 1 → F.usable Q = F.opts Q)
    (hsing_tail : ∀ Q ∈ R, ∀ U ∈ R, Q ≠ U → F.tail Q = F.tail U →
      (F.opts Q).card = 1 → (F.opts U).card = 1 → Disjoint (F.opts Q) (F.opts U))
    (hforbidden : ∀ Q ∈ R, ∀ U ∈ R, Q ≠ U → F.head Q = F.head U →
      (F.opts Q).card = 2 → (F.opts U).card = 2 →
      ¬ (F.usable Q = {F.far U} ∧ F.usable U = {F.far Q}))
    (hsingleHead : ∀ Q ∈ R, ∀ U ∈ R, Q ≠ U → F.head Q = F.head U →
      ((F.opts Q).card = 1 ∨ (F.opts U).card = 1) →
        F.far U ∉ F.usable Q ∨ F.far Q ∉ F.usable U) : False := by
  obtain ⟨f,hmem,htail,hhead⟩ := F.choose_compatible h hsize hsing hsing_tail hforbidden
  let p := fun Q => ({F.tail Q,F.far Q,f Q} : Finset V)
  have hf : ∀ Q ∈ R, FreePage G O A P Q (p Q) :=
    fun Q hQ => F.free Q hQ (f Q) (Finset.mem_sdiff.mp (hmem Q hQ)).1
  have hj : ∀ Q ∈ R, Disjoint (triangleEdges G J) (triangleEdges G (p Q)) := by
    intro Q hQ
    by_contra hd
    change Meet G J (p Q) at hd
    exact (Finset.mem_sdiff.mp (hmem Q hQ)).2 (apex_mem_of_meet hd.symm (hbaseN Q hQ))
  have hpair : ∀ Q ∈ R, ∀ U ∈ R, Q ≠ U →
      Disjoint (triangleEdges G (p Q)) (triangleEdges G (p U)) := by
    intro Q hQ U hU hn
    by_contra hd
    change Meet G (p Q) (p U) at hd
    have hQp : ({F.tail Q,F.far Q,F.head Q} : Finset V) ∈ P :=
      Eq.mp (congrArg (· ∈ P) (F.form Q hQ)) (Finset.mem_filter.mp (F.source Q hQ)).1
    have hUp : ({F.tail U,F.far U,F.head U} : Finset V) ∈ P :=
      Eq.mp (congrArg (· ∈ P) (F.form U hU)) (Finset.mem_filter.mp (F.source U hU)).1
    have hnQU : ({F.tail Q,F.far Q,F.head Q} : Finset V) ≠ {F.tail U,F.far U,F.head U} :=
      fun he => hn ((F.form Q hQ).trans (he.trans (F.form U hU).symm))
    have hredQ : s(F.tail Q,F.far Q) ∈ redPart G O {F.tail Q,F.far Q,F.head Q} :=
      Eq.mp (congrArg (fun T => s(F.tail Q,F.far Q) ∈ redPart G O T)
        (F.form Q hQ)) (F.baseRed Q hQ)
    have hredU : s(F.tail U,F.far U) ∈ redPart G O {F.tail U,F.far U,F.head U} :=
      Eq.mp (congrArg (fun T => s(F.tail U,F.far U) ∈ redPart G O T)
        (F.form U hU)) (F.baseRed U hU)
    have hpageQ : FreePage G O A P {F.tail Q,F.far Q,F.head Q} (p Q) :=
      Eq.mp (congrArg (fun T => FreePage G O A P T (p Q)) (F.form Q hQ)) (hf Q hQ)
    have hpageU : FreePage G O A P {F.tail U,F.far U,F.head U} (p U) :=
      Eq.mp (congrArg (fun T => FreePage G O A P T (p U)) (F.form U hU)) (hf U hU)
    have hNQ := (Finset.mem_sdiff.mp (hmem Q hQ)).2
    have hNU := (Finset.mem_sdiff.mp (hmem U hU)).2
    rcases h.free_pages_collision hQp hUp hnQU F.triangle (F.gate Q hQ) (F.gate U hU)
        hredQ hredU (hbaseN Q hQ) (hbaseN U hU) hNQ hNU hpageQ hpageU hd with
      ⟨htail',heq⟩|⟨hhead',hqe,hue⟩
    · exact htail Q hQ U hU hn htail' heq
    · rcases hsize Q hQ with h₁|h₁ <;> rcases hsize U hU with h₂|h₂
      · exact (hsingleHead Q hQ U hU hn hhead' (Or.inl h₁)).elim
          (fun hn => hn (hqe ▸ hmem Q hQ)) (fun hn => hn (hue ▸ hmem U hU))
      · exact (hsingleHead Q hQ U hU hn hhead' (Or.inl h₁)).elim
          (fun hn => hn (hqe ▸ hmem Q hQ)) (fun hn => hn (hue ▸ hmem U hU))
      · exact (hsingleHead Q hQ U hU hn hhead' (Or.inr h₂)).elim
          (fun hn => hn (hqe ▸ hmem Q hQ)) (fun hn => hn (hue ▸ hmem U hU))
      · exact (hhead Q hQ U hU hn hhead' h₁ h₂).elim (fun hn => hn hqe) (fun hn => hn hue)
  exact h.no_extra_after_replacements (fun _ hQ => F.source _ hQ)
    p hf hpair F.triangle ha hrest hj

end ApexPool

namespace ApexPool
variable (F : ApexPool G O A P J R) {Q U : Finset V}

/-- The head-to-apex edge is the one used to protect a singleton page.
A singleton apex on J would therefore produce a protected edge of J. -/
theorem singleton_apex_kept
    (hQ : Q ∈ R)
    (hProtect : ∀ x ∈ F.opts Q, s(F.head Q,x) ∉ triangleEdges G J) :
    F.usable Q = F.opts Q := by
  ext x
  constructor
  · exact fun h => (Finset.mem_sdiff.mp h).1
  · intro hx
    refine Finset.mem_sdiff.mpr ⟨hx,?_⟩
    intro hxJ
    have hz := (mem_pair_edges.mp (F.gate Q hQ)).2.2
    exact hProtect x hx (clique_pair_mem F.triangle hz hxJ (F.apex_ne_head hQ hx).symm)

/-- If a common-head source with two original candidates is forced to use
the other source's far vertex, its lost apex is precisely the other source's
tail, so the original option set consists of the other base endpoints. -/
theorem forced_opts_from_common_head (h : Optimal G O A P)
    (hQ : Q ∈ R) (hU : U ∈ R) (hneq : Q ≠ U)
    (hHead : F.head Q = F.head U)
    (hcard : (F.opts Q).card = 2) (hforced : F.usable Q = {F.far U}) :
    F.opts Q = {F.tail U,F.far U} := by
  obtain ⟨v,_,_,hJ⟩ := apex_of_edge F.triangle (F.gate Q hQ)
  have hTail : F.tail U ≠ F.tail Q := fun he =>
    hneq (F.gate_injective h hQ hU (by
      change s(F.tail Q,F.head Q) = s(F.tail U,F.head U)
      rw [he,hHead]))
  have hTailH : F.tail U ≠ F.head Q := by
    rw [hHead]
    exact (mem_pair_edges.mp (F.gate U hU)).1.ne
  have hTailJ := (mem_pair_edges.mp (F.gate U hU)).2.1
  have hTailv := Eq.mp (congrArg (fun T => F.tail U ∈ T) hJ) hTailJ
  simp only [Finset.mem_insert,Finset.mem_singleton] at hTailv
  have hU_v := (hTailv.resolve_left hTail).resolve_left hTailH
  have hfarU : F.far U ∈ F.usable Q := hforced.symm ▸ Finset.mem_singleton_self _
  have hleft : (F.opts Q ∩ J).Nonempty := by
    have hcount := Finset.card_sdiff_add_card_inter (F.opts Q) J
    change (F.usable Q).card + (F.opts Q ∩ J).card = (F.opts Q).card at hcount
    rw [hforced,Finset.card_singleton,hcard] at hcount
    exact Finset.card_pos.mp (by omega)
  obtain ⟨x,hx⟩ := hleft
  obtain ⟨hxO,hxJ⟩ := Finset.mem_inter.mp hx
  rw [hJ] at hxJ
  simp only [Finset.mem_insert,Finset.mem_singleton] at hxJ
  have hxv := (hxJ.resolve_left (F.apex_ne_tail hQ hxO)).resolve_left (F.apex_ne_head hQ hxO)
  have hTailO : F.tail U ∈ F.opts Q := (hU_v.trans hxv.symm).symm ▸ hxO
  have hFarO := (Finset.mem_sdiff.mp hfarU).1
  have hUT : F.tail U ≠ F.far U := (G.mem_edgeSet.mp
    (mem_triangleEdges.mp (Finset.mem_sdiff.mp (F.baseRed U hU)).1).1).ne
  symm
  apply Finset.eq_of_subset_of_card_le
  · simp [Finset.insert_subset_iff,hTailO,hFarO]
  · rw [Finset.card_pair hUT,hcard]

end ApexPool

#print axioms ApexPool.forced_opts_from_common_head

#print axioms ApexPool.no_missed_triangle

#print axioms ApexPool.choose_compatible

#print axioms ApexPool.tail_pair_unique
#print axioms ApexPool.head_pair_unique

#print axioms ApexPool.common_tail_keeps
#print axioms ApexPool.lost_at_most_one

#print axioms select_apices
#print axioms select_distinct
#print axioms select_not_forbidden
end Tuza

