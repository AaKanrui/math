import TuzaLean.Regional
import TuzaLean.BoundaryTag
import TuzaLean.Koenig

/-!
# Boundary matching and the extra regional saving

We need not reconstruct the entire selected source packing after the
switch. Only the links contribute to the regional count. They survive,
and the matched triangles are disjoint from them. This gives the bound
of Vuong 3.5 without tracking a bijection of discarded sources.
-/

noncomputable section
namespace Tuza.Boundary
open Finset
open scoped Classical

/-- König's bound from the padded Hall lemma. The matching is indexed
by its right endpoints, so the witness explicitly forbids repetitions. -/
theorem bipartite {B C : Type*} [Fintype B] (N : B → Finset C) (L : ℕ)
    (h : ∀ (M : Finset C) (f : ↥M → B), Function.Injective f →
      (∀ i, i.val ∈ N (f i)) → M.card ≤ L) :
    ∃ X : Finset B, ∃ Y : Finset C, X.card + Y.card ≤ L ∧
      ∀ x y, y ∈ N x → x ∈ X ∨ y ∈ Y := by
  by_contra hn
  have hh (X : Finset B) : L < (univ \ X).card + (X.biUnion N).card := by
    by_contra! he
    apply hn
    refine ⟨univ \ X, X.biUnion N,he,?_⟩
    intro x y hxy
    by_cases hx : x ∈ X
    · exact Or.inr (mem_biUnion.mpr ⟨x,hx,hxy⟩)
    exact Or.inl (mem_sdiff.mpr ⟨mem_univ _,hx⟩)
  obtain ⟨d,p,_,hp,hl⟩ := Ryser.hall_pad N L hh
  let M := (univ.image p).toLeft
  have he (i : ↥M) : ∃ x, p x = Sum.inl i.val := by
    obtain ⟨x,_,hx⟩ := mem_image.mp (mem_toLeft.mp i.property)
    exact ⟨x,hx⟩
  choose f hf using he
  exact not_le.mpr hl (h M f (fun i j hij =>
    Subtype.ext (Sum.inl.inj ((hf i).symm.trans ((congrArg p hij).trans (hf j)))))
    (fun i => hp _ _ (hf i)))

variable {V : Type*} {G : SimpleGraph V} {J W q K U p R : Finset V}
    {O A P S : Finset (Finset V)} {g e t a b d : Sym2 V} {tau : ℕ}

/-- The old paired roots which must remain touched. -/
def old (G : SimpleGraph V) (O A P : Finset (Finset V)) :=
  touched G (touched G O A) (P.filter (TwoBlue G O))

theorem untouched_avoids (hu : ∀ J ∈ S, Untouched G O A P J) :
    Disjoint (edges G (touched G O S)) (edges G (P.filter (TwoBlue G O))) := by
  apply disjoint_left.mpr
  intro i hi hq
  obtain ⟨R,hr,hir⟩ := mem_edges.mp hi
  obtain ⟨hr,J,hj,hm⟩ := mem_touched_iff.mp hr
  exact disjoint_left.mp (hu _ hj).2
    (mem_edges.mpr ⟨R,mem_touch_single.mpr ⟨hr,hm⟩,hir⟩) hq

theorem untouched_disjoint (hu : ∀ J ∈ S, Untouched G O A P J) :
    Disjoint (old G O A P) (touched G O S) := by
  apply disjoint_left.mpr
  intro R hr hs
  exact (mem_touched.mp hr).2 (Packing.avoids_member (untouched_avoids hu).symm hs).symm

theorem Tagged.disjoint (h : Optimal G O A P)
    (w : Tagged G O A P J W q g e t) (y : Tagged G O A P K U p a b d)
    (hne : J ≠ K) (ht : t ≠ d) : Disjoint (triangleEdges G W) (triangleEdges G U) := by
  apply disjoint_left.mpr
  intro i hi hi'
  rw [w.shape] at hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · have he := y.toRaw.on_page hi' w.toRaw.outerGate
    exact hne (h.outer.pages.unique_edge w.page y.page w.gate (he.symm ▸ y.gate))
  · have he := y.toRaw.on_root hi' w.toRaw.tagBlue
    have hq := h.pack.unique_edge w.owner y.owner w.tag (he.symm ▸ y.tag)
    subst p
    exact hne (w.same_site h y)
  · rw [y.shape] at hi'
    simp only [mem_insert,mem_singleton] at hi'
    rcases hi' with rfl|rfl|rfl
    · exact w.extA y.toRaw.outerGate
    · exact w.extO y.toRaw.tagBlue
    · exact ht rfl

theorem Tagged.misses_links (h : Optimal G O A P) (w : Tagged G O A P J W q g e t)
    (hn : q ∉ links G O A P) :
    Disjoint (edges G (links G O A P)) (triangleEdges G W) := by
  apply w.toRaw.misses h (Subset.trans touched_subset (filter_subset _ _))
  intro he
  obtain ⟨p,hp,hep⟩ := mem_edges.mp he
  have heq := h.pack.unique_edge w.owner (filter_subset _ _ (touched_subset hp)) w.tag hep
  exact hn (heq.symm ▸ hp)

/-- Any family of distinct positions with distinct external edges buys
as many savings, provided the associated sources are not links. -/
theorem matched_saving (h : Optimal G O A P) (htau : CoverNumber G tau)
    (M : Finset (Sym2 V)) (J : ↥M → Finset V) (hinj : Function.Injective J)
    (hm : ∀ i : ↥M, ∃ W q g e, Tagged G O A P (J i) W q g e i.val ∧ q ∉ links G O A P) :
    tau + A.card + (old G O A P).card + M.card ≤ 3 * O.card := by
  choose W q g e hw hn using hm
  let S := M.attach.image J
  let L := links G O A P
  let F := M.attach.image W
  have hu : ∀ T ∈ S, Untouched G O A P T := by
    intro T ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    exact (hw i).untouched
  have hs : S ⊆ A := fun _ hj => (hu _ hj).1
  have hl : Sources G (turned G O S) (backs G O A S) L :=
    ((sources h).flip hs (untouched_avoids hu)).sub touched_subset
  have hj (i : ↥M) : J i ∈ S := mem_image.mpr ⟨i,mem_attach _ _,rfl⟩
  have hsw (i : ↥M) := (hw i).toRaw.switched h.outer hs (hj i)
  have hf : Sources G (turned G O S) (backs G O A S) F := by
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro T ht
      obtain ⟨i,_,rfl⟩ := mem_image.mp ht
      exact (hw i).tri
    · intro T ht U hu hne e he hs ht'
      obtain ⟨i,_,rfl⟩ := mem_image.mp ht
      obtain ⟨j,_,rfl⟩ := mem_image.mp hu
      have hij : i ≠ j := fun eq => hne (congrArg W eq)
      exact disjoint_left.mp (Tagged.disjoint h (hw i) (hw j) (hinj.ne hij)
        (fun eq => hij (Subtype.ext eq))) (mem_triangleEdges.mpr ⟨he,hs⟩)
          (mem_triangleEdges.mpr ⟨he,ht'⟩)
    · apply disjoint_left.mpr
      intro d hd hf
      obtain ⟨T,ht,hd'⟩ := mem_edges.mp hf
      obtain ⟨i,_,rfl⟩ := mem_image.mp ht
      exact disjoint_left.mp (hsw i).2 hd hd'
    · intro T ht
      obtain ⟨i,_,rfl⟩ := mem_image.mp ht
      exact (hsw i).1
  have hd : Disjoint (edges G L) (edges G F) := by
    apply disjoint_left.mpr
    intro d hd hf
    obtain ⟨T,ht,hd'⟩ := mem_edges.mp hf
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    exact disjoint_left.mp (Tagged.misses_links h (hw i) (hn i)) hd hd'
  have hb := hl.union hf hd
  have hcover := (h.outer.flip hs).cover_links htau hb.pack hb.avoid hb.two
  rw [(h.outer.flip_card hs).1,(h.outer.flip_card hs).2,h.outer.flip_paired hs] at hcover
  have hsub : old G O A P ∪ S ⊆ touched G ((touched G O A \ touched G O S) ∪ S) (L ∪ F) := by
    intro T ht
    rcases mem_union.mp ht with ht|ht
    · obtain ⟨hp,Q,hQ,hmeet⟩ := mem_touched_iff.mp ht
      have hL : Q ∈ L := mem_touched_iff.mpr ⟨hQ,T,hp,hmeet.symm⟩
      exact mem_touched_iff.mpr ⟨mem_union_left _ (mem_sdiff.mpr
        ⟨hp,disjoint_left.mp (untouched_disjoint hu) ht⟩),Q,mem_union_left _ hL,hmeet⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    exact mem_touched_iff.mpr ⟨mem_union_right _ (hj i),W i,
      mem_union_right _ (mem_image.mpr ⟨i,mem_attach _ _,rfl⟩),
      meet_iff.mpr ⟨g i,(hw i).gate,(hw i).toRaw.gate_in⟩⟩
  have hdis : Disjoint (old G O A P) S := by
    apply disjoint_left.mpr
    intro T ht hu
    exact (h.outer.blue _ (hs hu)).ne_root h.outer.roots
      (touched_subset (touched_subset ht))
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hdis,show S.card = M.card by
    rw [show S = M.attach.image J from rfl,card_image_iff.mpr hinj.injOn,card_attach]] at hcard
  omega

theorem matching_cover [Fintype V] (h : Optimal G O A P) (htau : CoverNumber G tau) :
    ∃ X : Finset (Finset V), ∃ Y : Finset (Sym2 V),
      tau + A.card + (old G O A P).card + X.card + Y.card ≤ 3 * O.card ∧
      ∀ J W q g e t, Tagged G O A P J W q g e t → q ∉ links G O A P → J ∈ X ∨ t ∈ Y := by
  let N (J : Finset V) : Finset (Sym2 V) := univ.filter fun t =>
    ∃ W q g e, Tagged G O A P J W q g e t ∧ q ∉ links G O A P
  let L := 3 * O.card - (tau + A.card + (old G O A P).card)
  have hM (M : Finset (Sym2 V)) (J : ↥M → Finset V) (hi : Function.Injective J)
      (hn : ∀ i, i.val ∈ N (J i)) : M.card ≤ L := by
    have hh := matched_saving h htau M J hi (fun i => (mem_filter.mp (hn i)).2)
    unfold L
    omega
  obtain ⟨X,Y,hxy,hc⟩ := bipartite N L hM
  have hq := sources h
  have hh := h.outer.cover_links htau hq.pack hq.avoid hq.two
  change tau + A.card + (old G O A P).card ≤ 3 * O.card at hh
  refine ⟨X,Y,?_,?_⟩
  · unfold L at hxy
    omega
  intro J W q g e t hw hn
  exact hc J t (mem_filter.mpr ⟨mem_univ _,W,q,g,e,hw,hn⟩)

#print axioms matching_cover
end Tuza.Boundary
