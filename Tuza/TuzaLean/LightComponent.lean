import TuzaLean.BoundaryTag
import TuzaLean.LightPivot

/-!
# Rotating a tight component

Replace U by its internal sources and W. All original sources outside
the component survive in the test packing A ∪ (Q \ S) ∪ U. The
intersection bound counts W once on A and at most once on U.
-/

noncomputable section
namespace Tuza.Boundary
open Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}
  {O A P Q S U I Z : Finset (Finset V)} {J W q F R Y : Finset V} {g e t : Sym2 V}

def rotate (O U S : Finset (Finset V)) (q W : Finset V) :=
  O \ U ∪ S.erase q ∪ {W}

theorem rotate_cost :
    cost G (rotate O U S q W) Z ≤ cost G (O \ U) Z + cost G (S.erase q) Z + cost G {W} Z :=
  (cost_union G (O \ U ∪ S.erase q) {W} Z).trans
    (Nat.add_le_add_right (cost_union G (O \ U) (S.erase q) Z) _)

theorem rotate_budget (ho : Packing G O) (hs : U ⊆ O)
    (hi : Disjoint (edges G (S.erase q)) (triangleEdges G F))
    (hw : Disjoint (triangleEdges G W) (triangleEdges G F)) :
    cost G (rotate O U S q W) {F} + cost G U {F} ≤ (triangleEdges G F ∩ edges G O).card := by
  have h₁ := rotate_cost (G := G) (O := O) (U := U) (S := S) (q := q) (W := W) (Z := {F})
  have h₂ := cost_split (Z := {F}) ho hs
  have h₃ : cost G (S.erase q) {F} = 0 := cost_disjoint (by rw [edges_singleton]; exact hi)
  have h₄ : cost G {W} {F} = 0 := cost_disjoint (by rw [edges_singleton,edges_singleton]; exact hw)
  rw [cost_symm G O {F},cost_single] at h₂
  omega

theorem retained_sub (hq : q ∈ S) (hQ : Q ⊆ P) : Q \ S ⊆ P.erase q := by
  intro T ht
  obtain ⟨ht,hn⟩ := mem_sdiff.mp ht
  exact mem_erase.mpr ⟨fun he => hn (he.symm ▸ hq),hQ ht⟩

theorem Tagged.in_component (w : Tagged G O A P J W q g e t)
    (c : Component G O A Q q S U) : e ∈ edges G U := by
  obtain ⟨R,hR,hE⟩ := mem_edges.mp w.unpaired
  obtain ⟨hr,hn⟩ := mem_sdiff.mp hR
  exact mem_edges.mpr ⟨R,c.tag (mem_sdiff.mpr
    ⟨mem_touch_single.mpr ⟨hr,meet_iff.mpr ⟨e,hE,w.tag⟩⟩,hn⟩),hE⟩

theorem Tagged.avoids_remainder (w : Tagged G O A P J W q g e t) (h : Optimal G O A P)
    (c : Component G O A Q q S U) : Disjoint (edges G (O \ U)) (triangleEdges G W) := by
  refine disjoint_left.mpr ?_
  intro i hi hw
  have he := w.toRaw.on_root hw (edges_mono sdiff_subset hi)
  exact disjoint_left.mp (h.outer.roots.cut c.roots) hi (he.symm ▸ w.in_component c)

/-- The first replacement is again a maximum root packing. -/
theorem Tagged.rotated (w : Tagged G O A P J W q g e t) (h : Optimal G O A P)
    (c : Component G O A (P.filter (TwoBlue G O)) q S U) :
    Packing G (rotate O U S q W) ∧ (rotate O U S q W).card = O.card := by
  have hs := c.sub.trans (filter_subset _ _)
  have ho := h.outer.roots.of_subset (sdiff_subset (s := O) (t := U))
  have hi := h.pack.of_subset ((erase_subset q S).trans hs)
  have hp := ho.union hi c.internal
  have hd : Disjoint (edges G (O \ U ∪ S.erase q)) (triangleEdges G W) := by
    rw [edges_union,disjoint_union_left]
    exact ⟨w.avoids_remainder h c,(w.misses_rest h).mono_left (edges_mono (sub_erase hs))⟩
  refine ⟨hp.union (Packing.single w.tri) (by simpa using hd),?_⟩
  rw [rotate,add_card hp hd,card_union_of_disjoint (ho.disjoint_of_edges c.internal),
    Nat.add_assoc,card_erase_add_one c.link,← c.card,card_sdiff_add_card_eq_card c.roots]

theorem Tagged.cost_pages (w : Tagged G O A P J W q g e t) (h : Optimal G O A P)
    (c : Component G O A (P.filter (TwoBlue G O)) q S U) :
    cost G A (rotate O U S q W) ≤ A.card + 1 := by
  have h₁ : cost G (O \ U) A ≤ cost G O A := cost_mono sdiff_subset
  rw [cost_symm G O A] at h₁
  have h₂ : cost G A O = A.card := h.outer.pages.one_account h.outer.blue
  have h₃ := cost_disjoint (h.avoid.symm.mono_left (edges_mono
    ((erase_subset q S).trans (c.sub.trans (filter_subset _ _)))))
  have h₄ : cost G {W} A ≤ 1 := by
    rw [cost_single]
    exact card_le_one.mpr fun _ hi _ hj =>
      (w.toRaw.on_page (mem_inter.mp hi).1 (mem_inter.mp hi).2).trans
        (w.toRaw.on_page (mem_inter.mp hj).1 (mem_inter.mp hj).2).symm
  rw [cost_symm]
  exact rotate_cost.trans (by omega)

theorem Tagged.cost_external (w : Tagged G O A P J W q g e t) (h : Optimal G O A P)
    (c : Component G O A (P.filter (TwoBlue G O)) q S U) :
    cost G ((P.filter (TwoBlue G O)) \ S) (rotate O U S q W) ≤
      2 * ((P.filter (TwoBlue G O)) \ S).card := by
  let X := (P.filter (TwoBlue G O)) \ S
  have hX : Sources G O A X := (sources h).sub sdiff_subset
  have h₁ : cost G (O \ U) X ≤ cost G O X := cost_mono sdiff_subset
  rw [cost_symm G O X,cost_sources hX] at h₁
  have h₂ := cost_disjoint (((sources h).pack.cut c.sub).symm.mono_left (edges_mono (erase_subset q S)))
  have h₃ : cost G {W} X = 0 := cost_disjoint (by
    rw [edges_singleton]
    exact (w.misses_rest h).symm.mono_right (edges_mono (retained_sub c.link (filter_subset _ _))))
  rw [cost_symm]
  apply rotate_cost.trans
  change cost G (O \ U) X + cost G (S.erase q) X + cost G {W} X ≤ 2 * X.card
  change cost G (S.erase q) X = 0 at h₂
  omega

theorem Tagged.cost_internal (w : Tagged G O A P J W q g e t) (h : Optimal G O A P)
    (c : Component G O A (P.filter (TwoBlue G O)) q S U) :
    cost G U (rotate O U S q W) + 1 ≤ 2 * S.card := by
  have h₁ := cost_disjoint (h.outer.roots.cut c.roots)
  have hs := (sources h).sub ((erase_subset q S).trans c.sub)
  have h₂ : cost G (S.erase q) U ≤ cost G (S.erase q) O := cost_mono_right c.roots
  rw [cost_sources hs] at h₂
  have h₃ : cost G {W} U ≤ cost G {W} O := cost_mono_right c.roots
  rw [cost_single G O W] at h₃
  have h₄ := w.toRaw.one
  unfold OneBlue at h₄
  have h₅ := card_erase_add_one c.link
  rw [cost_symm]
  exact (Nat.add_le_add_right rotate_cost 1).trans (by omega)

theorem Tagged.pivot (w : Tagged G O A P J W q g e t) (h : Optimal G O A P)
    (c : Component G O A (P.filter (TwoBlue G O)) q S U)
    (hr : R ∈ O) (hm : Meet G R J) (hf : FreePage G O A P q F) :
    Pivot G O A P (rotate O U S q W) ((P.filter (TwoBlue G O)) \ S) U R F := by
  let X := (P.filter (TwoBlue G O)) \ S
  let B := rotate O U S q W
  have hX : Sources G O A X := (sources h).sub sdiff_subset
  have hp := h.outer.pages.union hX.pack hX.avoid
  have hd : Disjoint (edges G (A ∪ X)) (edges G U) := by
    rw [edges_union,disjoint_union_left]; exact ⟨c.unpaired.symm,c.external.symm⟩
  have hU := h.outer.roots.of_subset c.roots
  have hcap := w.cost_pages h c
  have hsz : X.card + S.card = (P.filter (TwoBlue G O)).card := card_sdiff_add_card_eq_card c.sub
  obtain ⟨hB,hk⟩ := w.rotated h c
  refine ⟨hB,hk,hp.union hU hd,?_,?_,hcap,?_,?_,hf.1,?_,w.free_meets h hf hr hm,?_⟩
  · change (A ∪ X ∪ U).card = _
    rw [card_union_of_disjoint (hp.disjoint_of_edges hd),
      card_union_of_disjoint (h.outer.pages.disjoint_of_edges hX.avoid),
      Nat.add_assoc,c.card,hsz]
  · have ht := (cost_union G (A ∪ X) U B).trans
      (Nat.add_le_add_right (cost_union G A X B) _)
    have he : cost G X B ≤ 2 * X.card := w.cost_external h c
    have hi : cost G U B + 1 ≤ 2 * S.card := w.cost_internal h c
    change cost G A B ≤ A.card + 1 at hcap
    exact ht.trans (by omega)
  · have hn : R ∉ U := fun hh => Packing.nonmeeting c.unpaired hh w.page hm
    exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hr,hn⟩))
  · exact (meet_cost hm).trans (cost_mono_right (singleton_subset_iff.mpr w.page))
  · rw [edges_union,disjoint_union_left]
    exact ⟨hf.2.1,(free_misses h.pack w.owner hf).mono_left
      (edges_mono (retained_sub c.link (filter_subset _ _)))⟩
  exact (rotate_budget h.outer.roots c.roots
    ((free_misses h.pack w.owner hf).mono_left (edges_mono (sub_erase (c.sub.trans
      (filter_subset _ _))))) (w.misses_free hf)).trans hf.2.2.1.le

#print axioms Tagged.pivot
end Tuza.Boundary
