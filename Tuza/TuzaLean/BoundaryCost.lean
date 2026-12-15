import TuzaLean.BoundaryRaw

/-!
# A lexicographic incidence test

Count the incidences of any test packing H with a maximum root packing B.
If the count is at most 2|H|−|A|, then the one-blue members must attain
the optimum |A|, and all remaining members are two-blue. This certifies
exchanges without ordering the unpaired component into a path.
-/

noncomputable section
namespace Tuza.Boundary
open Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}
  {O A P Q H X Y Z B C : Finset (Finset V)} {T R : Finset V}

def cost (G : SimpleGraph V) (X Y : Finset (Finset V)) :=
  (edges G X ∩ edges G Y).card

theorem cost_symm (G : SimpleGraph V) (X Y : Finset (Finset V)) : cost G X Y = cost G Y X := by
  rw [cost,cost,inter_comm]

theorem cost_mono (hs : X ⊆ Y) : cost G X Z ≤ cost G Y Z :=
  card_le_card (inter_subset_inter_right (edges_mono hs))

theorem cost_single (G : SimpleGraph V) (X : Finset (Finset V)) (T : Finset V) :
    cost G {T} X = (triangleEdges G T ∩ edges G X).card := by rw [cost,edges_singleton]

theorem cost_disjoint (hd : Disjoint (edges G X) (edges G Y)) : cost G X Y = 0 := by
  rw [cost,disjoint_iff_inter_eq_empty.mp hd,card_empty]

theorem cost_positive (hd : ¬ Disjoint (edges G X) (edges G Y)) : 1 ≤ cost G X Y := by
  obtain ⟨e,he,hf⟩ := not_disjoint_iff.mp hd
  exact card_pos.mpr ⟨e,mem_inter.mpr ⟨he,hf⟩⟩

theorem cost_union (G : SimpleGraph V) (X Y Z : Finset (Finset V)) :
    cost G (X ∪ Y) Z ≤ cost G X Z + cost G Y Z := by
  rw [cost,edges_union,union_inter_distrib_right]
  exact card_union_le _ _

theorem cost_split (hp : Packing G X) (hs : Y ⊆ X) :
    cost G (X \ Y) Z + cost G Y Z = cost G X Z := by
  have hd : Disjoint (edges G (X \ Y) ∩ edges G Z) (edges G Y ∩ edges G Z) :=
    (hp.cut hs).mono inter_subset_left inter_subset_left
  unfold cost
  rw [← card_union_of_disjoint hd,← union_inter_distrib_right,← edges_union,
    sdiff_union_of_subset hs]

theorem cost_sources (hs : Sources G O A X) : cost G X O = 2 * X.card := by
  have hh := hs.pack.source_account (O := O) (fun T hT => Or.inl (hs.two _ hT))
  rw [filter_eq_self.mpr hs.two] at hh
  unfold cost
  omega

theorem cost_erase (hp : Packing G B) (hr : R ∈ B) :
    cost G (B.erase R) H + cost G {R} H = cost G B H := by
  rw [← sdiff_singleton_eq_erase]
  exact cost_split hp (singleton_subset_iff.mpr hr)

/-- Test optimality against an arbitrary maximum packing B, not just O. -/
theorem cost_test (h : Optimal G O A P) (hb : Packing G B) (hk : B.card = O.card)
    (hh : Packing G H) :
    2 * H.card ≤ cost G H B + A.card ∧
    (cost G H B + A.card ≤ 2 * H.card →
      H.card ≤ A.card + (P.filter (TwoBlue G O)).card) := by
  let L := H.filter (OneBlue G B)
  have hs : L ⊆ H := filter_subset _ _
  have ho : Outer G B L :=
    ⟨hb,fun X hp => hk.symm ▸ h.outer.max _ hp,hh.of_subset hs,fun _ ht => (mem_filter.mp ht).2⟩
  have hmax := h.outerMax ho
  have hcount : cost G H B + L.card = 2 * H.card + (H.filter (ThreeBlue G B)).card := by
    apply hh.root_account
    intro T ht hd
    have ha := ho.no_all_red (hh.1 _ ht)
    rw [disjoint_iff_inter_eq_empty.mp hd,card_empty] at ha
    omega
  refine ⟨by omega,?_⟩
  intro hle
  have hL : L.card = A.card := by omega
  have h3 : (H.filter (ThreeBlue G B)).card = 0 := by omega
  have hd := (hh.cut hs).symm
  have htwo : ∀ T ∈ H \ L, TwoBlue G B T := by
    intro T ht
    obtain ⟨ht,hn⟩ := mem_sdiff.mp ht
    have hn1 : ¬ OneBlue G B T := fun he => hn (mem_filter.mpr ⟨ht,he⟩)
    have hn3 : ¬ ThreeBlue G B T := fun he =>
      not_mem_empty T (card_eq_zero.mp h3 ▸ (show T ∈ H.filter (ThreeBlue G B)
        from mem_filter.mpr ⟨ht,he⟩))
    have hl := ho.no_all_red (hh.1 _ ht)
    have hu := (card_le_card (inter_subset_left (s₁ := triangleEdges G T) (s₂ := edges G B))).trans
      (triangleEdges_card_le_three (hh.1 _ ht))
    unfold OneBlue at hn1
    unfold ThreeBlue at hn3
    unfold TwoBlue
    omega
  have hm := h.bound_sources ho hL (hh.of_subset sdiff_subset) hd htwo
  have := card_sdiff_add_card_eq_card hs
  omega

/-- In particular a packing of size a+p at cost at most a+2p cannot
be extended by any triangle with at most two blue edges. -/
theorem no_more (h : Optimal G O A P) (hb : Packing G B) (hk : B.card = O.card)
    (hh : Packing G H) (hn : H.card = A.card + (P.filter (TwoBlue G O)).card)
    (hc : cost G H B ≤ A.card + 2 * (P.filter (TwoBlue G O)).card)
    (ht : G.IsNClique 3 T) (hd : Disjoint (edges G H) (triangleEdges G T))
    (he : cost G {T} B ≤ 2) : False := by
  have hu := hh.union (Packing.single ht) (by simpa using hd)
  have hi := add_card hh hd
  have hi' := cost_union G H {T} B
  have hi'' := (cost_test h hb hk hu).2
  omega

#print axioms cost_test
end Tuza.Boundary
