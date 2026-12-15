import TuzaLean.RootGeometry
import TuzaLean.RootCounts

/-!
# Occupancies of the original roots after arbitrary face choices

All counts below refer to `O`, the actual packing of blue triangles.
On paired roots the varying occupied edges inject into the chosen faces
that are links. The injection uses the exchange obstruction in
`Outer.link_card`, not an assumption about how links behave under a flip.
-/

noncomputable section
namespace Tuza
open scoped Classical BigOperators

variable {V I : Type*} {G : SimpleGraph V} {O A B : Finset (Finset V)}

def privateLinks (G : SimpleGraph V) (O A K : Finset (Finset V)) : Finset (Finset V) :=
  K.filter fun T => TwoBlue G O T ∧ (∃ r ∈ touched G O A, Meet G r T) ∧
    (∃ m, Marked.Private G O K m ∧ m.owner = T)

namespace TetraFamily
variable (F : TetraFamily G O A B I) {i j : I} {p q : I × Bool} {r t : ↥O}
  {b : Bool} {e : Sym2 V} {s s₀ : I × Bool → Bool}

theorem selected (s : I × Bool → Bool) (p : I × Bool) :
    F.variableEdge p (s p) ∈ triangleEdges G (F.pick s p.1) := by
  obtain ⟨i,d⟩ := p
  cases d <;> exact (F.block i).edge_in_face _ _ _

theorem pick_blue (s : I × Bool → Bool) (i : I)
    (he : e ∈ triangleEdges G (F.pick s i)) (hb : e ∈ edges G O) :
    ∃ d, e = F.variableEdge (i,d) (s (i,d)) := by
  have hm := Finset.mem_inter.mpr ⟨he,hb⟩
  rw [pick,(F.block i).face_blue] at hm
  rcases Finset.mem_insert.mp hm with hm|hm
  · exact ⟨false,hm⟩
  · exact ⟨true,Finset.mem_singleton.mp hm⟩

theorem inc_selected (h : s p = F.side r p) :
    F.incidence r p ∈ triangleEdges G (F.pick s p.1) := by
  rw [incidence,← h]
  exact F.selected _ _

variable [Fintype I]

/-- Varying edges of the root are exactly the selected incidences. -/
theorem chosen_eq (s : I × Bool → Bool) (r : ↥O) :
    triangleEdges G r.val ∩ edges G (F.chosen s) =
      ((F.ports r).filter fun p => s p = F.side r p).image (F.incidence r) := by
  ext e
  constructor
  · intro he
    obtain ⟨hr,hc⟩ := Finset.mem_inter.mp he
    obtain ⟨T,ht,hT⟩ := mem_edges.mp hc
    obtain ⟨i,rfl⟩ := F.mem_chosen.mp ht
    obtain ⟨d,rfl⟩ := F.pick_blue _ _ hT (mem_edges.mpr ⟨_,r.property,hr⟩)
    have hd := F.side_eq hr
    refine Finset.mem_image.mpr ⟨(i,d),Finset.mem_filter.mpr
      ⟨F.mem_ports.mpr ⟨_,hr⟩,hd.symm⟩,?_⟩
    rw [incidence,hd]
  intro he
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨hp,hs⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_inter.mpr ⟨F.inc_root hp,mem_edges.mpr
    ⟨_,F.mem_chosen.mpr ⟨_,rfl⟩,F.inc_selected hs⟩⟩

theorem total_eq (h : F.Optimal s₀) (s : I × Bool → Bool) (r : ↥O) :
    (F.roots h).total s r = (triangleEdges G r.val ∩ edges G (F.outcome s)).card := by
  have hd : Disjoint (triangleEdges G r.val ∩ edges G B)
      (triangleEdges G r.val ∩ edges G (F.chosen s)) :=
    Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (F.chosen_avoids s)
  rw [outcome,edges_union, Finset.inter_union_distrib_left,Finset.card_union_of_disjoint hd,
    F.chosen_eq, Finset.card_image_of_injective _ (F.inc_inj r)]
  rfl

theorem filter_root_card (O : Finset (Finset V)) (p : Finset V → Prop) [DecidablePred p] :
    ((Finset.univ : Finset ↥O).filter fun r => p r.val).card = (O.filter p).card := by
  have hi : (((Finset.univ : Finset ↥O).filter fun r => p r.val).image Subtype.val)
      = O.filter p := by
    ext T
    constructor
    · intro h
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨r.property,(Finset.mem_filter.mp hr).2⟩
    intro h
    obtain ⟨ht,hp⟩ := Finset.mem_filter.mp h
    exact Finset.mem_image.mpr ⟨⟨T,ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,rfl⟩
  rw [← hi,Finset.card_image_of_injective _ Subtype.val_injective]

theorem oneUnpaired_eq (h : F.Optimal s₀) (s : I × Bool → Bool) :
    (F.roots h).oneUnpaired s =
      (O.filter fun T => T ∉ touched G O A ∧ OneBlue G (F.outcome s) T).card := by
  unfold RootData.oneUnpaired
  rw [← filter_root_card]
  congr 1
  ext r
  simp only [Finset.mem_filter, F.total_eq,OneBlue]
  rfl

theorem saturated_eq (h : F.Optimal s₀) (s : I × Bool → Bool) :
    (F.roots h).saturated s = (O.filter (ThreeBlue G (F.outcome s))).card := by
  unfold RootData.saturated
  rw [← filter_root_card]
  congr 1
  ext r
  simp only [Finset.mem_filter, F.total_eq,ThreeBlue]

def ownersAt (s : I × Bool → Bool) (r : ↥O) : Finset (Finset V) :=
  if r.val ∈ touched G O A then
    ((F.ports r).filter (fun p => s p = F.side r p)).image (fun p => F.pick s p.1)
  else ∅

theorem owners_card (h : F.Optimal s₀) (s : I × Bool → Bool) (r : ↥O) :
    (F.ownersAt s r).card =
    if (F.roots h).paired r then (F.roots h).occ s r else 0 := by
  by_cases hr : r.val ∈ touched G O A
  · have hpaired : (F.roots h).paired r := hr
    rw [ownersAt,if_pos hr,if_pos hpaired,RootData.occ]
    apply Finset.card_image_of_injOn
    intro p hp q hq heq
    by_contra hn
    exact F.different_blocks hn (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1
      (F.injective s heq)
  · have hpaired : ¬ (F.roots h).paired r := hr
    rw [ownersAt,if_neg hr,if_neg hpaired,Finset.card_empty]

theorem mem_owners {T : Finset V} (ht : T ∈ F.ownersAt s r) :
    T ∈ F.chosen s ∧ r.val ∈ touched G O A ∧ Meet G r.val T := by
  unfold ownersAt at ht
  split at ht
  · rename_i hr
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hp,hs⟩ := Finset.mem_filter.mp hp
    exact ⟨F.mem_chosen.mpr ⟨_,rfl⟩,hr,meet_iff.mpr ⟨_, F.inc_root hp,F.inc_selected hs⟩⟩
  · simp at ht

theorem owners_disjoint (s : I × Bool → Bool) :
    (Finset.univ : Finset ↥O).toSet.PairwiseDisjoint (F.ownersAt s) := by
  intro r _ t _ hne
  apply Finset.disjoint_left.mpr
  intro T hr ht
  obtain ⟨hT,hrp,hmr⟩ := F.mem_owners hr
  obtain ⟨_,htp,hmt⟩ := F.mem_owners ht
  obtain ⟨i,rfl⟩ := F.mem_chosen.mp hT
  have hd : Disjoint (edges G A) (triangleEdges G (F.pick s i)) :=
    Disjoint.mono (edges_mono F.pages) (F.pick_mem s i) (F.avoid i).symm
  have hc := (F.outer.link_card (F.pick_clique s i) (F.pick_source s i) hd hrp hmr).2.1
  have hh : t.val ∈ touched G O {F.pick s i} ∩ touched G O A :=
    Finset.mem_inter.mpr ⟨mem_touch_single.mpr ⟨t.property,hmt⟩,htp⟩
  rw [hc,Finset.mem_singleton] at hh
  exact hne (Subtype.ext hh.symm)

theorem paired_injection (h : F.Optimal s₀) (s : I × Bool → Bool)
    (hpriv : ∀ i, ∃ m, Marked.Private G O (F.outcome s) m ∧ m.owner = F.pick s i) :
    (F.roots h).pairedOccupied s ≤ (privateLinks G O A (F.outcome s)).card := by
  have hsub : Finset.univ.biUnion (F.ownersAt s) ⊆ privateLinks G O A (F.outcome s) := by
    intro T ht
    obtain ⟨r,_,hr⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨hT,hpaired,hm⟩ := F.mem_owners hr
    obtain ⟨i,rfl⟩ := F.mem_chosen.mp hT
    exact Finset.mem_filter.mpr ⟨F.pick_in _ _, F.pick_source _ _,
      ⟨_,hpaired,hm⟩,hpriv _⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_biUnion (F.owners_disjoint s)] at hc
  simp_rw [F.owners_card h] at hc
  exact hc

#print axioms total_eq
#print axioms oneUnpaired_eq
#print axioms saturated_eq
#print axioms paired_injection

end TetraFamily
end Tuza
