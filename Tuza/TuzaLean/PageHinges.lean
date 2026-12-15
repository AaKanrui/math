import TuzaLean.PagePlan
import TuzaLean.SingleMarks

/-!
# Counting distinct opposite edges of singleton blocks

Every private singleton has a unique free page. Its two apex coordinates
in any page plan therefore recover its marked hinge, independent of the
ordering of the red base. Count the union of these hinges only once, plus
at most one opposite edge for each remaining singleton.
-/
noncomputable section
namespace Tuza.PagePlan
open Finset FaceStats
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {O A P H : Finset (Finset V)}
  {gs : List (Sym2 V × Finset (Finset V))} {Q : Finset V}
  (F : PagePlan G O A P (singles G O A P gs) H)

theorem opposite_private (h : Optimal G O A P)
    (hp : Q ∈ privateSingles G O A P gs) :
    F.opp Q ⊆ privateHinges G O A P gs := by
  obtain ⟨hs,m,hm,rfl⟩ := mem_filter.mp hp
  have hq := mem_union_left H hs
  have hb : TwoBlue G O m.owner := (mem_filter.mp (F.mem_source hq)).2
  have hf := hm.free_page h hb
  intro e he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp he).1
  have hpage : m.page = {F.a m.owner,F.b m.owner,x} :=
    (mem_filter.mp (F.hs hs)).2.unique hf (F.free _ hq x hx)
  have hown := F.form _ hq
  have hz : m.z ∈ ({F.a m.owner,F.b m.owner,F.z m.owner} : Finset V) :=
    hown ▸ (show m.z ∈ m.owner from by simp [Marked.Mark.owner])
  have hz' : m.z ∉ ({F.a m.owner,F.b m.owner,x} : Finset V) :=
    hpage ▸ hm.tip_away h.combined
  have hx : m.x ∈ ({F.a m.owner,F.b m.owner,x} : Finset V) :=
    hpage ▸ (show m.x ∈ m.page from by simp [Marked.Mark.page])
  have hx' : m.x ∉ ({F.a m.owner,F.b m.owner,F.z m.owner} : Finset V) :=
    hown ▸ hm.apex_away
  simp only [mem_insert,mem_singleton] at hz hz' hx hx'
  have hze : m.z = F.z m.owner := by tauto
  have hxe : m.x = x := by tauto
  exact (mem_privateHinges h).mpr ⟨m,hm,hs,by rw [Marked.Mark.hinge,hze,hxe]⟩

theorem opposite_bound (h : Optimal G O A P) :
    F.oppositeEdges.card + (privateSingles G O A P gs).card ≤
      (singles G O A P gs).card + (privateHinges G O A P gs).card := by
  let R := singles G O A P gs \ privateSingles G O A P gs
  have hsub : F.oppositeEdges ⊆ R.biUnion F.opp ∪ privateHinges G O A P gs := by
    intro e he
    obtain ⟨q,hq,hqe⟩ := mem_biUnion.mp he
    by_cases hp : q ∈ privateSingles G O A P gs
    · exact mem_union_right _ (F.opposite_private h hp hqe)
    · exact mem_union_left _ (mem_biUnion.mpr ⟨q,mem_sdiff.mpr ⟨hq,hp⟩,hqe⟩)
  have hb : (R.biUnion F.opp).card ≤ R.card * 1 := by
    apply card_biUnion_le_card_mul
    intro q hq
    exact (card_filter_le _ _).trans (card_image_le.trans (F.single_card q (mem_sdiff.mp hq).1).le)
  have hc : R.card + (privateSingles G O A P gs).card = (singles G O A P gs).card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have hd := (card_le_card hsub).trans (card_union_le _ _)
  omega

#print axioms opposite_bound

end Tuza.PagePlan
