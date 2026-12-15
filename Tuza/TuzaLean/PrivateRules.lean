import TuzaLean.ArmStats
import TuzaLean.Coloring
import TuzaLean.SingleMarks

/-!
# The private-source rules, including the shared-hinge saving

A one-gate contact fixes a private mark only up to the order of its
base. One rule of weight three serves either order. At a hinge that
occurs several times among the singletons, a single rule of weight
four suffices, regardless of multiplicity.
-/

noncomputable section
namespace Tuza
open Finset Coloring FaceStats
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {O A P : Finset (Finset V)}
  {q W : Finset V} {χ : V → Bool} {m n : Marked.Mark V}

def OneNeed (G : SimpleGraph V) (O A P : Finset (Finset V)) (q : Finset V)
    (χ : V → Bool) (W : Finset V) : Prop :=
  ∃ m : Marked.Mark V, Marked.Private G O (A ∪ P) m ∧ m.owner = q ∧
    TwoBlue G O q ∧ m.hinge ∈ triangleEdges G W ∧
      s(m.a,m.z) ∈ triangleEdges G W ∧ ¬ Cross χ m.hinge ∧ Cross χ s(m.a,m.z)

theorem Marked.Private.arm (hm : Marked.Private G O (A ∪ P) m)
    (h : Optimal G O A P) (hb : TwoBlue G O m.owner) :
    Arm G O A P m.owner m.a m.z m.x :=
  ⟨m.b,rfl,mem_sdiff.mpr ⟨hm.valid.spine.2,hm.redBase⟩,hm.free_page h hb⟩

theorem OneNeed.isPrivateSource (hn : OneNeed G O A P q χ W) :
    IsPrivateSource G O A P q := by
  obtain ⟨m,hm,rfl,_⟩ := hn
  exact ⟨m,hm,rfl⟩

theorem OneNeed.gate (hn : OneNeed G O A P q χ W) (h : Optimal G O A P) :
    ∃ g ∈ bluePart G O q, g ∈ triangleEdges G W ∧ Cross χ g := by
  obtain ⟨m,hm,rfl,hb,_,hg,_,hc⟩ := hn
  exact ⟨_,mem_inter.mpr ((hm.arm h hb).gate h (hm.single h hb)),hg,hc⟩

variable [Fintype V]

theorem OneNeed.rate (h : Optimal G O A P) (hq : IsPrivateSource G O A P q)
    (hb : TwoBlue G O q) :
    ∃ r, Rate G r 3 ∧ ∀ χ W, OneNeed G O A P q χ W → Hit G (r χ) W := by
  obtain ⟨m,hm,rfl⟩ := hq
  obtain ⟨hab,haz,hbz⟩ := SimpleGraph.is3Clique_triple_iff.mp (h.combined.1 _ hm.source)
  obtain ⟨_,hax,hbx⟩ := SimpleGraph.is3Clique_triple_iff.mp hm.page
  refine ⟨_,rate_three (G.mem_edgeSet.mpr hm.adjacent) False hm.adjacent.ne
    haz.ne.symm hbz.ne.symm hax.ne.symm hbx.ne.symm hab.ne,?_⟩
  rintro χ W ⟨n,hn,he,_,hw,_,hnc,hc⟩
  have hb' : TwoBlue G O n.owner := he.symm ▸ hb
  have an := hn.arm h hb'
  rw [he] at an
  obtain ⟨hz,hx⟩ := an.apices (hm.arm h hb) h (hm.single h hb)
  have hna := (an.geometry h (hm.single h hb)).1
  have ne := (SimpleGraph.is3Clique_triple_iff.mp (h.combined.1 _ hn.source)).2.1.ne
  simp only [Marked.Mark.owner,mem_insert,mem_singleton] at hna
  rw [hz] at ne hc
  rw [hn.hinge_eq hm h hb' he] at hnc hw
  refine ⟨m.hinge,mem_selectWhen.mpr ⟨⟨iff_false_intro hnc,?_⟩,rfl⟩,hw⟩
  rw [Sym2.eq_swap] at hc
  rcases hna with hh|hh|hh
  · exact Or.inl (hh ▸ hc)
  · exact Or.inr (hh ▸ hc)
  · exact (ne hh).elim

variable {gs : List (Sym2 V × Finset (Finset V))}

theorem OneNeed.singletons (h : Optimal G O A P)
    (gs : List (Sym2 V × Finset (Finset V))) :
    ∃ r, Rate G r ((privateSingles G O A P gs).card + 2 * (privateHinges G O A P gs).card) ∧
      ∀ q ∈ singles G O A P gs, ∀ χ W, OneNeed G O A P q χ W → Hit G (r χ) W := by
  let B := privateSingles G O A P gs
  let D := privateHinges G O A P gs
  let f : B → Sym2 V := fun i => (privateMark i).hinge
  let F := fun e => univ.filter (fun i : B => f i = e)
  have hf : ∀ i : B, i ∈ univ → f i ∈ D := fun i hi => mem_image.mpr ⟨i,hi,rfl⟩
  have hsum : (∑ e ∈ D, ((F e).card + 2)) = B.card + 2 * D.card := by
    have hx : ∑ e ∈ D, (F e).card = B.card := by
      simpa [F] using sum_fiberwise_of_maps_to hf (fun i => (1:ℕ))
    rw [sum_add_distrib,hx,sum_const,smul_eq_mul,mul_comm]
  have aux : ∀ e ∈ D, ∃ r, Rate G r ((F e).card + 2) ∧
      ∀ i ∈ F e, ∀ χ W, OneNeed G O A P i.val χ W → Hit G (r χ) W := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    have hm := privateMark_private i
    have hin : i ∈ F (f i) := mem_filter.mpr ⟨hi,rfl⟩
    by_cases hs : (F (f i)).card ≤ 1
    · have hp := card_pos.mpr ⟨i,hin⟩
      obtain ⟨r,hr,hh⟩ := OneNeed.rate h (q:=i.val)
        ⟨privateMark i,hm,privateMark_owner i⟩ (privateMark_owner i ▸ privateMark_blue i)
      refine ⟨r,hr.weaken ?_,?_⟩
      · change 3 ≤ (F (f i)).card + 2
        omega
      intro j hj
      rw [card_le_one.mp hs _ hj i hin]
      exact hh
    · refine ⟨_,(rate_same (G.mem_edgeSet.mpr hm.adjacent)).weaken ?_,?_⟩
      · change 4 ≤ (F (f i)).card + 2
        omega
      rintro j hj χ W ⟨m,hmp,he,hb,hw,_,hsame,_⟩
      have eq : m.hinge = (privateMark i).hinge :=
        (hmp.hinge_eq (privateMark_private j) h (he.symm ▸ hb)
          (he.trans (privateMark_owner j).symm)).trans (mem_filter.mp hj).2
      rw [eq] at hsame hw
      exact ⟨_,mem_selectWhen.mpr ⟨hsame,rfl⟩,hw⟩
  choose! u hr hhit using aux
  refine ⟨_,(Rate.biUnion (w:=fun e => (F e).card + 2) hr).weaken hsum.le,?_⟩
  intro q hq χ W hw
  let i : B := ⟨q,mem_filter.mpr ⟨hq,hw.isPrivateSource⟩⟩
  have he := hf i (mem_univ i)
  exact (hhit (f i) he i (mem_filter.mpr ⟨mem_univ _,rfl⟩) χ W hw).mono
    fun e hh => mem_biUnion.mpr ⟨_,he,hh⟩

#print axioms OneNeed.singletons
end Tuza
