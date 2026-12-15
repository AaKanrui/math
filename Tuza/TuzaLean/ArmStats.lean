import TuzaLean.CheckShape
import TuzaLean.PageContacts

/-! Geometry of the two gates and two free sides of a single source. -/
noncomputable section
namespace Tuza
open Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {O A P : Finset (Finset V)}
  {q r : Finset V} {e : Sym2 V} {a b z x c w y : V} {m : Marked.Mark V}

namespace Arm

theorem side (arm : Arm G O A P q a z x) (hq : q ∈ singleSources G O A P) :
    s(a,x) ∈ singleSides G O A P q := by
  obtain ⟨b,he,hb,hf⟩ := arm.shape
  rw [singleSides,chosenPage_unique hq hf,hf.bluePart_eq_sides hb]
  simp

theorem gate (arm : Arm G O A P q a z x) (h : Optimal G O A P)
    (hq : q ∈ singleSources G O A P) :
    s(a,z) ∈ triangleEdges G q ∧ s(a,z) ∈ edges G O := by
  obtain ⟨b,rfl,hb,hf⟩ := arm.shape
  obtain ⟨hp,ht⟩ := mem_filter.mp (mem_filter.mp hq).1
  obtain ⟨hab,haz,hbz⟩ := SimpleGraph.is3Clique_triple_iff.mp (h.pack.1 _ hp)
  have he : s(a,z) ∈ triangleEdges G {a,b,z} := mem_pair_edges.mpr ⟨haz,by simp⟩
  exact ⟨he,OneRed.side_blue (h.pack.1 _ hp) ht hb he
    (by simp [Sym2.eq_iff,hbz.ne.symm,hab.ne])⟩

theorem geometry (arm : Arm G O A P q a z x) (h : Optimal G O A P)
    (hq : q ∈ singleSources G O A P) :
    a ∈ q ∧ z ∈ q ∧ x ∈ chosenPage G O A P q ∧
      q \ chosenPage G O A P q = {z} ∧ chosenPage G O A P q \ q = {x} := by
  obtain ⟨b,rfl,hb,hf⟩ := arm.shape
  have hp := (mem_filter.mp (mem_filter.mp hq).1).1
  obtain ⟨hab,haz,hbz⟩ := SimpleGraph.is3Clique_triple_iff.mp (h.pack.1 _ hp)
  obtain ⟨_,hax,hbx⟩ := SimpleGraph.is3Clique_triple_iff.mp hf.1
  have hxz : x ≠ z := by rintro rfl; exact hf.ne_source hp rfl
  rw [chosenPage_unique hq hf]
  refine ⟨by simp,by simp,by simp,?_,?_⟩
  · ext v
    simp only [mem_sdiff,mem_insert,mem_singleton]
    constructor
    · tauto
    rintro rfl
    exact ⟨by tauto,not_or_intro haz.ne.symm (not_or_intro hbz.ne.symm hxz.symm)⟩
  · ext v
    simp only [mem_sdiff,mem_insert,mem_singleton]
    constructor
    · tauto
    rintro rfl
    exact ⟨by tauto,not_or_intro hax.ne.symm (not_or_intro hbx.ne.symm hxz)⟩

theorem apices (arm : Arm G O A P q a z x) (arm' : Arm G O A P q c w y)
    (h : Optimal G O A P) (hq : q ∈ singleSources G O A P) : z = w ∧ x = y := by
  obtain ⟨_,_,_,hz,hx⟩ := arm.geometry h hq
  obtain ⟨_,_,_,hw,hy⟩ := arm'.geometry h hq
  exact ⟨singleton_inj.mp (hz.symm.trans hw),singleton_inj.mp (hx.symm.trans hy)⟩

theorem aligned (arm : Arm G O A P q a z x) (arm' : Arm G O A P q c w y)
    (h : Optimal G O A P) (hq : q ∈ singleSources G O A P)
    (he : s(a,x) = s(c,y)) : a = c ∧ z = w ∧ x = y := by
  obtain ⟨rfl,rfl⟩ := arm.apices arm' h hq
  refine ⟨?_,rfl,rfl⟩
  rcases Sym2.eq_iff.mp he with he|he
  · exact he.1
  · exact he.1.trans he.2

theorem hinge_eq (arm : Arm G O A P q a z x) (h : Optimal G O A P)
    (hm : Marked.Private G O (A ∪ P) m) (he : m.owner = q) (hb : TwoBlue G O q) :
    m.hinge = s(z,x) := by
  subst q
  have am : Arm G O A P m.owner m.a m.z m.x :=
    ⟨m.b,rfl,mem_sdiff.mpr ⟨hm.valid.spine.2,hm.redBase⟩,hm.free_page h hb⟩
  obtain ⟨hz,hx⟩ := am.apices arm h (hm.single h hb)
  rw [Marked.Mark.hinge,hz,hx]

theorem heads_ne (arm : Arm G O A P q a z x) (arm' : Arm G O A P r a w y)
    (h : Optimal G O A P) (hq : q ∈ singleSources G O A P)
    (hr : r ∈ singleSources G O A P) (hne : q ≠ r) : z ≠ w := by
  rintro rfl
  exact disjoint_left.mp (h.pack.edges_disjoint (mem_filter.mp (mem_filter.mp hq).1).1
    (mem_filter.mp (mem_filter.mp hr).1).1 hne) (arm.gate h hq).1 (arm'.gate h hr).1

theorem of_side (h : Optimal G O A P) (hq : q ∈ singleSources G O A P)
    (he : e ∈ singleSides G O A P q) : ∃ a z x, Arm G O A P q a z x ∧ s(a,x) = e := by
  obtain ⟨hp,hb⟩ := mem_filter.mp (mem_filter.mp hq).1
  obtain ⟨a,b,hbase⟩ := Sym2.exists.mp (card_eq_one.mp (redPart_single (h.pack.1 _ hp) hb))
  have hr : s(a,b) ∈ redPart G O q := by rw [hbase]; simp
  obtain ⟨z,_,_,heq⟩ := apex_of_edge (h.pack.1 _ hp) (mem_sdiff.mp hr).1
  have hf := chosenPage_free hq
  obtain ⟨x,_,_,hx⟩ := apex_of_edge hf.1 (mem_sdiff.mp
    (show s(a,b) ∈ redPart G O (chosenPage G O A P q) from hf.2.2.2.1.symm ▸ hr)).1
  rw [hx] at hf
  rw [singleSides,hx,hf.bluePart_eq_sides hr] at he
  rcases mem_insert.mp he with rfl|he
  · exact ⟨a,z,x,⟨b,heq,hr,hf⟩,rfl⟩
  · have swap (v : V) : ({a,b,v} : Finset V) = {b,a,v} := by ext; simp; tauto
    exact ⟨b,z,x,⟨a,heq.trans (swap z),by rwa [Sym2.eq_swap],by rwa [← swap x]⟩,
      (mem_singleton.mp he).symm⟩

end Arm

#print axioms Arm.hinge_eq
#print axioms Arm.of_side
end Tuza
