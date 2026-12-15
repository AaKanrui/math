import TuzaLean.Local.Cases

/-! # Classifying the two- and four-face domains -/

noncomputable section
namespace Tuza
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {a b c d x y z : V}
  {R S T U F H : Finset V} {O A C : Finset (Finset V)}

theorem meet_on (ht : G.IsNClique 3 T) (ha : a ∈ T) (hb : b ∈ T)
    (ha' : a ∈ U) (hb' : b ∈ U) (hn : a ≠ b) : Meet G T U :=
  meet_iff.mpr ⟨s(a,b),clique_pair_mem ht ha hb hn,
    mem_pair_edges.mpr ⟨ht.isClique ha hb hn,ha',hb'⟩⟩

/-- Two edge-disjoint faces sharing one vertex have no other common vertex. -/
theorem no_other (ht : G.IsNClique 3 T) (hm : ¬ Meet G T U)
    (ha : a ∈ T) (ha' : a ∈ U) (hb : b ∈ T) (hn : a ≠ b) : b ∉ U :=
  fun hb' => hm (meet_on ht ha hb ha' hb' hn)

theorem no_same (ht : G.IsNClique 3 T) (hm : ¬ Meet G T U)
    (ha : a ∈ T) (ha' : a ∈ U) (hb : b ∈ T) (hc : c ∈ U) (hn : a ≠ b) : b ≠ c := by
  rintro rfl
  exact no_other ht hm ha ha' hb hn hc

theorem split_meet (ht : G.IsNClique 3 {a,b,c}) (hu : G.IsNClique 3 U)
    (hm : Meet G {a,b,c} U) (hn : s(a,b) ∉ triangleEdges G U) :
    (∃ x, U = {a,c,x} ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c) ∨
    (∃ x, U = {b,c,x} ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c) := by
  obtain ⟨ha,hb,hc⟩ := triangle_adj ht
  obtain ⟨e,he,hf⟩ := meet_iff.mp hm
  rw [Local.triangleEdges_triple ha hb hc] at he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl|rfl|rfl
  · exact False.elim (hn hf)
  · obtain ⟨x,hxa,hxc,hx⟩ := apex_of_edge hu hf
    refine Or.inl ⟨x,hx,hxa,?_,hxc⟩
    rintro rfl
    exact hn (mem_pair_edges.mpr ⟨ha,by simp [hx]⟩)
  obtain ⟨x,hxb,hxc,hx⟩ := apex_of_edge hu hf
  refine Or.inr ⟨x,hx,?_,hxb,hxc⟩
  rintro rfl
  exact hn (mem_pair_edges.mpr ⟨ha,by simp [hx]⟩)

theorem meet_labels (ht : G.IsNClique 3 T) (hu : G.IsNClique 3 U) (hne : T ≠ U)
    (hm : Meet G T U) :
    ∃ a b c d, T = {a,b,c} ∧ U = {a,b,d} ∧ [a,b,c,d].Nodup := by
  obtain ⟨e,he,hf⟩ := meet_iff.mp hm
  revert he hf
  refine Sym2.inductionOn e (fun a b he hf => ?_)
  obtain ⟨c,hca,hcb,rfl⟩ := apex_of_edge ht he
  obtain ⟨d,hda,hdb,rfl⟩ := apex_of_edge hu hf
  have hcd : c ≠ d := by rintro rfl; contradiction
  have hab := (mem_pair_edges.mp he).1.ne
  exact ⟨a,b,c,d,rfl,rfl,by simp [hab,hca.symm,hcb.symm,hda.symm,hdb.symm,hcd]⟩

theorem afford_alone (ht : G.IsNClique 3 T) : Affordable G (triangleEdges G T) 1 3 := by
  obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := SimpleGraph.is3Clique_iff.mp ht
  rw [← edges_singleton]
  exact Local.shape_alone a b c (by simp [ha.ne,hb.ne,hc.ne]) (by simpa using ht)

theorem afford_two (ht : G.IsNClique 3 T) (hu : G.IsNClique 3 U)
    (hne : T ≠ U) (hm : Meet G T U) :
    Affordable G (triangleEdges G T ∪ triangleEdges G U) 1 2 := by
  obtain ⟨a,b,c,d,rfl,rfl,hn⟩ := meet_labels ht hu hne hm
  have h := Local.shape_two (G := G) a b c d hn (by simp [ht,hu])
  rwa [edges_insert,edges_singleton] at h

/-- Four faces in order with all three consecutive adjacencies. -/
structure Chain (G : SimpleGraph V) (F R T U : Finset V) : Prop where
  page : G.IsNClique 3 F
  root : G.IsNClique 3 R
  centre : G.IsNClique 3 T
  last : G.IsNClique 3 U
  diff : R ≠ T
  left : Meet G R F
  middle : Meet G R T
  right : Meet G T U
  skip₁ : ¬ Meet G F T
  skip₂ : ¬ Meet G R U
  skip₃ : ¬ Meet G F U

theorem Chain.orient (h : Chain G F R T U) :
    ∃ a b c d x, R = {a,b,c} ∧ T = {a,b,d} ∧ F = {a,c,x} ∧ [a,b,c,d,x].Nodup := by
  obtain ⟨a,b,c,d,rfl,rfl,hn⟩ := meet_labels h.root h.centre h.diff h.middle
  have hadj := (triangle_adj h.centre).1
  have hno : s(a,b) ∉ triangleEdges G F := by
    intro he
    exact h.skip₁ (meet_iff.mpr ⟨_,he,mem_pair_edges.mpr ⟨hadj,by simp⟩⟩)
  simp at hn
  rcases split_meet h.root h.page h.left hno with ⟨x,rfl,hxa,hxb,hxc⟩ | ⟨x,rfl,hxa,hxb,hxc⟩
  · have hxd : x ≠ d :=
      no_same (a := a) h.page h.skip₁ (by simp) (by simp) (by simp) (by simp) hxa.symm
    exact ⟨a,b,c,d,x,rfl,rfl,rfl,by simp; grind⟩
  have hxd : x ≠ d :=
    no_same (a := b) h.page h.skip₁ (by simp) (by simp) (by simp) (by simp) hxb.symm
  exact ⟨b,a,c,d,x,Finset.insert_comm ..,Finset.insert_comm ..,rfl,by simp; grind⟩

theorem Chain.affordable (h : Chain G F R T U) :
    Affordable G (edges G {F,R,T,U}) 2 4 := by
  obtain ⟨a,b,c,d,x,rfl,rfl,rfl,hn⟩ := h.orient
  have hadj := (triangle_adj h.root).1
  have hno : s(a,b) ∉ triangleEdges G U := by
    intro he
    exact h.skip₂ (meet_iff.mpr ⟨_,mem_pair_edges.mpr ⟨hadj,by simp⟩,he⟩)
  simp at hn
  rcases split_meet h.centre h.last h.right hno with ⟨y,rfl,hya,hyb,hyd⟩ | ⟨y,rfl,hya,hyb,hyd⟩
  · have hcy : c ≠ y :=
      no_same (a := a) h.root h.skip₂ (by simp) (by simp) (by simp) (by simp) hn.1.2.1
    have hxy : x ≠ y :=
      no_same (a := a) h.page h.skip₃ (by simp) (by simp) (by simp) (by simp) hn.1.2.2.2
    exact Local.shape_fan a b c d x y (by simp; grind) (by simp [h.page,h.root,h.centre,h.last])
  have hcy : c ≠ y :=
    no_same (a := b) h.root h.skip₂ (by simp) (by simp) (by simp) (by simp) hn.2.1.1
  by_cases hxy : x = y
  · subst y
    exact Local.shape_equal a b c d x (by simpa using hn) (by simp [h.page,h.root,h.centre,h.last])
  exact Local.shape_distinct a b c d x y (by simp; grind)
    (by simp [h.page,h.root,h.centre,h.last])

#print axioms Chain.affordable

end Tuza
