import TuzaLean.Pages

/-!
# Triangular and tetrahedral marks

Geometry for Lemma 7.2 of Nguyen Minh Vuong, arXiv:2612.12882v1.
The two marked edges are the common spine and the line between the two
apices. In the triangular case the latter need not be an edge of the graph.
-/

noncomputable section
namespace Tuza.Marked
open scoped Classical BigOperators

variable {V ι : Type*} {G : SimpleGraph V} {J T W W' : Finset V}
  {R : Finset (Finset V)} {a b z x : V} {e : Sym2 V}

/-- A triangular page with owner abz, or the tetrahedron on these four
vertices with specified opposite pair ab,zx. -/
structure Mark (V : Type*) where
  a : V
  b : V
  z : V
  x : V
  tet : Bool

def Mark.owner (m : Mark V) : Finset V := {m.a, m.b, m.z}
def Mark.page (m : Mark V) : Finset V := {m.a, m.b, m.x}
def Mark.vertices (m : Mark V) : Finset V :=
  if m.tet then insert m.z m.page else m.page
def Mark.body (m : Mark V) (G : SimpleGraph V) := triangleEdges G m.vertices
def Mark.pair (m : Mark V) : Finset (Sym2 V) := {s(m.a,m.b), s(m.z,m.x)}

structure Valid (G : SimpleGraph V) (R : Finset (Finset V)) (m : Mark V) : Prop where
  owned : m.owner ∈ R
  triangle : G.IsNClique 3 m.page
  diff : m.z ≠ m.x
  hinge : m.tet = true → G.Adj m.z m.x
  occupied : ∀ ⦃e⦄, e ∈ m.body G → e ∈ edges G R → e ∈ triangleEdges G m.owner

/-- Same-type marks are edge-disjoint. A triangular mark avoids both
specified edges of every tetrahedral mark. -/
structure Family (G : SimpleGraph V) (R : Finset (Finset V))
    (F : ι → Mark V) (D : Finset ι) : Prop where
  pack : Packing G R
  valid : ∀ i ∈ D, Valid G R (F i)
  apart : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → (F i).tet = (F j).tet →
    Disjoint ((F i).body G) ((F j).body G)
  cross : ∀ i ∈ D, ∀ j ∈ D, (F i).tet = false → (F j).tet = true →
    Disjoint ((F i).body G) (F j).pair

variable {m : Mark V} {F : ι → Mark V} {D : Finset ι} {i j : ι}

theorem edges_sub {S : Finset V} (h : T ⊆ S) :
    triangleEdges G T ⊆ triangleEdges G S := by
  intro e he
  obtain ⟨hg,ht⟩ := mem_triangleEdges.mp he
  exact mem_triangleEdges.mpr ⟨hg, fun v hv => h (ht v hv)⟩

theorem Mark.page_sub (m : Mark V) (G : SimpleGraph V) :
    triangleEdges G m.page ⊆ m.body G := by
  apply edges_sub
  unfold Mark.vertices
  split <;> simp

theorem Valid.spine (h : Valid G R m) :
    s(m.a,m.b) ∈ m.body G ∧ s(m.a,m.b) ∈ triangleEdges G m.owner := by
  have hab := (SimpleGraph.is3Clique_triple_iff.mp h.triangle).1
  exact ⟨m.page_sub G (mem_pair_edges.mpr ⟨hab,by simp [Mark.page]⟩),
    mem_pair_edges.mpr ⟨hab,by simp [Mark.owner]⟩⟩

theorem Valid.avoid (h : Valid G R m) (hp : Packing G R)
    (hT : T ∈ R) (hne : m.owner ≠ T) : Disjoint (m.body G) (triangleEdges G T) := by
  refine Finset.disjoint_left.mpr fun e he ht => ?_
  exact Finset.disjoint_left.mp (hp.edges_disjoint h.owned hT hne)
    (h.occupied he (mem_edges.mpr ⟨T,hT,ht⟩)) ht

/-- A supplied triangle touches its owner. In particular it can add at
most two edges outside the packing. -/
structure Supply (G : SimpleGraph V) (m : Mark V) (W : Finset V) : Prop where
  triangle : G.IsNClique 3 W
  sub : triangleEdges G W ⊆ m.body G
  hit : Meet G W m.owner

theorem Valid.page (h : Valid G R m) : Supply G m m.page := by
  refine ⟨h.triangle, m.page_sub G, meet_iff.mpr ⟨_,?_,h.spine.2⟩⟩
  exact mem_pair_edges.mpr ⟨(mem_pair_edges.mp h.spine.2).1,by simp [Mark.page]⟩

/-- Each triangle edge meets every other edge at a vertex. -/
theorem endpoint (h : G.IsNClique 3 W) (hab : s(a,b) ∈ triangleEdges G W)
    (hm : Meet G W T) : a ∈ T ∨ b ∈ T := by
  obtain ⟨x,_,_,rfl⟩ := apex_of_edge h hab
  by_cases ha : a ∈ T
  · exact Or.inl ha
  have eq : ({a,b,x} : Finset V) = {b,x,a} := by ext; simp; tauto
  rw [eq] at hm
  by_cases he : s(b,x) ∈ triangleEdges G T
  · exact Or.inr (mem_pair_edges.mp he).2.1
  exact (ha (apex_mem_of_meet hm he)).elim

/-- In the tetrahedral case a hit at az is answered by the face bzx,
or conversely with a,b interchanged. The points b,x lie outside J. -/
structure Replacement (G : SimpleGraph V) (m : Mark V) (J W : Finset V) : Prop
    extends Supply G m W where
  avoids : Disjoint (triangleEdges G W) (triangleEdges G J)
  tri : m.tet = false → W = m.page
  tetra : m.tet = true → ∃ a b, a ∈ m.owner ∧ b ∈ m.owner ∧
    b ∉ J ∧ m.x ∉ J ∧ s(a,m.z) ∈ triangleEdges G J ∧ W = {b,m.z,m.x}

theorem tetra_face (hT : G.IsNClique 3 {a,b,z}) (hM : G.IsNClique 3 {a,b,x})
    (hzx : G.Adj z x) (hJ : G.IsNClique 3 J) (haz : s(a,z) ∈ triangleEdges G J)
    (hab : s(a,b) ∉ triangleEdges G J) (hopp : s(z,x) ∉ triangleEdges G J) :
    G.IsNClique 3 {b,z,x} ∧ b ∉ J ∧ x ∉ J ∧
      Disjoint (triangleEdges G {b,z,x}) (triangleEdges G J) := by
  obtain ⟨hab',_,hbz⟩ := SimpleGraph.is3Clique_triple_iff.mp hT
  obtain ⟨_,_,hbx⟩ := SimpleGraph.is3Clique_triple_iff.mp hM
  obtain ⟨_,ha,hz⟩ := mem_pair_edges.mp haz
  have hb : b ∉ J := fun hb => hab (clique_pair_mem hJ ha hb hab'.ne)
  have hx : x ∉ J := fun hx => hopp (clique_pair_mem hJ hz hx hzx.ne)
  refine ⟨SimpleGraph.is3Clique_triple_iff.mpr ⟨hbz,hbx,hzx⟩,hb,hx,?_⟩
  by_contra h
  exact hx (apex_mem_of_meet h (fun he => hb (mem_pair_edges.mp he).2.1))

theorem Valid.replace (h : Valid G R m) (hp : Packing G R)
    (hJ : G.IsNClique 3 J) (hh : Meet G m.owner J)
    (hmiss : Disjoint (triangleEdges G J) m.pair) :
    ∃ W, Replacement G m J W := by
  have hab : s(m.a,m.b) ∉ triangleEdges G J :=
    Finset.disjoint_right.mp hmiss (by simp [Mark.pair])
  have hx : s(m.z,m.x) ∉ triangleEdges G J :=
    Finset.disjoint_right.mp hmiss (by simp [Mark.pair])
  by_cases ht : m.tet = false
  · refine ⟨m.page,h.page,?_,fun _ => rfl,by simp [ht]⟩
    by_contra hmeet
    exact (two_pages h.diff hJ hh hmeet).elim hab hx
  have ht' : m.tet = true := by simpa using ht
  have hT := hp.1 _ h.owned
  have hz : m.z ∈ J := apex_mem_of_meet hh hab
  obtain ⟨huv,huz,hvz⟩ := SimpleGraph.is3Clique_triple_iff.mp hT
  obtain ⟨hux,hvx⟩ := (SimpleGraph.is3Clique_triple_iff.mp h.triangle).2
  rcases endpoint hT h.spine.2 hh with ha|hb
  · have he := clique_pair_mem hJ ha hz huz.ne
    obtain ⟨hw,hb,hx',hd⟩ := tetra_face hT h.triangle (h.hinge ht') hJ he hab hx
    refine ⟨{m.b,m.z,m.x},⟨hw,?_,?_⟩,hd,by simp [ht'],?_⟩
    · apply edges_sub
      intro y hy; simp [Mark.vertices,ht',Mark.page] at hy ⊢; tauto
    · exact meet_iff.mpr ⟨s(m.b,m.z),mem_pair_edges.mpr ⟨hvz,by simp⟩,
        mem_pair_edges.mpr ⟨hvz,by simp [Mark.owner]⟩⟩
    · exact fun _ => ⟨m.a,m.b,by simp [Mark.owner],by simp [Mark.owner],hb,hx',he,rfl⟩
  · have he := clique_pair_mem hJ hb hz hvz.ne
    have hT' : G.IsNClique 3 {m.b,m.a,m.z} :=
      SimpleGraph.is3Clique_triple_iff.mpr ⟨huv.symm,hvz,huz⟩
    have hM' : G.IsNClique 3 {m.b,m.a,m.x} :=
      SimpleGraph.is3Clique_triple_iff.mpr ⟨huv.symm,hvx,hux⟩
    have hba : s(m.b,m.a) ∉ triangleEdges G J := by rwa [Sym2.eq_swap]
    obtain ⟨hw,ha,hx',hd⟩ := tetra_face hT' hM' (h.hinge ht') hJ he hba hx
    refine ⟨{m.a,m.z,m.x},⟨hw,?_,?_⟩,hd,by simp [ht'],?_⟩
    · apply edges_sub
      intro y hy; simp [Mark.vertices,ht',Mark.page] at hy ⊢; tauto
    · exact meet_iff.mpr ⟨s(m.a,m.z),mem_pair_edges.mpr ⟨huz,by simp⟩,
        mem_pair_edges.mpr ⟨huz,by simp [Mark.owner]⟩⟩
    · exact fun _ => ⟨m.b,m.a,by simp [Mark.owner],by simp [Mark.owner],ha,hx',he,rfl⟩

theorem Mark.owner_sub (ht : m.tet = true) : m.owner ⊆ m.vertices := by
  intro y hy
  simp [Mark.vertices,ht,Mark.page,Mark.owner] at hy ⊢
  tauto

/-- The only potential collision with a tetrahedral replacement bzx is
on bx. Such an edge forces the triangular mark's owner to contain one
of b,x as well as one of a,z. This would give it an edge in the tetrahedron. -/
theorem Family.mixed (h : Family G R F D) (hi : i ∈ D) (hj : j ∈ D)
    (ht : (F i).tet = false) (hu : (F j).tet = true)
    (hne : (F i).owner ≠ (F j).owner) (hJ : G.IsNClique 3 J)
    (hh : Meet G (F i).owner J) (hW : Replacement G (F i) J W)
    (hW' : Replacement G (F j) J W') :
    Disjoint (triangleEdges G W) (triangleEdges G W') := by
  have vi := h.valid i hi
  have vj := h.valid j hj
  obtain ⟨a,b,ha,hb,hnb,hnx,haz,rfl⟩ := hW'.tetra hu
  have nozx : s((F j).z,(F j).x) ∉ triangleEdges G W := fun he =>
    Finset.disjoint_left.mp (h.cross i hi j hj ht hu) (hW.sub he) (by simp [Mark.pair])
  have nobz : s(b,(F j).z) ∉ triangleEdges G W := by
    intro he
    have hbz := mem_pair_edges.mpr (show G.Adj b (F j).z ∧ b ∈ (F j).owner ∧
        (F j).z ∈ (F j).owner from ⟨(mem_pair_edges.mp he).1,hb,by simp [Mark.owner]⟩)
    exact Finset.disjoint_left.mp (vi.avoid h.pack vj.owned hne) (hW.sub he) hbz
  by_contra hmeet
  have hm := Meet.symm (show Meet G W {b,(F j).z,(F j).x} from hmeet)
  have hx := apex_mem_of_meet hm nobz
  have hbm : b ∈ W := by
    have eq : ({b,(F j).z,(F j).x} : Finset V) = {(F j).z,(F j).x,b} := by
      ext; simp; tauto
    rw [eq] at hm
    exact apex_mem_of_meet hm nozx
  have abx := (SimpleGraph.is3Clique_triple_iff.mp hW'.triangle).2.1
  have hbx := endpoint hW.triangle (clique_pair_mem hW.triangle hbm hx abx.ne) hW.hit
  have hq : ∃ q ∈ (F i).owner, q ∈ (F j).vertices ∧ q ∉ J := by
    rcases hbx with h|h
    · exact ⟨b,h,Mark.owner_sub hu hb,hnb⟩
    · exact ⟨(F j).x,h,by simp [Mark.vertices,hu,Mark.page],hnx⟩
  have hp : ∃ p ∈ (F i).owner, p ∈ (F j).vertices ∧ p ∈ J := by
    rcases endpoint hJ haz hh.symm with h|h
    · exact ⟨a,h,Mark.owner_sub hu ha,(mem_pair_edges.mp haz).2.1⟩
    · exact ⟨(F j).z,h,by simp [Mark.vertices,hu],(mem_pair_edges.mp haz).2.2⟩
  obtain ⟨q,hq,hq',hn⟩ := hq
  obtain ⟨p,hp,hp',hin⟩ := hp
  have he := clique_pair_mem (h.pack.1 _ vi.owned) hp hq (by rintro rfl; contradiction)
  exact Finset.disjoint_left.mp (vj.avoid h.pack vi.owned hne.symm)
    (mem_pair_edges.mpr ⟨(mem_pair_edges.mp he).1,hp',hq'⟩) he

theorem Family.replacements_disjoint (h : Family G R F D) (hi : i ∈ D) (hj : j ∈ D)
    (hne : (F i).owner ≠ (F j).owner) (hJ : G.IsNClique 3 J)
    (h₁ : Meet G (F i).owner J) (h₂ : Meet G (F j).owner J)
    (hW : Replacement G (F i) J W) (hW' : Replacement G (F j) J W') :
    Disjoint (triangleEdges G W) (triangleEdges G W') := by
  by_cases heq : (F i).tet = (F j).tet
  · have hne' : i ≠ j := by rintro rfl; contradiction
    exact Finset.disjoint_left.mpr fun _ he hf =>
      Finset.disjoint_left.mp (h.apart i hi j hj hne' heq) (hW.sub he) (hW'.sub hf)
  cases ht : (F i).tet <;> cases hu : (F j).tet
  · exact (heq (ht.trans hu.symm)).elim
  · exact h.mixed hi hj ht hu hne hJ h₁ hW hW'
  · exact (h.mixed hj hi hu ht hne.symm hJ h₂ hW' hW).symm
  · exact (heq (ht.trans hu.symm)).elim

/-- Distinct marks with a common owner provide two disjoint triangles. -/
theorem Family.same_owner (h : Family G R F D) (hi : i ∈ D) (hj : j ∈ D)
    (hne : i ≠ j) (ho : (F i).owner = (F j).owner) :
    ∃ W W', Supply G (F i) W ∧ Supply G (F j) W' ∧
      Disjoint (triangleEdges G W) (triangleEdges G W') := by
  have vi := h.valid i hi
  have vj := h.valid j hj
  by_cases heq : (F i).tet = (F j).tet
  · exact ⟨_,_,vi.page,vj.page,Finset.disjoint_left.mpr fun _ he hf =>
      Finset.disjoint_left.mp (h.apart i hi j hj hne heq) (vi.page.sub he) (vj.page.sub hf)⟩
  cases ht : (F i).tet <;> cases hu : (F j).tet
  · exact (heq (ht.trans hu.symm)).elim
  · have hm := vi.page.hit.symm
    rw [ho] at hm
    obtain ⟨W,hw⟩ := vj.replace h.pack vi.triangle hm
      (Finset.disjoint_left.mpr fun _ he hf =>
        Finset.disjoint_left.mp (h.cross i hi j hj ht hu) (vi.page.sub he) hf)
    exact ⟨_,_,vi.page,hw.toSupply,hw.avoids.symm⟩
  · have hm := vj.page.hit.symm
    rw [← ho] at hm
    obtain ⟨W,hw⟩ := vi.replace h.pack vj.triangle hm
      (Finset.disjoint_left.mpr fun _ he hf =>
        Finset.disjoint_left.mp (h.cross j hj i hi hu ht) (vj.page.sub he) hf)
    exact ⟨_,_,hw.toSupply,vj.page,hw.avoids⟩
  · exact (heq (ht.trans hu.symm)).elim

/-- Each owner has at most three marks: the spines are distinct edges. -/
theorem Family.spine_inj (h : Family G R F D) (hi : i ∈ D) (hj : j ∈ D)
    (he : s((F i).a,(F i).b) = s((F j).a,(F j).b)) : i = j := by
  by_contra hne
  have ei := (h.valid i hi).spine.1
  have ej := (h.valid j hj).spine.1
  by_cases heq : (F i).tet = (F j).tet
  · rw [he] at ei
    exact Finset.disjoint_left.mp (h.apart i hi j hj hne heq) ei ej
  cases ht : (F i).tet <;> cases hu : (F j).tet
  · exact heq (ht.trans hu.symm)
  · rw [he] at ei
    exact Finset.disjoint_left.mp (h.cross i hi j hj ht hu) ei (by simp [Mark.pair])
  · rw [← he] at ej
    exact Finset.disjoint_left.mp (h.cross j hj i hi hu ht) ej (by simp [Mark.pair])
  · exact heq (ht.trans hu.symm)

end Tuza.Marked
