import TuzaLean.Grouping

/-!
# The four faces of a private tetrahedron

The red diagonals are its two rows (viewed as horizontal pairs after a
rotation); all cross edges are blue. The two opposite pairs of blue edges
are indexed by the xor of their endpoint labels. A simultaneous choice
of a side in each pair selects one of the four one-red triangles.
-/

noncomputable section
namespace Tuza
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {O : Finset (Finset V)}
  {T U : Finset V} {e f : Sym2 V}

/-- Edges supported on a triangle meet in a vertex. -/
theorem share_vertex (hT : G.IsNClique 3 T)
    (he : e ∈ triangleEdges G T) (hf : f ∈ triangleEdges G T) :
    ∃ v, v ∈ e ∧ v ∈ f := by
  revert he hf
  refine Sym2.inductionOn e (fun a b he => ?_)
  refine Sym2.inductionOn f (fun x y hf => ?_)
  obtain ⟨c,_,_,hc⟩ := apex_of_edge hT he
  obtain ⟨hxy,hx,hy⟩ := mem_pair_edges.mp hf
  have hne := hxy.ne
  simp only [hc, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with hx|hx|hx
  · exact ⟨x,Sym2.mem_iff.mpr (Or.inl hx),Sym2.mem_mk_left _ _⟩
  · exact ⟨x,Sym2.mem_iff.mpr (Or.inr hx),Sym2.mem_mk_left _ _⟩
  rcases hy with hy|hy|hy
  · exact ⟨y,Sym2.mem_iff.mpr (Or.inl hy),Sym2.mem_mk_right _ _⟩
  · exact ⟨y,Sym2.mem_iff.mpr (Or.inr hy),Sym2.mem_mk_right _ _⟩
  exact False.elim (hne (hx.trans hy.symm))

/-- Two distinct edges of a triangle determine all its vertices. -/
theorem subset_of_two_edges (hT : G.IsNClique 3 T) (hne : e ≠ f)
    (he : e ∈ triangleEdges G T) (hf : f ∈ triangleEdges G T)
    (he' : e ∈ triangleEdges G U) (hf' : f ∈ triangleEdges G U) : T ⊆ U := by
  revert hne he hf he' hf'
  refine Sym2.inductionOn e (fun a b => ?_)
  refine Sym2.inductionOn f (fun x y hne he hf he' hf' => ?_)
  obtain ⟨c,_,_,hc⟩ := apex_of_edge hT he
  obtain ⟨hxy,hx,hy⟩ := mem_pair_edges.mp hf
  obtain ⟨_,ha,hb⟩ := mem_pair_edges.mp he'
  obtain ⟨_,hx',hy'⟩ := mem_pair_edges.mp hf'
  have hxy' := hxy.ne
  simp only [hc, Finset.mem_insert, Finset.mem_singleton] at hx hy
  have hmem : c ∈ U := by
    rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
      first | assumption | contradiction | exact False.elim (hne Sym2.eq_swap)
  rw [hc]
  exact Finset.insert_subset ha (Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hmem))

theorem edges_of_three {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) :
    triangleEdges G {a,b,c} = {s(a,b),s(a,c),s(b,c)} := by
  have ht : G.IsNClique 3 {a,b,c} := SimpleGraph.is3Clique_iff.mpr ⟨a,b,c,hab,hac,hbc,rfl⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · simp [Finset.insert_subset_iff, mem_pair_edges, hab, hac, hbc]
  · apply (triangleEdges_card_le_three ht).trans
    have h₁ : s(a,b) ≠ s(a,c) := by simp [Sym2.eq_iff, hbc.ne, hab.ne.symm]
    have h₂ : s(a,b) ≠ s(b,c) := by simp [Sym2.eq_iff, hab.ne, hac.ne]
    have h₃ : s(a,c) ≠ s(b,c) := by simp [Sym2.eq_iff, hab.ne, hac.ne]
    simp [h₁,h₂,h₃]

/-- Two disjoint red diagonals with all four cross edges blue. -/
structure Tetra (G : SimpleGraph V) (O : Finset (Finset V)) where
  row : Bool → V
  col : Bool → V
  redRow : G.Adj (row false) (row true)
  redCol : G.Adj (col false) (col true)
  notBlueRow : s(row false,row true) ∉ edges G O
  notBlueCol : s(col false,col true) ∉ edges G O
  blue : ∀ i j, s(row i,col j) ∈ edges G O

namespace Tetra
variable (D : Tetra G O)

def vertices : Finset V :=
  {D.row false, D.row true} ∪ {D.col false, D.col true}

def domain := triangleEdges G D.vertices

def edge (d a : Bool) := s(D.row a,D.col (a ^^ d))

def face (a b : Bool) : Finset V :=
  if a = b then {D.row a,D.col a,D.col (!a)} else {D.col a,D.row a,D.row b}

def base (a b : Bool) : Sym2 V :=
  if a = b then s(D.col false,D.col true) else s(D.row false,D.row true)

theorem cross (a b : Bool) : G.Adj (D.row a) (D.col b) :=
  G.mem_edgeSet.mp (edges_graph (D.blue a b))

theorem row_inj : Function.Injective D.row := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact False.elim (D.redRow.ne h) |
    exact False.elim (D.redRow.ne.symm h)

theorem col_inj : Function.Injective D.col := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact False.elim (D.redCol.ne h) |
    exact False.elim (D.redCol.ne.symm h)

theorem edge_inj {d a d' a' : Bool} (he : D.edge d a = D.edge d' a') :
    d = d' ∧ a = a' := by
  rcases Sym2.eq_iff.mp he with ⟨hr,hc⟩ | ⟨hr,_⟩
  · have ha := D.row_inj hr
    have hf := D.col_inj hc
    subst a'
    cases a <;> cases d <;> cases d' <;> simp_all
  · exact False.elim ((D.cross _ _).ne hr)

theorem edge_opposite (d : Bool) {a b : Bool} (hab : a ≠ b) {x : V}
    (ha : x ∈ D.edge d a) (hb : x ∈ D.edge d b) : False := by
  simp only [edge, Sym2.mem_iff] at ha hb
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · exact hab (D.row_inj (ha.symm.trans hb))
  · exact (D.cross _ _).ne (ha.symm.trans hb)
  · exact (D.cross _ _).ne (hb.symm.trans ha)
  have hf := D.col_inj (ha.symm.trans hb)
  cases a <;> cases b <;> cases d <;> simp_all

theorem edge_blue (d a : Bool) : D.edge d a ∈ edges G O := D.blue _ _

theorem base_red (a b : Bool) : D.base a b ∉ edges G O := by
  unfold base
  split <;> first | exact D.notBlueRow | exact D.notBlueCol

theorem row_mem (a : Bool) : D.row a ∈ D.vertices := by cases a <;> simp [vertices]

theorem col_mem (a : Bool) : D.col a ∈ D.vertices := by cases a <;> simp [vertices]

theorem vert_iff (x : V) : x ∈ D.vertices ↔ (∃ a, x = D.row a) ∨ (∃ a, x = D.col a) := by
  simp [vertices,Bool.exists_bool]
  tauto

theorem clique : G.IsClique (D.vertices : Set V) := by
  intro x hx y hy hne
  rcases (D.vert_iff x).mp hx with ⟨i,rfl⟩|⟨i,rfl⟩ <;>
    rcases (D.vert_iff y).mp hy with ⟨j,rfl⟩|⟨j,rfl⟩
  · cases i <;> cases j <;> first | contradiction | exact D.redRow | exact D.redRow.symm
  · exact D.cross i j
  · exact (D.cross j i).symm
  · cases i <;> cases j <;> first | contradiction | exact D.redCol | exact D.redCol.symm

theorem pair_mem {x y : V} (hx : x ∈ D.vertices) (hy : y ∈ D.vertices) (hne : x ≠ y) :
    s(x,y) ∈ D.domain := mem_pair_edges.mpr ⟨D.clique hx hy hne,hx,hy⟩

theorem edge_mem (d a : Bool) : D.edge d a ∈ D.domain :=
  D.pair_mem (D.row_mem _) (D.col_mem _) (D.cross _ _).ne

theorem face_sub (a b : Bool) : D.face a b ⊆ D.vertices := by
  unfold face
  split <;> simp [Finset.insert_subset_iff,D.row_mem,D.col_mem]

theorem face_mem (a b : Bool) : triangleEdges G (D.face a b) ⊆ D.domain := by
  intro e he
  obtain ⟨h,h'⟩ := mem_triangleEdges.mp he
  exact mem_triangleEdges.mpr ⟨h,fun x hx => D.face_sub _ _ (h' _ hx)⟩

theorem face_clique (a b : Bool) : G.IsNClique 3 (D.face a b) := by
  unfold face
  split
  · apply SimpleGraph.is3Clique_iff.mpr
    exact ⟨_,_,_,D.cross _ _, D.cross _ _, by cases a <;>
       first | exact D.redCol | exact D.redCol.symm, rfl⟩
  · rename_i hn
    apply SimpleGraph.is3Clique_iff.mpr
    exact ⟨_,_,_,(D.cross _ _).symm,(D.cross _ _).symm,by
      cases a <;> cases b <;> first | contradiction | exact D.redRow | exact D.redRow.symm,rfl⟩

theorem face_edges (a b : Bool) :
    triangleEdges G (D.face a b) = {D.edge false a, D.edge true b, D.base a b} := by
  cases a <;> cases b
  · exact edges_of_three (D.cross _ _) (D.cross _ _) D.redCol
  · simp only [face,base,edge, Bool.false_eq_true, ↓reduceIte,
      Bool.false_xor,Bool.true_xor,Bool.not_true]
    rw [edges_of_three (D.cross _ _).symm (D.cross _ _).symm D.redRow,
      (show s(D.col false,D.row false) = s(D.row false,D.col false) from Sym2.eq_swap), (show s(D.col false,D.row true) = s(D.row true,D.col false) from Sym2.eq_swap)]
  · simp only [face,base,edge, Bool.true_eq_false, ↓reduceIte,
      Bool.true_xor,Bool.false_xor,Bool.not_false]
    rw [edges_of_three (D.cross _ _).symm (D.cross _ _).symm D.redRow.symm,
      (show s(D.col true,D.row true) = s(D.row true,D.col true) from Sym2.eq_swap), (show s(D.col true,D.row false) = s(D.row false,D.col true) from Sym2.eq_swap),
      (show s(D.row true,D.row false) = s(D.row false,D.row true) from Sym2.eq_swap)]
  · simp only [face,base,edge,↓reduceIte,Bool.true_xor,Bool.not_false,Bool.not_true]
    rw [edges_of_three (D.cross _ _) (D.cross _ _) D.redCol.symm,
      (show s(D.col true,D.col false) = s(D.col false,D.col true) from Sym2.eq_swap)]

theorem face_blue (a b : Bool) :
    triangleEdges G (D.face a b) ∩ edges G O = {D.edge false a, D.edge true b} := by
  ext e
  rw [D.face_edges,Finset.mem_inter]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have h₀ := D.edge_blue false a
  have h₁ := D.edge_blue true b
  have h₂ := D.base_red a b
  constructor
  · rintro ⟨h|h|h,hb⟩
    · exact .inl h
    · exact .inr h
    · exact False.elim (h₂ (h ▸ hb))
  · rintro (rfl|rfl) <;> simp_all

theorem face_source (a b : Bool) : TwoBlue G O (D.face a b) := by
  unfold TwoBlue
  rw [D.face_blue]
  exact Finset.card_pair (fun h => Bool.false_ne_true (D.edge_inj h).1)

theorem edge_in_face (a b d : Bool) :
    D.edge d (if d then b else a) ∈ triangleEdges G (D.face a b) := by
  cases d <;> simp [D.face_edges]

theorem base_distinct :
    s(D.col false,D.col true) ≠ s(D.row false,D.row true) := by
  rw [Ne, Sym2.eq_iff]
  exact fun h => h.elim (fun h => (D.cross false false).ne h.1.symm)
    (fun h => (D.cross true false).ne h.1.symm)

theorem base_missing (a b : Bool) : D.base a b ∉ triangleEdges G (D.face a (!b)) := by
  have hn : D.base a b ≠ D.base a (!b) := by
    cases a <;> cases b <;> first | exact D.base_distinct | exact Ne.symm D.base_distinct
  rw [D.face_edges]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro (h|h|h)
  · exact D.base_red a b (h.symm ▸ D.edge_blue false a)
  · exact D.base_red a b (h.symm ▸ D.edge_blue true (!b))
  · contradiction

theorem avoid_edge (e : Sym2 V) : ∃ a b, e ∉ triangleEdges G (D.face a b) := by
  by_contra! h
  have h₁ := h false false
  have h₂ := h true true
  rw [D.face_edges] at h₁ h₂
  simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
  rcases h₁ with he|he|he
  · subst e
    rcases h₂ with h|h|h
    · exact Bool.false_ne_true (D.edge_inj h).2
    · exact Bool.false_ne_true (D.edge_inj h).1
    · exact D.base_red _ _ (h ▸ D.edge_blue false false)
  · subst e
    rcases h₂ with h|h|h
    · exact Ne.symm Bool.false_ne_true (D.edge_inj h).1
    · exact Bool.false_ne_true (D.edge_inj h).2
    · exact D.base_red _ _ (h ▸ D.edge_blue true false)
  · subst e
    exact D.base_missing false false (h false true)

/-- Any triangle blocking every face lies entirely in the tetrahedron. -/
theorem subset_of_blocks (hT : G.IsNClique 3 T)
    (h : ∀ a b, Meet G T (D.face a b)) : T ⊆ D.vertices := by
  obtain ⟨e,he,he'⟩ := meet_iff.mp (h false false)
  obtain ⟨a,b,ha⟩ := D.avoid_edge e
  obtain ⟨f,hf,hf'⟩ := meet_iff.mp (h a b)
  exact subset_of_two_edges hT (by rintro rfl; contradiction) he hf
    (D.face_mem _ _ he') (D.face_mem _ _ hf')

theorem root_outside (hO : Packing G O) (hT : T ∈ O) : ¬ T ⊆ D.vertices := by
  have hTri := hO.1 _ hT
  have hle (a b : V) (hne : a ≠ b) (hred : s(a,b) ∉ edges G O) :
      (T ∩ {a,b}).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨hxx,hx'⟩ := Finset.mem_inter.mp hx
    obtain ⟨hyy,hy'⟩ := Finset.mem_inter.mp hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx' hy'
    rcases hx' with rfl|rfl <;> rcases hy' with rfl|rfl <;>
      first | rfl | exact False.elim (hred (mem_edges.mpr
        ⟨_,hT,clique_pair_mem hTri hxx hyy hne⟩)) |
      exact False.elim (hred (mem_edges.mpr ⟨_,hT,clique_pair_mem hTri hyy hxx hne⟩))
  intro hsub
  have he : T = T ∩ D.vertices := (Finset.inter_eq_left.mpr hsub).symm
  have ht := hTri.card_eq
  rw [he, vertices, Finset.inter_union_distrib_left] at ht
  have hl := (Finset.card_union_le _ _).trans (Nat.add_le_add
    (hle _ _ D.redRow.ne D.notBlueRow) (hle _ _ D.redCol.ne D.notBlueCol))
  omega

theorem root_unique (hO : Packing G O) (hT : T ∈ O)
    (he : e ∈ triangleEdges G T) (hf : f ∈ triangleEdges G T)
    (he' : e ∈ D.domain) (hf' : f ∈ D.domain) : e = f := by
  by_contra hn
  exact D.root_outside hO hT (subset_of_two_edges (hO.1 _ hT) hn he hf he' hf')

#print axioms Tetra.root_unique
#print axioms Tetra.subset_of_blocks

end Tetra
end Tuza
