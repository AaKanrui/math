import TuzaLean.TetraFamily
import TuzaLean.Coupling

/-!
# The auxiliary graph from a packing of triangles

Associate a bit to each pair of opposite blue edges. We construct the
root data from the actual packing, including the absence of parallel
edges and triangles. The latter uses the possibility of simultaneously
changing the chosen faces: a forbidden cycle would give a triangle
avoiding the retained part of the packing and crossing three blocks.
-/

noncomputable section
namespace Tuza.TetraFamily
open scoped Classical BigOperators

variable {V I : Type*} {G : SimpleGraph V} {O A B : Finset (Finset V)}
  (F : TetraFamily G O A B I) {i j : I} {p q z : I × Bool} {r t u : ↥O}
  {b c : Bool} {x y w : V} {e : Sym2 V}

def variableEdge (p : I × Bool) (b : Bool) := (F.block p.1).edge p.2 b

theorem variable_mem (p : I × Bool) (b : Bool) :
    F.variableEdge p b ∈ (F.block p.1).domain := (F.block _).edge_mem _ _

theorem variable_blue (p : I × Bool) (b : Bool) :
    F.variableEdge p b ∈ edges G O := (F.block _).edge_blue _ _

theorem block_unique (hi : e ∈ (F.block i).domain) (hj : e ∈ (F.block j).domain) : i = j := by
  by_contra hne
  exact Finset.disjoint_left.mp (F.separate hne) hi hj

theorem variable_inj (h : F.variableEdge p b = F.variableEdge q c) :
    p = q ∧ b = c := by
  have hij := F.block_unique (F.variable_mem p b) (h.symm ▸ F.variable_mem q c)
  obtain ⟨i,d⟩ := p
  obtain ⟨j,f⟩ := q
  change i = j at hij
  subst j
  obtain ⟨rfl,rfl⟩ := (F.block i).edge_inj h
  exact ⟨rfl,rfl⟩

include F in
theorem root_unique (hr : e ∈ triangleEdges G r.val) (ht : e ∈ triangleEdges G t.val) : r = t :=
  Subtype.ext (by
    by_contra hne
    exact Finset.disjoint_left.mp (F.outer.roots.edges_disjoint r.property t.property hne) hr ht)

theorem variable_unique (hb : F.variableEdge p b ∈ triangleEdges G r.val)
    (hc : F.variableEdge p c ∈ triangleEdges G r.val) : b = c :=
  (F.variable_inj ((F.block _).root_unique F.outer.roots r.property hb hc
    (F.variable_mem p b) (F.variable_mem p c))).2

def side (r : ↥O) (p : I × Bool) : Bool :=
  decide (F.variableEdge p true ∈ triangleEdges G r.val)

theorem side_eq (hb : F.variableEdge p b ∈ triangleEdges G r.val) :
    F.side r p = b := by
  cases b
  · have hno : F.variableEdge p true ∉ triangleEdges G r.val :=
      fun h => Bool.false_ne_true (F.variable_unique hb h)
    simp [side,hno]
  · simp [side,hb]

def incidence (r : ↥O) (p : I × Bool) := F.variableEdge p (F.side r p)

theorem inc_inj (r : ↥O) : Function.Injective (F.incidence r) :=
  fun _ _ h => (F.variable_inj h).1

theorem inc_mem (r : ↥O) (p : I × Bool) :
    F.incidence r p ∈ (F.block p.1).domain := F.variable_mem p _

theorem inc_vertex (r : ↥O) (p : I × Bool) {x : V} (h : x ∈ F.incidence r p) :
    x ∈ (F.block p.1).vertices := (mem_triangleEdges.mp (F.inc_mem r p)).2 _ h

variable [Fintype I] {s : I × Bool → Bool}

def ports (r : ↥O) : Finset (I × Bool) :=
  Finset.univ.filter (fun p => ∃ b, F.variableEdge p b ∈ triangleEdges G r.val)

theorem mem_ports : p ∈ F.ports r ↔ ∃ b, F.variableEdge p b ∈ triangleEdges G r.val := by
  simp [ports]

theorem inc_root (hp : p ∈ F.ports r) : F.incidence r p ∈ triangleEdges G r.val := by
  obtain ⟨b,hb⟩ := F.mem_ports.mp hp
  rw [incidence, F.side_eq hb]
  exact hb

theorem port_owner (p : I × Bool) (b : Bool) :
    ∃! r : ↥O, p ∈ F.ports r ∧ F.side r p = b := by
  obtain ⟨T,ht,hb⟩ := mem_edges.mp (F.variable_blue p b)
  refine ⟨⟨T,ht⟩,⟨F.mem_ports.mpr ⟨b,hb⟩,F.side_eq hb⟩,?_⟩
  rintro t ⟨hp,hs⟩
  have he := F.inc_root hp
  rw [incidence,hs] at he
  exact F.root_unique he hb

theorem different_blocks (hpq : p ≠ q) (hp : p ∈ F.ports r) (hq : q ∈ F.ports r) :
    p.1 ≠ q.1 := by
  intro heq
  have hq' := F.inc_mem r q
  rw [← heq] at hq'
  exact hpq (F.inc_inj r ((F.block _).root_unique F.outer.roots r.property
    (F.inc_root hp) (F.inc_root hq) (F.inc_mem r p) hq'))

theorem opposite_sides (hrt : r ≠ t) (hr : p ∈ F.ports r) (ht : p ∈ F.ports t) :
    F.side r p ≠ F.side t p := fun h =>
  hrt ((F.port_owner _ _).unique ⟨hr,h⟩ ⟨ht,rfl⟩)

theorem no_third (hrt : r ≠ t) (hru : r ≠ u) (htu : t ≠ u)
    (hr : p ∈ F.ports r) (ht : p ∈ F.ports t) (hu : p ∈ F.ports u) : False := by
  apply F.opposite_sides htu ht hu
  rw [Bool.eq_not_of_ne (F.opposite_sides hrt.symm ht hr),
    Bool.eq_not_of_ne (F.opposite_sides hru.symm hu hr)]

theorem inc_disjoint (hrt : r ≠ t) (hr : p ∈ F.ports r) (ht : p ∈ F.ports t)
    (hx : x ∈ F.incidence r p) (hx' : x ∈ F.incidence t p) : False :=
  (F.block _).edge_opposite _ (F.opposite_sides hrt hr ht) hx hx'

theorem cross_vertex (hp : p ∈ F.ports r) (hq : q ∈ F.ports r) :
    ∃ x, x ∈ F.incidence r p ∧ x ∈ F.incidence r q :=
  share_vertex (F.outer.roots.1 _ r.property) (F.inc_root hp) (F.inc_root hq)

theorem ports_separate (hrt : r ≠ t) (hrp : p ∈ F.ports r) (htp : p ∈ F.ports t)
    (hrq : q ∈ F.ports r) (htq : q ∈ F.ports t) : p = q := by
  by_contra hn
  obtain ⟨x,hxp,hxq⟩ := F.cross_vertex hrp hrq
  obtain ⟨y,hyp,hyq⟩ := F.cross_vertex htp htq
  have hxy : x ≠ y := by rintro rfl; exact F.inc_disjoint hrt hrp htp hxp hyp
  have h₁ := (F.block p.1).pair_mem (F.inc_vertex _ _ hxp) (F.inc_vertex _ _ hyp) hxy
  have h₂ := (F.block q.1).pair_mem (F.inc_vertex _ _ hxq) (F.inc_vertex _ _ hyq) hxy
  exact F.different_blocks hn hrp hrq (F.block_unique h₁ h₂)

theorem no_crossing_triangle (h : F.Optimal s) (hne : i ≠ j) {l : I}
    (hxy : s(x,y) ∈ (F.block i).domain) (hxw : s(x,w) ∈ (F.block j).domain)
    (hyw : s(y,w) ∈ (F.block l).domain) : False := by
  have h₁ := (mem_pair_edges.mp hxy).1
  have h₂ := (mem_pair_edges.mp hxw).1
  have h₃ := (mem_pair_edges.mp hyw).1
  have htri : G.IsNClique 3 {x,y,w} :=
    SimpleGraph.is3Clique_iff.mpr ⟨x,y,w,h₁,h₂,h₃,rfl⟩
  have hd : Disjoint (triangleEdges G {x,y,w}) (edges G B) := by
    rw [edges_of_three h₁ h₂ h₃]
    apply Finset.disjoint_left.mpr
    intro e he hf
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl
    · exact Finset.disjoint_left.mp (F.avoid i) hxy hf
    · exact Finset.disjoint_left.mp (F.avoid j) hxw hf
    · exact Finset.disjoint_left.mp (F.avoid l) hyw hf
  obtain ⟨k,hk⟩ := F.blocked h htri hd
  have hik := F.block_unique hxy ((F.block k).pair_mem (hk (by simp)) (hk (by simp)) h₁.ne)
  have hjk := F.block_unique hxw ((F.block k).pair_mem (hk (by simp)) (hk (by simp)) h₂.ne)
  exact hne (hik.trans hjk.symm)

theorem ports_triangleFree (h : F.Optimal s) (hrt : r ≠ t) (hru : r ≠ u) (htu : t ≠ u)
    (hrp : p ∈ F.ports r) (htp : p ∈ F.ports t) (hrq : q ∈ F.ports r)
    (huq : q ∈ F.ports u) (htz : z ∈ F.ports t) (huz : z ∈ F.ports u) : False := by
  have hpq : p ≠ q := by rintro rfl; exact F.no_third hrt hru htu hrp htp huq
  obtain ⟨x,hxp,hxq⟩ := F.cross_vertex hrp hrq
  obtain ⟨y,hyp,hyz⟩ := F.cross_vertex htp htz
  obtain ⟨w,hwq,hwz⟩ := F.cross_vertex huq huz
  have hxy : x ≠ y := by rintro rfl; exact F.inc_disjoint hrt hrp htp hxp hyp
  have hxw : x ≠ w := by rintro rfl; exact F.inc_disjoint hru hrq huq hxq hwq
  have hyw : y ≠ w := by rintro rfl; exact F.inc_disjoint htu htz huz hyz hwz
  exact F.no_crossing_triangle h (F.different_blocks hpq hrp hrq)
    ((F.block p.1).pair_mem (F.inc_vertex _ _ hxp) (F.inc_vertex _ _ hyp) hxy)
    ((F.block q.1).pair_mem (F.inc_vertex _ _ hxq) (F.inc_vertex _ _ hwq) hxw)
    ((F.block z.1).pair_mem (F.inc_vertex _ _ hyz) (F.inc_vertex _ _ hwz) hyw)

theorem port_room (r : ↥O) :
    (triangleEdges G r.val ∩ edges G B).card + (F.ports r).card ≤ 3 := by
  let S := (F.ports r).image (F.incidence r)
  have hd : Disjoint (triangleEdges G r.val ∩ edges G B) S := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hf
    exact Finset.disjoint_left.mp (F.avoid _) (F.inc_mem _ _) (Finset.mem_inter.mp he).2
  have hsub : (triangleEdges G r.val ∩ edges G B) ∪ S ⊆ triangleEdges G r.val := by
    apply Finset.union_subset Finset.inter_subset_left
    intro e he
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
    exact F.inc_root hp
  have hc := (Finset.card_le_card hsub).trans (triangleEdges_card_le_three
    (F.outer.roots.1 _ r.property))
  rwa [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ (F.inc_inj r)] at hc

/-- A graph-level construction of all the combinatorial inputs of the
coupling. The optimality of one reference choice of faces is enough. -/
def roots (h : F.Optimal s) : RootData (I × Bool) (↥O) where
  ports := F.ports
  side := F.side
  paired r := r.val ∈ touched G O A
  fixed r := (triangleEdges G r.val ∩ edges G B).card
  fixed_pos r := Finset.card_pos.mpr (F.root_fixed h r.property)
  room := F.port_room
  covers := F.port_owner
  separate := F.ports_separate
  triangleFree := F.ports_triangleFree h

#print axioms ports_separate
#print axioms ports_triangleFree
#print axioms roots

end Tuza.TetraFamily
