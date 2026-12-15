import TuzaLean.BoundaryUnique
import TuzaLean.HingeFamily
import TuzaLean.RootOccupancy

/-!
# A boundary source is not private

The tetrahedron meets the position's outer page in at most one vertex.
Choose the face missing this vertex. It is edge-disjoint from *every*
triangle meeting the outer page, including the root and the boundary
triangle. It can therefore be inserted along with the boundary triangle
after the flip. This does not require the link hypothesis.
-/

noncomputable section
namespace Tuza.Boundary
open Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}
  {O A P : Finset (Finset V)} {R J W q F : Finset V} {g e t : Sym2 V}

theorem face_missing (D : Tetra G O) {x : V} (hx : x ∈ D.vertices) :
    ∃ i j, x ∉ D.face i j := by
  rcases (D.vert_iff x).mp hx with ⟨i,rfl⟩|⟨i,rfl⟩
  · refine ⟨!i,!i,?_⟩
    have hc (j : Bool) := (D.cross i j).ne
    cases i <;> simp [Tetra.face,D.redRow.ne,D.redRow.ne.symm,hc]
  · refine ⟨!i,i,?_⟩
    have hc (j : Bool) := (D.cross j i).ne.symm
    cases i <;> simp [Tetra.face,D.redCol.ne,D.redCol.ne.symm,hc]

theorem away_from_page (D : Tetra G O) (hj : G.IsNClique 3 J)
    (hd : Disjoint D.domain (triangleEdges G J)) : ∃ i j, Disjoint (D.face i j) J := by
  by_cases hx : Disjoint D.vertices J
  · exact ⟨false,false,hx.mono_left (D.face_sub _ _)⟩
  obtain ⟨x,hx,hj'⟩ := not_disjoint_iff.mp hx
  obtain ⟨i,j,hn⟩ := face_missing D hx
  refine ⟨i,j,disjoint_left.mpr ?_⟩
  intro y hy hy'
  have hne : y ≠ x := by rintro rfl; contradiction
  exact disjoint_left.mp hd (D.pair_mem (D.face_sub _ _ hy) hx hne)
    (clique_pair_mem hj hy' hj' hne)

theorem misses_neighbours (hd : Disjoint F J) (hw : G.IsNClique 3 W) (hm : Meet G W J) :
    Disjoint (triangleEdges G W) (triangleEdges G F) := by
  obtain ⟨e,he,hej⟩ := meet_iff.mp hm
  refine disjoint_left.mpr ?_
  intro f hf hf'
  obtain ⟨x,hxe,hxf⟩ := share_vertex hw he hf
  exact disjoint_left.mp hd (edge_vertex hf' hxf) (edge_vertex hej hxe)

theorem Tagged.not_private (w : Tagged G O A P J W q g e t) (h : Optimal G O A P)
    {m : Marked.Mark V} (hp : Marked.Private G O (A ∪ P) m) (ho : m.owner = q) : False := by
  subst q
  let D := hp.tetra h.combined w.two
  have hbody : D.domain = m.body G := hp.tetra_body _ _
  have hD : Disjoint D.domain (edges G (A ∪ P.erase m.owner)) := by
    refine disjoint_left.mpr ?_
    intro i hi hi'
    obtain ⟨U,hu,he'⟩ := mem_edges.mp hi'
    have hU : U ∈ A ∪ P := union_subset_union (Subset.refl _) (erase_subset _ _) hu
    have hne : m.owner ≠ U := by
      rintro rfl
      rcases mem_union.mp hu with hA|hP
      · exact disjoint_left.mp (h.outer.pages.disjoint_of_edges h.avoid) hA w.owner
      · exact not_mem_erase _ _ hP
    exact disjoint_left.mp (hp.valid.avoid h.combined hU hne) (hbody ▸ hi) he'
  rw [edges_union,disjoint_union_right] at hD
  obtain ⟨R,hr,hm⟩ := position h.outer w.page
  obtain ⟨i,j,hF⟩ := away_from_page D (h.outer.pages.1 _ w.page)
    (hD.1.mono_right (fun _ he => mem_edges.mpr ⟨J,w.page,he⟩))
  have hR := misses_neighbours hF (h.outer.roots.1 _ hr) hm
  have hW := misses_neighbours hF w.tri (meet_iff.mpr ⟨g,w.toRaw.gate_in,w.gate⟩)
  have hs := singleton_subset_iff.mpr w.page
  have hQ := ((sources h).flip hs w.untouched.2).sub (erase_subset m.owner _)
  have hI := (Sources.single (D.face_clique i j) (D.face_source i j)
    (hD.1.symm.mono_right (D.face_mem i j))).flip hs
      (by rw [paired_eq h.outer w.page hr hm,edges_singleton,edges_singleton]; exact hR)
  have hx := w.toRaw.switched h.outer hs (mem_singleton_self _)
  have hsub := edges_mono (G := G) (sub_erase (q := m.owner) (filter_subset (TwoBlue G O) P))
  exact no_pair h (h.outer.flip hs) (h.outer.flip_card hs).2 w.source hQ
    w.tri hx.1 hx.2 ((w.misses_rest h).mono_left hsub)
    (D.face_clique i j) (hI.two _ (mem_singleton_self _))
    (Packing.avoids_member hI.avoid (mem_singleton_self _))
    (Disjoint.mono hsub (D.face_mem i j) hD.2.symm) hW

theorem charged_not_private (h : Optimal G O A P) :
    Disjoint (charged G O A P) (privateLinks G O A (A ∪ P)) := by
  refine disjoint_left.mpr ?_
  intro q hq hp
  obtain ⟨J,W,g,e,t,w⟩ := (mem_filter.mp hq).2
  obtain ⟨m,hm,ho⟩ := (mem_filter.mp hp).2.2.2
  exact w.toTagged.not_private h hm ho

#print axioms charged_not_private
end Tuza.Boundary
