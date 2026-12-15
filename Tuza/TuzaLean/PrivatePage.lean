import TuzaLean.PageReplacement
import TuzaLean.HingeFamily

/-!
# A private tetrahedron has exactly one free page

The argument uses a second face as a one-gate contact. This also shows
that neither the name of a mark nor the ordering of its base endpoints
affects the side set or hinge used in a grouping.
-/

noncomputable section
namespace Tuza.Marked.Private
open Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {O A P L K : Finset (Finset V)}
  {m n : Mark V}

theorem owner_source (h : Private G O (A ∪ P) m) (hop : Optimal G O A P)
    (hb : TwoBlue G O m.owner) : m.owner ∈ P.filter (TwoBlue G O) := by
  rw [← hop.outer.filter_combined]
  exact mem_filter.mpr ⟨h.source,hb⟩

theorem disjoint_body (h : Private G O K m) (hp : Packing G K)
    (hs : L ⊆ K) (hm : m.owner ∉ L) : Disjoint (m.body G) (edges G L) := by
  refine disjoint_left.mpr ?_
  intro e he hf
  obtain ⟨T,ht,hT⟩ := mem_edges.mp hf
  exact disjoint_left.mp (h.valid.avoid hp (hs ht) (by rintro rfl; contradiction)) he hT

theorem avoids_outer (h : Private G O (A ∪ P) m) (hop : Optimal G O A P)
    (hb : TwoBlue G O m.owner) : Disjoint (m.body G) (edges G A) := by
  apply h.disjoint_body hop.combined subset_union_left
  intro hx
  have hy := hop.outer.blue _ hx
  unfold OneBlue at hy
  unfold TwoBlue at hb
  omega

theorem side_eq (h : Private G O K m) : bluePart G O m.page = m.sides := by
  obtain ⟨hab,hax,hbx⟩ := SimpleGraph.is3Clique_triple_iff.mp h.page
  ext e
  rw [bluePart,Mark.page,edges_of_three hab hax hbx,mem_inter,mem_insert]
  constructor
  · rintro ⟨he|he,hb⟩
    · exact (h.redBase (he ▸ hb)).elim
    · exact he
  intro he
  exact ⟨Or.inr he,h.blue he⟩

theorem free_page (h : Private G O (A ∪ P) m) (hop : Optimal G O A P)
    (hb : TwoBlue G O m.owner) : FreePage G O A P m.owner m.page := by
  have hs : TwoBlue G O m.page := by
    change (bluePart G O m.page).card = 2
    rw [h.side_eq,Mark.sides]
    apply card_pair
    have he := (SimpleGraph.is3Clique_triple_iff.mp h.page).1.ne
    rw [Ne,Sym2.eq_iff]
    exact fun h => h.elim (fun h => he h.1) (fun h => he (h.1.trans h.2))
  refine ⟨h.page,((h.avoids_outer hop hb).mono_left (m.page_sub G)).symm,
    hs,?_,by rw [h.side_eq]; exact h.free.mono_right (edges_mono subset_union_right)⟩
  have h₁ : s(m.a,m.b) ∈ redPart G O m.owner := mem_sdiff.mpr ⟨h.valid.spine.2,h.redBase⟩
  have h₂ : s(m.a,m.b) ∈ redPart G O m.page := mem_sdiff.mpr
    ⟨mem_pair_edges.mpr ⟨(mem_pair_edges.mp h.valid.spine.2).1,by simp [Mark.page]⟩,h.redBase⟩
  have hleft := redPart_single h.page hs
  have hright := redPart_single (hop.combined.1 m.owner h.source) hb
  exact (eq_singleton_iff_unique_mem.mpr ⟨h₂,fun _ he =>
    card_le_one.mp hleft.le _ he _ h₂⟩).trans
    (eq_singleton_iff_unique_mem.mpr ⟨h₁,fun _ he =>
      card_le_one.mp hright.le _ he _ h₁⟩).symm

theorem single (h : Private G O (A ∪ P) m) (hop : Optimal G O A P)
    (hb : TwoBlue G O m.owner) : m.owner ∈ singleSources G O A P := by
  let D := h.tetra hop.combined hb
  have hw : D.face false false = {m.a,m.z,m.x} := rfl
  have hsub : triangleEdges G {m.a,m.z,m.x} ⊆ m.body G := by
    rw [← hw,← h.tetra_body hop.combined hb]
    exact D.face_mem false false
  have hrest : (P.filter (TwoBlue G O) \ {m.owner}) ⊆ A ∪ P :=
    sdiff_subset.trans ((filter_subset _ _).trans subset_union_right)
  have hno : m.owner ∉ P.filter (TwoBlue G O) \ {m.owner} := by simp
  refine hop.one_gate_single_source (h.owner_source hop hb)
    (mem_sdiff.mpr ⟨h.valid.spine.2,h.redBase⟩)
    (hw ▸ D.face_clique false false) (hw ▸ D.face_source false false)
    ((h.avoids_outer hop hb).mono_left hsub) ?_
    ((h.disjoint_body hop.combined hrest hno).mono_left hsub) ⟨m.page,h.free_page hop hb⟩
  exact D.base_missing false true

theorem chosen_sides (h : Private G O (A ∪ P) m) (hop : Optimal G O A P)
    (hb : TwoBlue G O m.owner) : singleSides G O A P m.owner = m.sides := by
  rw [singleSides,chosenPage_unique (h.single hop hb) (h.free_page hop hb),h.side_eq]

theorem apex_away (h : Private G O K m) : m.x ∉ m.owner := by
  obtain ⟨_,hx,hy⟩ := SimpleGraph.is3Clique_triple_iff.mp h.page
  simp [Mark.owner,Ne.symm hx.ne,Ne.symm hy.ne,Ne.symm h.adjacent.ne]

theorem tip_away (h : Private G O K m) (hp : Packing G K) : m.z ∉ m.page := by
  obtain ⟨_,hx,hy⟩ := SimpleGraph.is3Clique_triple_iff.mp (hp.1 _ h.source)
  simp [Mark.page,Ne.symm hx.ne,Ne.symm hy.ne,h.adjacent.ne]

theorem hinge_eq (h : Private G O (A ∪ P) m) (hn : Private G O (A ∪ P) n)
    (hop : Optimal G O A P) (hb : TwoBlue G O m.owner) (he : m.owner = n.owner) :
    m.hinge = n.hinge := by
  have hb' : TwoBlue G O n.owner := he ▸ hb
  have hp : m.page = n.page := by
    rw [← chosenPage_unique (h.single hop hb) (h.free_page hop hb),he,
      chosenPage_unique (hn.single hop hb') (hn.free_page hop hb')]
  have hx : m.x ∈ n.page := hp ▸ (show m.x ∈ m.page from by simp [Mark.page])
  have hz : m.z ∈ n.owner := he ▸ (show m.z ∈ m.owner from by simp [Mark.owner])
  have hx' : m.x ∉ n.owner := he ▸ h.apex_away
  have hz' : m.z ∉ n.page := hp ▸ h.tip_away hop.combined
  simp only [Mark.page,Mark.owner,mem_insert,mem_singleton] at hx hz hx' hz'
  have hxe : m.x = n.x := by tauto
  have hze : m.z = n.z := by tauto
  rw [Mark.hinge,Mark.hinge,hxe,hze]

#print axioms free_page
#print axioms single
#print axioms hinge_eq

end Tuza.Marked.Private
