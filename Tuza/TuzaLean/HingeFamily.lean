import TuzaLean.MarkedFaces

/-!
# Extracting disjoint tetrahedra from private hinges

The index set can be the actual set of distinct hinges. No assumption
that all the eligible private pages have distinct hinges is made.
-/

noncomputable section
namespace Tuza
open scoped Classical

variable {V I : Type*} {G : SimpleGraph V} {O A B K P : Finset (Finset V)}
  {m : Marked.Mark V}

namespace Marked.Private

theorem gates_blue (h : Private G O K m) (hp : Packing G K) (hb : TwoBlue G O m.owner) :
    s(m.a,m.z) ∈ edges G O ∧ s(m.b,m.z) ∈ edges G O := by
  obtain ⟨hab,haz,hbz⟩ := SimpleGraph.is3Clique_triple_iff.mp (hp.1 _ h.source)
  have hsub : triangleEdges G m.owner ∩ edges G O ⊆ {s(m.a,m.z),s(m.b,m.z)} := by
    rw [Mark.owner, edges_of_three hab haz hbz]
    intro e he
    obtain ⟨he,h'⟩ := Finset.mem_inter.mp he
    rcases Finset.mem_insert.mp he with rfl|he
    · exact False.elim (h.redBase h')
    exact he
  have heq := Finset.eq_of_subset_of_card_le hsub (Finset.card_le_two.trans hb.ge)
  have hh : ({s(m.a,m.z),s(m.b,m.z)} : Finset (Sym2 V)) ⊆ edges G O :=
    heq ▸ Finset.inter_subset_right (s₁ := triangleEdges G m.owner) (s₂ := edges G O)
  exact ⟨hh (by simp),hh (by simp)⟩

/-- Put the owner on the row-base face with column label false. -/
def tetra (h : Private G O K m) (hp : Packing G K) (hb : TwoBlue G O m.owner) :
    Tetra G O where
  row i := if i then m.b else m.a
  col i := if i then m.x else m.z
  redRow := (SimpleGraph.is3Clique_triple_iff.mp (hp.1 _ h.source)).1
  redCol := h.adjacent
  notBlueRow := h.redBase
  notBlueCol := h.redHinge
  blue := by
    intro i j
    cases i <;> cases j
    · exact (h.gates_blue hp hb).1
    · exact h.blue (show s(m.a,m.x) ∈ m.sides from by simp [Mark.sides])
    · exact (h.gates_blue hp hb).2
    · exact h.blue (show s(m.b,m.x) ∈ m.sides from by simp [Mark.sides])

theorem tetra_owner (h : Private G O K m) (hp : Packing G K) (hb : TwoBlue G O m.owner) :
    (h.tetra hp hb).face false true = m.owner := by
  ext
  simp [tetra,Tetra.face,Mark.owner]
  tauto

theorem tetra_vertices (h : Private G O K m) (hp : Packing G K) (hb : TwoBlue G O m.owner) :
    (h.tetra hp hb).vertices = m.vertices := by
  ext
  simp [tetra,Tetra.vertices,Mark.vertices,h.isTet,Mark.page]

theorem tetra_body (h : Private G O K m) (hp : Packing G K) (hb : TwoBlue G O m.owner) :
    (h.tetra hp hb).domain = m.body G :=
  congrArg (triangleEdges G) (h.tetra_vertices hp hb)

end Marked.Private

namespace TetraFamily

/-- The reference outcome selects all original owners. -/
def reference (p : I × Bool) : Bool := p.2

theorem of_private [Fintype I] (hopt : Tuza.Optimal G O A P) (M : I → Marked.Mark V)
    (hv : ∀ i, Marked.Private G O (A ∪ P) (M i))
    (hb : ∀ i, TwoBlue G O (M i).owner)
    (ho : Function.Injective (fun i => (M i).owner))
    (hs : ∀ i j, i ≠ j → Disjoint (M i).sides (M j).sides)
    (hh : Function.Injective (fun i => (M i).hinge)) :
    ∃ (B : Finset (Finset V)) (F : TetraFamily G O A B I),
      F.outcome reference = A ∪ P ∧ F.Optimal reference := by
  let S := Finset.univ.image (fun i => (M i).owner)
  let B := (A ∪ P) \ S
  have hK := hopt.combined
  have hsub : S ⊆ A ∪ P := by
    intro T ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    exact (hv i).source
  have ha : A ⊆ B := by
    intro T ht
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (.inl ht),?_⟩
    intro hn
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hn
    have hx := hopt.outer.blue _ ht
    have hy := hb i
    unfold OneBlue at hx
    unfold TwoBlue at hy
    omega
  let F : TetraFamily G O A B I := {
    outer := hopt.outer
    retained := hK.of_subset Finset.sdiff_subset
    pages := ha
    block := fun i => (hv i).tetra hK (hb i)
    separate := by
      intro i j hn
      rw [(hv i).tetra_body,(hv j).tetra_body]
      exact (hv i).disjoint (hv j) hK (ho.ne hn) (hs _ _ hn) (hh.ne hn)
    avoid := by
      intro i
      rw [(hv i).tetra_body]
      refine Finset.disjoint_left.mpr ?_
      intro e he hf
      obtain ⟨T,ht,he'⟩ := mem_edges.mp hf
      obtain ⟨hk,hn⟩ := Finset.mem_sdiff.mp ht
      have hne : (M i).owner ≠ T := fun eq => hn (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq⟩)
      exact Finset.disjoint_left.mp ((hv i).valid.avoid hK hk hne) he he'
  }
  have hchosen : F.chosen reference = S := by
    have hfun : F.pick reference = fun i => (M i).owner := by
      funext i
      exact (hv i).tetra_owner hK (hb i)
    rw [chosen,hfun]
  have heq : F.outcome reference = A ∪ P := by
    rw [outcome,hchosen]
    exact Finset.sdiff_union_of_subset hsub
  exact ⟨B,F,heq,F.from_optimal hopt heq⟩

/-- Choose one owner per distinct red hinge, as in baseline §4. -/
theorem of_hinges (hopt : Tuza.Optimal G O A P) (M : I → Marked.Mark V) (S : Finset I)
    (hv : ∀ i ∈ S, Marked.Private G O (A ∪ P) (M i))
    (hb : ∀ i ∈ S, TwoBlue G O (M i).owner)
    (ho : Set.InjOn (fun i => (M i).owner) S)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (M i).sides (M j).sides) :
    ∃ (B : Finset (Finset V)) (F : TetraFamily G O A B (↥(S.image (fun i => (M i).hinge)))),
      F.outcome reference = A ∪ P ∧ F.Optimal reference := by
  let J := S.image fun i => (M i).hinge
  have hex (j : ↥J) : ∃ i ∈ S, (M i).hinge = j.val := Finset.mem_image.mp j.property
  choose f hf he using hex
  have hinj : Function.Injective (fun j => (M (f j)).hinge) := by
    intro j k h
    exact Subtype.ext ((he j).symm.trans (h.trans (he k)))
  have hfinj : Function.Injective f := fun _ _ h => hinj (congrArg (fun i => (M i).hinge) h)
  exact of_private hopt (fun j => M (f j)) (fun j => hv _ (hf j)) (fun j => hb _ (hf j))
    (fun i j eq => hfinj (ho (hf i) (hf j) eq))
    (fun i j hn => hs _ (hf i) _ (hf j) (hfinj.ne hn)) hinj

#print axioms of_private
#print axioms of_hinges

end TetraFamily
end Tuza
