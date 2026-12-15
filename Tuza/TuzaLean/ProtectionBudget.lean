import TuzaLean.Protection

/-!
# Counting supports, spines and source gates

One mark per distinct new diagonal pays for every extra protected edge.
The argument uses upper bounds on the unions; no multiplicity assumption
on the diagonal edges is required.
-/

noncomputable section
namespace Tuza.Coloring
open Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {R J S L X Y W q : Finset V}
    {O A P : Finset (Finset V)} {e f d d' t g : Sym2 V}

def core (G : SimpleGraph V) (O A P : Finset (Finset V)) :=
  edges G O ∪ edges G A ∪ edges G P

def shell (G : SimpleGraph V) (O A P : Finset (Finset V)) :=
  core G O A P ∪ O.biUnion (fun R =>
    (touched G A {R}).biUnion fun J => triangleEdges G (R ∪ J))

theorem core_sub : core G O A P ⊆ shell G O A P := subset_union_left

theorem shell_graph (he : e ∈ shell G O A P) : e ∈ G.edgeSet := by
  rcases mem_union.mp he with he|he
  · rcases mem_union.mp he with he|he
    · exact (mem_union.mp he).elim edges_graph edges_graph
    exact edges_graph he
  obtain ⟨R,_,he⟩ := mem_biUnion.mp he
  obtain ⟨J,_,he⟩ := mem_biUnion.mp he
  exact (mem_triangleEdges.mp he).1

theorem at_position (hr : R ∈ O) (hj : J ∈ A) (hm : Meet G R J) :
    triangleEdges G (R ∪ J) ⊆ shell G O A P := by
  intro f hf
  exact mem_union_right _ (mem_biUnion.mpr ⟨R,hr,mem_biUnion.mpr
    ⟨J,mem_touch_single.mpr ⟨hj,hm.symm⟩,hf⟩⟩)

theorem off_shell (hw : G.IsNClique 3 W) (ht : t ∈ triangleEdges G W)
    (hn : t ∉ shell G O A P) : Outside G O A P W t :=
  ⟨hw,ht,fun ho => hn (core_sub (mem_union_left _ (mem_union_left _ ho))),
    fun ha => hn (core_sub (mem_union_left _ (mem_union_right _ ha))),
    fun hp => hn (core_sub (mem_union_right _ hp)),
    fun _ hr _ hj hm ht => hn (at_position hr hj hm ht)⟩

theorem diagonal_rep (hd : d ∈ shell G O A P \ core G O A P) :
    ∃ e R J, Rep G O A R J e d := by
  obtain ⟨hs,hc⟩ := mem_sdiff.mp hd
  obtain ⟨R,hr,hf⟩ := mem_biUnion.mp ((mem_union.mp hs).resolve_left hc)
  obtain ⟨J,hj,hf⟩ := mem_biUnion.mp hf
  obtain ⟨hj,hm⟩ := mem_touch_single.mp hj
  obtain ⟨e,he,hf'⟩ := meet_iff.mp hm
  exact ⟨e,R,J,⟨hr,hj,hf',he⟩,hf,
    fun ho => hc (mem_union_left _ (mem_union_left _ ho)),
    fun ha => hc (mem_union_left _ (mem_union_right _ ha))⟩

theorem choose_marks (ho : Outer G O A) (P : Finset (Finset V)) :
    ∃ M : Finset (Sym2 V), Marks G O A M ∧ M ⊆ edges G O ∩ edges G A ∧
      M.card = (shell G O A P \ core G O A P).card := by
  let D := shell G O A P \ core G O A P
  have hd (d : ↥D) := diagonal_rep d.property
  choose f R J hr using hd
  have hi : Function.Injective f := by
    intro d d' he
    have hn := hr d'
    rw [← he] at hn
    exact Subtype.ext ((hr d).diagonal_unique ho hn)
  refine ⟨D.attach.image f,⟨?_⟩,?_,?_⟩
  · intro e he
    obtain ⟨d,_,rfl⟩ := mem_image.mp he
    refine ⟨R d,J d,d.val,hr d,?_⟩
    intro g hg S L hs
    obtain ⟨d',_,rfl⟩ := mem_image.mp hg
    exact congrArg f (Subtype.ext ((hr d').diagonal_unique ho hs))
  · intro e he
    obtain ⟨d,_,rfl⟩ := mem_image.mp he
    exact mem_inter.mpr ⟨(hr d).toSpine.blue,(hr d).toSpine.paged⟩
  rw [card_image_iff.mpr hi.injOn,card_attach]

theorem core_bound (h : Optimal G O A P) :
    (core G O A P).card ≤ 3 * O.card + 2 * A.card + (P.filter (TwoBlue G O)).card := by
  let B := P.filter (TwoBlue G O)
  have hO : (edges G O).card ≤ O.card * 3 :=
    card_biUnion_le_card_mul O _ 3 (fun _ hr => triangleEdges_card_le_three (h.outer.roots.1 _ hr))
  have hA : (A.biUnion (redPart G O)).card ≤ A.card * 2 := by
    apply card_biUnion_le_card_mul
    intro T ht
    have hc := redPart_card (O := O) (h.outer.pages.1 _ ht)
    have hb : (bluePart G O T).card = 1 := h.outer.blue _ ht
    omega
  have hB : (B.biUnion (redPart G O)).card ≤ B.card * 1 := by
    apply card_biUnion_le_card_mul
    intro T ht
    obtain ⟨hp,hb⟩ := mem_filter.mp ht
    exact (redPart_single (h.pack.1 _ hp) hb).le
  have hsub : core G O A P ⊆ edges G O ∪ A.biUnion (redPart G O) ∪ B.biUnion (redPart G O) := by
    intro e he
    by_cases ho : e ∈ edges G O
    · exact mem_union_left _ (mem_union_left _ ho)
    rcases mem_union.mp he with ha|hp
    · obtain ⟨J,hj,he⟩ := mem_edges.mp ((mem_union.mp ha).resolve_left ho)
      exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨J,hj,mem_sdiff.mpr ⟨he,ho⟩⟩))
    obtain ⟨Q,hq,he⟩ := mem_edges.mp hp
    have hr : e ∈ redPart G O Q := mem_sdiff.mpr ⟨he,ho⟩
    have ht := (h.classification _ hq).resolve_right
      (fun h3 => by simp [no_red_of_threeBlue (h.pack.1 _ hq) h3] at hr)
    exact mem_union_right _ (mem_biUnion.mpr ⟨Q,mem_filter.mpr ⟨hq,ht⟩,hr⟩)
  have hc := card_le_card hsub
  have h₁ := card_union_le (edges G O) (A.biUnion (redPart G O))
  have h₂ := card_union_le (edges G O ∪ A.biUnion (redPart G O)) (B.biUnion (redPart G O))
  change (core G O A P).card ≤ 3 * O.card + 2 * A.card + B.card
  omega

theorem spine_bound (h : Outer G O A) : (edges G O ∩ edges G A).card ≤ A.card := by
  have hsub : edges G O ∩ edges G A ⊆ A.biUnion (bluePart G O) := by
    intro e he
    obtain ⟨ho,ha⟩ := mem_inter.mp he
    obtain ⟨J,hj,he⟩ := mem_edges.mp ha
    exact mem_biUnion.mpr ⟨J,hj,mem_inter.mpr ⟨he,ho⟩⟩
  exact (card_le_card hsub).trans ((card_biUnion_le_card_mul A (bluePart G O) 1
    (fun _ hj => (h.blue _ hj).le)).trans (by simp))

theorem shell_budget (h : Optimal G O A P) :
    ∃ M, Marks G O A M ∧ (shell G O A P).card + ((edges G O ∩ edges G A) \ M).card ≤
      3 * O.card + 3 * A.card + (P.filter (TwoBlue G O)).card := by
  obtain ⟨M,hm,hs,hc⟩ := choose_marks h.outer P
  have h₁ := core_bound h
  have h₂ := spine_bound h.outer
  have h₃ := card_sdiff_add_card_eq_card hs
  have h₄ := card_sdiff_add_card_eq_card (core_sub (G := G) (O := O) (A := A) (P := P))
  exact ⟨M,hm,by omega⟩

/-- Sources with no free page. -/
def dry (G : SimpleGraph V) (O A P : Finset (Finset V)) :=
  P.filter (TwoBlue G O) \ (singleSources G O A P ∪ repeatedSources G O A P)

theorem dry_card (G : SimpleGraph V) (O A P : Finset (Finset V)) :
    (dry G O A P).card + (singleSources G O A P).card + (repeatedSources G O A P).card =
      (P.filter (TwoBlue G O)).card := by
  have hd : Disjoint (singleSources G O A P) (repeatedSources G O A P) := by
    apply disjoint_left.mpr
    intro q hs hr
    obtain ⟨W,U,hne,hw,hu⟩ := (mem_filter.mp hr).2
    exact hne ((mem_filter.mp hs).2.unique hw hu)
  have hs : singleSources G O A P ∪ repeatedSources G O A P ⊆ P.filter (TwoBlue G O) :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  unfold dry
  rw [Nat.add_assoc,← card_union_of_disjoint hd,card_sdiff_add_card_eq_card hs]

theorem dry_gates_bound (G : SimpleGraph V) (O A P : Finset (Finset V)) :
    ((dry G O A P).biUnion (bluePart G O)).card ≤ (dry G O A P).card * 2 :=
  card_biUnion_le_card_mul _ _ _ (fun _ hq => (mem_filter.mp (mem_sdiff.mp hq).1).2.le)

theorem has_page (hq : q ∈ P.filter (TwoBlue G O))
    (hn : q ∉ dry G O A P) : ∃ F, FreePage G O A P q F := by
  have hs : q ∈ singleSources G O A P ∪ repeatedSources G O A P := by
    by_contra hh
    exact hn (mem_sdiff.mpr ⟨hq,hh⟩)
  rcases mem_union.mp hs with hs|hr
  · exact (mem_filter.mp hs).2.exists
  obtain ⟨W,_,_,hw,_⟩ := (mem_filter.mp hr).2
  exact ⟨W,hw⟩

#print axioms shell_budget
end Tuza.Coloring
