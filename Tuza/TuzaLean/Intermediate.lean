import TuzaLean.Retained

/-!
# Opening light positions

Retain all heavy pages, all spines and all occupied blue edges. At each
light position outside N one opposite edge suffices; at positions in N
the separate exclusion lemma makes even that edge unnecessary. We pay
for repeated bases and the actual greedy centers as in the residual cover.
-/

noncomputable section
namespace Tuza
open Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {O A P N : Finset (Finset V)}
  {R J T W : Finset V} {e : Sym2 V}
  {gs : List (Sym2 V × Finset (Finset V))}

private theorem in_graph (he : e ∈ edges G A) : e ∈ G.edgeSet := by
  obtain ⟨_,_,ht⟩ := mem_edges.mp he
  exact (mem_triangleEdges.mp ht).1

private theorem opposite_at (h : Outer G O A) (hj : J ∈ A) :
    ∃ D : Finset (Sym2 V), D.card ≤ 1 ∧ (∀ e ∈ D, e ∈ G.edgeSet) ∧
      ∀ W, G.IsNClique 3 W → Disjoint (triangleEdges G W) (edges G A ∩ edges G O) →
      Meet G J W → ∀ R ∈ O, Meet G R J → Meet G R W →
      ¬ Disjoint (triangleEdges G W) D := by
  obtain ⟨R,hr⟩ := card_eq_one.mp (h.roots_of_page hj)
  obtain ⟨ho,hm⟩ := mem_touch_single.mp (show R ∈ touched G O {J} from hr.symm ▸ mem_singleton_self R)
  have hne : J ≠ R := fun eq => (h.blue _ hj).ne_root h.roots (eq.symm ▸ ho)
  obtain ⟨e,he,hf⟩ := meet_iff.mp hm
  revert he hf
  refine Sym2.inductionOn e (fun u v he hf => ?_)
  obtain ⟨x,_,_,hR⟩ := apex_of_edge (h.roots.1 R ho) he
  obtain ⟨z,_,_,hJ⟩ := apex_of_edge (h.pages.1 J hj) hf
  have hxz : x ≠ z := by rintro rfl; exact hne (hJ.trans hR.symm)
  refine ⟨({s(x,z)} : Finset (Sym2 V)).filter (· ∈ G.edgeSet),
    (card_filter_le _ _).trans (card_singleton _).le,fun _ hh => (mem_filter.mp hh).2,?_⟩
  intro W hw hd hjw U hu hm' huw
  have hU : U = R := (h.blue _ hj).unique h.roots hu ho hm' hm
  subst U
  rw [hR] at huw
  rw [hJ] at hjw
  rcases two_pages hxz hw huw hjw with hsp|hopp
  · exact False.elim (disjoint_left.mp hd hsp (mem_inter.mpr
      ⟨mem_edges.mpr ⟨_,hj,hf⟩,mem_edges.mpr ⟨_,ho,he⟩⟩))
  exact not_disjoint_iff.mpr ⟨_,hopp,mem_filter.mpr ⟨mem_singleton_self _,(mem_triangleEdges.mp hopp).1⟩⟩

private theorem opposite_edges (h : Outer G O A) (hn : N ⊆ A) :
    ∃ D : Finset (Sym2 V), D.card ≤ N.card ∧ (∀ e ∈ D, e ∈ G.edgeSet) ∧
      ∀ J ∈ N, ∀ W, G.IsNClique 3 W →
      Disjoint (triangleEdges G W) (edges G A ∩ edges G O) →
      Meet G J W → ∀ R ∈ O, Meet G R J → Meet G R W →
      ¬ Disjoint (triangleEdges G W) D := by
  choose D hD hg hh using fun j : ↥N => opposite_at h (hn j.property)
  refine ⟨N.attach.biUnion D, ?_, ?_, ?_⟩
  · simpa using card_biUnion_le_card_mul N.attach D 1 (fun j _ => hD j)
  · intro e he
    obtain ⟨j,_,hed⟩ := mem_biUnion.mp he
    exact hg j _ hed
  · intro J hj W hw hd hjw R hr hrj hrw hdis
    exact hh ⟨J,hj⟩ _ hw hd hjw _ hr hrj hrw
      (Disjoint.mono_right (subset_biUnion_of_mem D (mem_attach N ⟨J,hj⟩)) hdis)

private theorem retained_card (h : Optimal G O A P) :
    (retained G O A P).card + 2 * (lightPages G O A P).card + (P.filter (TwoBlue G O)).card
      ≤ 3 * (A.card + P.card) := by
  let L := lightPages G O A P
  have hl : L ⊆ A := light_subset
  let X := edges G (A \ L)
  let Y := edges G L ∩ edges G O
  let Z := edges G P ∩ edges G O
  have ha : retained G O A P ⊆ X ∪ Y ∪ Z := by
    intro e he
    rcases mem_union.mp he with he|he
    · rcases mem_union.mp he with he|he
      · exact mem_union_left _ (mem_union_left _ he)
      obtain ⟨he,hg⟩ := mem_inter.mp he
      obtain ⟨T,ht,hf⟩ := mem_edges.mp he
      apply mem_union_left
      by_cases hm : T ∈ L
      · exact mem_union_right _ (mem_inter.mpr ⟨mem_edges.mpr ⟨_,hm,hf⟩,hg⟩)
      · exact mem_union_left _ (mem_edges.mpr ⟨_,mem_sdiff.mpr ⟨ht,hm⟩,hf⟩)
    exact mem_union_right _ he
  have hx : X.card ≤ (A \ L).card * 3 :=
    card_biUnion_le_card_mul _ _ _ fun T ht => triangleEdges_card_le_three
      (h.outer.pages.1 T (sdiff_subset ht))
  have hy : Y.card = L.card := (h.outer.part hl).pages.one_account (h.outer.part hl).blue
  have hz : Z.card + (P.filter (TwoBlue G O)).card = 3 * P.card :=
    h.pack.source_account h.classification
  have hc := card_le_card ha
  have h₁ := card_union_le X Y
  have h₂ := card_union_le (X ∪ Y) Z
  rw [card_sdiff hl] at hx
  have h₃ := card_le_card hl
  change _ + 2 * L.card + _ ≤ _
  omega


/-- At each charged position all opposite triangles are already hit. -/
def Cleared (G : SimpleGraph V) (O A P N : Finset (Finset V)) : Prop :=
  ∀ J ∈ N, ∀ W, G.IsNClique 3 W →
    Disjoint (triangleEdges G W) (retained G O A P) →
    Meet G J W → ∀ R ∈ O, Meet G R J → ¬ Meet G R W

theorem Optimal.open_light (h : Optimal G O A P)
    (hg : GreedyGrouping (singleSides G O A P) (singleSources G O A P) gs)
    (hn : N ⊆ lightPages G O A P) (hclear : Cleared G O A P N) :
    ∃ C : Finset (Sym2 V), (∀ e ∈ C, e ∈ G.edgeSet) ∧
      C.card + (lightPages G O A P).card + N.card + (P.filter (TwoBlue G O)).card ≤
        3 * (A.card + P.card) + (repeatedSources G O A P).card + gs.length ∧
      ∀ W, G.IsNClique 3 W → Disjoint (triangleEdges G W) C →
        ∃ J g f e, Threat G O A P J W g f e := by
  let L := lightPages G O A P
  have hl : L ⊆ A := light_subset
  obtain ⟨D,hd,hdG,hop⟩ := opposite_edges h.outer
    ((sdiff_subset (s := L) (t := N)).trans hl)
  let B := repeatedBases G O A P ∪ groupingCenters gs
  let C := retained G O A P ∪ D ∪ B
  refine ⟨C,?_,?_,?_⟩
  · intro e he
    rcases mem_union.mp he with hrd|hb
    · rcases mem_union.mp hrd with hr|hd
      · rcases mem_union.mp hr with ha|hp
        · rcases mem_union.mp ha with ha|ha
          · exact in_graph ha
          · exact in_graph (mem_inter.mp ha).1
        · exact in_graph (mem_inter.mp hp).1
      · exact hdG _ hd
    · rcases mem_union.mp hb with hr|hy
      · obtain ⟨_,_,ht⟩ := mem_biUnion.mp hr
        exact (mem_triangleEdges.mp (mem_sdiff.mp ht).1).1
      exact actual_center_in_graph hg _ hy
  · have h₁ := retained_card h
    have h₂ := repeatedBases_card_le h
    have h₃ := groupingCenters_card hg
    have h₄ := card_union_le (repeatedBases G O A P) (groupingCenters gs)
    have h₅ := card_union_le (retained G O A P) D
    have h₆ := card_union_le (retained G O A P ∪ D) B
    have h₇ := card_le_card hn
    rw [card_sdiff hn] at hd
    unfold C B L at *
    omega
  intro W hw hdis
  have hr : Disjoint (triangleEdges G W) (retained G O A P) :=
    Disjoint.mono_right (subset_union_left.trans subset_union_left) hdis
  have hsp : Disjoint (triangleEdges G W) (edges G A ∩ edges G O) :=
    Disjoint.mono_right (subset_union_right.trans subset_union_left) hr
  have hpp : Disjoint (triangleEdges G W) (edges G P ∩ edges G O) :=
    Disjoint.mono_right subset_union_right hr
  have hD : Disjoint (triangleEdges G W) D :=
    Disjoint.mono_right (subset_union_right.trans subset_union_left) hdis
  refine h.threat hw ?_ ?_ ?_
  · intro ha
    rw [inter_comm] at hpp
    obtain ⟨e,he,hs⟩ := h.residual_cover_extras_grouped hg hw ha.symm hpp
    have hep : e ∈ C := mem_union_right _ he
    exact disjoint_left.mp hdis (mem_triangleEdges.mpr ⟨by
      rcases mem_union.mp he with hm|hm
      · obtain ⟨_,_,ht⟩ := mem_biUnion.mp hm
        exact (mem_triangleEdges.mp (mem_sdiff.mp ht).1).1
      exact actual_center_in_graph hg _ hm,hs⟩) hep
  · rw [edges_union,inter_union_distrib_left, inter_comm (edges G O) (edges G A),
        inter_comm (edges G O) (edges G P)]
    exact disjoint_union_right.mpr ⟨hsp,hpp⟩
  · intro J hj hm R hR hrj
    have hjl : J ∈ L := by
      by_contra hjn
      obtain ⟨e,he,hf⟩ := meet_iff.mp hm
      exact disjoint_left.mp hr hf (mem_union_left _ (mem_union_left _
        (mem_edges.mpr ⟨J,mem_sdiff.mpr ⟨hj,hjn⟩,he⟩)))
    refine ⟨(mem_filter.mp hjl).2 _ hR hrj,?_⟩
    by_cases hjn : J ∈ N
    · exact hclear J hjn W hw hr hm R hR hrj
    · exact fun hrw => hop J (mem_sdiff.mpr ⟨hjl,hjn⟩) W hw hsp hm R hR hrj hrw hD

theorem Optimal.page_saving {τ : ℕ} (h : Optimal G O A P) (ht : CoverNumber G τ)
    (hg : GreedyGrouping (singleSides G O A P) (singleSources G O A P) gs)
    (hn : N ⊆ lightPages G O A P) (hclear : Cleared G O A P N) :
    τ + N.card + (P.filter (TwoBlue G O)).card ≤
      3 * (A.card + P.card) + (repeatedSources G O A P).card + gs.length := by
  obtain ⟨C,hc,hcount,hth⟩ := h.open_light hg hn hclear
  have hbound : τ ≤ C.card + (lightPages G O A P).card := by
    refine page_bound ht h.outer (fun _ hx => h.outerMax hx) light_subset hc ?_
    intro W hw hd
    obtain ⟨J,g,f,e,t⟩ := hth W hw hd
    exact ⟨J,t.light_page,t.atGate h⟩
  omega

end Tuza
