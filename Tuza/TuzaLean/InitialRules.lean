import TuzaLean.ProtectionBudget
import TuzaLean.BoundaryRules

/-!
# From the initial rule list to the residual contact problem

Count all noncrossing protected edges, the missing halves of the
unmarked spines, and both gates of sources without a free page. If a
triangle survives, it is either a boundary triangle or a residual
one-red triangle. The latter is the only input to the group rules.
-/

noncomputable section
namespace Tuza.Coloring
open Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {W q : Finset V}
    {O A P : Finset (Finset V)} {e t : Sym2 V} {χ : V → Bool}
    {M S : Finset (Sym2 V)} {m n tau : ℕ}

def across (S : Finset (Sym2 V)) (χ : V → Bool) :=
  S.biUnion fun e => selectWhen e (fun ψ => Cross ψ e) χ

def within (S : Finset (Sym2 V)) (χ : V → Bool) :=
  S.biUnion fun e => selectWhen e (fun ψ => ¬ Cross ψ e) χ

theorem across_in (he : e ∈ S) (hc : Cross χ e) : e ∈ across S χ :=
  mem_biUnion.mpr ⟨e,he,mem_selectWhen.mpr ⟨hc,rfl⟩⟩

theorem within_in (he : e ∈ S) (hc : ¬ Cross χ e) : e ∈ within S χ :=
  mem_biUnion.mpr ⟨e,he,mem_selectWhen.mpr ⟨hc,rfl⟩⟩

def initial (G : SimpleGraph V) (O A P : Finset (Finset V))
    (M : Finset (Sym2 V)) (χ : V → Bool) : Finset (Sym2 V) :=
  within (shell G O A P) χ ∪ across ((edges G O ∩ edges G A) \ M) χ ∪
    across ((dry G O A P).biUnion (bluePart G O)) χ

structure Survivor (G : SimpleGraph V) (O A P : Finset (Finset V))
    (χ : V → Bool) (W : Finset V) (t : Sym2 V) : Prop extends Outside G O A P W t where
  no_spine : ∀ e ∈ triangleEdges G W, e ∈ edges G O → e ∈ edges G A → False
  protected_edges : ∀ f ∈ triangleEdges G W, f ∈ shell G O A P → Cross χ f
  free : ∀ q ∈ P.filter (TwoBlue G O), ∀ e ∈ triangleEdges G W, e ∈ edges G O →
    e ∈ triangleEdges G q → ∃ F, FreePage G O A P q F

theorem survives (h : Optimal G O A P) (hm : Marks G O A M)
    (hw : G.IsNClique 3 W) (hn : ¬ Hit G (initial G O A P M χ) W) :
    ∃ t, Survivor G O A P χ W t := by
  have hc (f : Sym2 V) (hf : f ∈ triangleEdges G W) (he : f ∈ shell G O A P) : Cross χ f := by
    by_contra hnc
    exact hn ⟨f,mem_union_left _ (mem_union_left _ (within_in he hnc)),hf⟩
  obtain ⟨t,ht,hnt⟩ := same_edge hw χ
  have hd := off_shell hw ht (show t ∉ shell G O A P from fun h => hnt (hc _ ht h))
  have ho {f} (hf : f ∈ triangleEdges G W) (he : f ∈ edges G O) : Cross χ f :=
    hc f hf (core_sub (mem_union_left _ (mem_union_left _ he)))
  refine ⟨t,hd,(fun e => hd.avoid_spines (e := e) h hm ?_),hc,?_⟩
  · intro f hf he ha
    by_contra hnm
    exact hn ⟨f,mem_union_left _ (mem_union_right _
      (across_in (mem_sdiff.mpr ⟨mem_inter.mpr ⟨he,ha⟩,hnm⟩) (ho hf he))),hf⟩
  intro q hq e he heo heq
  apply has_page hq
  intro hd
  exact hn ⟨e,mem_union_right _ (across_in
    (mem_biUnion.mpr ⟨q,hd,mem_inter.mpr ⟨heq,heo⟩⟩) (ho he heo)),he⟩

theorem Survivor.risk (s : Survivor G O A P χ W t) (ho : Outer G O A)
    (ha : ¬ Disjoint (edges G A) (triangleEdges G W)) :
    ∃ J g e, Boundary.Risk G O A P χ J W g e t := by
  obtain ⟨J,g,e,w⟩ := s.toOutside.raw ho s.no_spine ha
  exact ⟨J,g,e,w,s.protected_edges _ w.gate_in
    (core_sub (mem_union_left _ (mem_union_right _ w.outerGate))),
    s.protected_edges _ w.tag_in (core_sub (mem_union_left _ (mem_union_left _ w.tagBlue))),
    fun q hq => s.free q hq e w.tag_in w.tagBlue⟩

theorem Survivor.two (s : Survivor G O A P χ W t) (h : Optimal G O A P)
    (ha : Disjoint (edges G A) (triangleEdges G W)) : TwoBlue G O W := by
  apply (h.residual s.tri ha).resolve_right
  intro h3
  have he : t ∈ redPart G O W := mem_sdiff.mpr ⟨s.edge,s.red⟩
  rw [no_red_of_threeBlue s.tri h3] at he
  simp at he

theorem Survivor.crosses (s : Survivor G O A P χ W t) :
    ∀ f ∈ triangleEdges G W, f ∈ edges G O ∪ edges G P → Cross χ f := by
  intro f hf h
  apply s.protected_edges f hf
  rcases mem_union.mp h with he|he
  · exact core_sub (mem_union_left _ (mem_union_left _ he))
  exact core_sub (mem_union_right _ he)

variable [Fintype V]

theorem rate_across (h : ∀ e ∈ S, e ∈ G.edgeSet) : Rate G (across S) (4 * S.card) :=
  Rate.biUnion_const (u := fun e => selectWhen e (fun ψ => Cross ψ e))
    (fun e he => rate_cross (h e he))

theorem rate_within (h : ∀ e ∈ S, e ∈ G.edgeSet) : Rate G (within S) (4 * S.card) :=
  Rate.biUnion_const (u := fun e => selectWhen e (fun ψ => ¬ Cross ψ e))
    (fun e he => rate_same (h e he))

theorem initial_rate (h : Optimal G O A P) :
    ∃ M, Marks G O A M ∧ Rate G (initial G O A P M)
      (4 * (3 * O.card + 3 * A.card + (P.filter (TwoBlue G O)).card) +
       8 * (dry G O A P).card) := by
  obtain ⟨M,hm,hc⟩ := shell_budget h
  have hs := rate_within (S := shell G O A P) (fun _ => shell_graph)
  have hu := rate_across (G := G) (S := (edges G O ∩ edges G A) \ M)
    (fun _ he => edges_graph (mem_inter.mp (mem_sdiff.mp he).1).1)
  have hd := rate_across (G := G) (S := (dry G O A P).biUnion (bluePart G O))
    (by
      intro e he
      obtain ⟨q,_,he⟩ := mem_biUnion.mp he
      exact edges_graph (mem_inter.mp he).2)
  have hb := dry_gates_bound G O A P
  exact ⟨M,hm,((hs.union hu).union hd).weaken (by omega)⟩

theorem combine (h : Optimal G O A P) (htau : CoverNumber G tau)
    (hw : n = 2 * (Boundary.charged G O A P).card ∨ n = 4 * (Boundary.sites G O A P).card)
    {r : (V → Bool) → Finset (Sym2 V)} (hr : Rate G r m)
    (hcontact : ∀ χ W, G.IsNClique 3 W → Disjoint (edges G A) (triangleEdges G W) →
      TwoBlue G O W →
      (∀ f ∈ triangleEdges G W, f ∈ edges G O ∪ edges G P → Cross χ f) →
      (∀ q ∈ P.filter (TwoBlue G O), ∀ e ∈ triangleEdges G W, e ∈ edges G O →
        e ∈ triangleEdges G q → ∃ F, FreePage G O A P q F) → Hit G (r χ) W) :
    12 * tau + 4 * A.card + 8 * (repeatedSources G O A P).card +
        8 * (singleSources G O A P).card ≤
      4 * (3 * O.card + 3 * A.card + (P.filter (TwoBlue G O)).card) +
        8 * (P.filter (TwoBlue G O)).card + 12 * O.card + n + m := by
  obtain ⟨M,hm,hi⟩ := initial_rate h
  obtain ⟨b,w,hb,hbudget,hboundary⟩ := Boundary.rules h htau hw
  have hall (χ : V → Bool) (W : Finset V) (hw : G.IsNClique 3 W) :
      Hit G (initial G O A P M χ ∪ (b χ ∪ r χ)) W := by
    by_cases hh : Hit G (initial G O A P M χ) W
    · exact hh.left
    obtain ⟨t,s⟩ := survives h hm hw hh
    by_cases ha : Disjoint (edges G A) (triangleEdges G W)
    · exact (hcontact χ W hw ha (s.two h ha) s.crosses s.free).right.right
    obtain ⟨J,g,e,hg⟩ := s.risk h.outer ha
    exact (hboundary _ _ _ _ _ _ hg).left.right
  have hsum := (hi.union (hb.union hr)).coverNumber htau (by
    intro χ W hw
    obtain ⟨d,hd,hg⟩ := hall χ W hw
    exact ⟨d,hd,(mem_triangleEdges.mp hg).2⟩)
  have := dry_card G O A P
  omega

#print axioms initial_rate
#print axioms combine
end Tuza.Coloring
