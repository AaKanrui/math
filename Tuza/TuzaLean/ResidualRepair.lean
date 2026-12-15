import TuzaLean.Intermediate
import TuzaLean.MatchedSwap
import TuzaLean.PrivateExclusion
import TuzaLean.ChargedThreat
import TuzaLean.LinkPrivate
import TuzaLean.ResidualStats

/-!
# A two-edge-per-match repair for the actual residual triangles

Charge the remaining red bases to links which are neither private nor
charged. Every surviving triangle is a genuine nonlink threat. Taking
the triangles themselves as indices keeps duplicate incidence triples
harmless: coordinatewise injectivity already forbids choosing both.
-/

noncomputable section
namespace Tuza
open Finset FaceStats Boundary
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {O A P B N : Finset (Finset V)}
  {C : Finset (Sym2 V)} {τ : ℕ} {gs : List (Sym2 V × Finset (Finset V))}

private theorem link_repair (h : Optimal G O A P) :
    ∃ D : Finset (Sym2 V), (∀ e ∈ D, e ∈ G.edgeSet) ∧
      D.card + v G O A P ≤ x G O A P ∧
      ∀ J W g f e, Threat G O A P J W g f e →
        Disjoint (triangleEdges G W) D → e ∉ edges G (links G O A P) := by
  let L := (links G O A P \ charged G O A P) \ privateLinks G O A (A ∪ P)
  let D := L.biUnion (redPart G O)
  have hs : L ⊆ links G O A P := sdiff_subset.trans sdiff_subset
  refine ⟨D,?_,?_,?_⟩
  · intro e he
    obtain ⟨_,_,ht⟩ := mem_biUnion.mp he
    exact (mem_triangleEdges.mp (mem_sdiff.mp ht).1).1
  · have hc : D.card ≤ L.card := by
      simpa using card_biUnion_le_card_mul L (redPart G O) 1 (fun T ht => by
        obtain ⟨hp,hb⟩ := mem_filter.mp (touched_subset (hs ht))
        exact (redPart_single (h.pack.1 _ hp) hb).le)
    exact (Nat.add_le_add_right hc _).trans (remaining_exact h).le
  intro J W g f e th hd he
  obtain ⟨T,ht,hb⟩ := mem_edges.mp he
  have hnc : T ∉ charged G O A P := fun hh => no_threat h hh hb th
  have hnp : T ∉ privateLinks G O A (A ∪ P) := by
    rw [Boundary.privateLinks_eq h]
    intro hp
    obtain ⟨m,hm,rfl⟩ := (mem_filter.mp hp).2
    exact th.not_private h hm (touched_subset ht) hb
  have hT : T ∈ L := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ht,hnc⟩,hnp⟩
  exact disjoint_left.mp hd th.base_in
    (mem_biUnion.mpr ⟨T,hT,mem_sdiff.mpr ⟨hb,th.red⟩⟩)

private theorem nonlink_repair [Fintype V] (h : Optimal G O A P)
    (ht : CoverNumber G τ) (d : RetainedDoubles G O A P B)
    (hc : ∀ e ∈ C, e ∈ G.edgeSet)
    (hth : ∀ W, G.IsNClique 3 W → Disjoint (triangleEdges G W) C →
      ∃ J g f e, Threat G O A P J W g f e ∧ e ∉ edges G (links G O A P)) :
    τ ≤ C.card + 2 * (alpha G O A P τ - B.card) := by
  let ι := { W : Finset V // G.IsNClique 3 W ∧ Disjoint (triangleEdges G W) C }
  let W : ι → Finset V := Subtype.val
  choose J g f e th he using fun i : ι => hth (W i) i.property.1 i.property.2
  let J' : ι → ↥A := fun i => ⟨J i,(th i).page⟩
  refine threat_bound (ι := ι) (W := W) (J := J') (f := f) (e := e) ht hc h.outer
    (fun _ ho => h.outerMax ho) (fun i => (th i).atGate h)
    (fun i => (th i).free_in) (fun i => (th i).base_in) ?_
    (fun U hu hd => ⟨⟨U,hu,hd⟩,rfl⟩)
  intro M hm
  have hh := d.exchange h ht (J := J') th he hm
  unfold alpha
  omega

/-- The cost of the Ryser repair with all certified savings retained.
This holds for *any* subset of light pages at which all opposite
triangles are already hit by the retained edges.
-/
theorem RetainedDoubles.repair [Fintype V] (d : RetainedDoubles G O A P B)
    (h : Optimal G O A P) (ht : CoverNumber G τ)
    (hg : GreedyGrouping (singleSides G O A P) (singleSources G O A P) gs)
    (hn : N ⊆ lightPages G O A P) (hclear : Cleared G O A P N) :
    cp G O A P + N.card + v G O A P + 2 * B.card ≤
      x G O A P + 2 * alpha G O A P τ + r G O A P gs τ := by
  obtain ⟨C,hc,hcount,hth⟩ := h.open_light hg hn hclear
  obtain ⟨D,hd,hcost,hlink⟩ := link_repair h
  have hCD : ∀ e ∈ C ∪ D, e ∈ G.edgeSet := fun e he =>
    (mem_union.mp he).elim (hc e) (hd e)
  have hh := nonlink_repair h ht d hCD (by
    intro W hw hdis
    obtain ⟨hW,hD⟩ := disjoint_union_right.mp hdis
    obtain ⟨J,g,f,e,th⟩ := hth W hw hW
    exact ⟨J,g,f,e,th,hlink J W g f e th hD⟩)
  have hb : B.card ≤ alpha G O A P τ := by
    have hbase := d.baseline h ht
    unfold alpha
    omega
  have he := r_exact h ht hg
  have hl : (lightPages G O A P).card = cp G O A P := h.outer.count_light _
  have hcard := card_union_le C D
  omega

/-- Addendum E: nonnegativity of M₂. -/
theorem Optimal.ryser_saving [Fintype V] (h : Optimal G O A P) (ht : CoverNumber G τ)
    (hg : GreedyGrouping (singleSides G O A P) (singleSources G O A P) gs) :
    cp G O A P + v G O A P + t G O P ≤
      x G O A P + 2 * alpha G O A P τ + r G O A P gs τ + sigma G O A P := by
  obtain ⟨B,d⟩ := h.retain_doubles
  have hh := d.repair h ht hg (N := ∅) (empty_subset _) (by simp [Cleared])
  have hg := d.gain
  omega

/-- Addendum G: each cleared position saves a full edge. -/
theorem Optimal.cleared_saving (h : Optimal G O A P) (ht : CoverNumber G τ)
    (hg : GreedyGrouping (singleSides G O A P) (singleSources G O A P) gs)
    (hn : N ⊆ lightPages G O A P) (hclear : Cleared G O A P N) :
    N.card ≤ r G O A P gs τ := by
  have hh := h.page_saving ht hg hn hclear
  have he := r_exact h ht hg
  omega

#print axioms RetainedDoubles.repair
#print axioms Optimal.ryser_saving
#print axioms Optimal.cleared_saving

end Tuza
