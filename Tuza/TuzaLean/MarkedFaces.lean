import TuzaLean.Optimal
import TuzaLean.TetraFamily

/-!
# Changing the selected faces of marked tetrahedra

A choice of one face in each disjoint domain retains optimality of the
entire triple, not just of the residual packing. The marked-cover bound
therefore applies to every outcome of the coupling.
-/

noncomputable section
namespace Tuza
open scoped Classical BigOperators

variable {V : Type*} {G : SimpleGraph V} {T : Finset V}
  {O A P B K : Finset (Finset V)}

theorem Packing.split_away (hp : Packing G K) (ha : A ⊆ K) :
    Disjoint (edges G A) (edges G (K \ A)) := by
  refine Finset.disjoint_left.mpr ?_
  intro e he hf
  obtain ⟨U,hu,he⟩ := mem_edges.mp he
  obtain ⟨W,hw,hf⟩ := mem_edges.mp hf
  obtain ⟨hw,hn⟩ := Finset.mem_sdiff.mp hw
  have hne : U ≠ W := by rintro rfl; contradiction
  exact Finset.disjoint_left.mp (hp.edges_disjoint (ha hu) hw hne) he hf

theorem Outer.filter_away (h : Outer G O A) (K : Finset (Finset V)) :
    (K \ A).filter (TwoBlue G O) = K.filter (TwoBlue G O) := by
  ext T
  simp only [Finset.mem_filter,Finset.mem_sdiff]
  refine ⟨fun h => ⟨h.1.1,h.2⟩,fun ⟨ht,hb⟩ => ⟨⟨ht,?_⟩,hb⟩⟩
  intro ha
  have he := h.blue T ha
  unfold OneBlue at he
  unfold TwoBlue at hb
  omega

theorem Outer.filter_combined (h : Outer G O A) (P : Finset (Finset V)) :
    (A ∪ P).filter (TwoBlue G O) = P.filter (TwoBlue G O) := by
  ext T
  simp only [Finset.mem_filter,Finset.mem_union]
  refine ⟨?_,fun h => ⟨Or.inr h.1,h.2⟩⟩
  rintro ⟨ha|hp,hb⟩
  · have he := h.blue T ha
    unfold OneBlue at he
    unfold TwoBlue at hb
    omega
  · exact ⟨hp,hb⟩

theorem Optimal.bound_combined (h : Optimal G O A P)
    (ha : A ⊆ K) (hp : Packing G K)
    (hs : ((A ∪ P).filter (TwoBlue G O)).card ≤ (K.filter (TwoBlue G O)).card) :
    K.card ≤ (A ∪ P).card := by
  have hr := hp.of_subset (Finset.sdiff_subset (t := A))
  have hd := hp.split_away ha
  rw [h.outer.filter_combined, ← h.outer.filter_away K] at hs
  have he := h.sourceMax h.outer rfl hr hd
  have hc := h.extensionMax h.outer rfl hr hd (le_antisymm he hs)
  rw [Finset.card_sdiff ha] at hc
  have := h.parameters
  omega

namespace Tetra
variable (D : Tetra G O)

def mark (a b : Bool) : Marked.Mark V :=
  if a = b then ⟨D.col false,D.col true,D.row a,D.row (!a),true⟩
  else ⟨D.row false,D.row true,D.col a,D.col (!a),true⟩

theorem mark_owner (a b : Bool) : (D.mark a b).owner = D.face a b := by
  cases a <;> cases b <;> ext <;> simp [mark,face,Marked.Mark.owner] <;> tauto

theorem mark_body (a b : Bool) : (D.mark a b).body G = D.domain := by
  apply congrArg (triangleEdges G)
  cases a <;> cases b <;> ext <;>
    simp [mark,vertices,Marked.Mark.vertices,Marked.Mark.page] <;> tauto

theorem mark_tet (a b : Bool) : (D.mark a b).tet = true := by unfold mark; split <;> rfl

theorem mark_page (a b : Bool) : G.IsNClique 3 (D.mark a b).page := by
  unfold mark
  split
  · exact SimpleGraph.is3Clique_triple_iff.mpr ⟨D.redCol,(D.cross _ _).symm,(D.cross _ _).symm⟩
  · exact SimpleGraph.is3Clique_triple_iff.mpr ⟨D.redRow,D.cross _ _,D.cross _ _⟩

theorem mark_adj (a b : Bool) : G.Adj (D.mark a b).z (D.mark a b).x := by
  unfold mark
  split
  · cases a <;> first | exact D.redRow | exact D.redRow.symm
  · cases a <;> first | exact D.redCol | exact D.redCol.symm

theorem mark_blue (a b : Bool) : (D.mark a b).sides ⊆ edges G O := by
  have rev (i j : Bool) : s(D.col i,D.row j) ∈ edges G O := by
    rw [Sym2.eq_swap]; exact D.blue _ _
  unfold mark
  split <;> simp [Marked.Mark.sides,Finset.insert_subset_iff,rev,D.blue]

theorem mark_red (a b : Bool) : Disjoint (edges G O) (D.mark a b).pair := by
  have row (u : Bool) : s(D.row u,D.row (!u)) ∉ edges G O := by
    cases u
    · exact D.notBlueRow
    · rw [Sym2.eq_swap]; exact D.notBlueRow
  have col (u : Bool) : s(D.col u,D.col (!u)) ∉ edges G O := by
    cases u
    · exact D.notBlueCol
    · rw [Sym2.eq_swap]; exact D.notBlueCol
  unfold mark
  split <;> refine Finset.disjoint_right.mpr ?_ <;> intro e he <;>
    simp only [Marked.Mark.pair, Finset.mem_insert, Finset.mem_singleton] at he <;>
    rcases he with rfl|rfl <;>
    first | exact D.notBlueRow | exact D.notBlueCol | exact row _ | exact col _

end Tetra

theorem Marked.Valid.isPrivate {m : Marked.Mark V} (h : Marked.Valid G K m)
    (ht : m.tet = true) (hr : Disjoint (edges G O) m.pair) (hb : m.sides ⊆ edges G O) :
    Marked.Private G O K m := by
  obtain ⟨_,hax,hbx⟩ := SimpleGraph.is3Clique_triple_iff.mp h.triangle
  have hn : m.x ∉ m.owner := by
    simp [Marked.Mark.owner,hax.ne.symm,hbx.ne.symm,h.diff.symm]
  have hf (y : V) (hy : y ∈ m.vertices) (hadj : G.Adj y m.x) :
      s(y,m.x) ∉ edges G K := by
    intro he
    have he' : s(y,m.x) ∈ m.body G :=
      mem_pair_edges.mpr ⟨hadj,hy,by simp [Marked.Mark.vertices,ht,Marked.Mark.page]⟩
    exact hn (mem_pair_edges.mp (h.occupied he' he)).2.2
  refine ⟨ht,h.owned,h.triangle,Finset.disjoint_right.mp hr (by simp [Marked.Mark.pair]),
    hb,?_,h.hinge ht,Finset.disjoint_right.mp hr (by simp [Marked.Mark.pair,Marked.Mark.hinge]),
    hf m.z (by simp [Marked.Mark.vertices,ht]) (h.hinge ht)⟩
  refine Finset.disjoint_left.mpr ?_
  intro e he
  simp only [Marked.Mark.sides,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl|rfl
  · exact hf m.a (by simp [Marked.Mark.vertices,ht,Marked.Mark.page]) hax
  · exact hf m.b (by simp [Marked.Mark.vertices,ht,Marked.Mark.page]) hbx

namespace TetraFamily
variable {I : Type*} (F : TetraFamily G O A B I)
  {s : I × Bool → Bool}

def mark (s : I × Bool → Bool) (i : I) : Marked.Mark V :=
  (F.block i).mark (s (i,false)) (s (i,true))

theorem mark_owner (s : I × Bool → Bool) (i : I) : (F.mark s i).owner = F.pick s i :=
  (F.block i).mark_owner _ _

theorem mark_body (s : I × Bool → Bool) (i : I) : (F.mark s i).body G = (F.block i).domain :=
  (F.block i).mark_body _ _

variable [Fintype I]

theorem mark_valid (s : I × Bool → Bool) (i : I) : Marked.Valid G (F.outcome s) (F.mark s i) := by
  refine ⟨(F.mark_owner s i).symm ▸ F.pick_in s i,(F.block i).mark_page _ _,
    ((F.block i).mark_adj _ _).ne,fun _ => (F.block i).mark_adj _ _,?_⟩
  intro e he hk
  rw [F.mark_body] at he
  rw [F.mark_owner]
  rw [outcome,edges_union] at hk
  rcases Finset.mem_union.mp hk with hk|hk
  · exact (Finset.disjoint_left.mp (F.avoid i) he hk).elim
  obtain ⟨T,ht,he'⟩ := mem_edges.mp hk
  obtain ⟨j,rfl⟩ := F.mem_chosen.mp ht
  by_cases hi : i = j
  · rwa [hi]
  exact (Finset.disjoint_left.mp (F.separate hi) he (F.pick_mem s j he')).elim

theorem isPrivate (s : I × Bool → Bool) (i : I) :
    Marked.Private G O (F.outcome s) (F.mark s i) :=
  (F.mark_valid s i).isPrivate ((F.block i).mark_tet _ _) ((F.block i).mark_red _ _)
    ((F.block i).mark_blue _ _)

theorem marked_bound {tau : ℕ} (s : I × Bool → Bool) (ht : CoverNumber G tau) :
    tau + 9 * (F.outcome s).card +
      ((O.filter (OneBlue G (F.outcome s))).card + Fintype.card I) ≤ 12 * O.card := by
  apply Marked.tetra_bound (F := F.mark s) ⟨⟨_,F.outer.roots,rfl⟩,F.outer.max⟩ ht
    F.outer.roots (F.packing s) (F.mark_valid s) (fun i => (F.block i).mark_tet _ _)
    (fun i => (F.block i).mark_red _ _)
  intro i j hn
  rw [F.mark_body,F.mark_body]
  exact F.separate hn

theorem from_optimal (h : Tuza.Optimal G O A P) (he : F.outcome s = A ∪ P) :
    F.Optimal s := by
  intro K ha hp hc
  rw [he] at hc ⊢
  exact h.bound_combined ha hp hc

theorem global_optimal_all (h : Tuza.Optimal G O A P) (he : F.outcome s = A ∪ P)
    (t : I × Bool → Bool) : Tuza.Optimal G O A (F.outcome t \ A) := by
  have ha : A ⊆ F.outcome t := F.pages.trans Finset.subset_union_left
  apply h.rebuild h.outer rfl ((F.packing t).of_subset Finset.sdiff_subset)
    ((F.packing t).split_away ha)
  · rw [h.outer.filter_away,F.source_count,← F.source_count s,he,h.outer.filter_combined]
  · rw [Finset.card_sdiff ha,F.size,← F.size s,he,h.parameters.1]
    omega

#print axioms Tuza.TetraFamily.marked_bound
#print axioms Tuza.TetraFamily.global_optimal_all
end TetraFamily
end Tuza
