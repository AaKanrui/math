import TuzaLean.Centres
import TuzaLean.Ryser

/-!
# One common edge per threatened position

The position coordinate is its outer page: these are in one-to-one
correspondence with the paired roots. The argument is independent of
whether a base belongs to a link, and so applies both before and after
the link-base exclusions.
-/

noncomputable section
namespace Tuza

open Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {O A : Finset (Finset V)}
    {J W U : Finset V} {u v x : V}

/-- The threats on one outer page are one-blue; they avoid the spine
and all the other outer pages. -/
structure AtGate (G : SimpleGraph V) (O A : Finset (Finset V)) (J W : Finset V) : Prop where
  tri : G.IsNClique 3 W
  blue : OneBlue G O W
  gate : Meet G J W
  noSpine : ∀ e ∈ triangleEdges G J, e ∈ edges G O → e ∉ triangleEdges G W
  isolated : ∀ L ∈ A, L ≠ J → ¬ Meet G L W

theorem AtGate.meet (ho : Outer G O A)
    (maxA : ∀ ⦃A'⦄, Outer G O A' → A'.card ≤ A.card)
    (hj : J ∈ A) (hw : AtGate G O A J W) (hu : AtGate G O A J U) : Meet G W U := by
  intro dis
  let B := ({W} ∪ {U} : Finset (Finset V))
  have hb : Packing G B := (Packing.single hw.tri).union (Packing.single hu.tri)
    (by simpa only [edges_singleton] using dis)
  have hd : Disjoint (edges G (A.erase J)) (edges G B) := by
    apply Packing.disjoint_of_nonmeeting
    intro L hl M hm
    obtain ⟨hne,hl⟩ := mem_erase.mp hl
    rcases mem_union.mp hm with hm|hm
    · rw [mem_singleton] at hm
      subst M
      exact hw.isolated L hl hne
    · rw [mem_singleton] at hm
      subst M
      exact hu.isolated L hl hne
  have ha := ho.pages.of_subset (erase_subset J A)
  have hnew : Outer G O (A.erase J ∪ B) := by
    refine ⟨ho.roots,ho.max,ha.union hb hd,?_⟩
    intro M hm
    rcases mem_union.mp hm with hm|hm
    · exact ho.blue M (erase_subset _ _ hm)
    rcases mem_union.mp hm with hm|hm
    · exact (mem_singleton.mp hm).symm ▸ hw.blue
    · exact (mem_singleton.mp hm).symm ▸ hu.blue
  have card := maxA hnew
  have hdis := (Packing.single hw.tri).disjoint_of_edges (Q := {U})
    (by simpa only [edges_singleton] using dis)
  rw [card_union_of_disjoint (ha.disjoint_of_edges hd)] at card
  unfold B at card
  rw [card_union_of_disjoint hdis, card_singleton, card_singleton] at card
  have := card_erase_add_one hj
  omega

/-- An intersecting family of triangles on either of two gates
has a common edge: either a gate, or the edge from the page apex
to the common outside vertex imposed by the opposite gate. -/
theorem two_gates_common (hJ : G.IsNClique 3 {u,v,x})
    (eJ : s(u,v) ∈ triangleEdges G {u,v,x}) (hxu : x ≠ u) (hxv : x ≠ v)
    (P : Finset V → Prop) (tri : ∀ W, P W → G.IsNClique 3 W)
    (gate : ∀ W, P W → Meet G {u,v,x} W)
    (skip : ∀ W, P W → s(u,v) ∉ triangleEdges G W)
    (meet : ∀ W, P W → ∀ U, P U → Meet G W U) :
    ∃ e ∈ G.edgeSet, ∀ W, P W → e ∈ triangleEdges G W := by
  have allx (W) (hw : P W) := apex_mem_of_meet (gate W hw) (skip W hw)
  have uv := (mem_pair_edges.mp eJ).1
  have UX := clique_pair_mem hJ (u := u) (v := x) (by simp) (by simp) hxu.symm
  have VX := clique_pair_mem hJ (u := v) (v := x) (by simp) (by simp) hxv.symm
  by_cases hu : ∀ W, P W → u ∈ W
  · exact ⟨_,(mem_triangleEdges.mp UX).1, fun W h =>
      clique_pair_mem (tri W h) (hu W h) (allx W h) hxu.symm⟩
  by_cases hv : ∀ W, P W → v ∈ W
  · exact ⟨_,(mem_triangleEdges.mp VX).1, fun W h =>
      clique_pair_mem (tri W h) (hv W h) (allx W h) hxv.symm⟩
  push_neg at hu hv
  obtain ⟨W,hw,hwu⟩ := hu
  obtain ⟨U,ht,htv⟩ := hv
  have hUg : s(u,x) ∈ triangleEdges G U := by
    have hn : s(v,x) ∉ triangleEdges G U := fun h => htv (mem_pair_edges.mp h).2.1
    have hg : Meet G {v,x,u} U := by
      convert gate U ht using 1
      ext
      simp; tauto
    exact clique_pair_mem (tri U ht) (apex_mem_of_meet hg hn) (allx U ht) hxu.symm
  have hWg : s(v,x) ∈ triangleEdges G W := by
    have hn : s(u,x) ∉ triangleEdges G W := fun h => hwu (mem_pair_edges.mp h).2.1
    have hg : Meet G {u,x,v} W := by
      convert gate W hw using 1
      ext
      simp; tauto
    exact clique_pair_mem (tri W hw) (apex_mem_of_meet hg hn) (allx W hw) hxv.symm
  obtain ⟨y,_,hyx,hUy⟩ := apex_of_edge (tri U ht) hUg
  have hyW : y ∈ W := apex_mem_of_meet (hUy ▸ meet U ht W hw : Meet G {u,x,y} W)
    (fun hh => hwu (mem_pair_edges.mp hh).2.1)
  have hWy : W = {v,x,y} := by
    have hyv : y ≠ v := fun he => htv (by rw [hUy,← he]; simp)
    apply Eq.symm
    apply eq_of_subset_of_card_le
    · exact insert_subset (mem_pair_edges.mp hWg).2.1
        (insert_subset (allx _ hw) (singleton_subset_iff.mpr hyW))
    · rw [(tri W hw).card_eq,card_insert_of_not_mem (by simp [hxv.symm,hyv.symm]),
        card_pair hyx.symm]
  refine ⟨s(y,x),(mem_triangleEdges.mp (clique_pair_mem (tri W hw) hyW
    (allx _ hw) hyx)).1,?_⟩
  intro L hl
  apply clique_pair_mem (tri L hl) _ (allx _ hl) hyx
  by_cases hm : u ∈ L
  · have hn : v ∉ L := fun hv => skip L hl (mem_pair_edges.mpr ⟨uv,hm,hv⟩)
    exact apex_mem_of_meet (hWy ▸ meet W hw L hl : Meet G {v,x,y} L)
      (fun hh => hn (mem_pair_edges.mp hh).2.1)
  exact apex_mem_of_meet (hUy ▸ meet U ht L hl : Meet G {u,x,y} L)
    (fun hh => hm (mem_pair_edges.mp hh).2.1)

theorem gate_common (ho : Outer G O A)
    (maxA : ∀ ⦃A'⦄, Outer G O A' → A'.card ≤ A.card)
    (hj : J ∈ A) : ∃ e ∈ G.edgeSet, ∀ W, AtGate G O A J W → e ∈ triangleEdges G W := by
  obtain ⟨e,he⟩ := card_eq_one.mp (ho.blue J hj)
  have em : e ∈ triangleEdges G J ∩ edges G O := by rw [he]; simp
  obtain ⟨ht,hb⟩ := mem_inter.mp em
  clear he em
  revert ht hb
  refine Sym2.inductionOn e fun u v ht hb => ?_
  obtain ⟨x,hxu,hxv,rfl⟩ := apex_of_edge (ho.pages.1 _ hj) ht
  exact two_gates_common (ho.pages.1 _ hj) ht hxu hxv (AtGate G O A _)
    (fun _ h => h.tri) (fun _ h => h.gate) (fun _ h => h.noSpine _ ht hb)
    (fun _ hw _ hu => AtGate.meet ho maxA hj hw hu)


/-- Repair the three-coordinate incidence system with actual graph
edges. No bound on multiplicity of identical rows is required. -/
theorem repair_threats [Fintype V] {ι : Type*} [Fintype ι] {ρ : ℕ}
    (ho : Outer G O A) (maxA : ∀ ⦃A'⦄, Outer G O A' → A'.card ≤ A.card)
    {W : ι → Finset V} {J : ι → ↥A} {f e : ι → Sym2 V}
    (gate : ∀ i, AtGate G O A (J i).val (W i))
    (hf : ∀ i, f i ∈ triangleEdges G (W i)) (he : ∀ i, e i ∈ triangleEdges G (W i))
    (hρ : ∀ M : Finset ι, Ryser.Pack J f e M → M.card ≤ ρ) :
    ∃ C : Finset (Sym2 V), C.card ≤ 2 * ρ ∧ (∀ g ∈ C, g ∈ G.edgeSet) ∧
      ∀ i, ∃ g ∈ C, Supports (W i) g := by
  obtain ⟨X,Y,Z,hcov,hcard⟩ := Ryser.tripartite hρ
  choose p hp hg using fun j : ↥A => gate_common ho maxA j.property
  let C := ((X.image p ∪ Y) ∪ Z).filter (· ∈ G.edgeSet)
  refine ⟨C, ?_, fun _ h => (mem_filter.mp h).2, ?_⟩
  · refine (card_filter_le _ _).trans ?_
    have h1 := card_union_le (X.image p ∪ Y) Z
    have h2 := card_union_le (X.image p) Y
    have h3 : (X.image p).card ≤ X.card := card_image_le
    omega
  intro i
  have h (g : Sym2 V) (hmem : g ∈ X.image p ∪ Y ∪ Z) (ht : g ∈ triangleEdges G (W i)) :
      ∃ g ∈ C, Supports (W i) g :=
    ⟨g,mem_filter.mpr ⟨hmem,(mem_triangleEdges.mp ht).1⟩,(mem_triangleEdges.mp ht).2⟩
  rcases hcov i with hX|hY|hZ
  · exact h _ (mem_union_left _ (mem_union_left _ (mem_image_of_mem p hX)))
      (hg _ _ (gate i))
  · exact h _ (mem_union_left _ (mem_union_right _ hY)) (hf i)
  · exact h _ (mem_union_right _ hZ) (he i)

/-- The second repair in Addendum G: the same common edge covers all
threats at a page, without any restriction on their sources. -/
theorem repair_pages {L : Finset (Finset V)}
    (ho : Outer G O A) (maxA : ∀ ⦃A'⦄, Outer G O A' → A'.card ≤ A.card)
    (hL : L ⊆ A) :
    ∃ C : Finset (Sym2 V), C.card ≤ L.card ∧ (∀ g ∈ C, g ∈ G.edgeSet) ∧
      ∀ j ∈ L, ∀ W, AtGate G O A j W → ∃ g ∈ C, Supports W g := by
  choose p hp hg using fun j : ↥L => gate_common ho maxA (hL j.property)
  refine ⟨L.attach.image p, card_image_le.trans card_attach.le, ?_, ?_⟩
  · intro g h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact hp j
  · intro j hj W hw
    exact ⟨p ⟨j,hj⟩, mem_image_of_mem p (mem_attach _ _),
      (mem_triangleEdges.mp (hg ⟨j,hj⟩ W hw)).2⟩

theorem repair_union {τ : ℕ} (ht : CoverNumber G τ)
    {C D : Finset (Sym2 V)} (hc : ∀ g ∈ C, g ∈ G.edgeSet) (hd : ∀ g ∈ D, g ∈ G.edgeSet)
    (h : ∀ W, G.IsNClique 3 W → Disjoint (triangleEdges G W) C → ∃ g ∈ D, Supports W g) :
    τ ≤ C.card + D.card := by
  refine (ht.2 (C ∪ D) ⟨?_,?_⟩).trans (card_union_le _ _)
  · exact fun g hg => (mem_union.mp hg).elim (hc g) (hd g)
  · intro W hw
    by_cases he : Disjoint (triangleEdges G W) C
    · obtain ⟨g,hg,hs⟩ := h W hw he
      exact ⟨g,mem_union_right _ hg,hs⟩
    obtain ⟨g,hs,hg⟩ := not_disjoint_iff.mp he
    exact ⟨g,mem_union_left _ hg,(mem_triangleEdges.mp hs).2⟩

theorem page_bound {τ : ℕ} (ht : CoverNumber G τ)
    {L : Finset (Finset V)} {C : Finset (Sym2 V)}
    (ho : Outer G O A) (maxA : ∀ ⦃A'⦄, Outer G O A' → A'.card ≤ A.card)
    (hL : L ⊆ A) (hc : ∀ g ∈ C, g ∈ G.edgeSet)
    (h : ∀ W, G.IsNClique 3 W → Disjoint (triangleEdges G W) C →
      ∃ j ∈ L, AtGate G O A j W) : τ ≤ C.card + L.card := by
  obtain ⟨D,hD,hd,hcov⟩ := repair_pages ho maxA hL
  refine le_trans (repair_union ht hc hd ?_) (Nat.add_le_add_left hD _)
  intro W hw hav
  obtain ⟨j,hj,hgate⟩ := h W hw hav
  exact hcov _ hj W hgate

theorem threat_bound [Fintype V] {ι : Type*} [Fintype ι] {ρ τ : ℕ}
    (ht : CoverNumber G τ) {C : Finset (Sym2 V)} (hc : ∀ g ∈ C, g ∈ G.edgeSet)
    (ho : Outer G O A) (maxA : ∀ ⦃A'⦄, Outer G O A' → A'.card ≤ A.card)
    {W : ι → Finset V} {J : ι → ↥A} {f e : ι → Sym2 V}
    (gate : ∀ i, AtGate G O A (J i).val (W i))
    (hf : ∀ i, f i ∈ triangleEdges G (W i)) (he : ∀ i, e i ∈ triangleEdges G (W i))
    (hρ : ∀ M : Finset ι, Ryser.Pack J f e M → M.card ≤ ρ)
    (h : ∀ U, G.IsNClique 3 U → Disjoint (triangleEdges G U) C → ∃ i, W i = U) :
    τ ≤ C.card + 2 * ρ := by
  obtain ⟨D,hD,hd,hcov⟩ := repair_threats ho maxA gate hf he hρ
  refine le_trans (repair_union ht hc hd ?_) (Nat.add_le_add_left hD _)
  intro U hu hav
  obtain ⟨i,rfl⟩ := h U hu hav
  exact hcov i

end Tuza

