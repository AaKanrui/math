import TuzaLean.Threats
import TuzaLean.FreePages
import TuzaLean.LinkComponent

/-!
# The exposed three-edge pattern of a boundary triangle

The external edge need only avoid the roots, the pages and the residual
packing.  Having a free page at a source is used separately, not built
into the geometric definition.
-/

noncomputable section
namespace Tuza.Boundary
open Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}
  {O A P Q S O' A' : Finset (Finset V)} {R J W q F : Finset V} {g e t : Sym2 V}

structure Raw (G : SimpleGraph V) (O A P : Finset (Finset V)) (J W : Finset V)
    (g e t : Sym2 V) : Prop where
  tri : G.IsNClique 3 W
  page : J ∈ A
  gate : g ∈ triangleEdges G J
  gateRed : g ∉ edges G O
  unpaired : e ∈ edges G (O \ touched G O A)
  extA : t ∉ edges G A
  extO : t ∉ edges G O
  extP : t ∉ edges G P
  shape : triangleEdges G W = {g,e,t}

namespace Raw
variable (w : Raw G O A P J W g e t)
include w

theorem gate_in : g ∈ triangleEdges G W := by simp [w.shape]
theorem tag_in : e ∈ triangleEdges G W := by simp [w.shape]
theorem ext_in : t ∈ triangleEdges G W := by simp [w.shape]
theorem outerGate : g ∈ edges G A := mem_edges.mpr ⟨J,w.page,w.gate⟩
theorem tagBlue : e ∈ edges G O := edges_mono sdiff_subset w.unpaired
theorem tagNotPage : e ∉ edges G A := free_avoids_pages w.unpaired

theorem on_page {i : Sym2 V} (hw : i ∈ triangleEdges G W) (ha : i ∈ edges G A) : i = g := by
  rw [w.shape] at hw
  simp only [mem_insert,mem_singleton] at hw
  rcases hw with rfl|rfl|rfl
  · rfl
  · exact (w.tagNotPage ha).elim
  · exact (w.extA ha).elim

theorem on_root {i : Sym2 V} (hw : i ∈ triangleEdges G W) (ho : i ∈ edges G O) : i = e := by
  rw [w.shape] at hw
  simp only [mem_insert,mem_singleton] at hw
  rcases hw with rfl|rfl|rfl
  · exact (w.gateRed ho).elim
  · rfl
  · exact (w.extO ho).elim

theorem on_residual (h : Optimal G O A P) {i : Sym2 V} (hw : i ∈ triangleEdges G W)
    (hp : i ∈ edges G P) : i = e := by
  rw [w.shape] at hw
  simp only [mem_insert,mem_singleton] at hw
  rcases hw with rfl|rfl|rfl
  · exact (disjoint_left.mp h.avoid w.outerGate hp).elim
  · rfl
  · exact (w.extP hp).elim

theorem one : OneBlue G O W :=
  card_eq_one.mpr ⟨e,eq_singleton_iff_unique_mem.mpr
    ⟨mem_inter.mpr ⟨w.tag_in,w.tagBlue⟩,
      fun _ hi => w.on_root (mem_inter.mp hi).1 (mem_inter.mp hi).2⟩⟩

theorem atGate (h : Outer G O A) : AtGate G O A J W := by
  refine ⟨w.tri,w.one,meet_iff.mpr ⟨g,w.gate,w.gate_in⟩,?_,?_⟩
  · intro i hi ho hw
    have he := w.on_page hw (mem_edges.mpr ⟨J,w.page,hi⟩)
    exact w.gateRed (he ▸ ho)
  intro L hl hn hm
  obtain ⟨i,hi,hw⟩ := meet_iff.mp hm
  have he := w.on_page hw (mem_edges.mpr ⟨L,hl,hi⟩)
  exact hn (h.pages.unique_edge hl w.page (he ▸ hi) w.gate)

theorem switched (h : Outer G O A) (hs : S ⊆ A) (hj : J ∈ S) :
    TwoBlue G (turned G O S) W ∧ Disjoint (edges G (backs G O A S)) (triangleEdges G W) :=
  switch_triangle h hs hj w.gate w.gateRed w.unpaired w.extO w.extA w.shape

theorem misses (h : Optimal G O A P) (hQ : Q ⊆ P) (he : e ∉ edges G Q) :
    Disjoint (edges G Q) (triangleEdges G W) := by
  refine disjoint_left.mpr fun i hi hw => he ?_
  rwa [← w.on_residual h hw (edges_mono hQ hi)]

end Raw

/-- A residual packing consisting solely of one-red triangles. -/
structure Sources (G : SimpleGraph V) (O A S : Finset (Finset V)) : Prop where
  pack : Packing G S
  avoid : Disjoint (edges G A) (edges G S)
  two : ∀ T ∈ S, TwoBlue G O T

theorem sources (h : Optimal G O A P) : Sources G O A (P.filter (TwoBlue G O)) :=
  ⟨h.pack.of_subset (filter_subset _ _), h.avoid.mono_right (edges_mono (filter_subset _ _)),
    fun _ ht => (mem_filter.mp ht).2⟩

namespace Sources

theorem sub (h : Sources G O A Q) (hs : S ⊆ Q) : Sources G O A S :=
  ⟨h.pack.of_subset hs,h.avoid.mono_right (edges_mono hs),fun _ ht => h.two _ (hs ht)⟩

theorem union (h : Sources G O A Q) (hs : Sources G O A S)
    (hd : Disjoint (edges G Q) (edges G S)) : Sources G O A (Q ∪ S) := by
  refine ⟨h.pack.union hs.pack hd,?_,?_⟩
  · rw [edges_union,disjoint_union_right]; exact ⟨h.avoid,hs.avoid⟩
  intro T ht
  exact (mem_union.mp ht).elim (h.two T) (hs.two T)

theorem single (hw : G.IsNClique 3 W) (ht : TwoBlue G O W)
    (ha : Disjoint (edges G A) (triangleEdges G W)) : Sources G O A {W} := by
  refine ⟨Packing.single hw,by simpa using ha,?_⟩
  intro T hT
  rwa [mem_singleton.mp hT]

theorem add (h : Sources G O A Q) (hw : G.IsNClique 3 W) (ht : TwoBlue G O W)
    (ha : Disjoint (edges G A) (triangleEdges G W))
    (hd : Disjoint (edges G Q) (triangleEdges G W)) : Sources G O A (Q ∪ {W}) :=
  h.union (single hw ht ha) (by simpa using hd)

theorem bound (hs : Sources G O' A' S) (h : Optimal G O A P) (h' : Outer G O' A')
    (he : A'.card = A.card) : S.card ≤ (P.filter (TwoBlue G O)).card :=
  h.bound_sources h' he hs.pack hs.avoid hs.two

theorem flip (h : Sources G O A Q) (hs : S ⊆ A)
    (hd : Disjoint (edges G (touched G O S)) (edges G Q)) :
    Sources G (turned G O S) (backs G O A S) Q :=
  ⟨h.pack,(flip_preexisting hs h.avoid hd h.two).1,(flip_preexisting hs h.avoid hd h.two).2⟩

end Sources

theorem add_card (hp : Packing G Q) (hd : Disjoint (edges G Q) (triangleEdges G W)) :
    (Q ∪ {W}).card = Q.card + 1 := by
  rw [card_union_of_disjoint (hp.disjoint_of_edges (Q := {W}) (by simpa using hd)),card_singleton]

/-- No exchange of one selected source for two disjoint available ones. -/
theorem no_pair (h : Optimal G O A P) (ho : Outer G O' A') (hc : A'.card = A.card)
    (hq : q ∈ P.filter (TwoBlue G O))
    (hr : Sources G O' A' ((P.filter (TwoBlue G O)).erase q))
    (hw : G.IsNClique 3 W) (hw' : TwoBlue G O' W)
    (ha : Disjoint (edges G A') (triangleEdges G W))
    (hd : Disjoint (edges G ((P.filter (TwoBlue G O)).erase q)) (triangleEdges G W))
    (hf : G.IsNClique 3 F) (hf' : TwoBlue G O' F)
    (hb : Disjoint (edges G A') (triangleEdges G F))
    (hi : Disjoint (edges G ((P.filter (TwoBlue G O)).erase q)) (triangleEdges G F))
    (hx : Disjoint (triangleEdges G W) (triangleEdges G F)) : False := by
  have h1 := hr.add hw hw' ha hd
  have hj : Disjoint (edges G ((P.filter (TwoBlue G O)).erase q ∪ {W})) (triangleEdges G F) := by
    rw [edges_union,edges_singleton,disjoint_union_left]
    exact ⟨hi,hx⟩
  have h2 := (h1.add hf hf' hb hj).bound h ho hc
  rw [add_card h1.pack hj,add_card hr.pack hd] at h2
  have := card_erase_add_one hq
  omega

/-- A position where flipping the page would not destroy a source. -/
def Untouched (G : SimpleGraph V) (O A P : Finset (Finset V)) (J : Finset V) : Prop :=
  J ∈ A ∧ Disjoint (edges G (touched G O {J})) (edges G (P.filter (TwoBlue G O)))

theorem Raw.occupied (w : Raw G O A P J W g e t) (h : Optimal G O A P)
    (hu : Untouched G O A P J) : e ∈ edges G (P.filter (TwoBlue G O)) := by
  by_contra he
  have hs := singleton_subset_iff.mpr w.page
  have hr := (sources h).flip hs hu.2
  obtain ⟨hb,ha⟩ := w.switched h.outer hs (mem_singleton_self _)
  have hd := w.misses h (filter_subset _ _) he
  have hn := (hr.add w.tri hb ha hd).bound h (h.outer.flip hs) (h.outer.flip_card hs).2
  rw [add_card hr.pack hd] at hn
  omega

end Tuza.Boundary
