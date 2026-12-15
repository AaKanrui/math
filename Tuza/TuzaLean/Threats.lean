import TuzaLean.ThreatDef

/-!
# A threat remains usable after flipping other positions

Only the incidence pattern of the three edges is required. The general
form also applies to the set-aside boundary triangles, where the
unpaired blue edge is occupied rather than free.
-/

noncomputable section
namespace Tuza
open Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {O A S P : Finset (Finset V)}
  {R J T U W : Finset V} {g f e : Sym2 V}

theorem free_avoids_pages (hf : f ∈ edges G (O \ touched G O A)) : f ∉ edges G A :=
  disjoint_left.mp roots_avoid_switch hf

theorem free_avoids_roots (ho : Packing G O) (hf : f ∈ edges G (O \ touched G O A))
    (hs : S ⊆ A) : f ∉ edges G (touched G O S) :=
  fun hr => disjoint_left.mp (ho.cut touched_subset) hf (edges_mono (touched_mono_right hs) hr)

theorem unpaired_stays (hf : f ∈ edges G (O \ touched G O A))
    (hs : S ⊆ A) : f ∈ edges G (turned G O S) := by
  apply edges_mono (P := O \ touched G O A) _ hf
  intro R hr
  obtain ⟨ho,hn⟩ := mem_sdiff.mp hr
  exact mem_union_left _ (mem_sdiff.mpr ⟨ho,fun hx => hn (touched_mono_right hs hx)⟩)

theorem switch_triangle (ho : Outer G O A) (hs : S ⊆ A) (hj : J ∈ S)
    (hg : g ∈ triangleEdges G J) (hgr : g ∉ edges G O)
    (hf : f ∈ edges G (O \ touched G O A)) (he : e ∉ edges G O)
    (ha : e ∉ edges G A) (hW : triangleEdges G W = {g,f,e}) :
    TwoBlue G (turned G O S) W ∧
    Disjoint (edges G (backs G O A S)) (triangleEdges G W) := by
  have hgs : g ∈ edges G S := mem_edges.mpr ⟨J,hj,hg⟩
  have hgo : g ∈ edges G (turned G O S) := edges_mono subset_union_right hgs
  have hfo : f ∈ edges G (turned G O S) := unpaired_stays hf hs
  have hen : e ∉ edges G (turned G O S) := by
    rw [turned,edges_union]
    exact fun h => (mem_union.mp h).elim (fun h => he (edges_mono sdiff_subset h))
      (fun h => ha (edges_mono hs h))
  constructor
  · have heq : triangleEdges G W ∩ edges G (turned G O S) = {g,f} := by
      ext i
      rw [hW,mem_inter]
      simp only [mem_insert,mem_singleton]
      constructor
      · rintro ⟨h|h|h,hi⟩
        · exact Or.inl h
        · exact Or.inr h
        · exact False.elim (hen (h ▸ hi))
      · rintro (rfl|rfl)
        · exact ⟨Or.inl rfl,hgo⟩
        · exact ⟨Or.inr (Or.inl rfl),hfo⟩
    unfold TwoBlue
    rw [heq,card_pair (show g ≠ f by rintro rfl; exact hgr (edges_mono sdiff_subset hf))]
  rw [backs,edges_union,hW]
  refine disjoint_right.mpr ?_
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl <;> intro hm <;> rcases mem_union.mp hm with hm|hm
  · exact disjoint_left.mp (ho.pages.cut hs) hm hgs
  · exact hgr (edges_mono touched_subset hm)
  · exact free_avoids_pages hf (edges_mono sdiff_subset hm)
  · exact free_avoids_roots ho.roots hf hs hm
  · exact ha (edges_mono sdiff_subset hm)
  · exact he (edges_mono touched_subset hm)

namespace Threat
variable (t : Threat G O A P J W g f e)
include t

theorem gate_in : g ∈ triangleEdges G W := by simp [t.shape]
theorem free_in : f ∈ triangleEdges G W := by simp [t.shape]
theorem base_in : e ∈ triangleEdges G W := by simp [t.shape]
theorem outside (h : Optimal G O A P) : e ∉ edges G A := disjoint_right.mp h.avoid t.base
theorem blue : f ∈ edges G O := edges_mono sdiff_subset t.freeRoot
theorem light_page : J ∈ lightPages G O A P := mem_filter.mpr ⟨t.page,t.light⟩
theorem switched (h : Optimal G O A P) (hs : S ⊆ A) (hj : J ∈ S) :
    TwoBlue G (turned G O S) W ∧ Disjoint (edges G (backs G O A S)) (triangleEdges G W) :=
  switch_triangle h.outer hs hj t.gate t.gateRed t.freeRoot t.red (t.outside h) t.shape

theorem on_page (h : Optimal G O A P) {i : Sym2 V} (hw : i ∈ triangleEdges G W)
    (ha : i ∈ edges G A) : i = g := by
  rw [t.shape] at hw
  simp only [mem_insert,mem_singleton] at hw
  rcases hw with rfl|rfl|rfl
  · rfl
  · exact (free_avoids_pages t.freeRoot ha).elim
  · exact (t.outside h ha).elim

theorem on_residual (h : Optimal G O A P) {i : Sym2 V} (hw : i ∈ triangleEdges G W)
    (hp : i ∈ edges G P) : i = e := by
  rw [t.shape] at hw
  simp only [mem_insert,mem_singleton] at hw
  rcases hw with rfl|rfl|rfl
  · exact (disjoint_left.mp h.avoid (mem_edges.mpr ⟨J,t.page,t.gate⟩) hp).elim
  · exact (t.free hp).elim
  · rfl

theorem on_root {i : Sym2 V} (hw : i ∈ triangleEdges G W)
    (ho : i ∈ edges G O) : i = f := by
  rw [t.shape] at hw
  simp only [mem_insert,mem_singleton] at hw
  rcases hw with rfl|rfl|rfl
  · exact (t.gateRed ho).elim
  · rfl
  · exact (t.red ho).elim

theorem atGate (h : Optimal G O A P) : AtGate G O A J W := by
  refine ⟨t.tri,card_eq_one.mpr ⟨f,eq_singleton_iff_unique_mem.mpr
    ⟨mem_inter.mpr ⟨t.free_in,t.blue⟩,?_⟩⟩,meet_iff.mpr ⟨g,t.gate,t.gate_in⟩,?_,?_⟩
  · intro i hi
    exact t.on_root (mem_inter.mp hi).1 (mem_inter.mp hi).2
  · intro i hi ho hw
    have he := t.on_page h hw (mem_edges.mpr ⟨J,t.page,hi⟩)
    exact t.gateRed (he ▸ ho)
  intro L hl hn hm
  obtain ⟨i,hi,hw⟩ := meet_iff.mp hm
  have he := t.on_page h hw (mem_edges.mpr ⟨L,hl,hi⟩)
  exact hn (h.outer.pages.unique_edge hl t.page (he ▸ hi) t.gate)

end Threat
end Tuza
