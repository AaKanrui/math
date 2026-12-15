import TuzaLean.OppositeFlip
import TuzaLean.OppositeCandidate

/-!
# No opposite edge is needed at a receiving position

The alternate face is available after a simultaneous switch at every
other page that contains its opposite. Replacing the receiving page by
the boundary triangle makes the alternate face disjoint from the new
outer family. Maximality makes it one-red, so it can be inserted along
with the free page of the charged source.
-/

noncomputable section
namespace Tuza.Boundary
open Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}
  {O A P S : Finset (Finset V)} {J W q F R T : Finset V} {g e t a b c : Sym2 V}

theorem exchange_avoid (ha : Disjoint (edges G A) (triangleEdges G T))
    (hw : Disjoint (triangleEdges G W) (triangleEdges G T)) (J : Finset V) :
    Disjoint (edges G (A.erase J ∪ {W})) (triangleEdges G T) := by
  rw [edges_union,edges_singleton,disjoint_union_left]
  exact ⟨ha.mono_left (edges_mono (erase_subset _ _)),hw⟩

theorem Charge.forbidden (w : Charge G O A P J W q g e t) (h : Optimal G O A P)
    (hf : FreePage G O A P q F) (hr : R ∈ O) (hm : Meet G R J)
    (hT : G.IsNClique 3 T) (ht : triangleEdges G T = {a,b,c})
    (ha : a ∈ triangleEdges G J) (har : a ∉ edges G O) (hb : b ∈ triangleEdges G R)
    (hba : b ∉ edges G A) (hc : c ∉ retained G O A P) (hcj : c ∉ triangleEdges G J)
    (htw : Disjoint (triangleEdges G T) (triangleEdges G W))
    (htf : c ∉ edges G P → Disjoint (triangleEdges G T) (triangleEdges G F)) : False := by
  obtain ⟨S,hsl,hn,hc'⟩ := clear_opposite hc hcj
  have hs := hsl.trans light_subset
  have hd := h.light_avoids hsl
  have hR := root_stays h.outer hs w.page hn hr hm
  have hB : b ∈ edges G (O \ touched G O S) := mem_edges.mpr ⟨R,hR,hb⟩
  have hbo : b ∈ edges G (turned G O S) := edges_mono subset_union_left hB
  have hba' : b ∉ edges G (backs G O A S) := by
    rw [backs,edges_union]
    exact fun he => (mem_union.mp he).elim (fun he => hba (edges_mono sdiff_subset he))
      (disjoint_left.mp (h.outer.roots.cut touched_subset) hB)
  have hbp := disjoint_left.mp (w.root_clear h hr hm) hb
  have hap := disjoint_left.mp h.avoid (mem_edges.mpr ⟨J,w.page,ha⟩)
  have hO := h.outer.flip hs
  have v := w.toRaw.flip_other h.outer hs hn
  obtain ⟨hO',hcard⟩ := v.exchange_page hO
  have heq := hcard.trans (h.outer.flip_card hs).2
  have hA : Disjoint (edges G ((backs G O A S).erase J ∪ {W})) (triangleEdges G T) := by
    rw [edges_union,edges_singleton,disjoint_union_left]
    exact ⟨gate_avoids hO v.page ht ha hba' hc',htw.symm⟩
  obtain ⟨hcB,htB⟩ := leftover_blue h hO' heq hT ht hA
    (gate_stays h.outer hs w.page hn ha har) hbo
  have hcp : c ∉ edges G P := by
    intro hh
    rw [turned,edges_union] at hcB
    rcases mem_union.mp hcB with ho|ho
    · exact hc (mem_union_right _ (mem_inter.mpr ⟨hh,edges_mono sdiff_subset ho⟩))
    exact disjoint_left.mp h.avoid (edges_mono hs ho) hh
  have hP : Disjoint (edges G P) (triangleEdges G T) := by
    refine disjoint_right.mpr ?_
    intro i hi
    rw [ht,mem_insert,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact hap
    · exact hbp
    exact hcp
  have hQ := ((sources h).flip hs (hd.mono_right (edges_mono
    (filter_subset (TwoBlue G O) P)))).sub (erase_subset q _)
  have hsub := edges_mono (G := G) (sub_erase (q := q) (filter_subset (TwoBlue G O) P))
  have hQ' : Sources G (turned G O S) ((backs G O A S).erase J ∪ {W})
      ((P.filter (TwoBlue G O)).erase q) := by
    refine ⟨hQ.pack,?_,hQ.two⟩
    rw [edges_union,edges_singleton,disjoint_union_left]
    exact ⟨hQ.avoid.mono_left (edges_mono (erase_subset _ _)),
      (w.toTagged.misses_rest h).symm.mono_right hsub⟩
  have hF := w.toTagged.free_flip h hf hs hn
  exact no_pair h hO' heq w.source hQ' hT htB hA
    (hP.mono_left (hsub.trans (edges_mono (erase_subset _ _)))) hf.1
    (hF.two _ (mem_singleton_self _))
    (exchange_avoid (Packing.avoids_member hF.avoid (mem_singleton_self _))
      (w.toTagged.misses_free hf) J)
    ((free_misses h.pack w.toTagged.owner hf).mono_left hsub) (htf hcp)

theorem no_opposite (h : Optimal G O A P) (J : Finset V) (hj : J ∈ sites G O A P)
    (Y : Finset V) (hy : G.IsNClique 3 Y)
    (hd : Disjoint (triangleEdges G Y) (retained G O A P))
    (hjY : Meet G J Y) (R : Finset V) (hr : R ∈ O) (hm : Meet G R J) : ¬ Meet G R Y := by
  intro hR
  obtain ⟨W,q,g,e,t,w⟩ := (mem_filter.mp hj).2
  obtain ⟨F,hf⟩ := w.hasPage
  obtain ⟨T,a,b,c,hT,ht,ha,har,hb,hba,hc,hcj,htw,htf⟩ :=
    w.toTagged.opposite_candidate h hf hr hm (w.light h) hy hd hjY hR
  exact w.forbidden h hf hr hm hT ht ha har hb hba (disjoint_left.mp hd hc) hcj htw htf

#print axioms no_opposite
end Tuza.Boundary
