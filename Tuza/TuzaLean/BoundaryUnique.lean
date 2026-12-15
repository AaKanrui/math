import TuzaLean.BoundaryTag
import TuzaLean.PrivateFaces

/-!
# A link cannot pay for two exposed triangles

Two different triangles with a common tag would have different gates
on the same page. Both gates would point from the same endpoint of the
tag to the two endpoints of the spine. The compulsory free page then
forces a red spoke into the source, contrary to its avoidance of the page.
-/

noncomputable section
namespace Tuza.Boundary
open Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}
  {O A P : Finset (Finset V)} {R J W q F L Y : Finset V} {g e t a b d s₀ : Sym2 V}

theorem edge_vertex {x : V} (he : e ∈ triangleEdges G W) (hx : x ∈ e) : x ∈ W :=
  (mem_triangleEdges.mp he).2 _ hx

theorem same_vertex {x y : V} (hj : G.IsNClique 3 J) (he : e ∉ triangleEdges G J)
    (hx : x ∈ e) (hy : y ∈ e) (hx' : x ∈ J) (hy' : y ∈ J) : x = y := by
  by_contra hn
  exact he ((Sym2.mem_and_mem_iff hn).mp ⟨hx,hy⟩ ▸ clique_pair_mem hj hx' hy' hn)

theorem two_specified {α : Type*} {D : Finset α} {u v x : α} (hc : D.card = 2)
    (hu : u ∈ D) (hv : v ∈ D) (hne : u ≠ v) (hx : x ∈ D) : x = u ∨ x = v := by
  classical
  have he : ({u,v} : Finset α) = D := eq_of_subset_of_card_le
    (insert_subset hu (singleton_subset_iff.mpr hv)) (by rw [card_pair hne,hc])
  rw [← he,mem_insert,mem_singleton] at hx
  exact hx

theorem Charge.same_tag (w : Charge G O A P J W q g e t)
    (y : Charge G O A P L Y q a b d) (h : Optimal G O A P) : e = b := by
  obtain ⟨_,R,hr,hm⟩ := mem_touched_iff.mp w.link
  obtain ⟨f,hf,hR⟩ := meet_iff.mp hm
  have hf' : f ∈ edges G (touched G O A) := mem_edges.mpr ⟨R,hr,hR⟩
  have hfe : e ≠ f := by
    rintro rfl
    exact free_avoids_roots h.outer.roots w.unpaired (Subset.refl A) hf'
  have hfb : b ≠ f := by
    rintro rfl
    exact free_avoids_roots h.outer.roots y.unpaired (Subset.refl A) hf'
  have hh := two_specified w.toTagged.two (mem_inter.mpr ⟨w.tag,w.toRaw.tagBlue⟩)
    (mem_inter.mpr ⟨hf,edges_mono touched_subset hf'⟩) hfe (mem_inter.mpr ⟨y.tag,y.toRaw.tagBlue⟩)
  exact (hh.resolve_right hfb).symm

/-- In a triangle with two edges incident at p, every endpoint of
the third edge is the other endpoint of one of those two edges. -/
theorem gate_fan {p x : V} (hj : G.IsNClique 3 J) (hg : g ∈ triangleEdges G J)
    (ha : a ∈ triangleEdges G J) (hs : s₀ ∈ triangleEdges G J)
    (hpg : p ∈ g) (hpa : p ∈ a) (hx : x ∈ s₀)
    (hga : g ≠ a) (hsg : s₀ ≠ g) (hsa : s₀ ≠ a) :
    x ≠ p ∧ (s(p,x) = g ∨ s(p,x) = a) := by
  obtain ⟨u,rfl⟩ := Sym2.mem_iff_exists.mp hpg
  obtain ⟨v,rfl⟩ := Sym2.mem_iff_exists.mp hpa
  have huv : u ≠ v := by rintro rfl; exact hga rfl
  obtain ⟨hpu,_,hu⟩ := mem_pair_edges.mp hg
  obtain ⟨hpv,_,hv⟩ := mem_pair_edges.mp ha
  have huv' := hj.isClique hu hv huv
  obtain ⟨z,_,_,hz⟩ := apex_of_edge hj hg
  rw [hz] at hv
  simp only [mem_insert,mem_singleton] at hv
  have : v = z := (hv.resolve_left hpv.ne.symm).resolve_left huv.symm
  subst z
  rw [hz,edges_of_three hpu hpv huv',mem_insert,mem_insert,mem_singleton] at hs
  rw [(hs.resolve_left hsg).resolve_left hsa] at hx
  rcases Sym2.mem_iff.mp hx with rfl|rfl
  · exact ⟨hpu.ne.symm,Or.inl rfl⟩
  · exact ⟨hpv.ne.symm,Or.inr rfl⟩

theorem charged_unique (h : Optimal G O A P) (w : Charge G O A P J W q g e t)
    (y : Charge G O A P L Y q a b d) : W = Y := by
  have hJ := w.toTagged.same_site h y.toTagged
  have hE := w.same_tag y h
  subst L b
  by_cases hga : g = a
  · subst a
    have hge : g ≠ e := by rintro rfl; exact w.gateRed w.toRaw.tagBlue
    exact eq_of_subset_of_card_le (subset_of_two_edges w.tri hge w.toRaw.gate_in w.toRaw.tag_in
      y.toRaw.gate_in y.toRaw.tag_in) (by rw [w.tri.card_eq,y.tri.card_eq])
  have hj := h.outer.pages.1 J w.page
  have he : e ∉ triangleEdges G J := fun hi => w.toRaw.tagNotPage (mem_edges.mpr ⟨J,w.page,hi⟩)
  obtain ⟨p,hpg,hpe⟩ := share_vertex w.tri w.toRaw.gate_in w.toRaw.tag_in
  obtain ⟨p',hpa,hpe'⟩ := share_vertex y.tri y.toRaw.gate_in y.toRaw.tag_in
  have hp := edge_vertex w.gate hpg
  have hpp := same_vertex hj he hpe hpe' hp (edge_vertex y.gate hpa)
  subst p'
  obtain ⟨F,hf⟩ := w.hasPage
  obtain ⟨R,hr,hm⟩ := position h.outer w.page
  obtain ⟨f,hfR,hfF⟩ := meet_iff.mp (w.toTagged.free_meets h hf hr hm)
  obtain ⟨s₀,hs,hj'⟩ := meet_iff.mp hm
  obtain ⟨x,hxf,hxs⟩ := share_vertex (h.outer.roots.1 _ hr) hfR hs
  have hso : s₀ ∈ edges G O := mem_edges.mpr ⟨R,hr,hs⟩
  obtain ⟨hxp,hgate⟩ := gate_fan hj w.gate y.gate hj' hpg hpa hxs hga
    (fun he => w.gateRed (he ▸ hso)) (fun he => y.gateRed (he ▸ hso))
  have hx := edge_vertex hj' hxs
  have hxe : x ∉ e := fun hn => hxp (same_vertex hj he hn hpe hx hp)
  have hq := h.pack.1 _ w.toTagged.owner
  obtain ⟨r,hr⟩ := card_pos.mp (by rw [redPart_single hq w.toTagged.two]; exact Nat.zero_lt_one :
    0 < (redPart G O q).card)
  obtain ⟨c,hce,hcr⟩ := share_vertex hq w.tag (mem_sdiff.mp hr).1
  have hrF : r ∈ redPart G O F := by rwa [hf.2.2.2.1]
  have hcf := edge_vertex (mem_sdiff.mp hrF).1 hcr
  have hxc : x ≠ c := by rintro rfl; contradiction
  have hxcF := clique_pair_mem hf.1 (edge_vertex hfF hxf) hcf hxc
  have hxcE : s(x,c) ≠ e := by rintro rfl; exact hxe (Sym2.mem_mk_left _ _)
  have hred : s(x,c) ∉ edges G O := by
    intro ho
    apply hxcE
    rcases hgate with hgate|hgate
    · have hg : s(p,x) ∈ triangleEdges G W := by rw [hgate]; exact w.toRaw.gate_in
      exact w.toRaw.on_root (clique_pair_mem w.tri (mem_pair_edges.mp hg).2.2
        (edge_vertex w.toRaw.tag_in hce) hxc) ho
    · have ha : s(p,x) ∈ triangleEdges G Y := by rw [hgate]; exact y.toRaw.gate_in
      exact y.toRaw.on_root (clique_pair_mem y.tri (mem_pair_edges.mp ha).2.2
        (edge_vertex y.toRaw.tag_in hce) hxc) ho
  have hxq := (mem_pair_edges.mp (free_red hf hxcF hred)).2.1
  have hpx := clique_pair_mem hj hp hx hxp.symm
  have hpx' := clique_pair_mem hq (edge_vertex w.tag hpe) hxq hxp.symm
  exact (disjoint_left.mp h.avoid (mem_edges.mpr ⟨J,w.page,hpx⟩)
    (mem_edges.mpr ⟨q,w.toTagged.owner,hpx'⟩)).elim

#print axioms charged_unique
end Tuza.Boundary
