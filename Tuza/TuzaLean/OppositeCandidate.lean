import TuzaLean.BoundaryUnique
import TuzaLean.Retained

/-!
# The face opposite a boundary charge

Label the spine uv and the old gate ux. The alternate triangle vxz
misses the charged triangle. A collision of its root side vz with the
free page would force the source to join {v,z} to {u,x}: take the end
of vz on the common base and the end of ux on the tag. Each of the four
possible joins is forbidden. This argument needs no choice of an
orientation of the free page or of the tag.
-/

noncomputable section
namespace Tuza.Boundary
open Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {O A P : Finset (Finset V)}
  {R J W F q Y : Finset V} {g e t : Sym2 V} {u v x z : V}

private theorem exact_face (h : G.IsNClique 3 {u,v,x}) (huv : u ≠ v) (hux : u ≠ x)
    (hvx : v ≠ x) : triangleEdges G {u,v,x} = {s(u,v),s(u,x),s(v,x)} := by
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset (clique_pair_mem h (by simp) (by simp) huv)
      (insert_subset (clique_pair_mem h (by simp) (by simp) hux)
        (singleton_subset_iff.mpr (clique_pair_mem h (by simp) (by simp) hvx)))
  rw [triangleEdges_card_eq_three h]
  simp [card_insert_of_not_mem, Sym2.eq_iff,huv,hux,hvx]

private theorem orient (w : Tagged G O A P J W q g e t)
    (h : Optimal G O A P) (hr : R ∈ O) (hm : Meet G R J) :
    ∃ u v x z : V, u ≠ v ∧ u ≠ x ∧ u ≠ z ∧ v ≠ x ∧ v ≠ z ∧ x ≠ z ∧
      J = {u,v,x} ∧ R = {u,v,z} ∧ g = s(u,x) := by
  obtain ⟨i,hi,hj⟩ := meet_iff.mp hm
  revert hi hj
  refine Sym2.inductionOn i (fun u v hi hj => ?_)
  have huv := (mem_pair_edges.mp hi).1.ne
  have hJ := h.outer.pages.1 _ w.page
  obtain ⟨x,hxu,hxv,hx⟩ := apex_of_edge hJ hj
  obtain ⟨z,hzu,hzv,hz⟩ := apex_of_edge (h.outer.roots.1 _ hr) hi
  have hxz : x ≠ z := by
    rintro rfl
    exact (h.outer.blue _ w.page).ne_root h.outer.roots ((hz.trans hx.symm) ▸ hr)
  have hg := w.gate
  rw [hx] at hg hJ
  rw [exact_face hJ huv hxu.symm hxv.symm,mem_insert,mem_insert,mem_singleton] at hg
  rcases hg with hg|hg|hg
  · exact (w.gateRed (hg.symm ▸ mem_edges.mpr ⟨R,hr,hi⟩)).elim
  · exact ⟨u,v,x,z,huv,hxu.symm,hzu.symm,hxv.symm,hzv.symm,hxz,hx,hz,hg⟩
  · exact ⟨v,u,x,z,huv.symm,hxv.symm,hzv.symm,hxu.symm,hzu.symm,hxz,
      hx.trans (insert_comm _ _ _),hz.trans (insert_comm _ _ _),hg⟩

private theorem no_cross (w : Tagged G O A P J W q g e t)
    (h : Optimal G O A P) (hf : FreePage G O A P q F)
    (hr : R ∈ O) (hm : Meet G R J) (hJ : J = {u,v,x}) (hR : R = {u,v,z}) (hg : g = s(u,x))
    (huv : u ≠ v) (huz : u ≠ z) (hvx : v ≠ x) (hxz : x ≠ z)
    (hcp : s(x,z) ∉ edges G P) : s(v,z) ∉ triangleEdges G F := by
  intro hF
  obtain ⟨a,ha⟩ := card_eq_one.mp (redPart_single hf.1 hf.2.2.1)
  have haF : a ∈ redPart G O F := by rw [ha]; exact mem_singleton_self _
  have haq : a ∈ redPart G O q := by rw [← hf.2.2.2.1]; exact haF
  obtain ⟨i,hi,hb⟩ := share_vertex hf.1 hF (mem_sdiff.mp haF).1
  obtain ⟨j,hj,he⟩ := share_vertex w.tri w.toRaw.gate_in w.toRaw.tag_in
  have hq := h.pack.1 _ w.owner
  have hiq := edge_vertex (mem_sdiff.mp haq).1 hb
  have hjq := edge_vertex w.tag he
  have hxA : ∀ m ∈ triangleEdges G J, m ∉ triangleEdges G q :=
    fun _ hm hq => disjoint_left.mp h.avoid (mem_edges.mpr ⟨_,w.page,hm⟩)
      (mem_edges.mpr ⟨_,w.owner,hq⟩)
  have hxR : ∀ m ∈ triangleEdges G R, m ∉ triangleEdges G q :=
    fun _ hm' hq => disjoint_left.mp w.untouched.2
      (mem_edges.mpr ⟨_,mem_touch_single.mpr ⟨hr,hm⟩,hm'⟩)
      (mem_edges.mpr ⟨_,w.source,hq⟩)
  rw [hg] at hj
  rcases Sym2.mem_iff.mp hi with rfl|rfl <;> rcases Sym2.mem_iff.mp hj with rfl|rfl
  · exact hxA _ (clique_pair_mem (h.outer.pages.1 _ w.page) (by simp [hJ])
      (by simp [hJ]) huv) (clique_pair_mem hq hjq hiq huv)
  · exact hxA _ (clique_pair_mem (h.outer.pages.1 _ w.page) (by simp [hJ])
      (by simp [hJ]) hvx) (clique_pair_mem hq hiq hjq hvx)
  · exact hxR _ (clique_pair_mem (h.outer.roots.1 _ hr) (by simp [hR])
      (by simp [hR]) huz) (clique_pair_mem hq hjq hiq huz)
  · exact hcp (mem_edges.mpr ⟨_,w.owner,clique_pair_mem hq hjq hiq hxz⟩)


theorem Tagged.opposite_candidate (w : Tagged G O A P J W q g e t)
    (h : Optimal G O A P) (hf : FreePage G O A P q F) (hr : R ∈ O) (hm : Meet G R J)
    (hl : J ∈ lightPages G O A P) (hy : G.IsNClique 3 Y)
    (hd : Disjoint (triangleEdges G Y) (retained G O A P))
    (hj : Meet G J Y) (hR : Meet G R Y) :
    ∃ T a b c, G.IsNClique 3 T ∧ triangleEdges G T = {a,b,c} ∧
      a ∈ triangleEdges G J ∧ a ∉ edges G O ∧ b ∈ triangleEdges G R ∧ b ∉ edges G A ∧
      c ∈ triangleEdges G Y ∧ c ∉ triangleEdges G J ∧
      Disjoint (triangleEdges G T) (triangleEdges G W) ∧
      (c ∉ edges G P → Disjoint (triangleEdges G T) (triangleEdges G F)) := by
  obtain ⟨u,v,x,z,huv,hux,huz,hvx,hvz,hxz,hje,hre,hg⟩ := orient w h hr hm
  have j := h.outer.pages.1 _ w.page
  have r := h.outer.roots.1 _ hr
  have hs := clique_pair_mem j (by simp [hje]) (by simp [hje]) huv
  have hs' := clique_pair_mem r (by simp [hre]) (by simp [hre]) huv
  have ha := clique_pair_mem j (by simp [hje]) (by simp [hje]) hvx
  have hb := clique_pair_mem r (by simp [hre]) (by simp [hre]) hvz
  have hsa : s(u,v) ∈ edges G A := mem_edges.mpr ⟨_,w.page,hs⟩
  have hso : s(u,v) ∈ edges G O := mem_edges.mpr ⟨_,hr,hs'⟩
  have hno : s(u,v) ∉ triangleEdges G Y := fun he =>
    disjoint_left.mp hd he (mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hsa,hso⟩)))
  have hc : s(x,z) ∈ triangleEdges G Y := by
    rw [hje] at hj
    rw [hre] at hR
    exact (two_pages hxz hy hj hR).resolve_left hno
  have hT : G.IsNClique 3 {v,x,z} := SimpleGraph.is3Clique_iff.mpr
    ⟨v,x,z,(mem_pair_edges.mp ha).1,(mem_pair_edges.mp hb).1,(mem_pair_edges.mp hc).1,rfl⟩
  have hshape := exact_face hT hvx hvz hxz
  have ho : s(v,x) ∉ edges G O := by
    intro he
    have heq := card_le_one.mp (h.outer.blue _ w.page).le _
      (mem_inter.mpr ⟨ha,he⟩) _ (mem_inter.mpr ⟨hs,hso⟩)
    simp [Sym2.eq_iff,huv.symm,hux.symm] at heq
  have hA : s(v,z) ∉ edges G A := by
    intro he
    have hlight : OneBlue G (A ∪ P) R := (mem_filter.mp hl).2 _ hr hm
    have heq := card_le_one.mp hlight.le _ (mem_inter.mpr ⟨hb,edges_mono subset_union_left he⟩)
      _ (mem_inter.mpr ⟨hs',edges_mono subset_union_left hsa⟩)
    simp [Sym2.eq_iff,huv.symm,huz.symm] at heq
  have hcJ : s(x,z) ∉ triangleEdges G J := by
    intro hx
    have hz := (mem_pair_edges.mp hx).2.2
    simp [hje,huz.symm,hvz.symm,hxz.symm] at hz
  refine ⟨{v,x,z},s(v,x),s(v,z),s(x,z),hT,hshape,ha,ho,hb,hA,hc,hcJ,?_,?_⟩
  · have hmiss : Disjoint (triangleEdges G R) (triangleEdges G W) := by
      refine disjoint_left.mpr ?_
      intro i hi hw
      have heq := w.toRaw.on_root hw (mem_edges.mpr ⟨_,hr,hi⟩)
      exact free_avoids_roots h.outer.roots w.unpaired (Subset.rfl : A ⊆ A)
        (mem_edges.mpr ⟨R,mem_touched_iff.mpr ⟨hr,J,w.page,hm⟩,heq ▸ hi⟩)
    refine disjoint_left.mpr ?_
    intro i hi hw
    rw [hshape,mem_insert,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · have heq := w.toRaw.on_page hw (mem_edges.mpr ⟨J,w.page,ha⟩)
      rw [hg] at heq
      simp [Sym2.eq_iff,huv.symm,hvx] at heq
    · exact disjoint_left.mp hmiss hb hw
    · have hu : u ∈ W := edge_vertex w.toRaw.gate_in (by simp [hg,Sym2.mem_iff])
      have hz := (mem_pair_edges.mp hw).2.2
      exact disjoint_left.mp hmiss (clique_pair_mem r (by simp [hre]) (by simp [hre]) huz)
        (clique_pair_mem w.tri hu hz huz)
  · intro hcp
    have hnb := no_cross w h hf hr hm hje hre hg huv huz hvx hxz hcp
    refine disjoint_left.mpr ?_
    intro i hi hF
    rw [hshape,mem_insert,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact disjoint_left.mp hf.2.1 (mem_edges.mpr ⟨_,w.page,ha⟩) hF
    · exact hnb hF
    obtain ⟨i,hi,hiF⟩ := meet_iff.mp (w.free_meets h hf hr hm)
    obtain ⟨p,hpi,hps⟩ := share_vertex r hi hs'
    have hpf := edge_vertex hiF hpi
    have hxf := (mem_pair_edges.mp hF).2.1
    have hpx : p ≠ x := by
      rcases Sym2.mem_iff.mp hps with rfl|rfl
      · exact hux
      · exact hvx
    exact disjoint_left.mp hf.2.1
      (mem_edges.mpr ⟨_,w.page,clique_pair_mem j (edge_vertex hs hps) (by simp [hje]) hpx⟩)
      (clique_pair_mem hf.1 hpf hxf hpx)

#print axioms Tagged.opposite_candidate
end Tuza.Boundary
