import TuzaLean.Centres
import TuzaLean.Optimal

/-!
# Simultaneous position switches

An outer page and the root containing its spine may exchange roles.
The operation is simultaneous on an arbitrary subfamily. If the
removed roots avoid the residual packing, optimality is preserved.
-/

noncomputable section
namespace Tuza
open Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {O A S P : Finset (Finset V)}
  {R J T U : Finset V} {e : Sym2 V}

def turned (G : SimpleGraph V) (O S : Finset (Finset V)) :=
  (O \ touched G O S) ∪ S

def backs (G : SimpleGraph V) (O A S : Finset (Finset V)) :=
  (A \ S) ∪ touched G O S

theorem Packing.unique_edge (h : Packing G O) (ht : T ∈ O) (hu : U ∈ O)
    (he : e ∈ triangleEdges G T) (hf : e ∈ triangleEdges G U) : T = U := by
  by_contra hn
  exact disjoint_left.mp (h.edges_disjoint ht hu hn) he hf

theorem Packing.cut (h : Packing G O) (hs : S ⊆ O) : Disjoint (edges G (O \ S)) (edges G S) := by
  apply disjoint_left.mpr
  intro e he hf
  obtain ⟨T,ht,he⟩ := mem_edges.mp he
  obtain ⟨U,hu,hf⟩ := mem_edges.mp hf
  have := mem_sdiff.mp ht
  exact this.2 ((h.unique_edge this.1 (hs hu) he hf).symm ▸ hu)

theorem Outer.part (h : Outer G O A) (hs : S ⊆ A) : Outer G O S :=
  ⟨h.roots,h.max,h.pages.of_subset hs, fun _ ht => h.blue _ (hs ht)⟩

theorem Outer.positions_avoid (h : Outer G O A) (hs : S ⊆ A) :
    Disjoint (edges G (A \ S)) (edges G (touched G O S)) := by
  apply Packing.disjoint_of_nonmeeting
  intro J hj R hr hm
  obtain ⟨ha,hn⟩ := mem_sdiff.mp hj
  obtain ⟨ho,U,hu,hmu⟩ := mem_touched_iff.mp hr
  exact hn ((h.page_unique ho ha (hs hu) hm.symm hmu).symm ▸ hu)

theorem roots_avoid_switch :
    Disjoint (edges G (O \ touched G O S)) (edges G S) := by
  apply Packing.disjoint_of_nonmeeting
  intro R hr J hj hm
  obtain ⟨ho,hn⟩ := mem_sdiff.mp hr
  exact hn (mem_touched_iff.mpr ⟨ho,J,hj,hm⟩)

theorem Outer.flip_card (h : Outer G O A) (hs : S ⊆ A) :
    (turned G O S).card = O.card ∧ (backs G O A S).card = A.card := by
  have he := (h.part hs).card_paired
  have hsub : touched G O S ⊆ O := touched_subset
  constructor
  · unfold turned
    rw [card_union_of_disjoint ((h.roots.of_subset sdiff_subset).disjoint_of_edges
      roots_avoid_switch), ← he,card_sdiff_add_card_eq_card hsub]
  · unfold backs
    rw [card_union_of_disjoint ((h.pages.of_subset sdiff_subset).disjoint_of_edges
      (h.positions_avoid hs)),he,card_sdiff_add_card_eq_card hs]

theorem Outer.spine_turned (h : Outer G O A) (hs : S ⊆ A) (hj : J ∈ A)
    (he : e ∈ triangleEdges G J) (ho : e ∈ edges G O) : e ∈ edges G (turned G O S) := by
  rw [turned,edges_union]
  by_cases hjs : J ∈ S
  · exact mem_union_right _ (mem_edges.mpr ⟨J,hjs,he⟩)
  obtain ⟨R,hr,her⟩ := mem_edges.mp ho
  have hn : R ∉ touched G O S := fun ht =>
    disjoint_left.mp (h.positions_avoid hs)
      (mem_edges.mpr ⟨J,mem_sdiff.mpr ⟨hj,hjs⟩,he⟩) (mem_edges.mpr ⟨R,ht,her⟩)
  exact mem_union_left _ (mem_edges.mpr ⟨R,mem_sdiff.mpr ⟨hr,hn⟩,her⟩)

theorem Outer.flip (h : Outer G O A) (hs : S ⊆ A) :
    Outer G (turned G O S) (backs G O A S) := by
  refine ⟨(h.roots.of_subset sdiff_subset).union (h.pages.of_subset hs) roots_avoid_switch,
    fun T ht => (h.flip_card hs).1.symm ▸ h.max T ht,
    (h.pages.of_subset sdiff_subset).union (h.roots.of_subset touched_subset)
      (h.positions_avoid hs),?_⟩
  intro T ht
  rcases mem_union.mp ht with ht|ht
  · obtain ⟨ha,hn⟩ := mem_sdiff.mp ht
    have heq : triangleEdges G T ∩ edges G (turned G O S) =
        triangleEdges G T ∩ edges G O := by
      ext e
      constructor
      · intro he
        obtain ⟨hT,hb⟩ := mem_inter.mp he
        rw [turned,edges_union] at hb
        rcases mem_union.mp hb with hret|hnew
        · exact mem_inter.mpr ⟨hT,edges_mono sdiff_subset hret⟩
        obtain ⟨U,hu,he'⟩ := mem_edges.mp hnew
        exact False.elim (hn ((h.pages.unique_edge ha (hs hu) hT he').symm ▸ hu))
      intro he
      obtain ⟨hT,hb⟩ := mem_inter.mp he
      exact mem_inter.mpr ⟨hT,h.spine_turned hs ha hT hb⟩
    unfold OneBlue
    rw [heq]
    exact h.blue _ ha
  obtain ⟨ho,J,hj,hm⟩ := mem_touched_iff.mp ht
  obtain ⟨g,hg,hg'⟩ := meet_iff.mp hm
  have hge : g ∈ edges G O := mem_edges.mpr ⟨T,ho,hg⟩
  apply card_eq_one.mpr
  refine ⟨g,eq_singleton_iff_unique_mem.mpr ⟨mem_inter.mpr ⟨hg,
    h.spine_turned hs (hs hj) hg' hge⟩,?_⟩⟩
  intro e he
  obtain ⟨hT,hb⟩ := mem_inter.mp he
  rw [turned,edges_union] at hb
  rcases mem_union.mp hb with hret|hnew
  · obtain ⟨U,hu,he'⟩ := mem_edges.mp hret
    obtain ⟨hU,hn⟩ := mem_sdiff.mp hu
    exact False.elim (hn ((h.roots.unique_edge ho hU hT he') ▸ ht))
  obtain ⟨U,hu,he'⟩ := mem_edges.mp hnew
  have heq := h.page_unique ho (hs hu) (hs hj) (meet_iff.mpr ⟨e,hT,he'⟩) hm
  subst U
  exact card_le_one.mp (h.blue _ (hs hj)).le _
    (mem_inter.mpr ⟨he',mem_edges.mpr ⟨T,ho,hT⟩⟩) _ (mem_inter.mpr ⟨hg',hge⟩)


theorem touched_mono_right (hs : S ⊆ A) : touched G O S ⊆ touched G O A := by
  intro R h
  obtain ⟨hr,T,ht,hm⟩ := mem_touched_iff.mp h
  exact mem_touched_iff.mpr ⟨hr,T,hs ht,hm⟩

theorem Outer.flip_paired (h : Outer G O A) (hs : S ⊆ A) :
    touched G (turned G O S) (backs G O A S) = (touched G O A \ touched G O S) ∪ S := by
  ext R
  rw [mem_touched_iff]
  constructor
  · rintro ⟨hr,J,hj,hm⟩
    rcases mem_union.mp hr with hr|hr
    · obtain ⟨ho,hn⟩ := mem_sdiff.mp hr
      rcases mem_union.mp hj with hj|hj
      · exact mem_union_left _ (mem_sdiff.mpr
          ⟨mem_touched_iff.mpr ⟨ho,J,(mem_sdiff.mp hj).1,hm⟩,hn⟩)
      · have hne : R ≠ J := fun he => hn (he.symm ▸ hj)
        exact False.elim (hm (h.roots.edges_disjoint ho (touched_subset hj) hne))
    · exact mem_union_right _ hr
  intro hr
  rcases mem_union.mp hr with hr|hr
  · obtain ⟨hA,hn⟩ := mem_sdiff.mp hr
    obtain ⟨ho,J,hj,hm⟩ := mem_touched_iff.mp hA
    have hjs : J ∉ S := fun ht => hn (mem_touched_iff.mpr ⟨ho,J,ht,hm⟩)
    exact ⟨mem_union_left _ (mem_sdiff.mpr ⟨ho,hn⟩),J,
      mem_union_left _ (mem_sdiff.mpr ⟨hj,hjs⟩),hm⟩
  obtain ⟨J,hj⟩ := card_pos.mp (show 0 < (touched G O {R}).card by
      rw [h.roots_of_page (hs hr)]; exact Nat.one_pos)
  obtain ⟨ho,hm⟩ := mem_touch_single.mp hj
  exact ⟨mem_union_right _ hr,J,mem_union_right _
    (mem_touched_iff.mpr ⟨ho,R,hr,hm⟩),hm.symm⟩

theorem Outer.flip_unpaired (h : Outer G O A) (hs : S ⊆ A) :
    turned G O S \ touched G (turned G O S) (backs G O A S) = O \ touched G O A := by
  rw [h.flip_paired hs]
  ext R
  simp only [turned, mem_sdiff,mem_union]
  have hp : R ∈ touched G O S → R ∈ touched G O A := fun hr => touched_mono_right hs hr
  have hn : R ∈ S → R ∉ O := fun hr => (h.blue _ (hs hr)).ne_root h.roots
  tauto

theorem flip_stable {D : Finset (Sym2 V)}
    (ha : Disjoint D (edges G S)) (hb : Disjoint D (edges G (touched G O S))) :
    D ∩ edges G (turned G O S) = D ∩ edges G O := by
  rw [turned,edges_union]
  ext e
  constructor
  · intro h
    obtain ⟨hd,hb⟩ := mem_inter.mp h
    exact mem_inter.mpr ⟨hd,edges_mono sdiff_subset
      ((mem_union.mp hb).resolve_right (disjoint_left.mp ha hd))⟩
  intro h
  obtain ⟨hd,he⟩ := mem_inter.mp h
  obtain ⟨R,hr,hg⟩ := mem_edges.mp he
  have hn : R ∉ touched G O S :=
    fun ht => disjoint_left.mp hb hd (mem_edges.mpr ⟨R,ht,hg⟩)
  exact mem_inter.mpr ⟨hd,mem_union_left _ (mem_edges.mpr ⟨R,mem_sdiff.mpr ⟨hr,hn⟩,hg⟩)⟩

theorem Optimal.back_avoids (h : Optimal G O A P)
    (hd : Disjoint (edges G (touched G O S)) (edges G P)) :
    Disjoint (edges G (backs G O A S)) (edges G P) := by
  rw [backs,edges_union,disjoint_union_left]
  exact ⟨Disjoint.mono_left (edges_mono sdiff_subset) h.avoid,hd⟩

theorem Optimal.sources_stable (h : Optimal G O A P) (hs : S ⊆ A)
    (hd : Disjoint (edges G (touched G O S)) (edges G P)) :
    P.filter (TwoBlue G (turned G O S)) = P.filter (TwoBlue G O) := by
  apply filter_congr
  intro T ht
  have ha := (Packing.avoids_member (Disjoint.mono_left (edges_mono hs) h.avoid) ht).symm
  have hb := (Packing.avoids_member hd ht).symm
  unfold TwoBlue
  rw [flip_stable ha hb]

theorem Optimal.flip (h : Optimal G O A P) (hs : S ⊆ A)
    (hd : Disjoint (edges G (touched G O S)) (edges G P)) :
    Optimal G (turned G O S) (backs G O A S) P :=
  h.rebuild (h.outer.flip hs) (h.outer.flip_card hs).2 h.pack
    (h.back_avoids hd) (congrArg card (h.sources_stable hs hd)) rfl

def lightPages (G : SimpleGraph V) (O A P : Finset (Finset V)) :=
  A.filter (fun J => ∀ R ∈ O, Meet G R J → OneBlue G (A ∪ P) R)

theorem light_subset : lightPages G O A P ⊆ A := filter_subset _ _

theorem Optimal.light_avoids (h : Optimal G O A P) (hs : S ⊆ lightPages G O A P) :
    Disjoint (edges G (touched G O S)) (edges G P) := by
  refine disjoint_left.mpr ?_
  intro e he hp
  obtain ⟨R,hr,he⟩ := mem_edges.mp he
  obtain ⟨ho,J,hj,hm⟩ := mem_touched_iff.mp hr
  obtain ⟨ha,hlight⟩ := mem_filter.mp (hs hj)
  obtain ⟨g,hg,hg'⟩ := meet_iff.mp hm
  have hga := mem_edges.mpr (show ∃ J ∈ A, g ∈ triangleEdges G J from ⟨J,ha,hg'⟩)
  have heq := card_le_one.mp (hlight _ ho hm).le _
    (mem_inter.mpr ⟨he,edges_mono subset_union_right hp⟩) _
    (mem_inter.mpr ⟨hg,edges_mono subset_union_left hga⟩)
  exact disjoint_left.mp h.avoid hga (heq ▸ hp)

theorem Optimal.flip_light (h : Optimal G O A P) (hs : S ⊆ lightPages G O A P) :
    Optimal G (turned G O S) (backs G O A S) P :=
  h.flip (hs.trans light_subset) (h.light_avoids hs)

theorem Outer.count_light (h : Outer G O A) (P : Finset (Finset V)) :
    (lightPages G O A P).card = ((touched G O A).filter (OneBlue G (A ∪ P))).card := by
  rw [← (h.part (light_subset (G := G) (O := O) (A := A) (P := P))).card_paired]
  apply congrArg card
  ext R
  rw [mem_touched_iff,mem_filter,mem_touched_iff]
  constructor
  · rintro ⟨hr,J,hj,hm⟩
    obtain ⟨ha,hl⟩ := mem_filter.mp hj
    exact ⟨⟨hr,J,ha,hm⟩,hl _ hr hm⟩
  · rintro ⟨⟨hr,J,hj,hm⟩,hl⟩
    refine ⟨hr,J,mem_filter.mpr ⟨hj,?_⟩,hm⟩
    intro U hu hum
    have he := (h.blue _ hj).unique h.roots hu hr hum hm
    exact he.symm ▸ hl

theorem flip_preexisting {Q : Finset (Finset V)}
    (hs : S ⊆ A) (ha : Disjoint (edges G A) (edges G Q))
    (hd : Disjoint (edges G (touched G O S)) (edges G Q))
    (hq : ∀ T ∈ Q, TwoBlue G O T) :
    Disjoint (edges G (backs G O A S)) (edges G Q) ∧
      ∀ T ∈ Q, TwoBlue G (turned G O S) T := by
  constructor
  · rw [backs,edges_union,disjoint_union_left]
    exact ⟨Disjoint.mono_left (edges_mono sdiff_subset) ha,hd⟩
  intro T ht
  have hx := (Packing.avoids_member (Disjoint.mono_left (edges_mono hs) ha) ht).symm
  have hy := (Packing.avoids_member hd ht).symm
  unfold TwoBlue
  rw [flip_stable hx hy]
  exact hq _ ht

end Tuza

