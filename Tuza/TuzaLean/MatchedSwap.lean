import TuzaLean.Doubles
import TuzaLean.Regional
import TuzaLean.LinkStats

/-!
# Matching exchange with extra double contacts (D, §4)

Only keep the old links when inserting threats: the regional estimate
does not require a maximum source packing, and removing the other sources
cannot lose any previously counted paired root.
-/

noncomputable section
namespace Tuza
open Finset FaceStats Boundary
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {O A P B S Q : Finset (Finset V)}
  {R T W : Finset V} {τ : ℕ}

theorem RetainedDoubles.packed (d : RetainedDoubles G O A P B) : B ⊆ P :=
  d.subset.trans sdiff_subset

theorem RetainedDoubles.separate (d : RetainedDoubles G O A P B) (h : Optimal G O A P) :
    Disjoint (edges G (P.filter (TwoBlue G O))) (edges G B) :=
  (Disjoint.mono_left (edges_mono d.subset) (h.pack.cut (filter_subset _ _))).symm

theorem RetainedDoubles.baseline (d : RetainedDoubles G O A P B) (h : Optimal G O A P)
    (ht : CoverNumber G τ) : τ + A.card + u G O A P + B.card ≤ 3 * O.card :=
  h.outer.cover_doubles ht (h.pack.of_subset (filter_subset _ _))
    (Disjoint.mono_right (edges_mono (filter_subset _ _)) h.avoid)
    (fun _ hT => (mem_filter.mp hT).2) (h.pack.of_subset d.packed)
    (Disjoint.mono_right (edges_mono d.packed) h.avoid) (d.separate h)
    d.double d.fresh d.sep

theorem Optimal.double_bounds (h : Optimal G O A P) (ht : CoverNumber G τ) :
    τ + A.card + u G O A P ≤ 3 * O.card ∧
    τ + A.card + u G O A P + t G O P ≤ 3 * O.card + sigma G O A P := by
  obtain ⟨B,d⟩ := h.retain_doubles
  have hb := d.baseline h ht
  have hd := d.gain
  omega

private theorem stable_hit (h : Optimal G O A P) (hs : S ⊆ lightPages G O A P)
    (ht : T ∈ P) (hm : Meet G R T) :
    R ∈ touched G (turned G O S) (backs G O A S) ↔ R ∈ touched G O A := by
  rw [h.outer.flip_paired (hs.trans light_subset)]
  obtain ⟨i,hi,hf⟩ := meet_iff.mp hm
  have he := mem_edges.mpr ⟨T,ht,hf⟩
  have hn : R ∉ touched G O S := fun hr => disjoint_left.mp (h.light_avoids hs)
    (mem_edges.mpr ⟨_,hr,hi⟩) he
  have hn' : R ∉ S := fun hr => disjoint_left.mp h.avoid
    (mem_edges.mpr ⟨_,light_subset (hs hr),hi⟩) he
  simp only [mem_union,mem_sdiff,hn,hn',not_false_eq_true,and_true,or_false]

private theorem stable_contacts (h : Optimal G O A P) (hs : S ⊆ lightPages G O A P)
    (ht : T ∈ P) :
    touched G (turned G O S) {T} ∩ touched G (turned G O S) (backs G O A S) =
      touched G O {T} ∩ touched G O A := by
  rw [← paired_contacts,← paired_contacts]
  ext R
  rw [mem_touch_single,mem_touch_single]
  exact ⟨fun ⟨hr,hm⟩ => ⟨(stable_hit h hs ht hm).mp hr,hm⟩,
    fun ⟨hr,hm⟩ => ⟨(stable_hit h hs ht hm).mpr hr,hm⟩⟩

section Simultaneous

variable {ι : Type*} {W : ι → Finset V} {J : ι → ↥A} {g f e : ι → Sym2 V}
  {M : Finset ι}

private theorem pack_matched (h : Optimal G O A P)
    (th : ∀ i, Threat G O A P (J i).val (W i) (g i) (f i) (e i))
    (hm : Ryser.Pack J f e M) :
    Packing G (M.image W) := by
  constructor
  · intro T ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    exact (th i).tri
  intro T ht U hu hne a ha hat hau
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
  have hn : i ≠ j := fun he => hne (congrArg W he)
  have hd := (th i).disjoint h (th j) (fun hJ => hn (hm.1 hi hj (Subtype.ext hJ)))
    (fun hf => hn (hm.2.1 hi hj hf)) (fun he => hn (hm.2.2 hi hj he))
  exact disjoint_left.mp hd (mem_triangleEdges.mpr ⟨ha,hat⟩) (mem_triangleEdges.mpr ⟨ha,hau⟩)

private theorem matched_avoid (h : Optimal G O A P)
    (th : ∀ i, Threat G O A P (J i).val (W i) (g i) (f i) (e i))
    (hq : Q ⊆ P) (he : ∀ i, e i ∉ edges G Q) :
    Disjoint (edges G Q) (edges G (M.image W)) := by
  refine disjoint_left.mpr ?_
  intro i hi hi'
  obtain ⟨T,ht,ha⟩ := mem_edges.mp hi'
  obtain ⟨j,_,rfl⟩ := mem_image.mp ht
  have heq := (th j).on_residual h ha (edges_mono hq hi)
  exact he j (heq ▸ hi)

private theorem source_gain (h : Optimal G O A P)
    (th : ∀ i, Threat G O A P (J i).val (W i) (g i) (f i) (e i))
    (hm : Ryser.Pack J f e M)
    (hS : S = M.image (fun i => (J i).val)) (hs : S ⊆ lightPages G O A P) :
    u G O A P + M.card ≤
      (touched G (touched G (turned G O S) (backs G O A S))
        (links G O A P ∪ M.image W)).card := by
  let U := touched G (touched G O A) (P.filter (TwoBlue G O))
  have hd : Disjoint U S := by
    refine disjoint_left.mpr ?_
    intro R hr hs'
    exact (h.outer.blue _ (light_subset (hs hs'))).ne_root h.outer.roots
      (touched_subset (touched_subset hr))
  have hc : S.card = M.card := by
    rw [hS]
    exact card_image_of_injOn fun _ hi _ hj he => hm.1 hi hj (Subtype.ext he)
  change U.card + _ ≤ _
  rw [←hc,←card_union_of_disjoint hd]
  apply card_le_card
  intro R hr
  rcases mem_union.mp hr with hr|hr
  · obtain ⟨hr,T,ht,hmt⟩ := mem_touched_iff.mp hr
    have htl : T ∈ links G O A P :=
      mem_touched_iff.mpr ⟨ht,R,hr,hmt.symm⟩
    exact mem_touched_iff.mpr ⟨(stable_hit h hs (mem_filter.mp ht).1 hmt).mpr hr,T,
      mem_union_left _ htl,hmt⟩
  · have hR : R ∈ touched G (turned G O S) (backs G O A S) := by
      rw [h.outer.flip_paired (hs.trans light_subset)]
      exact mem_union_right _ hr
    rw [hS] at hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    exact mem_touched_iff.mpr ⟨hR,_,mem_union_right _ (mem_image_of_mem W hi),
      meet_iff.mpr ⟨_,(th i).gate,(th i).gate_in⟩⟩


/-- An edge on a doubled triangle is blue, so it cannot be the red base
of a matched threat. -/
private theorem doubles_miss (h : Optimal G O A P) (d : RetainedDoubles G O A P B)
    (th : ∀ i, Threat G O A P (J i).val (W i) (g i) (f i) (e i)) :
    ∀ i, e i ∉ edges G B := by
  intro i hi
  obtain ⟨T,ht,he⟩ := mem_edges.mp hi
  obtain ⟨hp,hn⟩ := mem_sdiff.mp (d.subset ht)
  have hb := (h.classification _ hp).resolve_left (fun h => hn (mem_filter.mpr ⟨hp,h⟩))
  exact (th i).red (three_blue_all (h.pack.1 _ hp) hb he)

/-- Match the remaining threats only on nonlink bases. After flipping,
the old links and selected doubles retain all their paired incidences,
and each matched page contributes a new incidence. -/
theorem RetainedDoubles.exchange (d : RetainedDoubles G O A P B) (h : Optimal G O A P)
    (ht : CoverNumber G τ)
    (th : ∀ i, Threat G O A P (J i).val (W i) (g i) (f i) (e i))
    (he : ∀ i, e i ∉ edges G (links G O A P))
    (hm : Ryser.Pack J f e M) :
    τ + A.card + u G O A P + M.card + B.card ≤ 3 * O.card := by
  let S := M.image (fun i => (J i).val)
  let L := links G O A P
  let K := M.image W
  have hl : L ⊆ P.filter (TwoBlue G O) := touched_subset
  have hp : L ⊆ P := hl.trans (filter_subset _ _)
  have hs : S ⊆ lightPages G O A P := by
    intro T ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    exact (th i).light_page
  have ha := hs.trans light_subset
  have h' := h.flip_light hs
  have hK : Packing G K := pack_matched h th hm
  have hQ := (h.pack.of_subset hp).union hK (matched_avoid h th hp he)
  have hback : Disjoint (edges G (backs G O A S)) (edges G (L ∪ K)) := by
    rw [edges_union,disjoint_union_right]
    refine ⟨Disjoint.mono_right (edges_mono hp) h'.avoid,disjoint_left.mpr ?_⟩
    intro a ha' hk
    obtain ⟨T,ht,he⟩ := mem_edges.mp hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact disjoint_left.mp ((th i).switched h ha (mem_image_of_mem _ hi)).2 ha' he
  have hblue : ∀ T ∈ L ∪ K, TwoBlue G (turned G O S) T := by
    intro T ht
    rcases mem_union.mp ht with hL|hK
    · have hT : T ∈ P.filter (TwoBlue G (turned G O S)) := by
        rw [h.sources_stable ha (h.light_avoids hs)]
        exact hl hL
      exact (mem_filter.mp hT).2
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hK
    exact ((th i).switched h ha (mem_image_of_mem _ hi)).1
  have hdis : Disjoint (edges G (L ∪ K)) (edges G B) := by
    rw [edges_union,disjoint_union_left]
    exact ⟨Disjoint.mono_left (edges_mono hl) (d.separate h),
      (matched_avoid h th d.packed (doubles_miss h d th)).symm⟩
  have hg := source_gain h th hm (S := S) rfl hs
  obtain ⟨hO,hA⟩ := h.outer.flip_card ha
  rw [← hO, ← hA]
  refine le_trans (b := τ + (backs G O A S).card +
    (touched G (touched G (turned G O S) (backs G O A S)) (L ∪ K)).card + B.card) ?_
    (h'.outer.cover_doubles ht hQ hback hblue (h.pack.of_subset d.packed)
      (Disjoint.mono_right (edges_mono d.packed) h'.avoid) hdis ?_ ?_ ?_)
  · rw [Nat.add_assoc (τ + _)]
    exact Nat.add_le_add_right (Nat.add_le_add_left hg _) _
  · intro T ht
    rw [stable_contacts h hs (d.packed ht)]
    exact d.double _ ht
  · intro R hr T ht U hu hrt hru
    have hr' := (stable_hit h hs (d.packed hu) hru).mp hr
    rcases mem_union.mp ht with htl|htk
    · exact d.fresh _ hr' _ (hl htl) _ hu hrt hru
    obtain ⟨i,_,rfl⟩ := mem_image.mp htk
    obtain ⟨a,har,haw⟩ := meet_iff.mp hrt
    have heq := (th i).on_root haw (mem_edges.mpr ⟨_,touched_subset hr',har⟩)
    exact free_avoids_roots h.outer.roots (th i).freeRoot (Subset.rfl : A ⊆ A)
      (mem_edges.mpr ⟨_,hr',heq ▸ har⟩)
  · intro R hr T ht U hu hrt hru
    exact d.sep _ ((stable_hit h hs (d.packed hu) hru).mp hr) _ ht _ hu hrt hru

end Simultaneous
end Tuza
