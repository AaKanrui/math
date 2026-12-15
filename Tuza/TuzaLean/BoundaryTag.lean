import TuzaLean.BoundaryRaw

/-!
# Which source pays for a boundary triangle?

A flip at an untouched position preserves the one-red packing. Thus its
boundary tag must be occupied. Replacing this source by any free page
shows that every such page must meet the root of the position.
-/

noncomputable section
namespace Tuza.Boundary
open Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}
  {O A P Q S : Finset (Finset V)} {R J W q F L Y : Finset V} {g e t a b d : Sym2 V}

theorem paired_eq (ho : Outer G O A) (hj : J ∈ A) (hr : R ∈ O) (hm : Meet G R J) :
    touched G O {J} = {R} := by
  have ht := mem_touch_single.mpr ⟨hr,hm⟩
  exact eq_singleton_iff_unique_mem.mpr ⟨ht,
    fun _ hu => card_le_one.mp (ho.roots_of_page hj).le _ hu _ ht⟩

theorem position (ho : Outer G O A) (hj : J ∈ A) :
    ∃ R ∈ O, Meet G R J := by
  obtain ⟨R,hr⟩ := card_pos.mp (show 0 < (touched G O {J}).card by
    rw [ho.roots_of_page hj]; exact Nat.zero_lt_one)
  exact ⟨R,mem_touch_single.mp hr⟩

/-- A boundary triangle at an untouched position with a free-page source. -/
structure Tagged (G : SimpleGraph V) (O A P : Finset (Finset V))
    (J W q : Finset V) (g e t : Sym2 V) : Prop extends Raw G O A P J W g e t where
  untouched : Untouched G O A P J
  source : q ∈ P.filter (TwoBlue G O)
  tag : e ∈ triangleEdges G q
  hasPage : ∃ F, FreePage G O A P q F

theorem Raw.tagged (w : Raw G O A P J W g e t) (h : Optimal G O A P)
    (hu : Untouched G O A P J)
    (hf : ∀ q ∈ P.filter (TwoBlue G O), e ∈ triangleEdges G q → ∃ F, FreePage G O A P q F) :
    ∃ q, Tagged G O A P J W q g e t := by
  obtain ⟨q,hq,he⟩ := mem_edges.mp (w.occupied h hu)
  exact ⟨q,w,hu,hq,he,hf _ hq he⟩

theorem free_red (hf : FreePage G O A P q F) {i : Sym2 V}
    (hi : i ∈ triangleEdges G F) (hr : i ∉ edges G O) : i ∈ triangleEdges G q := by
  have hh : i ∈ redPart G O F := mem_sdiff.mpr ⟨hi,hr⟩
  rw [hf.2.2.2.1] at hh
  exact (mem_sdiff.mp hh).1

theorem free_misses (hp : Packing G P) (hq : q ∈ P) (hf : FreePage G O A P q F) :
    Disjoint (edges G (P.erase q)) (triangleEdges G F) := by
  refine disjoint_left.mpr ?_
  intro i hi hF
  have hi' := edges_mono (erase_subset _ _) hi
  by_cases hO : i ∈ edges G O
  · exact disjoint_left.mp hf.2.2.2.2 (mem_inter.mpr ⟨hF,hO⟩) hi'
  obtain ⟨L,hL,hL'⟩ := mem_edges.mp hi
  obtain ⟨hn,hm⟩ := mem_erase.mp hL
  exact hn (hp.unique_edge hm hq hL' (free_red hf hF hO))

theorem sub_erase (hs : Q ⊆ P) : Q.erase q ⊆ P.erase q := by
  intro T ht
  obtain ⟨hn,hh⟩ := mem_erase.mp ht
  exact mem_erase.mpr ⟨hn,hs hh⟩

namespace Tagged
variable (w : Tagged G O A P J W q g e t)
include w

theorem owner : q ∈ P := (mem_filter.mp w.source).1
theorem two : TwoBlue G O q := (mem_filter.mp w.source).2
theorem selected : e ∈ edges G P := mem_edges.mpr ⟨q,w.owner,w.tag⟩

theorem misses_rest (h : Optimal G O A P) :
    Disjoint (edges G (P.erase q)) (triangleEdges G W) := by
  apply w.toRaw.misses h (erase_subset _ _)
  intro he
  obtain ⟨L,hL,hl⟩ := mem_edges.mp he
  obtain ⟨hn,hL⟩ := mem_erase.mp hL
  exact hn (h.pack.unique_edge hL w.owner hl w.tag)

theorem misses_free (hf : FreePage G O A P q F) :
    Disjoint (triangleEdges G W) (triangleEdges G F) := by
  refine disjoint_left.mpr ?_
  intro i hi hF
  rw [w.shape] at hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · exact disjoint_left.mp hf.2.1 w.toRaw.outerGate hF
  · exact disjoint_left.mp hf.2.2.2.2 (mem_inter.mpr ⟨hF,w.toRaw.tagBlue⟩) w.selected
  · exact w.extP (mem_edges.mpr ⟨q,w.owner,free_red hf hF w.extO⟩)

theorem free_meets (h : Optimal G O A P) (hf : FreePage G O A P q F)
    (hr : R ∈ O) (hm : Meet G R J) : Meet G R F := by
  intro hd
  have hs := singleton_subset_iff.mpr w.page
  have hQ := ((sources h).flip hs w.untouched.2).sub (erase_subset q _)
  have hF := (Sources.single hf.1 hf.2.2.1 hf.2.1).flip hs
    (by rw [paired_eq h.outer w.page hr hm,edges_singleton,edges_singleton]; exact hd)
  have hx := w.toRaw.switched h.outer hs (mem_singleton_self _)
  have hsub := edges_mono (G := G) (sub_erase (q := q) (filter_subset (TwoBlue G O) P))
  exact no_pair h (h.outer.flip hs) (h.outer.flip_card hs).2 w.source hQ
    w.tri hx.1 hx.2 ((w.misses_rest h).mono_left hsub)
    hf.1 (hF.two _ (mem_singleton_self _)) (Packing.avoids_member hF.avoid (mem_singleton_self _))
    ((free_misses h.pack w.owner hf).mono_left hsub) (w.misses_free hf)

theorem same_site (h : Optimal G O A P) (y : Tagged G O A P L Y q a b d) : J = L := by
  obtain ⟨F,hf⟩ := w.hasPage
  obtain ⟨R,hr,hm⟩ := position h.outer w.page
  obtain ⟨T,ht,hn⟩ := position h.outer y.page
  have hp : R ∈ touched G O A := mem_touched_iff.mpr ⟨hr,J,w.page,hm⟩
  have hl := (h.outer.link_card hf.1 hf.2.2.1 hf.2.1 hp (w.free_meets h hf hr hm)).2.1
  have hT : T ∈ touched G O {F} ∩ touched G O A := mem_inter.mpr
    ⟨mem_touch_single.mpr ⟨ht,y.free_meets h hf ht hn⟩,mem_touched_iff.mpr ⟨ht,L,y.page,hn⟩⟩
  rw [hl,mem_singleton] at hT
  subst T
  exact h.outer.page_unique hr w.page y.page hm hn

end Tagged

/-- A link is a source meeting a paired root. -/
def links (G : SimpleGraph V) (O A P : Finset (Finset V)) :=
  touched G (P.filter (TwoBlue G O)) (touched G O A)

structure Charge (G : SimpleGraph V) (O A P : Finset (Finset V))
    (J W q : Finset V) (g e t : Sym2 V) : Prop extends Tagged G O A P J W q g e t where
  link : q ∈ links G O A P

def isCharged (G : SimpleGraph V) (O A P : Finset (Finset V)) (J W : Finset V) : Prop :=
  ∃ q g e t, Charge G O A P J W q g e t

def charged (G : SimpleGraph V) (O A P : Finset (Finset V)) :=
  (links G O A P).filter fun q => ∃ J W g e t, Charge G O A P J W q g e t

def sites (G : SimpleGraph V) (O A P : Finset (Finset V)) :=
  A.filter fun J => ∃ W, isCharged G O A P J W

theorem isCharged.atGate (hw : isCharged G O A P J W) (h : Outer G O A) : AtGate G O A J W := by
  obtain ⟨q,g,e,t,w⟩ := hw
  exact w.toRaw.atGate h

theorem isCharged.site (hw : isCharged G O A P J W) : J ∈ sites G O A P := by
  obtain ⟨q,g,e,t,w⟩ := hw
  exact mem_filter.mpr ⟨w.page,W,q,g,e,t,w⟩

theorem Charge.paid (w : Charge G O A P J W q g e t) : q ∈ charged G O A P :=
  mem_filter.mpr ⟨w.link,J,W,g,e,t,w⟩

theorem Tagged.unlinked (w : Tagged G O A P J W q g e t) (hn : ¬ isCharged G O A P J W) :
    q ∉ links G O A P := fun hh => hn ⟨q,g,e,t,w,hh⟩

#print axioms Raw.occupied
#print axioms Tagged.free_meets
#print axioms Tagged.same_site
end Tuza.Boundary
