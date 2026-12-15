import TuzaLean.BoundaryMatching
import TuzaLean.BoundaryUnique
import TuzaLean.Coloring

/-!
# Two ways to pay for boundary triangles

The independent switches give the same matching budget in both cases.
A charged source pays for at most one exposed triangle; alternatively one
can cover an entire site with a half-rate rule on a common edge.
-/

noncomputable section
namespace Tuza
open Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {T W J q L : Finset V}
    {O A P S : Finset (Finset V)} {g e t f : Sym2 V} {χ : V → Bool}
    {C D : Finset (Sym2 V)} {tau n : ℕ}

namespace Boundary
open Coloring

structure Risk (G : SimpleGraph V) (O A P : Finset (Finset V)) (χ : V → Bool)
    (J W : Finset V) (g e t : Sym2 V) : Prop extends Raw G O A P J W g e t where
  cg : Cross χ g
  ce : Cross χ e
  free : ∀ q ∈ P.filter (TwoBlue G O), e ∈ triangleEdges G q → ∃ F, FreePage G O A P q F

theorem Risk.same (w : Risk G O A P χ J W g e t) : ¬ Cross χ t := by
  obtain ⟨d,hd,hc⟩ := same_edge w.tri χ
  rw [w.shape] at hd
  simp only [mem_insert,mem_singleton] at hd
  rcases hd with rfl|rfl|rfl
  · exact (hc w.cg).elim
  · exact (hc w.ce).elim
  exact hc

theorem Risk.active (w : Risk G O A P χ J W g e t) (hf : f ∈ triangleEdges G W) :
    Cross χ f ↔ f ∈ edges G A ∪ edges G O := by
  rw [w.shape] at hf
  simp only [mem_insert,mem_singleton] at hf
  rcases hf with rfl|rfl|rfl
  · exact iff_of_true w.cg (mem_union_left _ w.toRaw.outerGate)
  · exact iff_of_true w.ce (mem_union_right _ w.toRaw.tagBlue)
  exact iff_of_false w.same (by simp only [mem_union]; exact not_or_intro w.extA w.extO)

/-- The number of touched positions in page coordinates. -/
def oldSites (G : SimpleGraph V) (O A P : Finset (Finset V)) :=
  A.filter fun J => ¬ Untouched G O A P J

theorem oldSites_le (h : Outer G O A) (P : Finset (Finset V)) :
    (oldSites G O A P).card ≤ (old G O A P).card := by
  rw [← (h.part (show oldSites G O A P ⊆ A from filter_subset _ _)).card_paired]
  apply card_le_card
  intro R hr
  obtain ⟨hr,J,hj,hm⟩ := mem_touched_iff.mp hr
  obtain ⟨hp,hu⟩ := mem_filter.mp hj
  refine mem_touched.mpr ⟨mem_touched_iff.mpr ⟨hr,J,hp,hm⟩,fun hd => hu ⟨hp,?_⟩⟩
  rwa [paired_eq h hp hr hm,edges_singleton]

theorem charged_witness (hq : q ∈ charged G O A P) :
    ∃ J W g e t, Charge G O A P J W q g e t := (mem_filter.mp hq).2

variable [Fintype V]

theorem position_rules (h : Optimal G O A P) (S : Finset (Finset V)) :
    ∃ r, Rate G r (4 * S.card) ∧
      ∀ χ J W g e t, Risk G O A P χ J W g e t → J ∈ S → Hit G (r χ) W := by
  let need (J : Finset V) (χ : V → Bool) (W : Finset V) := ∃ g e t, Risk G O A P χ J W g e t
  have hs (J : Finset V) (_ : J ∈ S) :
      ∃ r, Rate G r 4 ∧ ∀ χ W, need J χ W → Hit G (r χ) W := by
    by_cases hj : J ∈ A
    · obtain ⟨f,hf,hh⟩ := gate_common h.outer (fun _ h' => h.outerMax h') hj
      by_cases hb : f ∈ edges G A ∪ edges G O
      · refine ⟨_,rate_cross hf,?_⟩
        rintro χ W ⟨g,e,t,w⟩
        have he := hh _ (w.toRaw.atGate h.outer)
        exact ⟨f,mem_selectWhen.mpr ⟨(w.active he).mpr hb,rfl⟩,he⟩
      refine ⟨_,rate_same hf,?_⟩
      rintro χ W ⟨g,e,t,w⟩
      have he := hh _ (w.toRaw.atGate h.outer)
      exact ⟨f,mem_selectWhen.mpr ⟨fun hc => hb ((w.active he).mp hc),rfl⟩,he⟩
    refine ⟨_,(Rate.empty G).weaken (Nat.zero_le _),?_⟩
    rintro χ W ⟨g,e,t,w⟩
    exact (hj w.page).elim
  obtain ⟨r,hr,hr'⟩ := batch S 4 need hs
  exact ⟨r,hr,fun χ J W g e t w hj => hr' J hj χ W ⟨g,e,t,w⟩⟩

theorem external_rules (Y : Finset (Sym2 V)) :
    ∃ r, Rate G r (4 * Y.card) ∧
      ∀ χ J W g e t, Risk G O A P χ J W g e t → t ∈ Y → Hit G (r χ) W := by
  let need (t : Sym2 V) (χ : V → Bool) (W : Finset V) := ∃ J g e, Risk G O A P χ J W g e t
  have hs (t : Sym2 V) (_ : t ∈ Y) :
      ∃ r, Rate G r 4 ∧ ∀ χ W, need t χ W → Hit G (r χ) W := by
    by_cases ht : t ∈ G.edgeSet
    · refine ⟨_,rate_same ht,?_⟩
      rintro χ W ⟨J,g,e,w⟩
      exact ⟨t,mem_selectWhen.mpr ⟨w.same,rfl⟩,w.toRaw.ext_in⟩
    refine ⟨_,(Rate.empty G).weaken (Nat.zero_le _),?_⟩
    rintro χ W ⟨J,g,e,w⟩
    exact (ht (mem_triangleEdges.mp w.toRaw.ext_in).1).elim
  obtain ⟨r,hr,hr'⟩ := batch Y 4 need hs
  exact ⟨r,hr,fun χ J W g e t w ht => hr' t ht χ W ⟨J,g,e,w⟩⟩

theorem charged_rules (h : Optimal G O A P) :
    ∃ r, Rate G r (2 * (charged G O A P).card) ∧
      ∀ χ J W g e t, Risk G O A P χ J W g e t → isCharged G O A P J W → Hit G (r χ) W := by
  let need (q : Finset V) (χ : V → Bool) (W : Finset V) :=
    ∃ J g e t, Charge G O A P J W q g e t ∧ Risk G O A P χ J W g e t
  have hs (q : Finset V) (hq : q ∈ charged G O A P) :
      ∃ r, Rate G r 2 ∧ ∀ χ W, need q χ W → Hit G (r χ) W := by
    obtain ⟨J,W,g,e,t,w⟩ := charged_witness hq
    have hg := (mem_triangleEdges.mp w.gate).1
    have hne : g ≠ e := fun he => w.gateRed (he.symm ▸ w.toRaw.tagBlue)
    obtain ⟨a,x,y,hx,hy,hxy,hg',he'⟩ := two_labels w.tri w.toRaw.gate_in w.toRaw.tag_in hne
    have hrate : Rate G (selectWhen g (fun χ => Cross χ g ∧ Cross χ e)) 2 := by
      rw [hg',he']
      exact rate_two (hg' ▸ hg) hx hy hxy
    refine ⟨_,hrate,?_⟩
    rintro χ U ⟨L,d,b,f,u,v⟩
    have hw : W = U := charged_unique h w u
    subst U
    have hc := v.active w.toRaw.gate_in
    have hd := v.active w.toRaw.tag_in
    exact ⟨g,mem_selectWhen.mpr ⟨⟨hc.mpr (mem_union_left _ w.toRaw.outerGate),
      hd.mpr (mem_union_right _ w.toRaw.tagBlue)⟩,rfl⟩,w.toRaw.gate_in⟩
  obtain ⟨r,hr,hr'⟩ := batch _ 2 need hs
  refine ⟨r,hr,?_⟩
  rintro χ J W g e t w ⟨q,d,b,f,u⟩
  have he := w.toRaw.on_root u.toRaw.tag_in u.toRaw.tagBlue
  have hg := w.toRaw.on_page u.toRaw.gate_in u.toRaw.outerGate
  subst b d
  have hv : Risk G O A P χ J W g e f := ⟨u.toRaw,w.cg,w.ce,w.free⟩
  exact hr' _ u.paid χ W ⟨J,g,e,f,u,hv⟩

theorem charge_options (h : Optimal G O A P)
    (hw : n = 2 * (charged G O A P).card ∨ n = 4 * (sites G O A P).card) :
    ∃ r, Rate G r n ∧
      ∀ χ J W g e t, Risk G O A P χ J W g e t → isCharged G O A P J W → Hit G (r χ) W := by
  rcases hw with rfl | rfl
  · exact charged_rules h
  obtain ⟨r,hr,hh⟩ := position_rules h (sites G O A P)
  exact ⟨r,hr,fun χ J W g e t w hw => hh χ J W g e t w hw.site⟩

/-- Boundary rule weight, with the matching allowance already absorbed. -/
theorem rules (h : Optimal G O A P) (htau : CoverNumber G tau)
    (hw : n = 2 * (charged G O A P).card ∨ n = 4 * (sites G O A P).card) :
    ∃ r m, Rate G r m ∧ m + 4 * (tau + A.card) ≤ 12 * O.card + n ∧
      ∀ χ J W g e t, Risk G O A P χ J W g e t → Hit G (r χ) W := by
  obtain ⟨X,Y,hxy,hc⟩ := matching_cover h htau
  obtain ⟨rx,hx,hx'⟩ := position_rules h X
  obtain ⟨ry,hy,hy'⟩ := external_rules (G := G) (O := O) (A := A) (P := P) Y
  obtain ⟨ru,hu,hu'⟩ := position_rules h (oldSites G O A P)
  obtain ⟨rq,hq,hq'⟩ := charge_options h hw
  have hle := oldSites_le h.outer P
  refine ⟨_,_,(hx.union hy).union (hu.union hq),by omega,?_⟩
  intro χ J W g e t w
  by_cases hv : Untouched G O A P J
  · obtain ⟨q,v⟩ := w.toRaw.tagged h hv w.free
    by_cases hil : q ∈ links G O A P
    · exact (hq' _ _ _ _ _ _ w ⟨q,g,e,t,v,hil⟩).right.right
    rcases hc _ _ _ _ _ _ v hil with haj|hst
    · exact (hx' _ _ _ _ _ _ w haj).left.left
    exact (hy' _ _ _ _ _ _ w hst).right.left
  exact (hu' _ _ _ _ _ _ w (mem_filter.mpr ⟨w.page,hv⟩)).left.right

#print axioms rules
end Boundary
end Tuza
