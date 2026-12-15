import TuzaLean.Optimal
import TuzaLean.Centres

/-!
# A tight component at a link

One can perform the path switch without ordering the path. Start at the
link, then keep adjoining any source sharing an unpaired root. Each step
adds precisely one unpaired root by the packing exchange inequality. At
a maximum such family, all outside sources avoid the component.
-/

noncomputable section
namespace Tuza.Boundary
open Finset
open scoped Classical BigOperators

variable {V : Type*} {G : SimpleGraph V} {T q R : Finset V}
  {O A Q S U : Finset (Finset V)}

def neighbourhood (G : SimpleGraph V) (O A S : Finset (Finset V)) :=
  touched G O S \ touched G O A

/-- Only q can have a paired root among its blue incidences. -/
structure Tight (G : SimpleGraph V) (O A Q : Finset (Finset V)) (q : Finset V)
    (S : Finset (Finset V)) : Prop where
  sub : S ⊆ Q
  link : q ∈ S
  card : (neighbourhood G O A S).card = S.card
  plain : ∀ T ∈ S, T ≠ q → ∀ R ∈ touched G O A, ¬ Meet G R T

theorem neighbourhood_unpaired (h : R ∈ neighbourhood G O A S) :
    R ∈ O ∧ R ∉ touched G O A :=
  ⟨touched_subset (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩

theorem Tight.adjoin (h : Tight G O A Q q S)
    (ho : Outer G O A) (hp : Packing G Q) (hd : Disjoint (edges G A) (edges G Q))
    (ht : T ∈ Q) (hn : T ∉ S) (h2 : TwoBlue G O T)
    (hr : R ∈ neighbourhood G O A S) (hm : Meet G R T) :
    Tight G O A Q q (S ∪ {T}) := by
  have hs : S ∪ {T} ⊆ Q := union_subset h.sub (singleton_subset_iff.mpr ht)
  have hh := ho.unpaired_hall (hp.of_subset hs) (hd.mono_right (edges_mono hs))
  have hc : (S ∪ {T}).card = S.card + 1 := by
    rw [card_union_of_disjoint (by simpa using hn),card_singleton]
  have hg : neighbourhood G O A (S ∪ {T}) =
      neighbourhood G O A S ∪ neighbourhood G O A {T} := by
    rw [neighbourhood,touched_union,union_sdiff_distrib]
    rfl
  change (S ∪ {T}).card ≤ (neighbourhood G O A (S ∪ {T})).card at hh
  rw [hc,hg] at hh
  have hx := neighbourhood_unpaired hr
  have hy : R ∈ neighbourhood G O A {T} :=
    mem_sdiff.mpr ⟨mem_touch_single.mpr ⟨hx.1,hm⟩,hx.2⟩
  have hpos := card_pos.mpr (show (neighbourhood G O A S ∩ neighbourhood G O A {T}).Nonempty
    from ⟨R,mem_inter.mpr ⟨hr,hy⟩⟩)
  have hsum := card_union_add_card_inter (neighbourhood G O A S) (neighbourhood G O A {T})
  rw [h.card] at hsum
  have hl : (neighbourhood G O A {T}).card ≤ 2 :=
    (card_le_card sdiff_subset).trans ((touched_le_blue ho.roots).trans h2.le)
  have he : (neighbourhood G O A {T}).card = 2 := by omega
  refine ⟨hs,mem_union_left _ h.link,?_,?_⟩
  · rw [hg,hc]
    omega
  intro X hx hn' R hr' hmeet
  rcases mem_union.mp hx with hx|hx
  · exact h.plain _ hx hn' _ hr' hmeet
  rw [mem_singleton.mp hx] at hmeet
  have hi := (ho.link_card (hp.1 _ ht) h2 (Packing.avoids_member hd ht) hr' hmeet).2.2
  unfold neighbourhood at he
  omega

structure Component (G : SimpleGraph V) (O A Q : Finset (Finset V)) (q : Finset V)
    (S U : Finset (Finset V)) : Prop where
  sub : S ⊆ Q
  roots : U ⊆ O
  link : q ∈ S
  card : U.card = S.card
  unpaired : Disjoint (edges G U) (edges G A)
  external : Disjoint (edges G U) (edges G (Q \ S))
  internal : Disjoint (edges G (O \ U)) (edges G (S.erase q))
  tag : neighbourhood G O A {q} ⊆ U

theorem component_exists (ho : Outer G O A) (hp : Packing G Q)
    (hd : Disjoint (edges G A) (edges G Q)) (h2 : ∀ T ∈ Q, TwoBlue G O T)
    (hq : q ∈ Q) (hr : R ∈ touched G O A) (hm : Meet G R q) :
    ∃ S U, Component G O A Q q S U := by
  let B := Q.powerset.filter (Tight G O A Q q)
  have h₀ : {q} ∈ B := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hq),
      singleton_subset_iff.mpr hq,mem_singleton_self _,?_,?_⟩
    · rw [card_singleton]
      exact (ho.link_card (hp.1 _ hq) (h2 _ hq) (Packing.avoids_member hd hq) hr hm).2.2
    · exact fun _ hx hn => (hn (mem_singleton.mp hx)).elim
  obtain ⟨S,hS,hmax⟩ := exists_max_image B card ⟨_,h₀⟩
  have hs := (mem_filter.mp hS).2
  refine ⟨S,neighbourhood G O A S,hs.sub,fun _ hu => (neighbourhood_unpaired hu).1,hs.link,
    hs.card,?_,?_,?_,?_⟩
  · apply Packing.disjoint_of_nonmeeting
    intro X hx T ht hxt
    have hr := neighbourhood_unpaired hx
    exact hr.2 (mem_touched_iff.mpr ⟨hr.1,T,ht,hxt⟩)
  · apply Packing.disjoint_of_nonmeeting
    intro X hx T ht hxt
    obtain ⟨ht,hn⟩ := mem_sdiff.mp ht
    have ha := hs.adjoin ho hp hd ht hn (h2 _ ht) hx hxt
    have hm := hmax _ (mem_filter.mpr ⟨mem_powerset.mpr ha.sub,ha⟩)
    rw [card_union_of_disjoint (by simpa using hn),card_singleton] at hm
    omega
  · apply Packing.disjoint_of_nonmeeting
    intro X hx T ht hxt
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    obtain ⟨hne,ht⟩ := mem_erase.mp ht
    exact hn (mem_sdiff.mpr ⟨mem_touched_iff.mpr ⟨hx,T,ht,hxt⟩,
      fun hp => hs.plain _ ht hne _ hp hxt⟩)
  · intro X hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    obtain ⟨hx,hx'⟩ := mem_touch_single.mp hx
    exact mem_sdiff.mpr ⟨mem_touched_iff.mpr ⟨hx,q,hs.link,hx'⟩,hn⟩

end Tuza.Boundary
