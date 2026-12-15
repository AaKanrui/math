import TuzaLean.CheckShape
import TuzaLean.ArmStats
import TuzaLean.PageMixedContact

/-! The check-triangle case split on actual graph data (Vuong §§4.3, 5.3). -/
noncomputable section
namespace Tuza
open Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {O A P : Finset (Finset V)}
  {W Q : Finset V} {χ : V → Bool}

theorem pack_red_edge_ends_same (ht : G.IsNClique 3 W) (hb : TwoBlue G O W)
    (hc : ∀ e ∈ triangleEdges G W, e ∈ edges G O → Cross χ e)
    {e : Sym2 V} (he : e ∈ redPart G O W) : ¬ Cross χ e := by
  refine Sym2.inductionOn e (fun u v hf => ?_) he
  obtain ⟨f,hfo⟩ := mem_sdiff.mp hf
  obtain ⟨x,_,_,hw⟩ := apex_of_edge ht f
  have hg := hw ▸ ht
  obtain ⟨huv,hux,hvx⟩ := SimpleGraph.is3Clique_triple_iff.mp hg
  have h₁ : s(u,x) ∈ triangleEdges G W := hw.symm ▸ mem_pair_edges.mpr ⟨hux,by simp,by simp⟩
  have h₂ : s(v,x) ∈ triangleEdges G W := hw.symm ▸ mem_pair_edges.mpr ⟨hvx,by simp,by simp⟩
  have hc₁ := hc _ h₁ (OneRed.side_blue ht hb hf h₁ (by simp [Sym2.eq_iff, hvx.ne.symm, huv.ne]))
  have hc₂ := hc _ h₂ (OneRed.side_blue ht hb hf h₂ (by simp [Sym2.eq_iff, hux.ne.symm, huv.ne.symm]))
  have hbool : ∀ U V X : Bool, U ≠ X → V ≠ X → U = V := by decide
  exact fun hne => hne (hbool _ _ _ hc₁ hc₂)

theorem check_red_not_occupied (ht : G.IsNClique 3 W) (hb : TwoBlue G O W)
    (hc : ∀ e ∈ triangleEdges G W, e ∈ edges G O ∪ edges G P → Cross χ e)
    {e : Sym2 V} (he : e ∈ redPart G O W) : e ∉ edges G P := by
  exact fun hP => pack_red_edge_ends_same ht hb
    (fun f hf ho => hc f hf (mem_union_left _ ho)) he
    (hc e (mem_sdiff.mp he).1 (mem_union_right _ hP))

/-- Orient the base and chosen gate and write down any free page on this base. -/
theorem gate_arm (ht : G.IsNClique 3 Q) (hb : TwoBlue G O Q)
    {e : Sym2 V} (he : e ∈ triangleEdges G Q) (hblue : e ∈ edges G O)
    {F : Finset V} (hf : FreePage G O A P Q F) :
    ∃ a b z x : V, Q = {a,b,z} ∧ e = s(a,z) ∧
      s(a,b) ∈ redPart G O Q ∧ F = {a,b,x} := by
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (redPart G O Q).card from
    (redPart_single ht hb).symm ▸ by decide)
  revert hr
  refine Sym2.inductionOn r (fun a b hr => ?_)
  obtain ⟨z,_,_,hQ⟩ := apex_of_edge ht (mem_sdiff.mp hr).1
  have hq := hQ ▸ ht
  obtain ⟨hab,haz,hbz⟩ := SimpleGraph.is3Clique_triple_iff.mp hq
  have hre : e ≠ s(a,b) := fun hh => (mem_sdiff.mp hr).2 (hh ▸ hblue)
  have hposs : e = s(a,z) ∨ e = s(b,z) := by
    rw [hQ,edges_of_three hab haz hbz] at he
    simpa [hre] using he
  have hrF := hf.2.2.2.1.symm ▸ hr
  obtain ⟨x,_,_,hF⟩ := apex_of_edge hf.1 (mem_sdiff.mp hrF).1
  rcases hposs with h|h
  · exact ⟨a,b,z,x,hQ,h,hr,hF⟩
  · refine ⟨b,a,z,x,?_,h,?_,?_⟩
    · exact hQ.trans (by ext t; simp [or_comm,or_left_comm,or_assoc])
    · rwa [Sym2.eq_swap]
    · exact hF.trans (by ext t; simp [or_comm,or_left_comm,or_assoc])


private def checkContacts (G : SimpleGraph V) (O P : Finset (Finset V)) (W : Finset V) :=
  (P.filter (TwoBlue G O)).filter (fun Q => Meet G W Q)

private theorem contact_rest_disjoint {S : Finset (Finset V)}
    (hs : checkContacts G O P W ⊆ S) :
    Disjoint (triangleEdges G W) (edges G (P.filter (TwoBlue G O) \ S)) := by
  refine disjoint_left.mpr fun e he hp => ?_
  obtain ⟨Q,hQ,hqe⟩ := mem_edges.mp hp
  exact (mem_sdiff.mp hQ).2 (hs (mem_filter.mpr ⟨(mem_sdiff.mp hQ).1,Finset.not_disjoint_iff.mpr ⟨e,he,hqe⟩⟩))

private theorem active_check_contacts (h : Optimal G O A P)
    (hw : G.IsNClique 3 W) (hb : TwoBlue G O W)
    (hA : Disjoint (edges G A) (triangleEdges G W))
    (hc : ∀ e ∈ triangleEdges G W, e ∈ edges G O ∪ edges G P → Cross χ e)
    (hf : ∀ q ∈ P.filter (TwoBlue G O), ∀ e ∈ triangleEdges G W,
      e ∈ edges G O → e ∈ triangleEdges G q → ∃ F, FreePage G O A P q F) :
    (checkContacts G O P W).Nonempty ∧ (checkContacts G O P W).card ≤ 2 ∧
      ∀ q ∈ checkContacts G O P W, ∃ e ∈ bluePart G O W,
        e ∈ triangleEdges G q ∧ ∃ F, FreePage G O A P q F := by
  have hex : ∀ q ∈ checkContacts G O P W, ∃ e ∈ bluePart G O W,
      e ∈ triangleEdges G q ∧ ∃ F, FreePage G O A P q F := by
    intro q hq
    obtain ⟨hqQ, hmeet⟩ := mem_filter.mp hq
    obtain ⟨e,he,heq⟩ := Finset.not_disjoint_iff.mp hmeet
    have ho : e ∈ edges G O := by
      by_contra hn
      exact check_red_not_occupied hw hb hc (mem_sdiff.mpr ⟨he,hn⟩)
        (mem_edges.mpr ⟨q,(mem_filter.mp hqQ).1,heq⟩)
    exact ⟨e,mem_inter.mpr ⟨he,ho⟩,heq,hf q hqQ e he ho heq⟩
  refine ⟨?_,?_,hex⟩
  · by_contra hn
    have hz : checkContacts G O P W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have hs : checkContacts G O P W ⊆ ∅ := by rw [hz]
    have hd := contact_rest_disjoint hs
    have hbound := h.source_exchange_bound (D := ∅) (I := {W}) (empty_subset _)
      (Packing.single hw) (by simpa) (by simpa using hA) (by simpa using hd.symm)
    simp at hbound
  · have hfind (q : ↥(checkContacts G O P W)) : ∃ e : ↥(bluePart G O W),
        e.val ∈ triangleEdges G q.val := by
      obtain ⟨e,he,heq,_⟩ := hex q.val q.property
      exact ⟨⟨e,he⟩,heq⟩
    choose f fh using hfind
    have hi : Function.Injective f := by
      intro q r hh
      apply Subtype.ext
      by_contra hne
      have hqr : q.val ∈ P := (mem_filter.mp (mem_filter.mp q.property).1).1
      have hrr : r.val ∈ P := (mem_filter.mp (mem_filter.mp r.property).1).1
      have hfr : (f q).val ∈ triangleEdges G r.val := by rw [hh]; exact fh r
      exact disjoint_left.mp (h.pack.edges_disjoint hqr hrr hne) (fh q) hfr
    exact (card_le_card_of_injective hi).trans (le_of_eq hb)


private theorem one_check_shape (h : Optimal G O A P) {a b z x : V}
    (hq : ({a,b,z} : Finset V) ∈ P.filter (TwoBlue G O))
    (hw : G.IsNClique 3 W) (hb : TwoBlue G O W)
    (hA : Disjoint (edges G A) (triangleEdges G W))
    (hc : ∀ e ∈ triangleEdges G W, e ∈ edges G O ∪ edges G P → Cross χ e)
    (he : s(a,z) ∈ triangleEdges G W)
    (hbase : s(a,b) ∈ redPart G O {a,b,z})
    (hf : FreePage G O A P {a,b,z} {a,b,x})
    (hs : checkContacts G O P W = {{a,b,z}}) :
    CheckShape G O A P χ W := by
  have hQ := (mem_filter.mp hq).1
  have hQB := (mem_filter.mp hq).2
  have hqr := (mem_sdiff.mp hbase).2
  have hqAdj := SimpleGraph.is3Clique_triple_iff.mp (h.pack.1 _ hQ)
  have hab := hqAdj.1
  have haz := hqAdj.2.1
  have hbz := hqAdj.2.2
  have hqBase : s(a,b) ∈ edges G P := mem_edges.mpr ⟨_,hQ,(mem_sdiff.mp hbase).1⟩
  have hbaseW : s(a,b) ∉ triangleEdges G W := by
    intro hfW
    exact check_red_not_occupied hw hb hc (mem_sdiff.mpr ⟨hfW,hqr⟩) hqBase
  obtain ⟨y,_,_,hy⟩ := apex_of_edge hw he
  have heq := h.one_gate_page_unique hq hbase (hy ▸ hw) (hy ▸ hb) (hy ▸ hA.symm)
    (hy ▸ hbaseW) (hy ▸ contact_rest_disjoint (S := {{a,b,z}}) (le_of_eq hs)) hf
  have hx : x = y := by
    have hxy := heq ▸ (show x ∈ ({a,b,x} : Finset V) from by simp)
    obtain ⟨_,hax,hbx⟩ := SimpleGraph.is3Clique_triple_iff.mp hf.1
    simpa [hax.ne.symm,hbx.ne.symm] using hxy
  subst y
  have hwc := SimpleGraph.is3Clique_triple_iff.mp (hy ▸ hw)
  have hzx := hwc.2.2
  have hzxe : s(z,x) ∈ triangleEdges G W := hy.symm ▸ mem_pair_edges.mpr ⟨hzx,by simp,by simp⟩
  have hpage := SimpleGraph.is3Clique_triple_iff.mp hf.1
  have hax := hpage.2.1
  have hbx := hpage.2.2
  have hgQ : s(a,z) ∈ triangleEdges G {a,b,z} := mem_pair_edges.mpr ⟨haz,by simp,by simp⟩
  have hag := OneRed.side_blue (h.pack.1 _ hQ) hQB hbase hgQ
    (by simp [Sym2.eq_iff,hbz.ne.symm,hab.ne])
  have hfa : s(a,x) ∈ triangleEdges G {a,b,x} := mem_pair_edges.mpr ⟨hax,by simp,by simp⟩
  have hfb : s(b,x) ∈ triangleEdges G {a,b,x} := mem_pair_edges.mpr ⟨hbx,by simp,by simp⟩
  have hn1 : s(a,x) ≠ s(a,b) := by simp [Sym2.eq_iff,hbx.ne.symm,hab.ne]
  have hn2 : s(b,x) ≠ s(a,b) := by simp [Sym2.eq_iff,hab.ne.symm,hax.ne.symm]
  have hsa := hf.side_is_blue hbase hfa hn1
  have hsb := hf.side_is_blue hbase hfb hn2
  have haxW : s(a,x) ∈ triangleEdges G W := hy.symm ▸ mem_pair_edges.mpr ⟨hax,by simp,by simp⟩
  have hzxr : s(z,x) ∉ edges G O := by
    intro hz
    have hsub : ({s(a,z),s(a,x),s(z,x)} : Finset (Sym2 V)) ⊆ bluePart G O W := by
      rw [bluePart,subset_inter_iff]
      exact ⟨by rw [hy,edges_of_three haz hax hzx],
        by simp [insert_subset_iff,hag,hsa,hz]⟩
    have hh := card_le_card hsub
    rw [← edges_of_three (G:=G) haz hax hzx,triangleEdges_card_eq_three (hy ▸ hw)] at hh
    change (bluePart G O W).card = 2 at hb
    omega
  have hzxp := check_red_not_occupied hw hb hc (mem_sdiff.mpr ⟨hzxe,hzxr⟩)
  let m : Marked.Mark V := ⟨a,b,z,x,true⟩
  have hp : Marked.Private G O (A ∪ P) m := by
    refine ⟨rfl,mem_union_right _ hQ,hf.1,hqr,?_,?_,hzx,hzxr,?_⟩
    · simp [m,Marked.Mark.sides,insert_subset_iff,hsa,hsb]
    · rw [edges_union]
      refine disjoint_left.mpr fun e he hE => ?_
      have hm : e ∈ triangleEdges G {a,b,x} ∧ e ≠ s(a,b) := by
        simp only [m,Marked.Mark.sides,mem_insert,mem_singleton] at he
        rcases he with rfl | rfl
        · exact ⟨hfa,hn1⟩
        · exact ⟨hfb,hn2⟩
      exact (mem_union.mp hE).elim
        (fun hEa => disjoint_left.mp hf.2.1 hEa hm.1)
        (hf.side_avoids_edge hbase hm.1 hm.2)
    · rw [edges_union]
      exact fun hE => (mem_union.mp hE).elim
        (fun hEa => disjoint_left.mp hA hEa hzxe) hzxp
  exact .one m hp hQB hzxe he
    (pack_red_edge_ends_same hw hb (fun f hfw hfo => hc f hfw (mem_union_left _ hfo))
      (mem_sdiff.mpr ⟨hzxe,hzxr⟩))
    (hc _ he (mem_union_left _ hag))


private theorem two_check_not_private (h : Optimal G O A P) {a b z c w x : V}
    (hq : ({a,b,z} : Finset V) ∈ P.filter (TwoBlue G O))
    (hr : ({a,c,w} : Finset V) ∈ P.filter (TwoBlue G O))
    (hne : ({a,b,z} : Finset V) ≠ {a,c,w})
    (hw : G.IsNClique 3 ({a,z,w} : Finset V))
    (hb : TwoBlue G O {a,z,w})
    (hA : Disjoint (edges G A) (triangleEdges G {a,z,w}))
    (hqbase : s(a,b) ∈ redPart G O {a,b,z})
    (hrbase : s(a,c) ∈ redPart G O {a,c,w})
    (hqbaseW : s(a,b) ∉ triangleEdges G {a,z,w})
    (hrbaseW : s(a,c) ∉ triangleEdges G {a,z,w})
    (hqF : FreePage G O A P {a,b,z} {a,b,x})
    (hrF : FreePage G O A P {a,c,w} {a,c,x})
    (hrest : Disjoint (triangleEdges G {a,z,w})
      (edges G (P.filter (TwoBlue G O) \ {{a,b,z},{a,c,w}}))) :
    ¬ IsPrivateSource G O A P {a,b,z} := by
  rintro ⟨m,hm,he⟩
  have hhinge : m.hinge = s(z,x) :=
    Arm.hinge_eq (show Arm G O A P {a,b,z} a z x from ⟨b,rfl,hqbase,hqF⟩)
      h hm he (mem_filter.mp hq).2
  have hnO : s(z,x) ∉ edges G O := hhinge ▸ hm.redHinge
  have hnK : s(z,x) ∉ edges G (A ∪ P) := hhinge ▸ hm.unselected
  have hnA : s(z,x) ∉ edges G A := fun he => hnK (edges_mono subset_union_left he)
  have hnP : s(z,x) ∉ edges G (P.filter (TwoBlue G O)) := fun he => hnK
    (edges_mono ((filter_subset _ _).trans subset_union_right) he)
  have hzAdj : G.Adj z x := by
    apply G.mem_edgeSet.mp
    change s(z,x) ∈ G.edgeSet
    rw [← hhinge]
    exact G.mem_edgeSet.mpr hm.adjacent
  obtain ⟨haz,haw,hzw⟩ := SimpleGraph.is3Clique_triple_iff.mp hw
  have hbW : b ≠ w := by
    rintro rfl
    exact hqbaseW (mem_pair_edges.mpr ⟨haw,by simp,by simp⟩)
  have hcZ : c ≠ z := by
    rintro rfl
    exact hrbaseW (mem_pair_edges.mpr ⟨haz,by simp,by simp⟩)
  have hbc : b ≠ c := by
    rintro rfl
    exact disjoint_left.mp
      (h.pack.edges_disjoint (mem_filter.mp hq).1 (mem_filter.mp hr).1 hne)
      (mem_sdiff.mp hqbase).1 (mem_sdiff.mp hrbase).1
  have hxW : x ≠ w := by
    rintro rfl
    have hwF : s(a,x) ∈ triangleEdges G {a,b,x} := mem_pair_edges.mpr ⟨haw,by simp,by simp⟩
    have hbw := (SimpleGraph.is3Clique_triple_iff.mp hqF.1).2.2
    exact hqF.side_avoids_edge hqbase hwF (by
      simp [Sym2.eq_iff,hbw.ne.symm,(SimpleGraph.is3Clique_triple_iff.mp hqF.1).1.ne])
      (mem_edges.mpr ⟨{a,c,x},(mem_filter.mp hr).1,mem_pair_edges.mpr ⟨haw,by simp,by simp⟩⟩)
  exact h.no_mixed_contact hq hr hqbase hqF hrF hw hb hA hrest.symm
    hzAdj hnO hnA hnP hbW hcZ hbc hxW

private theorem two_check_shape (h : Optimal G O A P) {a b z c d w x y : V}
    (hq : ({a,b,z} : Finset V) ∈ P.filter (TwoBlue G O))
    (hr : ({c,d,w} : Finset V) ∈ P.filter (TwoBlue G O))
    (hne : ({a,b,z} : Finset V) ≠ {c,d,w})
    (hw : G.IsNClique 3 W) (hb : TwoBlue G O W)
    (hA : Disjoint (edges G A) (triangleEdges G W))
    (hc : ∀ e ∈ triangleEdges G W, e ∈ edges G O ∪ edges G P → Cross χ e)
    (hgq : s(a,z) ∈ triangleEdges G W) (hgr : s(c,w) ∈ triangleEdges G W)
    (hqbase : s(a,b) ∈ redPart G O {a,b,z})
    (hrbase : s(c,d) ∈ redPart G O {c,d,w})
    (hqF : FreePage G O A P {a,b,z} {a,b,x})
    (hrF : FreePage G O A P {c,d,w} {c,d,y})
    (hs : checkContacts G O P W = {{a,b,z},{c,d,w}}) :
    CheckShape G O A P χ W := by
  have hqp := (mem_filter.mp hq).1
  have hrp := (mem_filter.mp hr).1
  have hqN : s(a,b) ∉ triangleEdges G W := fun he =>
    check_red_not_occupied hw hb hc (mem_sdiff.mpr ⟨he,(mem_sdiff.mp hqbase).2⟩)
      (mem_edges.mpr ⟨_,hqp,(mem_sdiff.mp hqbase).1⟩)
  have hrN : s(c,d) ∉ triangleEdges G W := fun he =>
    check_red_not_occupied hw hb hc (mem_sdiff.mpr ⟨he,(mem_sdiff.mp hrbase).2⟩)
      (mem_edges.mpr ⟨_,hrp,(mem_sdiff.mp hrbase).1⟩)
  have hrest := contact_rest_disjoint (S := {{a,b,z},{c,d,w}}) (le_of_eq hs)
  have hsingle := h.two_gate_single_sources hq hr hne hw hb hA.symm hgq hgr hqbase hrbase hqN hrN
    hrest ⟨_,_,hqF,hrF⟩
  obtain ⟨hac,hxy⟩ := h.two_gate_common_tail hq hr hne hw hb hA.symm hgq hgr hqbase hrbase
    hqN hrN hrest hqF hrF
  subst c
  subst y
  obtain ⟨haz,haW,hzW⟩ := mem_pair_edges.mp hgq
  obtain ⟨haw,_,hwW⟩ := mem_pair_edges.mp hgr
  have hgqQ : s(a,z) ∈ triangleEdges G {a,b,z} := mem_pair_edges.mpr ⟨haz,by simp,by simp⟩
  have hgrR : s(a,w) ∈ triangleEdges G {a,d,w} := mem_pair_edges.mpr ⟨haw,by simp,by simp⟩
  have hzw : z ≠ w := by
    intro hh
    exact disjoint_left.mp (h.pack.edges_disjoint hqp hrp hne) hgqQ (hh.symm ▸ hgrR)
  have hWW : W = {a,z,w} := by
    symm
    refine eq_of_subset_of_card_le ?_ ?_
    · simp [insert_subset_iff,haW,hzW,hwW]
    · rw [hw.card_eq]
      simp [Finset.card_insert_of_not_mem,haz.ne,haw.ne,hzw]
  have hzad : G.Adj z w := hw.isClique hzW hwW hzw
  have hgoq := OneRed.side_blue (h.pack.1 _ hqp) (mem_filter.mp hq).2 hqbase hgqQ
    (by have h := (SimpleGraph.is3Clique_triple_iff.mp (h.pack.1 _ hqp)).2.2.ne
        simp [Sym2.eq_iff,h.symm,haz.ne.symm])
  have hgor := OneRed.side_blue (h.pack.1 _ hrp) (mem_filter.mp hr).2 hrbase hgrR
    (by have h := (SimpleGraph.is3Clique_triple_iff.mp (h.pack.1 _ hrp)).2.2.ne
        simp [Sym2.eq_iff,h.symm,haw.ne.symm])
  have hzc := hc _ hgq (mem_union_left _ hgoq)
  have hwc := hc _ hgr (mem_union_left _ hgor)
  have hzwr : s(z,w) ∉ edges G O := by
    intro hbo
    have he : s(z,w) ∈ triangleEdges G W := mem_pair_edges.mpr ⟨hzad,hzW,hwW⟩
    have hcross := hc _ he (mem_union_left _ hbo)
    have hbool : ∀ A Z W : Bool, A ≠ Z → A ≠ W → Z = W := by decide
    exact hcross (hbool _ _ _ hzc hwc)
  have hnq := two_check_not_private h hq hr hne (hWW ▸ hw) (hWW ▸ hb) (hWW ▸ hA)
    hqbase hrbase (hWW ▸ hqN) (hWW ▸ hrN) hqF hrF (hWW ▸ hrest)
  have hWswap : W = {a,w,z} := hWW.trans (by ext t; simp [or_comm,or_left_comm,or_assoc])
  have hrRest : Disjoint (triangleEdges G W)
      (edges G (P.filter (TwoBlue G O) \ {{a,d,w},{a,b,z}})) :=
    contact_rest_disjoint (by
      rw [hs]
      intro t ht
      simpa [or_comm] using ht)
  have hnr := two_check_not_private h hr hq hne.symm (hWswap ▸ hw) (hWswap ▸ hb) (hWswap ▸ hA)
    hrbase hqbase (hWswap ▸ hrN) (hWswap ▸ hqN) hrF hqF (hWswap ▸ hrRest)
  exact .two {a,b,z} {a,d,w} a z w x hsingle.1 hsingle.2.1 hne
    ⟨b,rfl,hqbase,hqF⟩ ⟨d,rfl,hrbase,hrF⟩ hnq hnr hzad hzwr hgq hgr hzc hwc

theorem Optimal.check_shape (h : Optimal G O A P) (hW : G.IsNClique 3 W)
    (hd : Disjoint (edges G A) (triangleEdges G W)) (hb : TwoBlue G O W)
    (hc : ∀ f ∈ triangleEdges G W, f ∈ edges G O ∪ edges G P → Cross χ f)
    (hf : ∀ q ∈ P.filter (TwoBlue G O), ∀ e ∈ triangleEdges G W,
      e ∈ edges G O → e ∈ triangleEdges G q → ∃ F, FreePage G O A P q F) :
    CheckShape G O A P χ W := by
  obtain ⟨hne,hle,hex⟩ := active_check_contacts h hW hb hd hc hf
  have hcpos := card_pos.mpr hne
  have hcases : (checkContacts G O P W).card = 1 ∨
      (checkContacts G O P W).card = 2 := by omega
  rcases hcases with hs | hs
  · obtain ⟨q,hq⟩ := card_eq_one.mp hs
    have hmem : q ∈ checkContacts G O P W := hq.symm ▸ mem_singleton_self q
    have hqf := (mem_filter.mp hmem).1
    obtain ⟨e,he,hqe,F,hF⟩ := hex q hmem
    obtain ⟨a,b,z,x,rfl,rfl,hbase,rfl⟩ :=
      gate_arm (h.pack.1 _ (mem_filter.mp hqf).1) (mem_filter.mp hqf).2 hqe (mem_inter.mp he).2 hF
    exact one_check_shape h hqf hW hb hd hc (mem_inter.mp he).1 hbase hF hq
  · obtain ⟨q,r,hn,hqr⟩ := card_eq_two.mp hs
    have hqm : q ∈ checkContacts G O P W := hqr.symm ▸ mem_insert_self q _
    have hrm : r ∈ checkContacts G O P W := hqr.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    have hqf := (mem_filter.mp hqm).1
    have hrf := (mem_filter.mp hrm).1
    obtain ⟨e,he,hqe,F,hF⟩ := hex q hqm
    obtain ⟨f,hf,hre,K,hK⟩ := hex r hrm
    obtain ⟨a,b,z,x,rfl,rfl,hqb,rfl⟩ :=
      gate_arm (h.pack.1 _ (mem_filter.mp hqf).1) (mem_filter.mp hqf).2 hqe (mem_inter.mp he).2 hF
    obtain ⟨c,d,w,y,rfl,rfl,hrb,rfl⟩ :=
      gate_arm (h.pack.1 _ (mem_filter.mp hrf).1) (mem_filter.mp hrf).2 hre (mem_inter.mp hf).2 hK
    exact two_check_shape h hqf hrf hn hW hb hd hc (mem_inter.mp he).1 (mem_inter.mp hf).1
      hqb hrb hF hK hqr

#print axioms Optimal.check_shape

end Tuza
