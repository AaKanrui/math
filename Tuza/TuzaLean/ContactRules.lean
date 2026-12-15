import TuzaLean.PairRules

/-!
# Common-tail geometry and the two-gate rules

The two gates are determined by the free side and the ordered pair of
sources. Three mutually contacting sources would give an all-red triangle.
-/
noncomputable section
namespace Tuza
open Finset Coloring FaceStats
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {O A P S T : Finset (Finset V)}
  {q r p W : Finset V} {e f : Sym2 V} {a z w x c y b u : V} {χ : V → Bool}

def GatePair (G : SimpleGraph V) (O A P : Finset (Finset V))
    (e : Sym2 V) (q r : Finset V) : Prop :=
  ∃ a z w x, ContactData G O A P e q r a z w x

theorem PairNeed.contact (ht : PairNeed G O A P e q r χ W) :
    GatePair G O A P e q r := by
  obtain ⟨a,z,w,x,t,_⟩ := ht
  exact ⟨a,z,w,x,t⟩

theorem GatePair.symm (ht : GatePair G O A P e q r) : GatePair G O A P e r q := by
  obtain ⟨a,z,w,x,t⟩ := ht
  exact ⟨a,w,z,x,t.symm⟩

theorem GatePair.ne (ht : GatePair G O A P e q r) : q ≠ r := by
  obtain ⟨a,z,w,x,t⟩ := ht
  exact t.hne

theorem ContactData.left (t : ContactData G O A P e q r a z w x)
    (h : Optimal G O A P) : G.Adj a z :=
  (mem_pair_edges.mp (t.aq.gate h t.hq).1).1

theorem ContactData.align (t : ContactData G O A P e q r a z w x)
    (t' : ContactData G O A P e q p c y b u) (h : Optimal G O A P) :
    a = c ∧ z = y ∧ x = u :=
  t.aq.aligned t'.aq h t.hq (t.edge.trans t'.edge.symm)

theorem ContactData.first_gate (t : ContactData G O A P e q r a z w x)
    (h : Optimal G O A P) (ht : PairNeed G O A P e q p χ W) :
    s(a,z) ∈ triangleEdges G W ∧ Cross χ s(a,z) := by
  obtain ⟨a',z',w',x',t',hg,_,hc,_⟩ := ht
  obtain ⟨rfl,rfl,_⟩ := t.align t' h
  exact ⟨hg,hc⟩

theorem ContactData.second_gate (t : ContactData G O A P e q r a z w x)
    (h : Optimal G O A P) (ht : PairNeed G O A P e q r χ W) :
    s(a,w) ∈ triangleEdges G W ∧ Cross χ s(a,w) :=
  t.symm.first_gate h ht.symm

theorem GatePair.no_triangle (h : Optimal G O A P) (t : GatePair G O A P e q r)
    (t' : GatePair G O A P e q p) (t'' : GatePair G O A P e r p) : False := by
  obtain ⟨a,z,w,x,j⟩ := t
  obtain ⟨a',z',u,x',k⟩ := t'
  obtain ⟨a'',w'',u'',x'',l⟩ := t''
  obtain ⟨rfl,rfl,rfl⟩ := j.align k h
  obtain ⟨rfl,rfl,rfl⟩ := j.symm.align l h
  have he := (k.symm.align l.symm h).2.1
  subst u''
  have ht : G.IsNClique 3 {z,w,u} := SimpleGraph.is3Clique_triple_iff.mpr ⟨j.red,k.red,l.red⟩
  obtain ⟨d,hd⟩ := card_pos.mp (h.outer.no_all_red ht)
  obtain ⟨hw,ho⟩ := mem_inter.mp hd
  rw [edges_of_three j.red k.red l.red] at hw
  simp only [mem_insert,mem_singleton] at hw
  rcases hw with rfl|rfl|rfl
  · exact j.unchosen ho
  · exact k.unchosen ho
  · exact l.unchosen ho

theorem PairNeed.gate (hn : PairNeed G O A P e q r χ W) (h : Optimal G O A P) :
    ∃ g ∈ bluePart G O q, g ∈ triangleEdges G W ∧ Cross χ g := by
  obtain ⟨a,z,w,x,t,hg,_,hc,_⟩ := hn
  exact ⟨_,mem_inter.mpr (t.aq.gate h t.hq),hg,hc⟩

variable [Fintype V]

theorem GatePair.rate (t : GatePair G O A P e q r) (h : Optimal G O A P) :
    ∃ v, Rate G v 2 ∧ ∀ χ W, PairNeed G O A P e q r χ W → Hit G (v χ) W := by
  obtain ⟨a,z,w,x,j⟩ := t
  refine ⟨_,rate_two (G.mem_edgeSet.mpr (j.left h)) (j.left h).ne (j.symm.left h).ne j.red.ne,?_⟩
  intro χ W ht
  obtain ⟨hg,hc⟩ := j.first_gate h ht
  exact ⟨_,mem_selectWhen.mpr ⟨⟨hc,(j.second_gate h ht).2⟩,rfl⟩,hg⟩

theorem GatePair.rate_pair (t : GatePair G O A P e q r)
    (t' : GatePair G O A P e q p) (hne : r ≠ p) (h : Optimal G O A P) :
    ∃ v, Rate G v 3 ∧ ∀ χ W,
      PairNeed G O A P e q r χ W ∨ PairNeed G O A P e q p χ W → Hit G (v χ) W := by
  obtain ⟨a,z,w,x,j⟩ := t
  obtain ⟨a',z',u,x',k⟩ := t'
  obtain ⟨rfl,rfl,rfl⟩ := j.align k h
  have hw := j.ar.heads_ne k.ar h j.hr k.hr hne
  refine ⟨_,rate_three (G.mem_edgeSet.mpr (j.left h)) True (j.left h).ne
    (j.symm.left h).ne (k.symm.left h).ne j.red.ne k.red.ne hw,?_⟩
  rintro χ W (ht|ht)
  · obtain ⟨hg,hc⟩ := j.first_gate h ht
    exact ⟨_,mem_selectWhen.mpr ⟨⟨iff_true_intro hc,Or.inl (j.second_gate h ht).2⟩,rfl⟩,hg⟩
  · obtain ⟨hg,hc⟩ := j.first_gate h ht
    exact ⟨_,mem_selectWhen.mpr ⟨⟨iff_true_intro hc,Or.inr (k.second_gate h ht).2⟩,rfl⟩,hg⟩

#print axioms GatePair.no_triangle
#print axioms GatePair.rate_pair
end Tuza
