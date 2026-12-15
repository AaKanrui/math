import TuzaLean.Local.Contacts

/-!
# From unhit anchors to a local edge budget

An unhit anchor has at least two residual edges (every individual edge
can be avoided) and at most two (the residual set is triangle-free).
It therefore gives a wedge on our finite list. The extra edge set need
only meet the closures of the surviving wedges.
-/

noncomputable section
namespace Tuza.Local
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {a x y z : V}
  {r : Row} {f : ℕ → V} {g : V → ℕ} {D F S : Finset (Sym2 V)}
  {d : ℕ} {T : Finset V} {e : Sym2 V} {A X Y : Sides}

/-- Orient an unhit anchor so the missing side closes the two contacts. -/
theorem Safe.orient (hs : Tuza.Safe G D d F) (ht : G.IsNClique 3 T)
    (hdis : Disjoint (triangleEdges G T) F) :
    ∃ a x y, triangleEdges G T = {s(a,x),s(x,y),s(a,y)} ∧ s(a,y) ∉ D := by
  obtain ⟨a,x,y,ha,hx,hy,rfl⟩ := SimpleGraph.is3Clique_iff.mp ht
  have he := triangleEdges_triple ha hx hy
  rw [he] at hdis ⊢
  by_cases h₁ : s(a,x) ∈ D
  · by_cases h₂ : s(x,y) ∈ D
    · refine ⟨a,x,y,?_,?_⟩
      · ext; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
      intro h₃
      exact hs.noTriangle a x y
        (Finset.mem_sdiff.mpr ⟨h₁,Finset.disjoint_left.mp hdis (by simp)⟩)
        (Finset.mem_sdiff.mpr ⟨h₂,Finset.disjoint_left.mp hdis (by simp)⟩)
        (Finset.mem_sdiff.mpr ⟨h₃,Finset.disjoint_left.mp hdis (by simp)⟩)
    refine ⟨x,a,y,?_,h₂⟩
    rw [Sym2.eq_swap (a := x) (b := a)]
  refine ⟨a,y,x,?_,h₁⟩
  rw [Sym2.eq_swap (a := y) (b := x)]
  ext; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto

theorem Safe.orient_contact (hs : Tuza.Safe G D d F) (ht : G.IsNClique 3 T)
    (hdis : Disjoint (triangleEdges G T) F) (hb : Forces G D d (triangleEdges G T)) :
    ∃ a x y, triangleEdges G T = {s(a,x),s(x,y),s(a,y)} ∧ Contact G D d F s(a,x) s(x,y) := by
  obtain ⟨a,x,y,he,hn⟩ := Safe.orient hs ht hdis
  rw [he] at hb hdis
  have hforce : Forces G D d {s(a,x),s(x,y)} := by
    intro P hp hd
    obtain ⟨e,he,he'⟩ := Finset.not_disjoint_iff.mp (hb _ hp)
    simp only [Finset.mem_insert,Finset.mem_singleton] at he'
    rcases he' with rfl|rfl|rfl
    · exact Finset.disjoint_left.mp hd he (by simp)
    · exact Finset.disjoint_left.mp hd he (by simp)
    exact hn (hp.2.2 he)
  have hrev : Forces G D d {s(x,y),s(a,x)} := by rw [Finset.pair_comm]; exact hforce
  have h₁ : s(a,x) ∉ F := Finset.disjoint_left.mp hdis (by simp)
  have h₂ : s(x,y) ∉ F := Finset.disjoint_left.mp hdis (by simp)
  exact ⟨a,x,y,he,Finset.mem_sdiff.mpr ⟨hs.forced_mem h₂ hforce,h₁⟩,
    Finset.mem_sdiff.mpr ⟨hs.forced_mem h₁ hrev,h₂⟩,hforce⟩

abbrev Covers (r : Row) (X A : Sides) : Prop :=
  r.fixed.length + A.length ≤ r.cost ∧
  ∀ T ∈ r.wedges, ∃ e ∈ sides T, e ∈ X ++ r.fixed ++ A

def Pay (G : SimpleGraph V) (r : Row) (f : ℕ → V) (S : Finset (Sym2 V)) : Prop :=
  ∃ Z : Finset (Sym2 V), (evalL f r.fixed).card + Z.card ≤ r.cost ∧
    (∀ e ∈ Z, e ∈ G.edgeSet) ∧
    ∀ T, G.IsNClique 3 T → Forces G (evalL f r.dom) r.d (triangleEdges G T) →
      ¬ Disjoint (triangleEdges G T) (S ∪ Z)

theorem Embedded.pay (h : Embedded G r f g) (hs : evalL f r.fixed ⊆ S)
    (hmiss : ∀ e ∈ X, ¬ Available G S (evalE f e))
    (hc : Covers r X A) : Pay G r f S := by
  let Z := (evalL f A).filter (· ∈ G.edgeSet)
  refine ⟨Z, (Nat.add_le_add card_evalL ((Finset.card_filter_le _ _).trans card_evalL)).trans
    hc.1,fun _ he => (Finset.mem_filter.mp he).2,?_⟩
  intro T ht hb hd
  have hdis : Disjoint (triangleEdges G T) (evalL f r.fixed) :=
    Disjoint.mono_right (hs.trans Finset.subset_union_left) hd
  obtain ⟨a,x,y,he,hc'⟩ := Safe.orient_contact h.safe ht hdis hb
  obtain ⟨_,_,ha,hx,_⟩ := h.decode_free hc'.1
  obtain ⟨_,_,_,hy,_⟩ := h.decode_free hc'.2.1
  obtain ⟨p,hp,hp'⟩ := hc.2 _ (h.wedge hc')
  have hm : evalE f p ∈ triangleEdges G T := by
    rw [he]
    simp [sides] at hp
    rcases hp with rfl|rfl|rfl <;> simp [eval_side,ha,hx,hy]
  have hg := (mem_triangleEdges.mp hm).1
  have hv : Available G S (evalE f p) :=
    ⟨hg,fun hd' => Finset.disjoint_left.mp hd hm (Finset.mem_union_left _ hd')⟩
  rw [List.mem_append,List.mem_append] at hp'
  rcases hp' with (hp'|hp')|hp'
  · exact hmiss _ hp' hv
  · exact hv.2 (hs (mem_evalL.mpr ⟨_,hp',rfl⟩))
  exact Finset.disjoint_left.mp hd hm
    (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem_evalL.mpr ⟨_,hp',rfl⟩,hg⟩))

theorem Embedded.pay_all (h : Embedded G r f g) (hs : evalL f r.fixed ⊆ S)
    (hc : Covers r [] A) : Pay G r f S :=
  h.pay hs (by simp) hc

theorem Embedded.afford (h : Embedded G r f g)
    (run : ∀ S, evalL f r.fixed ⊆ S → Barrier G (evalL f r.dom) r.d S → Pay G r f S) :
    Affordable G (evalL f r.dom) r.d r.cost :=
  ⟨evalL f r.fixed,fun _ he => h.graph _ (evalL_mono h.fixed he),h.safe,run⟩

abbrev Witness (r : Row) (X Y : Sides) (P : Faces) :=
  Standard r.n X ∧ Standard r.n Y ∧ ValidPack (r.d + 1) (r.dom ++ X) Y P

theorem Embedded.raise (h : Embedded G r f g) (P : Faces)
    (hg : ∀ e ∈ X, evalE f e ∈ G.edgeSet) (hv : Witness r X Y P) :
    Raises G (evalL f r.dom) r.d (evalL f X) (evalL f Y) := by
  have hall : ∀ e ∈ evalL f (r.dom ++ X), e ∈ G.edgeSet := by
    rw [evalL_append]
    intro e he
    rcases Finset.mem_union.mp he with he|he
    · exact h.graph _ he
    obtain ⟨p,hp,rfl⟩ := mem_evalL.mp he
    exact hg _ hp
  have he := lift_pack h.labels (std_append h.std hv.1) hv.2.1 hall hv.2.2
  rw [evalL_append] at he
  exact ⟨_,he⟩

theorem Embedded.raise1 (h : Embedded G r f g) {e : Edge} (P : Faces)
    (ha : Available G S (evalE f e)) (hv : Witness r [e] [] P) :
    Raises G (evalL f r.dom) r.d {evalE f e} ∅ := by
  simpa only [evalL_cons,evalL_nil] using
    h.raise P (by simpa using ha.1) hv

theorem Embedded.raise2 (h : Embedded G r f g) {e p : Edge} (P : Faces)
    (ha : Available G S (evalE f e)) (hb : Available G S (evalE f p))
    (hv : Witness r [e,p] [] P) :
    Raises G (evalL f r.dom) r.d {evalE f e,evalE f p} ∅ := by
  have hg : ∀ u ∈ [e,p], evalE f u ∈ G.edgeSet := by
    intro u hu
    simp at hu
    rcases hu with rfl|rfl
    · exact ha.1
    exact hb.1
  simpa only [evalL_cons,evalL_nil] using h.raise P hg hv

theorem Embedded.raise_skip (h : Embedded G r f g) {e p w : Edge} (P : Faces)
    (ha : Available G S (evalE f e)) (hb : Available G S (evalE f p))
    (hv : Witness r [e,p] [w] P) :
    Raises G (evalL f r.dom) r.d {evalE f e,evalE f p} {evalE f w} := by
  have hg : ∀ u ∈ [e,p], evalE f u ∈ G.edgeSet := by
    intro u hu
    simp at hu
    rcases hu with rfl|rfl
    · exact ha.1
    exact hb.1
  simpa only [evalL_cons,evalL_nil] using h.raise P hg hv

#print axioms Embedded.afford
#print axioms Embedded.pay
#print axioms Embedded.raise

end Tuza.Local
