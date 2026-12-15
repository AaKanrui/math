import TuzaLean.Local.Encoding

/-!
# Soundness of the incident-edge table

Every residual incident pair either misses a designated option or occurs
in the supplied directed wedge list. An individual wedge may be redundant.
Only consecutive, overlapping wedges must be considered for bridges.
-/

noncomputable section
namespace Tuza.Local
open scoped Classical

structure Row where
  n : ℕ
  d : ℕ
  cost : ℕ
  dom : Sides
  fixed : Sides
  opts : List Faces
  wedges : Faces
  bridges : List Faces

abbrev Free (r : Row) (i j : ℕ) : Prop :=
  side i j ∈ r.dom ∧ side i j ∉ r.fixed

abbrev Distinct (a b c d : ℕ) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

abbrev Directed (r : Row) : Prop :=
  ∀ a ∈ List.range r.n, ∀ x ∈ List.range r.n, Free r a x →
    ∀ y ∈ List.range r.n, Free r x y →
      ¬ Free r a y ∧ ((a,x,y) ∈ r.wedges ∨
        ∃ P ∈ r.opts, side a x ∉ support P ∧ side x y ∉ support P)

abbrev BridgeCheck (r : Row) : Prop :=
  ∀ p ∈ r.wedges, ∀ q ∈ r.wedges, p.2.1 = q.1 → p.2.2 = q.2.1 →
    Distinct p.1 p.2.1 p.2.2 q.2.2 →
      (p.2.2,q.2.2,p.1) ∉ r.wedges ∧
      (side p.2.1 q.2.2 ∉ r.dom → ∃ P ∈ r.bridges,
        ValidPack r.d (r.dom ++ [side p.2.1 q.2.2])
          [side p.2.1 p.2.2,side p.2.2 q.2.2] P)

abbrev Checked (r : Row) : Prop :=
  Standard r.n r.dom ∧ Inside r.fixed r.dom ∧
  (∀ P ∈ r.opts, ValidPack r.d r.dom [] P) ∧
  (∀ e ∈ r.dom, e ∉ r.fixed → ∃ P ∈ r.opts, e ∉ support P) ∧
  (∃ P ∈ r.opts, True) ∧ Directed r ∧ BridgeCheck r

structure Embedded {V : Type*} (G : SimpleGraph V) (r : Row)
    (f : ℕ → V) (g : V → ℕ) : Prop where
  check : Checked r
  labels : Labels r.n f g
  graph : ∀ e ∈ evalL f r.dom, e ∈ G.edgeSet

variable {V : Type*} {G : SimpleGraph V} {a x y z : V}
  {r : Row} {f : ℕ → V} {g : V → ℕ}
  {e : Sym2 V} {P : Faces}

theorem Embedded.std (h : Embedded G r f g) : Standard r.n r.dom := h.check.1
theorem Embedded.fixed (h : Embedded G r f g) : Inside r.fixed r.dom := h.check.2.1

theorem Embedded.option (h : Embedded G r f g) (hp : P ∈ r.opts) :
    Fits G (evalL f r.dom) r.d (evalP f P) ∧ edges G (evalP f P) = evalL f (support P) := by
  have hv := h.check.2.2.1 P hp
  have hsub : evalL f (support P) ⊆ evalL f r.dom := evalL_mono hv.2.2.1
  obtain ⟨hp,hc,he⟩ := eval_pack h.labels (std_subset h.std hv.2.2.1) hv.2.1
    (fun _ he => h.graph _ (hsub he))
  exact ⟨⟨hp,hc.trans hv.1,he ▸ hsub⟩,he⟩

theorem Embedded.avoid (h : Embedded G r f g) (he : e ∉ evalL f r.fixed) :
    ∃ P, Fits G (evalL f r.dom) r.d P ∧ e ∉ edges G P := by
  by_cases hd : e ∈ evalL f r.dom
  · obtain ⟨p,hp,rfl⟩ := mem_evalL.mp hd
    have hn : p ∉ r.fixed := fun hl => he (mem_evalL.mpr ⟨_,hl,rfl⟩)
    obtain ⟨P,hm,hno⟩ := h.check.2.2.2.1 p hp hn
    obtain ⟨hopt,heq⟩ := h.option hm
    refine ⟨_,hopt,?_⟩
    rw [heq]
    intro hE
    obtain ⟨q,hq,heq⟩ := mem_evalL.mp hE
    have heqp := h.labels.edge_inj h.std ((h.check.2.2.1 _ hm).2.2.1 q hq) hp heq
    subst q; exact hno hq
  obtain ⟨P,hm,_⟩ := h.check.2.2.2.2.1
  have hp := (h.option hm).1
  exact ⟨_,hp,fun hE => hd (hp.2.2 hE)⟩

theorem Embedded.decode_free (h : Embedded G r f g)
    (he : s(a,x) ∈ evalL f r.dom \ evalL f r.fixed) :
    g a < r.n ∧ g x < r.n ∧ f (g a) = a ∧ f (g x) = x ∧ Free r (g a) (g x) := by
  obtain ⟨hd,hn⟩ := Finset.mem_sdiff.mp he
  obtain ⟨ha,hx,he,hf,hmem⟩ := h.labels.decode h.std hd
  exact ⟨ha,hx,he,hf,hmem,fun hm => hn (mem_evalL.mpr ⟨_,hm,by rw [eval_side,he,hf]⟩)⟩

theorem Embedded.no_triangle (h : Embedded G r f g)
    (ha : s(a,x) ∈ evalL f r.dom \ evalL f r.fixed)
    (hx : s(x,y) ∈ evalL f r.dom \ evalL f r.fixed)
    (hy : s(a,y) ∈ evalL f r.dom \ evalL f r.fixed) : False := by
  obtain ⟨ha,hx',_,_,hp⟩ := h.decode_free ha
  obtain ⟨_,hy',_,_,hq⟩ := h.decode_free hx
  exact (h.check.2.2.2.2.2.1 _ (List.mem_range.mpr ha) _ (List.mem_range.mpr hx') hp _
    (List.mem_range.mpr hy') hq).1 (h.decode_free hy).2.2.2.2

theorem Embedded.wedge (h : Embedded G r f g)
    (hc : Contact G (evalL f r.dom) r.d (evalL f r.fixed) s(a,x) s(x,y)) :
    (g a,g x,g y) ∈ r.wedges := by
  obtain ⟨ha,hx,_,_,hp⟩ := h.decode_free hc.1
  obtain ⟨_,hy,_,_,hq⟩ := h.decode_free hc.2.1
  rcases (h.check.2.2.2.2.2.1 _ (List.mem_range.mpr ha) _ (List.mem_range.mpr hx) hp _
    (List.mem_range.mpr hy) hq).2 with hw | ⟨P,hm,hn₁,hn₂⟩
  · exact hw
  obtain ⟨hfit,heq⟩ := h.option hm
  have hstd := std_subset h.std (h.check.2.2.1 _ hm).2.2.1
  obtain ⟨e,he,hf⟩ := Finset.not_disjoint_iff.mp (hc.2.2 _ hfit)
  rw [heq] at he
  simp only [Finset.mem_insert,Finset.mem_singleton] at hf
  rcases hf with rfl | rfl
  · exact False.elim (hn₁ (h.labels.decode hstd he).2.2.2.2)
  exact False.elim (hn₂ (h.labels.decode hstd he).2.2.2.2)

theorem distinct_labels (hd : FourDistinct a x y z)
    (ha : f (g a) = a) (hx : f (g x) = x) (hy : f (g y) = y) (hz : f (g z) = z) :
    Distinct (g a) (g x) (g y) (g z) := by
  have aux {a x : V} (ha : f (g a) = a) (hx : f (g x) = x) (hn : a ≠ x) : g a ≠ g x := by
    intro he
    exact hn (ha.symm.trans ((congrArg f he).trans hx))
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hd
  exact ⟨aux ha hx h₁,aux ha hy h₂,aux ha hz h₃,aux hx hy h₄,aux hx hz h₅,aux hy hz h₆⟩

theorem Embedded.path_info (h : Embedded G r f g)
    (hn : FourDistinct a x y z)
    (hc : Contact G (evalL f r.dom) r.d (evalL f r.fixed) s(a,x) s(x,y))
    (hc' : Contact G (evalL f r.dom) r.d (evalL f r.fixed) s(x,y) s(y,z)) :
    (g y,g z,g a) ∉ r.wedges ∧
      (side (g x) (g z) ∉ r.dom → ∃ P ∈ r.bridges,
        ValidPack r.d (r.dom ++ [side (g x) (g z)])
          [side (g x) (g y),side (g y) (g z)] P) := by
  obtain ⟨_,_,ha,hx,_⟩ := h.decode_free hc.1
  obtain ⟨_,_,hy,hz,_⟩ := h.decode_free hc'.2.1
  exact h.check.2.2.2.2.2.2 _ (h.wedge hc) _ (h.wedge hc') rfl rfl
    (distinct_labels hn ha hx hy hz)

theorem Embedded.safe (h : Embedded G r f g) :
    Safe G (evalL f r.dom) r.d (evalL f r.fixed) := by
  refine ⟨fun _ he => h.avoid he,fun _ _ _ => h.no_triangle,?_,?_⟩
  · intro a x y z hn hc hc' hc''
    exact (h.path_info hn hc hc').1 (h.wedge hc'')
  intro a x y z hn hc hc' hed hnot
  obtain ⟨_,hx',ha,hx,_⟩ := h.decode_free hc.1
  obtain ⟨hy',hz',hy,hz,_⟩ := h.decode_free hc'.2.1
  have hn' : side (g x) (g z) ∉ r.dom := fun he =>
    hnot (mem_evalL.mpr ⟨_,he,by rw [eval_side,hx,hz]⟩)
  obtain ⟨P,_,hv⟩ := (h.path_info hn hc hc').2 hn'
  obtain ⟨_,_,_,hxy,hxz,hyz⟩ := distinct_labels hn ha hx hy hz
  have h₁ : Standard r.n [side (g x) (g z)] := by
    simpa only [Standard,List.mem_singleton,forall_eq] using std_side hx' hz' hxz
  have h₂ : Standard r.n [side (g x) (g y),side (g y) (g z)] := by
    intro e he
    simp at he
    rcases he with rfl | rfl
    · exact std_side hx' hy' hxy
    exact std_side hy' hz' hyz
  have hg : ∀ e ∈ evalL f (r.dom ++ [side (g x) (g z)]), e ∈ G.edgeSet := by
    intro e he
    simp [eval_side,hx,hz] at he
    exact he.elim (h.graph _) (fun he => he.symm ▸ hed)
  have hh := lift_pack h.labels (std_append h.std h₁) h₂ hg hv
  simp only [evalL_append,evalL_cons,evalL_nil,eval_side,hx,hy,hz] at hh
  exact ⟨_,hh⟩

#print axioms Embedded.safe

end Tuza.Local
