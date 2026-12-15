import TuzaLean.Local.Budget

/-! # Short forms of the three nontrivial local obstruction witnesses -/

noncomputable section
namespace Tuza.Local
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {a x y z : ℕ}
  {r : Row} {f : ℕ → V} {g : V → ℕ} {S : Finset (Sym2 V)}

abbrev IndexFour (n a x y z : ℕ) :=
  a < n ∧ x < n ∧ y < n ∧ z < n ∧ Distinct a x y z

theorem Embedded.four (h : Embedded G r f g) (hi : IndexFour r.n a x y z) :
    FourDistinct (f a) (f x) (f y) (f z) := by
  obtain ⟨ha,hx,hy,hz,h₁,h₂,h₃,h₄,h₅,h₆⟩ := hi
  exact ⟨fun e => h₁ (h.labels.inj ha hx e),fun e => h₂ (h.labels.inj ha hy e),
    fun e => h₃ (h.labels.inj ha hz e),fun e => h₄ (h.labels.inj hx hy e),
    fun e => h₅ (h.labels.inj hx hz e),fun e => h₆ (h.labels.inj hy hz e)⟩

theorem Embedded.no3 (h : Embedded G r f g) (hb : Barrier G (evalL f r.dom) r.d S)
    (a x y : ℕ) (P Q : Faces)
    (he : Available G S (evalE f (side a x))) (hf : Available G S (evalE f (side x y)))
    (hg : Available G S (evalE f (side a y)))
    (hw : Witness r [side a x,side x y] [] P ∧ Witness r [side x y,side a y] [] Q) : False := by
  have hp := h.raise2 P he hf hw.1
  have hq := h.raise2 Q hf hg hw.2
  simp only [eval_side] at he hf hg hp hq
  exact hb.triangle _ _ _ he hf hg hp hq

theorem Embedded.no4 (h : Embedded G r f g) (hb : Barrier G (evalL f r.dom) r.d S)
    (a x y z : ℕ) (P Q R : Faces)
    (he : Available G S (evalE f (side a x))) (hf : Available G S (evalE f (side x y)))
    (hg : Available G S (evalE f (side y z))) (hh : Available G S (evalE f (side z a)))
    (hw : IndexFour r.n a x y z ∧ Witness r [side a x,side x y] [] P ∧
      Witness r [side x y,side y z] [] Q ∧ Witness r [side y z,side z a] [] R) : False := by
  have hp := h.raise2 P he hf hw.2.1
  have hq := h.raise2 Q hf hg hw.2.2.1
  have hr := h.raise2 R hg hh hw.2.2.2
  simp only [eval_side] at he hf hg hh hp hq hr
  exact hb.cycle _ _ _ _ (h.four hw.1) he hf hg hh hp hq hr

theorem Embedded.noPath (h : Embedded G r f g) (hb : Barrier G (evalL f r.dom) r.d S)
    (a x y z : ℕ) (P Q : Faces)
    (he : Available G S (evalE f (side a x))) (hf : Available G S (evalE f (side x y)))
    (hg : Available G S (evalE f (side y z)))
    (hw : IndexFour r.n a x y z ∧ side x z ∈ r.dom ∧
      Witness r [side a x,side x y] [] P ∧ Witness r [side x y,side y z] [side x z] Q) : False := by
  have hp := h.raise2 P he hf hw.2.2.1
  have hq := h.raise_skip (w := side x z) Q hf hg hw.2.2.2
  have hmem : evalE f (side x z) ∈ evalL f r.dom := mem_evalL.mpr ⟨_,hw.2.1,rfl⟩
  simp only [eval_side] at he hf hg hp hq hmem
  exact hb.path _ _ _ _ (h.four hw.1) he hf hg hmem (h.graph _ hmem) hp hq

end Tuza.Local
