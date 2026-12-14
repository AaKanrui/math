import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.BigOperators
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/- Chapter: SpectralTrace. -/

/-!
# Two spectral comparisons for MO 431996

The opening sections prove finite-array inequalities. The final sections
prove the operator inequality and the sharp scalar window directly; see
`trace_inequality` and `row_test_sharp`.
-/

namespace MathResearch.SpectralTrace

open scoped BigOperators
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The reciprocal first moment times the rms is at least one.
Prove the squared form directly by averaging a scalar cubic. -/
lemma reciprocal_moment (p c : κ → ℝ) (r : ℝ)
    (hp : ∀ k, 0 ≤ p k) (hc : ∀ k, 0 < c k) (hr : 0 < r)
    (hm : ∑ k, p k = 1) (he : ∑ k, p k / c k = r) :
    1 ≤ (∑ k, p k * c k ^ 2) * r ^ 2 := by
  have h : ∑ k, 3 * r * p k ≤
      ∑ k, ((p k * c k ^ 2) * r ^ 3 + 2 * (p k / c k)) := by
    apply Finset.sum_le_sum
    intro k _
    have hpos := hc k
    have h0 := mul_nonneg (hp k) (mul_nonneg (sq_nonneg (r * c k - 1))
      (show 0 ≤ r * c k + 2 by positivity))
    field_simp
    apply (le_div_iff₀ hpos).2
    nlinarith only [h0]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, hm, he] at h
  apply le_of_mul_le_mul_right _ hr
  nlinarith only [h]

/-- One diagonal entry of R (X+Y) R = I, with the nonnegative
off-diagonal contributions kept as slack. The second moment is the
matching diagonal entry of C² = X+Y. -/
structure Row (κ : Type*) [Fintype κ] (c : κ → ℝ) (x q a : ℝ) where
  p : κ → ℝ
  r : ℝ
  slack : ℝ
  weights : ∀ k, 0 ≤ p k
  mass : ∑ k, p k = 1
  invMean : ∑ k, p k / c k = r
  moment : ∑ k, p k * c k ^ 2 = x + q
  pos : 0 < r
  other : 0 ≤ slack
  balance : x * r ^ 2 + a + slack = 1

lemma harmonic_row {x q a : ℝ} {c : κ → ℝ} (hc : ∀ k, 0 < c k)
    (hx : 0 ≤ x) (hq : 0 ≤ q) (d : Row κ c x q a) : (x + q) * a ≤ q := by
  have h := reciprocal_moment d.p c d.r d.weights hc d.pos d.mass d.invMean
  rw [d.moment] at h
  have h1 : a ≤ 1 - x * d.r ^ 2 := by linarith only [d.balance, d.other]
  have h2 : (x + q) * a ≤ q := by
    nlinarith only [mul_le_mul_of_nonneg_left h1 (add_nonneg hx hq),
      mul_le_mul_of_nonneg_left h hx]
  exact h2

lemma row_bound {x q a : ℝ} {c : κ → ℝ} (hc : ∀ k, 0 < c k)
    (hx : 0 ≤ x) (hq : 0 ≤ q) (d : Row κ c x q a) : x * a ≤ q := by
  have h2 := harmonic_row hc hx hq d
  rcases le_total 0 a with h3 | h3
  · nlinarith only [h2, mul_nonneg hq h3]
  · exact (mul_nonpos_of_nonneg_of_nonpos hx h3).trans hq

/-- The diagonal identity R² (X+Y) R² = R² in squared-modulus form.
No estimate about the fractional powers is assumed. -/
lemma contraction {z x : ℝ} (hz : 0 ≤ z) (h : x * z ^ 2 ≤ z) : x * z ≤ 1 := by
  rcases hz.eq_or_lt with hz | hz
  · simp [← hz]
  apply le_of_mul_le_mul_right _ hz
  nlinarith only [h]

/-- The chord through two nonnegative nodes of a fractional power
has nonnegative slope and intercept. -/
lemma chord {s l u : ℝ} (hs : 0 < s) (hs' : s < 1) (hl : 0 ≤ l) (hu : l ≤ u) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ t : ℝ, t = l ∨ t = u → t ^ s = a + b * t := by
  rcases hu.eq_or_lt with h | h
  · refine ⟨l ^ s, 0, Real.rpow_nonneg hl _, le_rfl, ?_⟩
    intro t ht
    rcases ht with rfl | rfl <;> simp [h]
  have hd : 0 < u - l := sub_pos.mpr h
  have hu0 : 0 < u := hl.trans_lt h
  have hmul : l * u ^ s ≤ u * l ^ s := by
    rcases hl.eq_or_lt with hl | hl
    · simp [← hl, Real.zero_rpow hs.ne']
    have hpow := Real.rpow_le_rpow_of_nonpos hl h.le (sub_nonpos.mpr hs'.le)
    rw [Real.rpow_sub_one hu0.ne', Real.rpow_sub_one hl.ne'] at hpow
    simpa [mul_comm] using (div_le_div_iff₀ hu0 hl).mp hpow
  refine ⟨(u * l ^ s - l * u ^ s) / (u - l), (u ^ s - l ^ s) / (u - l),
    div_nonneg (sub_nonneg.mpr hmul) hd.le,
    div_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hl h.le hs.le)) hd.le, ?_⟩
  intro t ht
  rcases ht with rfl | rfl <;> field_simp <;> ring

lemma split_power {s x y : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ (1 + s) * y ≤
      s * (x * (x * y ^ s)) + (1 - s) * (y ^ s * (y * x)) := by
  have hw := Real.geom_mean_le_arith_mean2_weighted hs.le
    (sub_nonneg.mpr hs'.le) hx hy (by ring)
  have hm := mul_le_mul_of_nonneg_left hw (mul_nonneg hx (Real.rpow_nonneg hy s))
  have he : y ^ s * y ^ (1 - s) = y := by
    rw [← Real.rpow_add' hy (by linarith : s + (1 - s) ≠ 0),
      show s + (1 - s) = 1 by ring, Real.rpow_one]
  rw [Real.rpow_add' hx (by linarith : 1 + s ≠ 0), Real.rpow_one]
  calc
    _ = x * y ^ s * (x ^ s * y ^ (1 - s)) := by
      calc
        _ = x * x ^ s * (y ^ s * y ^ (1 - s)) := by rw [he]
        _ = _ := by ring
    _ ≤ _ := hm.trans_eq (by ring)

/-- Array comparison. U and V denote squared moduli, not amplitudes.
Only single-row and single-column first moments and the row contraction
are used. -/
theorem two_levels {s l u : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hl : 0 ≤ l) (hlu : l ≤ u) (x y : ι → ℝ) (U V : ι → ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, y j = l ∨ y j = u)
    (hU : ∀ i j, 0 ≤ U i j) (hV : ∀ i j, 0 ≤ V i j)
    (hrow : ∀ i, ∑ j, U i j = 1)
    (c : κ → ℝ) (hc : ∀ k, 0 < c k)
    (rows : ∀ i, Row κ c (x i) (∑ j, y j * U i j) (∑ j, y j * V i j))
    (cols : ∀ j, Row κ c (y j) (∑ i, x i * U i j) (∑ i, x i * V i j))
    (r2 : ∀ i, x i * (∑ j, V i j) ^ 2 ≤ ∑ j, V i j) :
    (∑ i, ∑ j, x i ^ (1 + s) * y j * V i j) ≤
      ∑ i, ∑ j, x i * y j ^ s * U i j := by
  have hy0 (j : ι) : 0 ≤ y j := by rcases hy j with h | h <;> rw [h] <;> linarith
  obtain ⟨a, b, ha, hb, hab⟩ := chord hs hs' hl hlu
  have g1 (i : ι) : x i * (∑ j, y j ^ s * V i j) ≤ ∑ j, y j ^ s * U i j := by
    have h0 := contraction (Finset.sum_nonneg (fun j _ => hV i j)) (r2 i)
    have h1 := row_bound hc (hx i)
      (Finset.sum_nonneg (fun j _ => mul_nonneg (hy0 j) (hU i j))) (rows i)
    simp_rw [fun j => hab (y j) (hy j), add_mul, Finset.sum_add_distrib,
      mul_assoc b, ← Finset.mul_sum, hrow i]
    nlinarith only [mul_le_mul_of_nonneg_left h0 ha, mul_le_mul_of_nonneg_left h1 hb]
  have g2 (j : ι) : y j * (∑ i, x i * V i j) ≤ ∑ i, x i * U i j :=
    row_bound hc (hy0 j)
      (Finset.sum_nonneg (fun i _ => mul_nonneg (hx i) (hU i j))) (cols j)
  let D := ∑ i, ∑ j, x i * y j ^ s * U i j
  have bound1 : (∑ i, ∑ j, x i * (x i * y j ^ s) * V i j) ≤ D := by
    apply Finset.sum_le_sum
    intro i _
    simp only [mul_assoc, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (g1 i) (hx i)
  have bound2 : (∑ i, ∑ j, y j ^ s * (y j * x i) * V i j) ≤ D := by
    unfold D
    rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => x i * y j ^ s * U i j)]
    apply Finset.sum_le_sum
    intro j _
    simp only [mul_comm _ (y j ^ s), mul_assoc, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (g2 j) (Real.rpow_nonneg (hy0 j) s)
  calc
    _ ≤ ∑ i, ∑ j, (s * (x i * (x i * y j ^ s) * V i j) +
        (1 - s) * (y j ^ s * (y j * x i) * V i j)) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact (mul_le_mul_of_nonneg_right
        (split_power hs hs' (hx i) (hy0 j)) (hV i j)).trans_eq (by ring)
    _ ≤ D := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      nlinarith only [mul_le_mul_of_nonneg_left bound1 hs.le,
        mul_le_mul_of_nonneg_left bound2 (sub_nonneg.mpr hs'.le)]

/-- A uniform tangent majorant for the lower half of the exponent range. -/
lemma quarter {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    a ^ t * b ≤ (a / 4 + b) * b ^ t := by
  have h : (a / b) ^ t ≤ (a / b) / 4 + 1 := by
    rcases le_total (a / b) 1 with h | h
    · exact (Real.rpow_le_one (by positivity) h ht).trans
        (le_add_of_nonneg_left (by positivity))
    · have h' := Real.rpow_le_rpow_of_exponent_le h ht'
      rw [← Real.sqrt_eq_rpow] at h'
      nlinarith only [h', sq_nonneg (Real.sqrt (a / b) - 2),
        Real.sq_sqrt (show 0 ≤ a / b by positivity)]
  rw [Real.div_rpow ha hb.le] at h
  have h' := (div_le_iff₀ (Real.rpow_pos_of_pos hb t)).mp h
  convert mul_le_mul_of_nonneg_right h' hb.le using 1
  field_simp
  ring

/-- A single row comparison when its ordinary mean q lies within
a factor four of every y. Uses no two-level or column assumption. -/
lemma narrow_row {s x q a : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hx : 0 < x) (hq : 0 < q) (ha : (x + q) * a ≤ q)
    (y w : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hm : ∑ j, w j = 1) (he : ∑ j, y j * w j = q)
    (hlo : ∀ j, q ≤ 4 * y j) (hhi : ∀ j, y j ≤ 4 * q) :
    x ^ s * a ≤ ∑ j, y j ^ s * w j := by
  have hy (j : ι) : 0 < y j := by linarith [hlo j]
  have key : x ^ s * q ≤ (x + q) * ∑ j, y j ^ s * w j := by
    rcases le_total s (1 / 2) with h | h
    · have each (j : ι) : x ^ s * q ≤ (x + q) * y j ^ s := by
        have g := quarter hx.le (hy j) hs.le h
        have step : (x / 4 + y j) * q ≤ (x + q) * y j := by
          nlinarith only [mul_le_mul_of_nonneg_left (hlo j) hx.le]
        apply le_of_mul_le_mul_right _ (hy j)
        nlinarith only [mul_le_mul_of_nonneg_right g hq.le,
          mul_le_mul_of_nonneg_right step (Real.rpow_nonneg (hy j).le s)]
      have avg := Finset.sum_le_sum (s := Finset.univ)
        (fun j _ => mul_le_mul_of_nonneg_right (each j) (hw j))
      simpa only [mul_assoc, ← Finset.mul_sum, hm, mul_one] using avg
    · have each (j : ι) : x ^ s * y j ≤ (x + q) * y j ^ s := by
        have g := quarter (hy j).le hx (sub_nonneg.mpr hs'.le)
          (by linarith : 1 - s ≤ 1 / 2)
        have step : y j ^ (1 - s) * x ≤ (x + q) * x ^ (1 - s) :=
          g.trans (mul_le_mul_of_nonneg_right (by linarith [hhi j])
            (Real.rpow_nonneg hx.le _))
        have h1 : x ^ s * x ^ (1 - s) = x := by
          rw [← Real.rpow_add hx, show s + (1 - s) = 1 by ring, Real.rpow_one]
        have h2 : y j ^ (1 - s) * y j ^ s = y j := by
          rw [← Real.rpow_add (hy j), show 1 - s + s = 1 by ring, Real.rpow_one]
        apply le_of_mul_le_mul_right _ hx
        calc
          _ = y j ^ (1 - s) * x * (x ^ s * y j ^ s) := by
            rw [show y j ^ (1 - s) * x * (x ^ s * y j ^ s) = x ^ s * (y j ^ (1 - s) * y j ^ s) * x by ring, h2]
          _ ≤ _ := (mul_le_mul_of_nonneg_right step
            (mul_nonneg (Real.rpow_nonneg hx.le s) (Real.rpow_nonneg (hy j).le s))).trans_eq
            (by rw [show (x + q) * x ^ (1 - s) * (x ^ s * y j ^ s) =
                 (x + q) * y j ^ s * (x ^ s * x ^ (1 - s)) by ring, h1])
      have avg := Finset.sum_le_sum (s := Finset.univ)
        (fun j _ => mul_le_mul_of_nonneg_right (each j) (hw j))
      simpa only [mul_assoc, ← Finset.mul_sum, he] using avg
  apply le_of_mul_le_mul_left _ (add_pos hx hq)
  nlinarith only [key, mul_le_mul_of_nonneg_left ha (Real.rpow_nonneg hx.le s)]

/-- Bounded spectral spread: arbitrarily many distinct levels allowed.
No column data or row-contraction estimate is needed here. -/
theorem bounded_spread {s m : ℝ} (hs : 0 < s) (hs' : s < 1) (hm : 0 < m)
    (x y : ι → ℝ) (U V : ι → ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, m ≤ y j ∧ y j ≤ 4 * m)
    (hU : ∀ i j, 0 ≤ U i j) (hrow : ∀ i, ∑ j, U i j = 1)
    (c : κ → ℝ) (hc : ∀ k, 0 < c k)
    (rows : ∀ i, Row κ c (x i) (∑ j, y j * U i j) (∑ j, y j * V i j)) :
    (∑ i, ∑ j, x i ^ (1 + s) * y j * V i j) ≤
      ∑ i, ∑ j, x i * y j ^ s * U i j := by
  apply Finset.sum_le_sum
  intro i _
  have hxi := hx i
  simp_rw [Real.rpow_add' hxi (by linarith : 1 + s ≠ 0), Real.rpow_one]
  simp only [mul_assoc, ← Finset.mul_sum]
  rcases hxi.eq_or_lt with hz | hp
  · simp [← hz]
  let q := ∑ j, y j * U i j
  have h1 : m ≤ q := by
    simpa only [← Finset.mul_sum, hrow i, mul_one, q] using Finset.sum_le_sum
      (s := Finset.univ) (fun j _ => mul_le_mul_of_nonneg_right (hy j).1 (hU i j))
  have h2 : q ≤ 4 * m := by
    simpa only [← Finset.mul_sum, hrow i, mul_one, q] using Finset.sum_le_sum
      (s := Finset.univ) (fun j _ => mul_le_mul_of_nonneg_right (hy j).2 (hU i j))
  have hq := hm.trans_le h1
  exact mul_le_mul_of_nonneg_left
    (narrow_row hs hs' hp hq (harmonic_row hc hp.le hq.le (rows i))
      y (U i) (hU i) (hrow i) rfl (fun j => by linarith [(hy j).1])
      (fun j => by linarith [(hy j).2])) hp.le

end MathResearch.SpectralTrace

/- Chapter: Spread16. -/

/-! Factor-sixteen spectral spread, with a purely algebraic chord estimate. -/
namespace MathResearch.SpectralTrace
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private lemma quadratic16 {m t q : ℝ} (ht : 1 ≤ t) (hu : t ≤ 4) :
    15*t*m*q ≤ (t^2*m+q)*(16*m-q+t*(q-m)) := by
  have h0 : 0 ≤ 16-t^2 := by nlinarith
  have h1 : 0 ≤ t-1 := by linarith
  have h2 : 4*(t-1)*(16-t^2) ≤ t^2*(16-t) := by
    exact (mul_le_mul_of_nonneg_right (show 4*(t-1) ≤ t^2 by
      nlinarith [sq_nonneg (t-2)]) h0).trans
        (mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg t))
  have h3 : 0 ≤ 4*m^2*(16-t^2) - m*(16-t^2)*q + q^2 := by
    nlinarith only [sq_nonneg (2*q-m*(16-t^2)), mul_nonneg (sq_nonneg (m*t)) h0]
  nlinarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg m), mul_nonneg h1 h3]

private lemma chord16 {m t x y s : ℝ} (hm : 0 < m) (ht : 1 ≤ t)
    (hu : t ≤ 4) (hx : 0 < x) (he : t^2*m = x)
    (hlo : m ≤ y) (hhi : y ≤ 16*m) (hs : 0 < s) (hl : s ≤ 1/2) :
    x^s * (16*m-y+t*(y-m)) ≤ 15*t*m*y^s := by
  have hy := hm.trans_le hlo
  have hp : 0 < t := by linarith
  rcases le_total x y with h|h
  · have ha : 16*m-y+t*(y-m) ≤ 15*t*m := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hhi)]
    exact (mul_le_mul_of_nonneg_left ha (Real.rpow_nonneg hx.le s)).trans
      ((mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx.le h hs.le)
        (show 0 ≤ 15*t*m by positivity)).trans_eq (by ring))
  have h1 : 16*m-y+t*(y-m) ≤ 3*(4*m+y) := by
    nlinarith only [mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hlo)]
  have h2 : (3*(4*m+y))^2 ≤ 225*m*y := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]
  have h3 : (x/y)^s ≤ Real.sqrt (x/y) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le ((one_le_div hy).mpr h) hl
  have h4 : Real.sqrt (x/y) * (3*(4*m+y)) ≤ 15*t*m := by
    have hh : (Real.sqrt (x/y) * (3*(4*m+y)))^2 ≤ (15*t*m)^2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      calc
        _ ≤ x/y * (225*m*y) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by rw [← he]; field_simp; ring
    nlinarith only [hh, show 0 < 15*t*m by positivity]
  have hb := (mul_le_mul_of_nonneg_right h3
      (show 0 ≤ 3*(4*m+y) by positivity)).trans h4
  rw [Real.div_rpow hx.le hy.le, div_mul_eq_mul_div] at hb
  exact (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hx.le s)).trans
    ((div_le_iff₀ (Real.rpow_pos_of_pos hy s)).mp hb)

private lemma lower16 {s m x q : ℝ} (hs : 0 < s) (hl : s ≤ 1/2)
    (hm : 0 < m) (hx : 0 < x) (hq : 0 < q) (y w : ι → ℝ)
    (hw : ∀ j, 0 ≤ w j) (ha : ∑ j, w j = 1)
    (he : ∑ j, y j * w j = q) (hy : ∀ j, m ≤ y j ∧ y j ≤ 16*m) :
    x^s*q ≤ (x+q) * ∑ j, y j ^ s * w j := by
  have hyp (i) := hm.trans_le (hy i).1
  rcases le_total x m with h|h
  · have hh : x^s ≤ ∑ j, y j^s*w j := by
      simpa only [← Finset.mul_sum, ha, mul_one] using Finset.sum_le_sum
        (s := Finset.univ) (fun j _ => mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hx.le (h.trans (hy j).1) hs.le) (hw j))
    rw [mul_comm (x^s)]
    exact mul_le_mul (by linarith) hh (by positivity) (by positivity)
  rcases le_total (16*m) x with h'|h'
  · have each (j : ι) : x^s*y j ≤ (x+q)*y j^s := by
      have hb := Real.rpow_le_rpow_of_nonpos (hyp j) ((hy j).2.trans h')
        (show s-1 ≤ 0 by linarith)
      rw [Real.rpow_sub_one hx.ne', Real.rpow_sub_one (hyp j).ne'] at hb
      exact ((div_le_div_iff₀ hx (hyp j)).mp hb).trans (by
        rw [mul_comm (y j ^ s) x]
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (hyp j).le _))
    simpa only [mul_assoc, ← Finset.mul_sum, he] using Finset.sum_le_sum
      (s := Finset.univ) (fun j _ => mul_le_mul_of_nonneg_right (each j) (hw j))
  let t := Real.sqrt (x/m)
  have hp : 0 < t := Real.sqrt_pos.2 (by positivity)
  have ht : 1 ≤ t := by
    simpa [t] using Real.sqrt_le_sqrt ((one_le_div hm).2 h)
  have hu : t ≤ 4 := by
    have hV : t^2 = x/m := Real.sq_sqrt (by positivity)
    nlinarith only [hV, (div_le_iff₀ hm).2 h']
  have ht2 : t^2*m = x := by
    rw [show t^2 = x/m from Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hm.ne']
  have avg : x^s * (16*m-q+t*(q-m)) ≤ 15*t*m * ∑ j, y j ^ s * w j := by
    have g := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      mul_le_mul_of_nonneg_right
        (chord16 hm ht hu hx ht2 (hy j).1 (hy j).2 hs hl) (hw j))
    simp only [mul_assoc (x^s), mul_assoc (15*t*m), ← Finset.mul_sum] at g
    have step : (∑ j, (16*m-y j+t*(y j-m))*w j) = 16*m-q+t*(q-m) := by
      simp only [add_mul, sub_mul, mul_assoc t, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ha, he, mul_one]
    rw [step] at g
    exact g
  have g := quadratic16 (m := m) (q := q) ht hu
  rw [ht2] at g
  apply le_of_mul_le_mul_left _ (show 0 < 15*t*m by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left g (Real.rpow_nonneg hx.le s),
    mul_le_mul_of_nonneg_left avg (add_pos hx hq).le]


/-- The high exponents follow by reciprocating x,y and tilting the weights. -/
lemma row16 {s m x q : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hm : 0 < m) (hx : 0 < x) (hq : 0 < q) (y w : ι → ℝ)
    (hw : ∀ j, 0 ≤ w j) (ha : ∑ j, w j = 1)
    (he : ∑ j, y j * w j = q) (hy : ∀ j, m ≤ y j ∧ y j ≤ 16*m) :
    x^s*q ≤ (x+q) * ∑ j, y j ^ s * w j := by
  rcases le_total s (1/2) with h | h
  · exact lower16 hs h hm hx hq y w hw ha he hy
  have hp (i) := hm.trans_le (hy i).1
  have hw' (i) : 0 ≤ y i * w i / q := div_nonneg
    (mul_nonneg (hp i).le (hw i)) hq.le
  have ha' : ∑ i, y i * w i / q = 1 := by
    rw [← Finset.sum_div, he, div_self hq.ne']
  have he' : ∑ i, (y i)⁻¹ * (y i * w i / q) = q⁻¹ := by
    simp_rw [← mul_div_assoc, inv_mul_cancel_left₀ (hp _).ne']
    rw [← Finset.sum_div, ha, one_div]
  have hy' (i) : (16*m)⁻¹ ≤ (y i)⁻¹ ∧ (y i)⁻¹ ≤ 16*(16*m)⁻¹ := by
    constructor
    · simpa only [one_div] using one_div_le_one_div_of_le (hp i) (hy i).2
    · rw [show 16*(16*m)⁻¹ = m⁻¹ by field_simp]
      simpa only [one_div] using one_div_le_one_div_of_le hm (hy i).1
  have g := lower16 (sub_pos.mpr hs') (by linarith : 1-s ≤ 1/2)
    (show 0 < (16*m)⁻¹ by positivity) (inv_pos.mpr hx) (inv_pos.mpr hq)
    (fun i => (y i)⁻¹) (fun i => y i * w i / q) hw' ha' he' hy'
  have hr (z : ℝ) (hz : 0 < z) : (z⁻¹)^(1-s) = z^s / z := by
    rw [Real.inv_rpow hz.le, ← Real.rpow_neg hz.le, neg_sub, Real.rpow_sub_one hz.ne']
  have each (i) : (y i)⁻¹ ^ (1-s) * (y i * w i / q) = y i^s * w i / q := by
    rw [hr _ (hp i)]
    have hpi := hp i
    field_simp
    ring
  simp only [hr x hx, each, ← Finset.sum_div] at g
  field_simp at g
  have hh := (div_le_div_iff₀ (show 0 < x*q by positivity) (show 0 < x*q*q by positivity)).mp g
  apply le_of_mul_le_mul_right _ (show 0 < x*q by positivity)
  nlinarith only [hh]

/-- Arbitrarily many levels within a factor sixteen are allowed, with no
further hypotheses on the columns or the size of x. -/
theorem bounded_spread16 {s m : ℝ} (hs : 0 < s) (hs' : s < 1) (hm : 0 < m)
    (x y : ι → ℝ) (U V : ι → ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, m ≤ y j ∧ y j ≤ 16*m)
    (hU : ∀ i j, 0 ≤ U i j) (hrow : ∀ i, ∑ j, U i j = 1)
    (c : κ → ℝ) (hc : ∀ k, 0 < c k)
    (rows : ∀ i, Row κ c (x i) (∑ j, y j * U i j) (∑ j, y j * V i j)) :
    (∑ i, ∑ j, x i ^ (1 + s) * y j * V i j) ≤
      ∑ i, ∑ j, x i * y j ^ s * U i j := by
  apply Finset.sum_le_sum
  intro i _
  have hxi := hx i
  simp_rw [Real.rpow_add' hxi (by linarith : 1 + s ≠ 0), Real.rpow_one]
  simp only [mul_assoc, ← Finset.mul_sum]
  rcases hxi.eq_or_lt with hz | hp
  · simp [← hz]
  let q := ∑ j, y j * U i j
  have h1 : m ≤ q := by
    simpa only [← Finset.mul_sum, hrow i, mul_one, q] using Finset.sum_le_sum
      (s := Finset.univ) (fun j _ => mul_le_mul_of_nonneg_right (hy j).1 (hU i j))
  have hq := hm.trans_le h1
  have key := row16 hs hs' hm hp hq y (U i) (hU i) (hrow i) rfl hy
  have ha := harmonic_row hc hp.le hq.le (rows i)
  apply mul_le_mul_of_nonneg_left _ hp.le
  apply le_of_mul_le_mul_left _ (add_pos hp hq)
  nlinarith only [key, mul_le_mul_of_nonneg_left ha (Real.rpow_nonneg hp.le s)]

#print axioms bounded_spread16
end MathResearch.SpectralTrace

/- Chapter: SpreadHalf. -/

namespace MathResearch.SpectralTrace
open scoped BigOperators
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

/-- At exponent 1/2 the sharp uniform spread for the scalar-row method.
The interval is [u²,v²] and (u+v)² ≤ 16uv is the threshold. -/
theorem half_row {x q a u v : ℝ}
    (hx : 0 ≤ x) (hq : 0 < q) (hu : 0 < u) (huv : u ≤ v)
    (hspread : (u+v)^2 ≤ 16*u*v)
    (y w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hm : ∑ j, w j = 1)
    (he : ∑ j, y j*w j = q)
    (hy : ∀ j, u^2 ≤ y j ∧ y j ≤ v^2)
    (ha : (x+q)*a ≤ q) :
    Real.sqrt x*a ≤ ∑ j, Real.sqrt (y j)*w j := by
  have hv : 0 < v := hu.trans_le huv
  have hsuv : (Real.sqrt (u*v))^2 = u*v := Real.sq_sqrt (by positivity)
  have hroot : u+v ≤ 4*Real.sqrt (u*v) := by
    by_contra! h
    have hh := mul_pos (sub_pos.mpr h)
      (show 0 < u+v+4*Real.sqrt (u*v) by positivity)
    nlinarith only [hh, hsuv, hspread]
  have key (j : J) : y j + u*v ≤ (u+v)*Real.sqrt (y j) := by
    have hyj : 0 ≤ y j := (sq_nonneg u).trans (hy j).1
    have hy_sq := Real.sq_sqrt hyj
    have hleft : u ≤ Real.sqrt (y j) := by
      simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg hu.le] using Real.sqrt_le_sqrt (hy j).1
    have hright : Real.sqrt (y j) ≤ v := by
      simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg hv.le] using Real.sqrt_le_sqrt (hy j).2
    nlinarith only [hy_sq, mul_nonneg (sub_nonneg.mpr hleft) (sub_nonneg.mpr hright)]
  have avg : q + u*v ≤ (u+v) * ∑ j, Real.sqrt (y j)*w j := by
    have h := Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => mul_le_mul_of_nonneg_right (key j) (hw j))
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
      hm, mul_one, he] at h
    simpa only [add_mul] using h
  have hsq := Real.sq_sqrt hq.le
  have ham : 2 * Real.sqrt (u*v) * Real.sqrt q ≤ q+u*v := by
    nlinarith only [sq_nonneg (Real.sqrt (u*v) - Real.sqrt q), hsq, hsuv]
  have hJ : Real.sqrt q / 2 ≤ ∑ j, Real.sqrt (y j)*w j := by
    apply le_of_mul_le_mul_left _ (add_pos hu hv)
    nlinarith only [ham, avg, mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg q)]
  have hX : Real.sqrt x * a ≤ Real.sqrt q / 2 := by
    have hp := add_pos_of_nonneg_of_pos hx hq
    have hXsq := Real.sq_sqrt hx
    have hA : 2 * Real.sqrt x * Real.sqrt q ≤ x+q := by
      nlinarith only [sq_nonneg (Real.sqrt x - Real.sqrt q), hsq, hXsq]
    apply le_of_mul_le_mul_left _ hp
    nlinarith only [mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg x),
      mul_le_mul_of_nonneg_right hA (Real.sqrt_nonneg q),
      congrArg (fun z : ℝ => Real.sqrt x * z) hsq]
  exact hX.trans hJ

theorem half_spread {u v : ℝ} (hu : 0 < u) (huv : u ≤ v)
    (hspread : (u+v)^2 ≤ 16*u*v)
    (x : I → ℝ) (y : J → ℝ) (U V : I → J → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, u^2 ≤ y j ∧ y j ≤ v^2)
    (hU : ∀ i j, 0 ≤ U i j) (hrow : ∀ i, ∑ j, U i j = 1)
    (c : K → ℝ) (hc : ∀ k, 0 < c k)
    (rows : ∀ i, Row K c (x i) (∑ j, y j * U i j) (∑ j, y j * V i j)) :
    (∑ i, ∑ j, x i ^ (1 + (1/2:ℝ)) * y j * V i j) ≤
      ∑ i, ∑ j, x i * y j ^ (1/2:ℝ) * U i j := by
  apply Finset.sum_le_sum
  intro i _
  simp_rw [Real.rpow_add' (hx i) (by norm_num : 1 + (1/2:ℝ) ≠ 0),
    Real.rpow_one, ← Real.sqrt_eq_rpow, mul_assoc, ← Finset.mul_sum]
  let q := ∑ j, y j * U i j
  have hq₀ : u^2 ≤ q := by
    simpa only [← Finset.mul_sum, hrow i, mul_one, q] using Finset.sum_le_sum
      (s := Finset.univ) (fun j _ => mul_le_mul_of_nonneg_right (hy j).1 (hU i j))
  have hq : 0 < q := (sq_pos_of_pos hu).trans_le hq₀
  exact mul_le_mul_of_nonneg_left
    (half_row (hx i) hq hu huv hspread y (U i) (hU i) (hrow i) rfl hy
      (harmonic_row hc (hx i) hq.le (rows i))) (hx i)

/-- Expression of the interval condition directly in the endpoint ratio. -/
theorem half_window_iff {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    (u+v)^2 ≤ 16*u*v ↔ v/u ≤ 7+4*Real.sqrt 3 := by
  have hr := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hlarge : (3:ℝ)/2 < Real.sqrt 3 := by
    by_contra! hn
    nlinarith only [hr, hn, mul_nonneg (Real.sqrt_nonneg 3) (sub_nonneg.mpr hn)]
  have hsmall : 7-4*Real.sqrt 3 < 1 := by linarith
  have hpos : 0 < v-(7-4*Real.sqrt 3)*u := by
    nlinarith only [huv, mul_lt_mul_of_pos_right hsmall hu]
  have hfac : (u+v)^2-16*u*v =
      (v-(7+4*Real.sqrt 3)*u)*(v-(7-4*Real.sqrt 3)*u) := by
    nlinarith only [congrArg (fun z : ℝ => z*u^2) hr]
  rw [← sub_nonpos, hfac, div_le_iff₀ hu]
  exact ⟨fun h => by
      by_contra! hn
      exact (not_lt_of_ge h) (mul_pos (sub_pos.mpr hn) hpos),
    fun h => mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hpos.le⟩

/-- A two-node scalar witness to failure beyond the sharp interval.
No realizability as actual operator row data is asserted. -/
theorem half_window_obstruction {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hspread : 16*u*v < (u+v)^2) :
    (v/(u+v))*u + (u/(u+v))*v < Real.sqrt (u*v)/2 := by
  have hp := add_pos hu hv
  have hr := Real.sq_sqrt (show 0 ≤ u*v by positivity)
  have hroot : 4*Real.sqrt (u*v) < u+v := by
    by_contra! hn
    have ht := mul_nonneg (sub_nonneg.mpr hn)
      (show 0 ≤ 4*Real.sqrt (u*v) + (u+v) by positivity)
    nlinarith only [ht, hr, hspread]
  apply lt_of_mul_lt_mul_right _ hp.le
  calc
    _ = 2*u*v := by
      field_simp
      ring
    _ < (Real.sqrt (u*v)/2)*(u+v) := by
      nlinarith only [hr, mul_lt_mul_of_pos_right hroot
        (Real.sqrt_pos.2 (mul_pos hu hv))]

#print axioms half_window_iff
#print axioms half_window_obstruction
#print axioms half_row
#print axioms half_spread
end MathResearch.SpectralTrace


noncomputable section
open Matrix Complex
open scoped BigOperators Matrix ComplexConjugate ComplexOrder
namespace MathResearch.SpectralTrace
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ

/- The real part of the Hermitian form on two columns with common index i. -/
private def ip (P V W : M) (i : ι) : ℝ := ((Vᴴ * (P * W)) i i).re

omit [DecidableEq ι] in
private lemma ip_symm {P : M} (hP : P.IsHermitian) (V W : M) (i : ι) :
    ip P V W i = ip P W V i := by
  have he : (Vᴴ * (P * W))ᴴ = Wᴴ * (P * V) := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hP.eq, Matrix.mul_assoc]
  unfold ip
  rw [← he]
  simp

private lemma ip_nn {P : M} (hP : P.PosSemidef) (V : M) (i : ι) :
    0 ≤ ip P V V i := by
  have h := (hP.conjTranspose_mul_mul_same V).re_dotProduct_nonneg (Pi.single i 1)
  have hstar : star (Pi.single i 1 : ι → ℂ) = (Pi.single i 1 : ι → ℂ) := by
    funext j
    by_cases e : j = i <;> simp [Pi.single_apply, e]
  rw [hstar, mulVec_single_one, single_dotProduct, one_mul, transpose_apply, Matrix.mul_assoc] at h
  exact h

private lemma quad_nonneg {a b c : ℝ} (p : ∀ t : ℝ, 0 ≤ a - 2*t*b + t^2*c) : b^2 ≤ a*c := by
  have h := discrim_le_zero (a := c) (b := -2*b) (c := a)
    (fun t => by linarith only [p t])
  unfold discrim at h
  linarith

private lemma ip_cs {P : M} (hP : P.PosSemidef) (V W : M) (i : ι) :
    ip P V W i ^ 2 ≤ ip P V V i * ip P W W i := by
  refine quad_nonneg fun t => ?_
  have h := ip_nn hP (V - (t : ℂ) • W) i
  have he := ip_symm hP.isHermitian V W i
  unfold ip at *
  simp only [conjTranspose_sub, conjTranspose_smul, Complex.star_def, conj_ofReal,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Complex.sub_re, Complex.mul_re, ofReal_im, ofReal_re, zero_mul, sub_zero] at h
  rw [← he] at h
  linarith

private def diagR (x : ι → ℝ) : M := diagonal fun i => (x i : ℂ)

private lemma ip_of_eigen {P U : M} {x : ι → ℝ} (hU : Uᴴ * U = 1)
    (h : P * U = U * diagR x) (i : ι) :
    ip P U U i = x i := by
  unfold ip
  rw [h, ← Matrix.mul_assoc, hU, one_mul]
  simp [diagR]

/-- The row comparison by three Cauchy–Schwarz inequalities. No inverse or
positive lower bound on C is needed, even if C has a kernel. -/
private theorem harmonic_operator {A B C U : M} {x : ι → ℝ}
    (ha : A.PosSemidef) (hc : C.PosSemidef) (hab : A+B=1)
    (hu : Uᴴ * U = 1) (he : (C*A*C)*U = U*diagR x)
    (i : ι) (hx : 0 < x i) :
    (x i + ip (C*B*C) U U i) * ip B U U i ≤ ip (C*B*C) U U i := by
  let W := A*(C*U)
  have hw : C*W = U*diagR x := by simpa only [W, Matrix.mul_assoc] using he
  have hwu : ip C U W i = x i := by
    unfold ip
    rw [hw, ← Matrix.mul_assoc, hu, one_mul]
    simp [diagR]
  have hxx : ip A (C*U) (C*U) i = x i := by
    have h := ip_of_eigen hu he i
    simpa only [ip, Matrix.mul_assoc, conjTranspose_mul, hc.isHermitian.eq] using h
  have hww : ip C W W i = x i * ip A U (C*U) i := by
    have hw' : Wᴴ = Uᴴ * C * A := by
      simp only [W, conjTranspose_mul, hc.isHermitian.eq, ha.isHermitian.eq]
    rw [ip_symm ha.isHermitian]
    unfold ip
    rw [hw, ← Matrix.mul_assoc, hw', conjTranspose_mul, hc.isHermitian.eq]
    simp only [diagR, mul_diagonal, Complex.mul_re, ofReal_re, ofReal_im, mul_zero,
      sub_zero, Matrix.mul_assoc]
    ring
  have hAB : ip A U U i + ip B U U i = 1 := by
    unfold ip
    rw [← Complex.add_re, ← Matrix.add_apply, ← Matrix.mul_add, ← Matrix.add_mul, hab,
      one_mul, hu]
    simp
  have hCC : ip (1 : M) (C*U) (C*U) i = x i + ip (C*B*C) U U i := by
    rw [← ip_of_eigen hu he i]
    unfold ip
    rw [one_mul, ← Complex.add_re, ← Matrix.add_apply, ← Matrix.mul_add,
      ← Matrix.add_mul, ← Matrix.add_mul, ← Matrix.mul_add, hab, mul_one,
      conjTranspose_mul, hc.isHermitian.eq]
    simp only [Matrix.mul_assoc]
  have h1 := ip_cs (P := (1 : M)) Matrix.PosSemidef.one U (C*U) i
  have h2 := ip_cs hc U W i
  have h3 := ip_cs ha U (C*U) i
  rw [hCC] at h1
  have hnorm : ip (1 : M) U U i = 1 := by simp [ip,hu]
  have hdiag : ip (1 : M) U (C*U) i = ip C U U i := by simp [ip]
  rw [hnorm, hdiag, one_mul] at h1
  rw [hwu,hww] at h2
  rw [hxx] at h3
  have hl : x i ≤ ip C U U i * ip A U (C*U) i := by
    apply le_of_mul_le_mul_left _ hx
    nlinarith only [h2]
  have h4 := mul_le_mul h1 h3 (sq_nonneg _) ((sq_nonneg _).trans h1)
  have h5 := pow_le_pow_left₀ hx.le hl 2
  rw [mul_pow] at h5
  have h6 : x i ≤ (x i + ip (C*B*C) U U i) * ip A U U i := by
    apply le_of_mul_le_mul_right _ hx
    nlinarith only [h5.trans h4]
  rw [show ip B U U i = 1 - ip A U U i by linarith only [hAB]]
  linarith only [h6]


/-- Spectral synthesis of a real diagonal in a chosen orthonormal basis. -/
private def synth (U : M) (x : ι → ℝ) : M := U * diagR x * Uᴴ

private lemma synth_trace (U P : M) (x : ι → ℝ) :
    (Matrix.trace (synth U x * P)).re = ∑ i, x i * ip P U U i := by
  unfold synth
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  simp only [Matrix.trace, diag_apply, diagR, diagonal_mul, re_sum, Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, Matrix.mul_assoc, ip]

private def overlap (U V : M) (i j : ι) : ℝ := normSq ((Uᴴ * V) i j)

private lemma synth_ip (U V : M) (y : ι → ℝ) (i : ι) :
    ip (synth V y) U U i = ∑ j, y j * overlap U V i j := by
  have hr : Vᴴ * U = (Uᴴ * V)ᴴ := by simp
  unfold ip synth
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc, hr]
  rw [Matrix.mul_apply, re_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [diagR, diagonal_mul, overlap, conjTranspose_apply, Complex.star_def,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

private lemma overlap_sum {U V : M} (hu : Uᴴ * U = 1) (hv : V * Vᴴ = 1) (i : ι) :
    ∑ j, overlap U V i j = 1 := by
  have h := synth_ip U V (fun _ => 1) i
  have h1 : diagR (fun _ : ι => 1) = 1 := by simp [diagR]
  simpa [ip, synth, h1, hv, hu] using h.symm

private lemma overlap_zero {X U V : M} {x : ι → ℝ} (hh : X.IsHermitian)
    (he : X*U=U*diagR x) {i j : ι} (hx : 0 < x i)
    (hker : ∀ k, (X*V) k j = 0) : overlap U V i j = 0 := by
  have hl : Uᴴ * X = diagR x * Uᴴ := by
    have h := congrArg Matrix.conjTranspose he
    have hstar : star (fun i => (x i : ℂ)) = (fun i => (x i : ℂ)) := by
      funext k; simp
    simpa [conjTranspose_mul, hh.eq, diagR, hstar] using h
  have hz : ((diagR x) * (Uᴴ * V)) i j = 0 := by
    rw [← Matrix.mul_assoc, ← hl, Matrix.mul_assoc, Matrix.mul_apply]
    simp [hker]
  simp only [diagR, diagonal_mul] at hz
  have hz' := (mul_eq_zero.mp hz).resolve_left (Complex.ofReal_ne_zero.mpr hx.ne')
  simp [overlap,hz']

/-- Real powers are defined by the spectral theorem applied to Hermitian matrices. -/
def spow {P : M} (hP : P.IsHermitian) (s : ℝ) : M :=
  synth hP.eigenvectorUnitary (fun i => hP.eigenvalues i ^ s)

private lemma synth_eq {P : M} (hP : P.IsHermitian) :
    P = synth hP.eigenvectorUnitary hP.eigenvalues := hP.spectral_theorem

/-- A spectral band for the restriction of CBC to the support of C.
In the ambient space, the only excluded eigenvectors are in the kernel of C. -/
def SupportedBand (C : M) {Y : M} (hY : Y.IsHermitian) (m L : ℝ) : Prop :=
  ∀ j, (m ≤ hY.eigenvalues j ∧ hY.eigenvalues j ≤ L) ∨
    ∀ k, (C * (hY.eigenvectorUnitary : M)) k j = 0

omit [DecidableEq ι] in
lemma sandwich {P C : M} (hp : P.PosSemidef) (hc : C.PosSemidef) :
    (C * P * C).PosSemidef := by
  simpa only [hc.isHermitian.eq] using hp.conjTranspose_mul_mul_same C

/-- Sufficient scalar test on the entire band. -/
def RowTest (ι : Type*) [Fintype ι] (s m L : ℝ) : Prop :=
  ∀ (x q a : ℝ) (_ : 0 < x) (_ : 0 < q) (y w : ι → ℝ)
    (_ : ∀ j, 0 ≤ w j) (_ : ∑ j, w j = 1)
    (_ : ∑ j, y j * w j = q) (_ : ∀ j, m ≤ y j ∧ y j ≤ L)
    (_ : (x+q)*a ≤ q), x^s*a ≤ ∑ j, y j^s*w j

/-- Operator-to-scalar reduction including singular C and arbitrary multiplicities.
The hypotheses are on A, B, C and the spectral band, not on row arrays. -/
theorem matrix_of_row_test {s m L : ℝ} (hs : 0 < s) (hm : 0 < m) (hl : m ≤ L)
    (ht : RowTest ι s m L)
    {A B C : M} (ha : A.PosSemidef) (hb : B.PosSemidef) (hc : C.PosSemidef)
    (hab : A + B = 1)
    (hband : SupportedBand C (sandwich hb hc).isHermitian m L) :
    (Matrix.trace (spow (sandwich ha hc).isHermitian (1+s) * B)).re ≤
    (Matrix.trace ((C*A*C) * spow (sandwich hb hc).isHermitian s)).re := by
  let X := C*A*C
  let Y := C*B*C
  have hX : X.IsHermitian := (sandwich ha hc).isHermitian
  have hY : Y.IsHermitian := (sandwich hb hc).isHermitian
  let U : M := hX.eigenvectorUnitary
  let V : M := hY.eigenvectorUnitary
  let x := hX.eigenvalues
  let y := hY.eigenvalues
  have hu : Uᴴ * U = 1 := unitary.coe_star_mul_self hX.eigenvectorUnitary
  have hv : V * Vᴴ = 1 := unitary.coe_mul_star_self hY.eigenvectorUnitary
  have su : X = synth U x := synth_eq hX
  have sv : Y = synth V y := synth_eq hY
  have he : X*U = U*diagR x := by
    rw [su,synth, Matrix.mul_assoc, hu, mul_one]
  change (Matrix.trace (synth U (fun i => x i ^ (1+s)) * B)).re ≤
    (Matrix.trace (X * synth V (fun j => y j ^ s))).re
  rw [su, synth_trace, synth_trace]
  apply Finset.sum_le_sum
  intro i _
  have hx : 0 ≤ x i := (sandwich ha hc).eigenvalues_nonneg i
  rw [Real.rpow_add' hx (by linarith : 1+s ≠ 0), Real.rpow_one, mul_assoc]
  rcases hx.eq_or_lt with hz | hp
  · simp [← hz]
  apply mul_le_mul_of_nonneg_left _ hp.le
  let w := overlap U V i
  let z := fun j => if m ≤ y j ∧ y j ≤ L then y j else m
  have hz (j) : m ≤ z j ∧ z j ≤ L := by
    unfold z; split
    · assumption
    · exact ⟨le_rfl,hl⟩
  have hprod (j) (g : ℝ → ℝ) : g (z j) * w j = g (y j) * w j := by
    rcases hband j with hy | hk
    · exact congrArg (fun t => g t * w j) (if_pos hy)
    · have hker : ∀ k, (X*V) k j = 0 := by
        intro k
        rw [show X = C*A*C from rfl, Matrix.mul_assoc, Matrix.mul_apply]
        simp [V, hk]
      have hn : w j = 0 := overlap_zero hX he hp hker
      simp [hn]
  have hw : ∀ j, 0 ≤ w j := fun j => Complex.normSq_nonneg _
  have hmass : ∑ j, w j = 1 := overlap_sum hu hv i
  have hmean : ∑ j, z j * w j = ip Y U U i := by
    rw [sv, synth_ip]
    exact Finset.sum_congr rfl fun j _ => hprod j id
  have hpq : 0 < ip Y U U i := by
    apply hm.trans_le
    rw [← hmean]
    simpa only [← Finset.mul_sum, hmass, mul_one] using
      Finset.sum_le_sum (s := Finset.univ) (fun j _ => mul_le_mul_of_nonneg_right (hz j).1 (hw j))
  refine (ht _ _ _ hp hpq z w hw hmass hmean hz (harmonic_operator ha hc hab hu he i hp)).trans_eq ?_
  rw [synth_ip]
  exact Finset.sum_congr rfl fun j _ => hprod j (fun t => t^s)


omit [DecidableEq ι] in
theorem row_test16 {s m : ℝ} (hs : 0 < s) (hs' : s < 1) (hm : 0 < m) :
    RowTest ι s m (16*m) := by
  intro x q a hx hq y w hw hw1 hq' hy ha
  have key := row16 hs hs' hm hx hq y w hw hw1 hq' hy
  apply le_of_mul_le_mul_left _ (add_pos hx hq)
  nlinarith only [key, mul_le_mul_of_nonneg_left ha (Real.rpow_nonneg hx.le s)]

omit [DecidableEq ι] in
theorem row_test_half {u v : ℝ} (hu : 0 < u) (huv : u ≤ v)
    (hspread : (u+v)^2 ≤ 16*u*v) :
    RowTest ι (1/2) (u^2) (v^2) := by
  intro x q a hx hq y w hw hw1 hq' hy ha
  simpa only [Real.sqrt_eq_rpow] using half_row hx.le hq hu huv hspread y w hw hw1 hq' hy ha

/-- Matrix trace inequality for every 0 < s < 1 on a factor-16 window. -/
theorem matrix_trace16 {s m : ℝ} (hs : 0 < s) (hs' : s < 1) (hm : 0 < m)
    {A B C : M} (ha : A.PosSemidef) (hb : B.PosSemidef) (hc : C.PosSemidef)
    (hab : A + B = 1)
    (hband : SupportedBand C (sandwich hb hc).isHermitian m (16*m)) :
    (Matrix.trace (spow (sandwich ha hc).isHermitian (1+s) * B)).re ≤
    (Matrix.trace ((C*A*C) * spow (sandwich hb hc).isHermitian s)).re :=
  matrix_of_row_test hs hm (by linarith) (row_test16 hs hs' hm) ha hb hc hab hband

/-- Matrix square-root inequality under the sharp scalar-test condition. -/
theorem matrix_trace_half {u v : ℝ} (hu : 0 < u) (huv : u ≤ v)
    (hspread : v/u ≤ 7+4*Real.sqrt 3)
    {A B C : M} (ha : A.PosSemidef) (hb : B.PosSemidef) (hc : C.PosSemidef)
    (hab : A + B = 1)
    (hband : SupportedBand C (sandwich hb hc).isHermitian (u^2) (v^2)) :
    (Matrix.trace (spow (sandwich ha hc).isHermitian (1+1/2) * B)).re ≤
    (Matrix.trace ((C*A*C) * spow (sandwich hb hc).isHermitian (1/2))).re :=
  matrix_of_row_test (by norm_num) (sq_pos_of_pos hu) (pow_le_pow_left₀ hu.le huv 2)
    (row_test_half hu huv ((half_window_iff hu huv).mpr hspread)) ha hb hc hab hband

#print axioms matrix_trace16
#print axioms matrix_trace_half
end MathResearch.SpectralTrace

end


noncomputable section
open Real

namespace MathResearch.SpectralTrace
variable {ι : Type*} [Fintype ι]

private lemma log_pair {s t p q : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s+t=1)
    (hp : 0 < p) (hq : 0 < q) :
    s * (log p - log s) + t * (log q - log t) ≤ log (p+q) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show p/s ∈ Set.Ioi (0:ℝ) from div_pos hp hs)
    (show q/t ∈ Set.Ioi (0:ℝ) from div_pos hq ht) hs.le ht.le hst
  simpa only [smul_eq_mul, log_div hp.ne' hs.ne', log_div hq.ne' ht.ne',
    mul_div_cancel₀ _ hs.ne', mul_div_cancel₀ _ ht.ne'] using h

private lemma weighted_chord {s R α β z : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hr : 1 < R) (hα : α + β = 1) (hβ : α + R*β = R^s) (hz : 1 ≤ z) (hz' : z ≤ R) :
    α + β*z ≤ z^s := by
  let p := (R-z)/(R-1)
  let q := (z-1)/(R-1)
  have hR : 0 < R-1 := by linarith
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr hz') hR.le
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr hz) hR.le
  have hpq : p+q=1 := by unfold p q; field_simp
  have hm : p*1 + q*R = z := by unfold p q; field_simp; ring
  have h := (Real.concaveOn_rpow hs.le hs'.le).2
    (show (1:ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr zero_le_one)
    (show R ∈ Set.Ici (0:ℝ) from Set.mem_Ici.mpr (zero_le_one.trans hr.le))
    hp hq hpq
  simp only [smul_eq_mul, hm, one_rpow] at h
  refine le_trans (le_of_eq ?_) h
  calc
    _ = (p+q)*α + β*(p*1+q*R) := by rw [hpq, hm]; ring
    _ = p*(α+β) + q*(α+R*β) := by ring
    _ = _ := by rw [hα, hβ]

private lemma row_from_chord {s R α β m : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hr : 1 < R) (hm : 0 < m) (ha : 0 < α) (hb : 0 < β)
    (hα : α + β = 1) (hβ : α+R*β = R^s)
    (hedge : 2 * (s*log s + (1-s)*log (1-s)) ≤ s*log β + (1-s)*log α) :
    RowTest ι s m (R*m) := by
  intro x q a hx hq y w hw hmass hmean hy hrow
  have hms := Real.rpow_pos_of_pos hm s
  have hxs := Real.rpow_pos_of_pos hx s
  have hpoint (j) : m^s * (α + β*(y j/m)) ≤ (y j)^s := by
    have hj := hy j
    have h := weighted_chord hs hs' hr hα hβ ((one_le_div hm).mpr hj.1)
      ((div_le_iff₀ hm).mpr hj.2)
    have h' := mul_le_mul_of_nonneg_left h hms.le
    rwa [Real.div_rpow (hm.le.trans hj.1) hm.le, mul_div_cancel₀ _ hms.ne'] at h'
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => mul_le_mul_of_nonneg_right (hpoint j) (hw j))
  have hlinear : ∑ j, m^s * (α + β*(y j/m)) * w j = m^s * (β * (q/m) + α) := by
    calc
      _ = ∑ j, (m^s*β/m * (y j * w j) + m^s*α * w j) :=
        Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hmean,hmass]; ring
  rw [hlinear] at hsum
  have ht : 0 < 1-s := by linarith
  have hi := log_pair hs ht (by ring) hx hq
  have hj := log_pair hs ht (by ring) (mul_pos hb (div_pos hq hm)) ha
  rw [log_mul hb.ne' (div_pos hq hm).ne', log_div hq.ne' hm.ne'] at hj
  have hpos := add_pos (mul_pos hb (div_pos hq hm)) ha
  have hmain : x^s*q ≤ (x+q) * (m^s * (β*(q/m)+α)) := by
    apply (log_le_log_iff (mul_pos hxs hq) (mul_pos (add_pos hx hq) (mul_pos hms hpos))).mp
    rw [log_mul hxs.ne' hq.ne', log_mul (add_pos hx hq).ne' (mul_pos hms hpos).ne',
      log_mul hms.ne' hpos.ne', log_rpow hm, log_rpow hx]
    linarith only [hi,hj,hedge]
  refine le_trans ?_ hsum
  apply le_of_mul_le_mul_left _ (add_pos hx hq)
  linarith only [mul_le_mul_of_nonneg_left hrow hxs.le, hmain]


private lemma sinh_partition {s t a : ℝ} (ha : 0 < a) (hst : s+t=1) :
    sinh (a*t)*exp (a*s)/sinh a + sinh (a*s)*exp (-(a*t))/sinh a = 1 := by
  have hne := (sinh_pos_iff.mpr ha).ne'
  rw [← add_div, div_eq_one_iff_eq hne, sinh_eq, sinh_eq, sinh_eq]
  simp only [div_mul_eq_mul_div, sub_mul, ← Real.exp_add]
  rw [show a*t+a*s=a by nlinarith, show -(a*t)+a*s=a*s+ -(a*t) by ring,
    show -(a*s)+ -(a*t)= -a by nlinarith]
  ring

def windowF (a t : ℝ) := t * log (sinh (a*t)/t^2)

private theorem row_from_window {s m a : ℝ} (hs : 0 < s) (hs' : s < 1) (hm : 0 < m)
    (ha : 0 < a) (hf : log (sinh a) ≤ windowF a s + windowF a (1-s)) :
    RowTest ι s m (exp (2*a)*m) := by
  let t := 1-s
  have ht : 0 < t := sub_pos.mpr hs'
  have hst : s+t=1 := by unfold t; ring
  have hr := Real.one_lt_exp_iff.mpr (show 0 < 2*a by positivity)
  have hp := sinh_pos_iff.mpr ha
  have hps := sinh_pos_iff.mpr (mul_pos ha hs)
  have hpt := sinh_pos_iff.mpr (mul_pos ha ht)
  let α := sinh (a*t)*exp (a*s)/sinh a
  let β := sinh (a*s)*exp (-(a*t))/sinh a
  have ha' : 0 < α := div_pos (mul_pos hpt (exp_pos _)) hp
  have hb' : 0 < β := div_pos (mul_pos hps (exp_pos _)) hp
  apply row_from_chord hs hs' hr hm ha' hb' (sinh_partition ha hst)
  · rw [← Real.exp_mul]
    have hz := sinh_partition (s := t) (t := s) ha (by linarith)
    calc
      α + exp (2*a) * β = exp (2*a*s) *
          (sinh (a*s)*exp (a*t)/sinh a + sinh (a*t)*exp (-(a*s))/sinh a) := by
        unfold α β
        simp only [mul_add, ← mul_div_assoc, mul_left_comm (exp _) (sinh _), ← Real.exp_add]
        rw [show 2*a + -(a*t) = 2*a*s + a*t by nlinarith,
          show 2*a*s + -(a*s) = a*s by ring]
        ring
      _ = _ := by rw [hz, mul_one]
  · change log (sinh a) ≤ windowF a s + windowF a t at hf
    change 2 * (s*log s + t*log t) ≤ s*log β + t*log α
    unfold windowF at hf
    rw [log_div hps.ne' (pow_ne_zero _ hs.ne'), log_div hpt.ne' (pow_ne_zero _ ht.ne'),
      log_pow, log_pow] at hf
    unfold β α
    rw [log_div (mul_pos hps (exp_pos _)).ne' hp.ne', log_div (mul_pos hpt (exp_pos _)).ne' hp.ne',
        log_mul hps.ne' (exp_pos _).ne', log_mul hpt.ne' (exp_pos _).ne', log_exp, log_exp]
    norm_num at hf
    linarith only [hf, congrArg (fun z => z * log (sinh a)) hst]


open Set Filter Topology

private def cothR (a t : ℝ) := cosh (a*t) / sinh (a*t)
private def F1 (a t : ℝ) := log (sinh (a*t)/t^2) + a*t*cothR a t - 2
private def F2 (a t : ℝ) := 2*a*cothR a t - 2/t - a^2*t/sinh (a*t)^2
private def F3 (a t : ℝ) := 2/t^2 - 3*a^2/sinh (a*t)^2 + 2*a^3*t*cothR a t/sinh (a*t)^2
private def F4 (a t : ℝ) :=
    8*a^3*cothR a t/sinh (a*t)^2 - 2*a^4*t/sinh (a*t)^4 -
      4*a^4*t*cothR a t^2/sinh (a*t)^2 - 4/t^3

section
variable {a t : ℝ}

private lemma dmul (a t : ℝ) : HasDerivAt (fun z => a*z) a t := by
  simpa using (hasDerivAt_id' t).const_mul a

private lemma dcoth (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (cothR a) (-a / sinh (a*t)^2) t := by
  have hp := sinh_pos_iff.mpr (mul_pos ha ht)
  convert (dmul a t).cosh.div (dmul a t).sinh hp.ne' using 1
  congr 1
  linear_combination a * (cosh_sq_sub_sinh_sq (a*t))

private lemma dF (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (windowF a) (F1 a t) t := by
  have hp := sinh_pos_iff.mpr (mul_pos ha ht)
  have hi := hasDerivAt_id' t
  have hl := ((dmul a t).sinh.div (hi.pow 2) (pow_ne_zero 2 ht.ne')).log
    (div_pos hp (sq_pos_of_pos ht)).ne'
  convert hi.mul hl using 1
  unfold F1 cothR
  norm_num
  field_simp
  ring

private lemma dF1 (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (F1 a) (F2 a t) t := by
  have hp := sinh_pos_iff.mpr (mul_pos ha ht)
  have hi := hasDerivAt_id' t
  have hl := ((dmul a t).sinh.div (hi.pow 2) (pow_ne_zero 2 ht.ne')).log
    (div_pos hp (sq_pos_of_pos ht)).ne'
  convert (hl.add ((dmul a t).mul (dcoth ha ht))).sub_const 2 using 1
  unfold F2 cothR
  norm_num
  field_simp
  ring

private lemma dF2 (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (F2 a) (F3 a t) t := by
  have hp := sinh_pos_iff.mpr (mul_pos ha ht)
  have hi := hasDerivAt_id' t
  have hf := ((dcoth ha ht).const_mul (2*a)).sub ((hasDerivAt_const t (2:ℝ)).div hi ht.ne')
  convert hf.sub ((dmul (a^2) t).div ((dmul a t).sinh.pow 2) (pow_ne_zero 2 hp.ne')) using 1
  unfold F3 cothR
  norm_num
  field_simp
  ring

private lemma dF3 (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (F3 a) (F4 a t) t := by
  have hp := sinh_pos_iff.mpr (mul_pos ha ht)
  have hq := (dmul a t).sinh.pow 2
  have hi := hasDerivAt_id' t
  have hf := ((hasDerivAt_const t (2:ℝ)).div (hi.pow 2) (pow_ne_zero 2 ht.ne')).sub
    ((hasDerivAt_const t (3*a^2)).div hq (pow_ne_zero 2 hp.ne'))
  convert hf.add (((dmul (2*a^3) t).mul (dcoth ha ht)).div hq (pow_ne_zero 2 hp.ne')) using 1
  unfold F4 cothR
  norm_num
  field_simp
  ring

private lemma F4_nonpos (ha : 0 < a) (ht : 0 < t) : F4 a t ≤ 0 := by
  have hp := sinh_pos_iff.mpr (mul_pos ha ht)
  have hs := self_le_sinh_iff.mpr (mul_pos ha ht).le
  have hsq := pow_le_pow_left₀ (mul_pos ha ht).le hs 2
  have hfac :
      - F4 a t * (t^3*sinh (a*t)^4) =
        4 * (a*t)^2 * (a*t*cosh (a*t)-sinh (a*t))^2 +
        4 * sinh (a*t)^2 * (sinh (a*t)^2 - (a*t)^2) + 2*(a*t)^4 := by
    unfold F4 cothR
    field_simp
    ring
  apply neg_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (show 0 < t^3*sinh (a*t)^4 by positivity)
  rw [hfac]
  have hn := sub_nonneg.mpr hsq
  positivity

end


private lemma F_cont {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    ContinuousAt (windowF a) t := by
  rcases ht.eq_or_lt with h | hp
  · subst t
    have h : Tendsto (fun t : ℝ => sinh (a*t) / t) (𝓝[≠] 0) (𝓝 a) := by
      simpa [div_eq_mul_inv, mul_comm, smul_eq_mul] using (dmul a 0).sinh.tendsto_slope_zero
    have hid : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hlim := (hid.mul (h.log ha.ne')).sub ((continuous_mul_log.tendsto 0).mono_left
      (show (𝓝[≠] (0:ℝ)) ≤ 𝓝 0 from nhdsWithin_le_nhds))
    apply continuousWithinAt_compl_self.mp
    change Tendsto (windowF a) (𝓝[≠] 0) (𝓝 (windowF a 0))
    have he : Tendsto (fun t : ℝ => t * log (sinh (a*t) / t) - t * log t)
        (𝓝[≠] 0) (𝓝 (windowF a 0)) := by simpa [windowF] using hlim
    refine he.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht'
    have hn : t ≠ 0 := ht'
    have hne := sinh_ne_zero.mpr (mul_ne_zero ha.ne' hn)
    unfold windowF
    rw [log_div hne hn, log_div hne (pow_ne_zero _ hn), log_pow]
    norm_num
    ring
  · exact (dF ha hp).continuousAt

private lemma F3_anti {a : ℝ} (ha : 0 < a) : AntitoneOn (F3 a) (Ioi 0) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := F4 a) (convex_Ioi _)
  · exact fun x hx => (dF3 ha hx).continuousAt.continuousWithinAt
  · exact fun x hx => (dF3 ha (interior_subset hx)).hasDerivWithinAt
  · exact fun x hx => F4_nonpos ha (interior_subset hx)

private lemma valley_exclusion {D E G : ℝ → ℝ}
    (hD : ContinuousOn D (Icc (1/2) 1)) (hm : D (1/2) = 0) (he : D 1 = 0)
    (he0 : E (1/2) = 0)
    (hd : ∀ t ∈ Ico (1/2) 1, HasDerivAt D (E t) t)
    (he' : ∀ t ∈ Ico (1/2) 1, HasDerivAt E (G t) t)
    (hg : AntitoneOn G (Ico (1/2) 1))
    {s : ℝ} (hs : 1/2 ≤ s) (hs' : s < 1) : 0 ≤ D s := by
  rcases hs.eq_or_lt with h | hp
  · rw [← h, hm]
  by_contra! hn
  obtain ⟨u, ⟨hu, hu'⟩, heu⟩ := exists_hasDerivAt_eq_slope D E hp
    (hD.mono (Icc_subset_Icc_right hs'.le)) fun z hz => hd z ⟨hz.1.le, hz.2.trans hs'⟩
  obtain ⟨v, ⟨hv, hv'⟩, hev⟩ := exists_hasDerivAt_eq_slope D E hs'
    (hD.mono (Icc_subset_Icc_left hs)) fun z hz => hd z ⟨hs.trans hz.1.le, hz.2⟩
  have eu : E u < 0 := by
    rw [heu, hm, sub_zero]
    exact div_neg_of_neg_of_pos hn (sub_pos.mpr hp)
  have ev : 0 < E v := by
    rw [hev, he, zero_sub]
    exact div_pos (neg_pos.mpr hn) (sub_pos.mpr hs')
  have hE : ContinuousOn E (Ico (1/2) 1) :=
    fun z hz => (he' z hz).continuousAt.continuousWithinAt
  have huu := hu'.trans hs'
  obtain ⟨b, ⟨hb, hb'⟩, eb⟩ := exists_hasDerivAt_eq_slope E G hu
    (hE.mono fun z hz => ⟨hz.1, hz.2.trans_lt huu⟩)
    fun z hz => he' z ⟨hz.1.le, hz.2.trans huu⟩
  obtain ⟨c, ⟨hc, hc'⟩, ec⟩ := exists_hasDerivAt_eq_slope E G (hu'.trans hv)
    (hE.mono fun z hz => ⟨hu.le.trans hz.1, hz.2.trans_lt hv'⟩)
    fun z hz => he' z ⟨hu.le.trans hz.1.le, hz.2.trans hv'⟩
  have gb : G b < 0 := by
    rw [eb, he0, sub_zero]
    exact div_neg_of_neg_of_pos eu (sub_pos.mpr hu)
  have gc : 0 < G c := by
    rw [ec]; exact div_pos (sub_pos.mpr (eu.trans ev)) (sub_pos.mpr (hu'.trans hv))
  exact not_le_of_gt (gb.trans gc) (hg ⟨hb.le,hb'.trans huu⟩
    ⟨(hu.trans hc).le,hc'.trans hv'⟩ (hb'.trans hc).le)


private theorem window_right {a s : ℝ} (ha : 0 < a) (hr : cosh (a/2) = 2)
    (hs : 1/2 ≤ s) (hs' : s < 1) :
    log (sinh a) ≤ windowF a s + windowF a (1-s) := by
  let D := fun t => windowF a t + windowF a (1-t) - log (sinh a)
  let E := fun t => F1 a t - F1 a (1-t)
  let G := fun t => F2 a t + F2 a (1-t)
  have hD : ContinuousOn D (Icc (1/2) 1) := by
    intro t h
    have h1 := F_cont ha (show 0 ≤ t by linarith [h.1])
    have h2 := (F_cont ha (sub_nonneg.mpr h.2)).comp
      (show ContinuousAt (fun z : ℝ => 1-z) t by fun_prop)
    exact ((h1.add h2).sub continuousAt_const).continuousWithinAt
  have hh : sinh a = 4*sinh (a/2) := by
    calc
      _ = sinh (2*(a/2)) := by congr 1; ring
      _ = _ := by rw [sinh_two_mul,hr]; ring
  have hm : D (1/2) = 0 := by
    unfold D windowF
    rw [show (1:ℝ)-1/2 = 1/2 by norm_num, show a*(1/2) = a/2 by ring,
      show sinh (a/2)/(1/2:ℝ)^2 = sinh a by rw [hh]; ring]
    ring
  have hd1 : D 1 = 0 := by simp [D,windowF]
  have he0 : E (1/2) = 0 := by norm_num [E]
  have hd : ∀ t ∈ Ico (1/2) 1, HasDerivAt D (E t) t := by
    intro t h
    have h1 := dF ha (show 0 < t by linarith [h.1])
    have h2 := (dF ha (sub_pos.mpr h.2)).comp t ((hasDerivAt_id' t).const_sub 1)
    simpa [D,E,Function.comp_def, sub_eq_add_neg] using (h1.add h2).sub_const (log (sinh a))
  have he : ∀ t ∈ Ico (1/2) 1, HasDerivAt E (G t) t := by
    intro t h
    have h1 := dF1 ha (show 0 < t by linarith [h.1])
    have h2 := (dF1 ha (sub_pos.mpr h.2)).comp t ((hasDerivAt_id' t).const_sub 1)
    simpa [E,G,Function.comp_def] using h1.sub h2
  have hg : ∀ t ∈ Ico (1/2) 1, HasDerivAt G (F3 a t - F3 a (1-t)) t := by
    intro t h
    have h1 := dF2 ha (show 0 < t by linarith [h.1])
    have h2 := (dF2 ha (sub_pos.mpr h.2)).comp t ((hasDerivAt_id' t).const_sub 1)
    simpa [G,Function.comp_def,sub_eq_add_neg] using h1.add h2
  have hg' : AntitoneOn G (Ico (1/2) 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => F3 a t - F3 a (1-t))
      (convex_Ico _ _)
    · exact fun t h => (hg t h).continuousAt.continuousWithinAt
    · exact fun t h => (hg t (interior_subset h)).hasDerivWithinAt
    · intro t h
      have ht : t ∈ Ico (1/2:ℝ) 1 := interior_subset h
      exact sub_nonpos.mpr (F3_anti ha (show 0 < 1-t by linarith [ht.2])
        (show 0 < t by linarith [ht.1]) (by linarith [ht.1]))
  exact sub_nonneg.mp (valley_exclusion hD hm hd1 he0 hd he hg' hs hs')

theorem window_all {a s : ℝ} (ha : 0 < a) (hr : cosh (a/2) = 2)
    (hs : 0 < s) (hs' : s < 1) :
    log (sinh a) ≤ windowF a s + windowF a (1-s) := by
  rcases le_total (1/2) s with h | h
  · exact window_right ha hr h hs'
  · have hh := window_right ha hr (s := 1-s) (by linarith) (by linarith)
    rwa [sub_sub_cancel, add_comm (windowF a (1-s))] at hh


private lemma critical : ∃ a : ℝ, 0<a ∧ cosh (a/2)=2 ∧ exp (2*a) = 97+56*√3 := by
  let p := 2+√3
  have hp : 1<p := by unfold p; linarith [Real.sqrt_nonneg 3]
  have hp0 : 0<p := by linarith
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hInv : p⁻¹ = 2 - √3 := by
    apply inv_eq_of_mul_eq_one_right
    unfold p
    nlinarith
  refine ⟨2 * log p, mul_pos (by norm_num) (log_pos hp), ?_, ?_⟩
  · rw [show 2*log p /2 = log p by ring, cosh_eq, exp_neg, exp_log hp0,hInv]; unfold p; ring
  · rw [show 2*(2*log p) = (↑(4:ℕ):ℝ)*log p by norm_num; ring, Real.exp_nat_mul,exp_log hp0]
    unfold p
    linear_combination (√3 ^2 + 8*√3+27)*hs


/-- The sharp scalar-test window, valid simultaneously for all interior exponents. -/
theorem row_test_sharp {s m : ℝ} (hs : 0 < s) (hs' : s < 1) (hm : 0 < m) :
    RowTest ι s m ((97+56*Real.sqrt 3)*m) := by
  obtain ⟨a,ha,hr,hv⟩ := critical
  rw [← hv]
  exact row_from_window hs hs' hm ha (window_all ha hr hs hs')

open scoped Matrix ComplexOrder
variable [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ

/-- The matrix trace inequality in the full sharp scalar-test window, without
a nonsingularity assumption on C. Beyond this window the scalar test can fail;
this is not a counterexample to the operator inequality. -/
theorem matrix_trace_sharp {s m L : ℝ} (hs : 0 < s) (hs' : s < 1) (hm : 0 < m)
    (hspread : L/m ≤ 97+56*Real.sqrt 3)
    {A B C : M} (ha : A.PosSemidef) (hb : B.PosSemidef) (hc : C.PosSemidef)
    (hab : A + B = 1)
    (hband : SupportedBand C (sandwich hb hc).isHermitian m L) :
    (Matrix.trace (spow (sandwich ha hc).isHermitian (1+s) * B)).re ≤
    (Matrix.trace ((C*A*C) * spow (sandwich hb hc).isHermitian s)).re := by
  have hupper : m ≤ (97+56*Real.sqrt 3)*m := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg 3) hm.le]
  refine matrix_of_row_test hs hm hupper (row_test_sharp hs hs' hm) ha hb hc hab ?_
  intro j
  rcases hband j with h|h
  · exact Or.inl ⟨h.1,h.2.trans ((div_le_iff₀ hm).mp hspread)⟩
  · exact Or.inr h

#print axioms row_test_sharp
#print axioms matrix_trace_sharp



private lemma spow_hermitian {P : M} (hP : P.IsHermitian) (s : ℝ) :
    (spow hP s).IsHermitian := by
  let d : ι → ℝ := fun j => hP.eigenvalues j ^ s
  have hh : (diagR d).IsHermitian := Matrix.isHermitian_diagonal_iff.mpr
    (fun i => by simp [IsSelfAdjoint])
  change ((hP.eigenvectorUnitary : M) * diagR d * (hP.eigenvectorUnitary : M)ᴴ)ᴴ =
    (hP.eigenvectorUnitary : M) * diagR d * (hP.eigenvectorUnitary : M)ᴴ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_mul, hh.eq, Matrix.mul_assoc]

omit [DecidableEq ι] in
private lemma trace_prod_real {P Q : M} (hP : P.IsHermitian) (hQ : Q.IsHermitian) :
    (Matrix.trace (P*Q)).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [← Complex.star_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hP.eq, hQ.eq,
    Matrix.trace_mul_comm]

/-- Full complex trace formulation. Each product has real trace even if its
factors do not commute. Matrix powers are spectral powers on the ambient space. -/
theorem trace_inequality {s m L : ℝ} (hs : 0 < s) (hs' : s < 1) (hm : 0 < m)
    (hspread : L/m ≤ 97+56*Real.sqrt 3)
    {A B C : M} (ha : A.PosSemidef) (hb : B.PosSemidef) (hc : C.PosSemidef)
    (hab : A + B = 1)
    (hband : SupportedBand C (sandwich hb hc).isHermitian m L) :
    Matrix.trace (spow (sandwich ha hc).isHermitian (1+s) * B) ≤
    Matrix.trace ((C*A*C) * spow (sandwich hb hc).isHermitian s) := by
  refine Complex.le_def.mpr ⟨matrix_trace_sharp hs hs' hm hspread ha hb hc hab hband, ?_⟩
  rw [trace_prod_real (spow_hermitian _ _) hb.isHermitian,
    trace_prod_real (sandwich ha hc).isHermitian (spow_hermitian _ _)]

#print axioms trace_inequality


/-- Two endpoint atoms suffice to refute the scalar test above the cutoff.
No matrix counterexample is claimed. -/
theorem row_test_failure {m L : ℝ} (hm : 0 < m)
    (hspread : 97+56*Real.sqrt 3 < L/m) :
    ¬ RowTest (Fin 2) (1/2) m L := by
  have hl := (lt_div_iff₀ hm).mp hspread
  have hml : m < L := by nlinarith [mul_nonneg (Real.sqrt_nonneg 3) hm.le]
  let u := Real.sqrt m
  let v := Real.sqrt L
  have hu : 0 < u := Real.sqrt_pos.mpr hm
  have hv : 0 < v := Real.sqrt_pos.mpr (hm.trans hml)
  have huv : u ≤ v := Real.sqrt_le_sqrt hml.le
  have hu2 : u^2 = m := Real.sq_sqrt hm.le
  have hv2 : v^2 = L := Real.sq_sqrt (hm.trans hml).le
  have hbad : 16*u*v < (u+v)^2 := by
    by_contra! hn
    have hratio := (div_le_iff₀ hu).mp ((half_window_iff hu huv).mp hn)
    have he := pow_le_pow_left₀ hv.le hratio 2
    have haux : (7+4*√3)^2 = 97+56*√3 := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
    rw [mul_pow, hu2, hv2, haux] at he
    exact (not_le_of_gt hl) he
  have ht := half_window_obstruction hu hv hbad
  have hsum := add_pos hu hv
  intro H
  have hr := H (u*v) (u*v) (1/2) (mul_pos hu hv) (mul_pos hu hv)
    ![m,L] ![v/(u+v),u/(u+v)]
    (by intro j; fin_cases j <;> simp <;> positivity)
    (by simp [Fin.sum_univ_two]; field_simp; ring)
    (by simp [Fin.sum_univ_two]; rw [← hu2, ← hv2]; field_simp; ring)
    (by intro j; fin_cases j <;> simp [hml.le])
    (by linarith)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← Real.sqrt_eq_rpow] at hr
  change Real.sqrt (u*v) * (1/2) ≤ u * (v/(u+v)) + v * (u/(u+v)) at hr
  linarith only [ht,hr]

#print axioms row_test_failure

end MathResearch.SpectralTrace
end

