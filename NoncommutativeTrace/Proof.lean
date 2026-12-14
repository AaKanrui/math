import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

/- Chapter: SpectralTrace. -/

/-!
# Two spectral comparisons for MO 431996

The data are squared moduli of entries in spectral bases. This formalizes
the finite-array theorem, not the reduction from operator functional calculus.
See solution.en.md for the precise dictionary and hypotheses.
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
