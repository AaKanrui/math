import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace BapatUpper

noncomputable def mag (k : ℕ) : ℝ := ((k : ℝ) + 7) / 3

theorem power_bound (k : ℕ) :
    (mag k ^ 4 + 1) / (4 : ℝ) ^ (k + 5) < 1 / 32 := by
  induction k with
  | zero => norm_num [mag]
  | succ k ih =>
    have hn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hb : 0 ≤ mag k := by unfold mag; positivity
    have hbs : 0 ≤ mag (k+1) := by unfold mag; positivity
    have hr : mag (k+1) ≤ (8/7 : ℝ) * mag k := by
      unfold mag
      push_cast
      linarith
    have hp0 := pow_le_pow_left₀ hbs hr 4
    have hp : mag (k+1)^4 ≤ (8/7 : ℝ)^4 * mag k^4 := by
      simpa only [mul_pow] using hp0
    have hc : (8/7 : ℝ)^4 ≤ 4 := by norm_num
    have hp2 := mul_le_mul_of_nonneg_right hc (pow_nonneg hb 4)
    have h : mag (k+1)^4 + 1 ≤ 4 * (mag k^4 + 1) := by linarith
    have hd : 0 < (4 : ℝ)^ (k+5) := by positivity
    have he : 0 < (4 : ℝ)^ (k+1+5) := by positivity
    apply (div_lt_iff₀ he).mpr
    have hi := (div_lt_iff₀ hd).mp ih
    change mag (k+1)^4 + 1 < (1/32) * (4 : ℝ)^(k+1+5)
    rw [show k + 1 + 5 = (k+5)+1 by omega, pow_succ (4 : ℝ) (k+5)]
    linarith

theorem trace_gap (n : ℝ) (hn : 9 ≤ n) :
    1 / 32 ≤ ((n-4)/4+4*((n-2)/3))/(n-1) - 1 - (n-2)/(3*(n-1)) := by
  have h : n-1 ≠ 0 := by linarith
  have he :
      ((n-4)/4+4*((n-2)/3))/(n-1) - 1 - (n-2)/(3*(n-1))
        = (n-8)/(4*(n-1)) := by field_simp; ring
  rw [he]
  apply (le_div_iff₀ (by linarith : 0 < 4*(n-1))).mpr
  linarith

theorem binomial_term (n : ℝ) (hn : 9 ≤ n) :
    ((n-2)/3)^4 / (n*(n-1)*(n-2)*(n-3)/24) < (n-2)/(3*(n-1)) := by
  have h2 : 0 < n-2 := by linarith
  have h1 : 0 < n-1 := by linarith
  have h3 : 0 < n-3 := by linarith
  have h0 : 0 < n := by linarith
  have hh : (n-2)^2 < n*(n-3) := by nlinarith
  have hmul : 8*(n-2)^2 < 9*(n*(n-3)) := by nlinarith [mul_pos h0 h3]
  have hm := mul_lt_mul_of_pos_left hmul (mul_pos h1 (pow_pos h2 2))
  apply (div_lt_div_iff₀ (by positivity : 0 < n*(n-1)*(n-2)*(n-3)/24)
    (by positivity : 0 < 3*(n-1))).mpr
  linear_combination hm / 216


/-- The complete scalar inequality for the two-polygon argument for n = k+9.
    The fourth binomial coefficient is written as its polynomial expression. -/
theorem family_arithmetic (k : ℕ) :
    let n : ℝ := (k : ℝ) + 9
    let C : ℝ := n*(n-1)*(n-2)*(n-3)/24
    let b : ℝ := (n-2)/3
    1 + b^4/C + (b^4 + 1/C)/(4 : ℝ)^(k+5) <
      ((n-4)/4 + 4*b)/(n-1) := by
  dsimp
  set n : ℝ := (k : ℝ) + 9 with hn_def
  have hn : 9 ≤ n := by unfold n; have h : 0 ≤ (k : ℝ) := Nat.cast_nonneg k; linarith
  set C := n*(n-1)*(n-2)*(n-3)/24
  set b := (n-2)/3
  change 1 + b^4/C + (b^4 + 1/C)/4^(k+5) < ((n-4)/4 + 4*b)/(n-1)
  have hC : 1 ≤ C := by
    unfold C
    have h1 : 1 ≤ n-1 := by linarith
    have h2 : 1 ≤ n-2 := by linarith
    have h3 : 4 ≤ n-3 := by linarith
    have h4 : 6 ≤ n := by linarith
    have a : 6 ≤ n*(n-1) := by
      nlinarith [mul_nonneg (show 0 ≤ n by linarith) (show 0 ≤ (n-1)-1 by linarith)]
    have a' : 6 ≤ n*(n-1)*(n-2) := by
      nlinarith [mul_nonneg (show 0 ≤ n*(n-1) by linarith) (show 0 ≤ (n-2)-1 by linarith)]
    have a'' : 24 ≤ n*(n-1)*(n-2)*(n-3) := by
      nlinarith [mul_nonneg (show 0 ≤ n*(n-1)*(n-2) by linarith) (show 0 ≤ (n-3)-4 by linarith)]
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 24)).mpr (by simpa using a'')
  have ht : b^4/C < (n-2)/(3*(n-1)) := binomial_term n hn
  have hg : 1/32 ≤ ((n-4)/4 + 4*b)/(n-1) - 1 - (n-2)/(3*(n-1)) := trace_gap n hn
  have hC' : 1 / C ≤ 1 := (div_le_iff₀ (by linarith : 0 < C)).mpr (by simpa using hC)
  have hm : mag k = b := by simp [mag, b, hn_def]; ring
  have hpow := power_bound k
  rw [hm] at hpow
  have hdiv : (b^4 + 1/C)/(4 : ℝ)^(k+5) ≤ (b^4+1)/(4 : ℝ)^(k+5) :=
    div_le_div_of_nonneg_right (add_le_add_left hC' _) (by positivity)
  linarith

#print axioms family_arithmetic
end BapatUpper
