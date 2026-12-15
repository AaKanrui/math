import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Tuza Addendum G: the averaging certificate

This file formalizes the numerical certificate, not the existence of the
graph-dependent data satisfying its hypotheses. The nonnegativity of
`critical` is required only after averaging, not at each outcome.
-/

noncomputable section

namespace Tuza.ChargedCertificate

open scoped BigOperators

/-- Free coordinates of the combinatorial calculation. -/
structure State where
  a : ℝ
  m : ℝ
  p : ℝ
  D₀ : ℝ
  alpha : ℝ
  x : ℝ
  c₃ : ℝ
  D : ℝ
  sigma : ℝ
  r : ℝ
  d : ℝ
  v : ℝ

variable (k tau : ℝ) (s : State)

def eta : ℝ := k - s.a - s.m
def t : ℝ := s.m - s.p
def delta : ℝ := 72 * k - 27 * tau
def j : ℝ := 4 * k + 6 * eta k s - 2 * s.a - s.p - tau
def cp : ℝ := 3 * k - tau - 2 * j k tau s + s.alpha + 14 * eta k s + s.sigma
def cu : ℝ := j k tau s + s.c₃ - 5 * eta k s - s.alpha - s.sigma
def w : ℝ := s.D - s.c₃
def g : ℝ := delta k tau - 12 * eta k s - 9 * s.r - s.d - 3 * s.D - 2 * s.alpha - 2 * s.x
def matchingSlack : ℝ := s.x - s.v + 2 * s.alpha + s.r - cp k tau s - t s + s.sigma
def u : ℝ := 3 * k - s.a - tau - s.alpha
def chargeSlack : ℝ := g k tau s + 4 * s.r - 2 * u k tau s + 2 * s.x
def critical : ℝ := s.v + cu k tau s + (3 / 2) * s.c₃ - 2 * j k tau s + 2 * s.D₀

def contribution : ℝ :=
  180 * eta k s + 4 * s.alpha + 4 * s.sigma + 53 * s.r + 9 * s.d + 2 * s.v +
  4 * g k tau s + 8 * matchingSlack k tau s + 12 * (s.D - s.D₀) + 15 * w s +
  2 * (s.alpha + s.sigma - t s) + 5 * chargeSlack k tau s

theorem certificate_identity :
    624 * k - 235 * tau = contribution k tau s + 6 * critical k tau s := by
  unfold contribution critical chargeSlack matchingSlack g w u cp cu j t delta eta
  ring

/-- Two graph inequalities in Addendum G imply its charge slack inequality. -/
theorem chargeSlack_nonnegative (n : ℝ) (hr : n ≤ s.r)
    (hg : 2 * (u k tau s - s.x) - 4 * n ≤ g k tau s) :
    0 ≤ chargeSlack k tau s := by
  unfold chargeSlack
  linarith

/-- Addendum E: the cover bound and the regional matching bound imply (E1). -/
theorem matchingSlack_nonnegative (rho : ℝ)
    (hcover : cp k tau s ≤ s.x - s.v + 2 * rho + s.r)
    (hsub : rho ≤ s.alpha)
    (hregion : t s - s.sigma ≤ s.alpha - rho) :
    0 ≤ matchingSlack k tau s := by
  unfold matchingSlack
  linarith

/-- The improvement over the 8/3 coefficient, not a proof of the factor 2. -/
theorem coefficient_gap : (624 : ℚ) / 235 = 8 / 3 - 8 / 705 := by norm_num

/-- The pointwise graph inequalities required by the certificate. -/
structure Pointwise : Prop where
  eta_nonneg : 0 ≤ eta k s
  alpha_nonneg : 0 ≤ s.alpha
  sigma_nonneg : 0 ≤ s.sigma
  r_nonneg : 0 ≤ s.r
  d_nonneg : 0 ≤ s.d
  v_nonneg : 0 ≤ s.v
  g_nonneg : 0 ≤ g k tau s
  matching_nonneg : 0 ≤ matchingSlack k tau s
  d_gap_nonneg : 0 ≤ s.D - s.D₀
  w_nonneg : 0 ≤ w s
  region_nonneg : 0 ≤ s.alpha + s.sigma - t s
  charge_nonneg : 0 ≤ chargeSlack k tau s

theorem contribution_nonnegative (h : Pointwise k tau s) :
    0 ≤ contribution k tau s := by
  obtain ⟨hη, ha, hs, hr, hd, hv, hg, hm, hD, hw, ht, hT⟩ := h
  unfold contribution
  linarith

/-- G follows from pointwise nonnegativity and one averaged inequality. -/
theorem bound_of_certificate {ι : Type*} (outcomes : Finset ι) (μ : ι → ℝ)
    (state : ι → State) (hμ : ∀ i ∈ outcomes, 0 ≤ μ i)
    (mass : ∑ i ∈ outcomes, μ i = 1)
    (hlocal : ∀ i ∈ outcomes, Pointwise k tau (state i))
    (hcritical : 0 ≤ ∑ i ∈ outcomes, μ i * critical k tau (state i)) :
    235 * tau ≤ 624 * k := by
  have hpos : 0 ≤ ∑ i ∈ outcomes, μ i * contribution k tau (state i) :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hμ i hi)
      (contribution_nonnegative k tau (state i) (hlocal i hi)))
  have hsum : 624 * k - 235 * tau =
      (∑ i ∈ outcomes, μ i * contribution k tau (state i)) +
        6 * (∑ i ∈ outcomes, μ i * critical k tau (state i)) := by
    calc
      624 * k - 235 * tau = (∑ i ∈ outcomes, μ i) * (624 * k - 235 * tau) := by
        rw [mass, one_mul]
      _ = ∑ i ∈ outcomes, μ i * (624 * k - 235 * tau) := by rw [Finset.sum_mul]
      _ = ∑ i ∈ outcomes,
          (μ i * contribution k tau (state i) + 6 * (μ i * critical k tau (state i))) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [certificate_identity k tau (state i)]
        ring
      _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]
  linarith

#print axioms certificate_identity
#print axioms chargeSlack_nonnegative
#print axioms matchingSlack_nonnegative
#print axioms coefficient_gap
#print axioms bound_of_certificate

end Tuza.ChargedCertificate
