import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic

/- Chapter: WeightedJohnson. -/

/-!
# Weighted Johnson graph: exact complex sum-of-squares certificate

The finite set of oriented exchanges counts each undirected edge twice.
The quadratic form is the real part of the Hermitian adjacency form.
No normalization is imposed until the final corollary.
-/

namespace WeightedJohnson

open Finset Complex
open scoped ComplexConjugate
variable {α : Type*} [Fintype α] [DecidableEq α]
abbrev Dart (α : Type*) := Finset α × α × α

def vertices (α : Type*) [Fintype α] (k : ℕ) : Finset (Finset α) :=
  univ.powersetCard k

def fan (S : Finset α) : Finset (Dart α) :=
  (S ×ˢ Sᶜ).image (fun p => (S, p))

def darts (α : Type*) [Fintype α] [DecidableEq α] (k : ℕ) : Finset (Dart α) :=
  (vertices α k).biUnion fan

def rev (e : Dart α) : Dart α :=
  (insert e.2.2 (e.1.erase e.2.1), e.2.2, e.2.1)

variable {k : ℕ}

omit [DecidableEq α] in
@[simp] lemma mem_vertices {S : Finset α} : S ∈ vertices α k ↔ S.card = k := by
  simp [vertices]

@[simp] lemma mem_darts {S : Finset α} {i j : α} :
    (S, i, j) ∈ darts α k ↔ S.card = k ∧ i ∈ S ∧ j ∉ S := by
  simp [darts, fan]

lemma rev_mem (e : Dart α) (he : e ∈ darts α k) : rev e ∈ darts α k := by
  rcases e with ⟨S,i,j⟩
  obtain ⟨hc,hi,hj⟩ := mem_darts.mp he
  have hne : i ≠ j := by rintro rfl; contradiction
  have hj' : j ∉ S.erase i := fun h => hj (mem_of_mem_erase h)
  unfold rev
  dsimp only
  refine mem_darts.mpr ⟨?_, mem_insert_self _ _, ?_⟩
  · rw [card_insert_of_not_mem hj', card_erase_add_one hi, hc]
  · simp [hne]

lemma rev_rev (e : Dart α) (he : e ∈ darts α k) : rev (rev e) = e := by
  rcases e with ⟨S,i,j⟩
  obtain ⟨_,hi,hj⟩ := mem_darts.mp he
  have hj' : j ∉ S.erase i := fun h => hj (mem_of_mem_erase h)
  simp only [rev, erase_insert hj', insert_erase hi]

lemma sum_rev (k : ℕ) (f : Dart α → ℝ) :
    ∑ e ∈ darts α k, f (rev e) = ∑ e ∈ darts α k, f e :=
  sum_bij' (fun e _ => rev e) (fun e _ => rev e) rev_mem rev_mem rev_rev rev_rev
    (fun _ _ => rfl)

lemma sum_darts (k : ℕ) (f : Dart α → ℝ) :
    ∑ e ∈ darts α k, f e =
      ∑ S ∈ vertices α k, ∑ i ∈ S, ∑ j ∈ Sᶜ, f (S, i, j) := by
  unfold darts
  rw [sum_biUnion]
  · refine sum_congr rfl fun S _ => ?_
    unfold fan
    rw [sum_image, sum_product]
    · intro p _ q _ h
      exact congrArg Prod.snd h
  · intro S _ T _ hST
    apply disjoint_left.mpr
    intro e h1 h2
    obtain ⟨p,_,rfl⟩ := mem_image.mp h1
    obtain ⟨q,_,he⟩ := mem_image.mp h2
    exact hST (congrArg Prod.fst he.symm)

/-- Squared ℓ² mass on the k-slice. -/
noncomputable def mass (k : ℕ) (u : Finset α → ℂ) : ℝ :=
  ∑ S ∈ vertices α k, normSq (u S)

/-- Real part of ⟨u,Au⟩, with A[S,T]=wᵢ conj(wⱼ) for T=S-i+j. -/
noncomputable def form (k : ℕ) (w : α → ℂ) (u : Finset α → ℂ) : ℝ :=
  ∑ e ∈ darts α k, (conj (u e.1) * w e.2.1 * conj (w e.2.2) * u (rev e).1).re

noncomputable def cost (k : ℕ) (w : α → ℂ) (u : Finset α → ℂ) (e : Dart α) : ℝ :=
  ((k : ℝ) * normSq (w e.2.1) + ((Fintype.card α - k : ℕ) : ℝ) * normSq (w e.2.2))
    * normSq (u e.1)

noncomputable def defect (k : ℕ) (w : α → ℂ) (u : Finset α → ℂ) (e : Dart α) : ℝ :=
  (k : ℝ) * normSq (conj (w e.2.1) * u e.1 - conj (w e.2.2) * u (rev e).1) +
  ((Fintype.card α - k : ℕ) : ℝ) *
    normSq (w e.2.2 * u e.1 - w e.2.1 * u (rev e).1)

lemma cost_sum (k : ℕ) (w : α → ℂ) (u : Finset α → ℂ) :
    ∑ e ∈ darts α k, cost k w u e =
    (k : ℝ) * ((Fintype.card α - k : ℕ) : ℝ) * (∑ i, normSq (w i)) * mass k u := by
  unfold mass
  rw [sum_darts, mul_sum]
  apply sum_congr rfl
  intro S hS
  have hc := mem_vertices.mp hS
  rw [← sum_add_sum_compl S (fun i => normSq (w i))]
  simp only [cost, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum, card_compl, hc]
  ring

lemma defect_expand (k : ℕ) (w : α → ℂ) (u : Finset α → ℂ) (e : Dart α)
    :
    defect k w u e = cost k w u e + cost k w u (rev e) -
      2 * ((k : ℝ) + ((Fintype.card α - k : ℕ) : ℝ)) *
        (conj (u e.1) * w e.2.1 * conj (w e.2.2) * u (rev e).1).re := by
  simp only [defect, cost, normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im]
  simp only [rev]
  ring

lemma defect_nonneg (k : ℕ) (w : α → ℂ) (u : Finset α → ℂ) (e : Dart α) :
    0 ≤ defect k w u e :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg _) (normSq_nonneg _))
    (mul_nonneg (Nat.cast_nonneg _) (normSq_nonneg _))

/-- Exact complex SOS identity, with every edge counted in both directions. -/
theorem sos (hk : k ≤ Fintype.card α) (w : α → ℂ) (u : Finset α → ℂ) :
    ∑ e ∈ darts α k, defect k w u e =
      2 * ((k : ℝ) * ((Fintype.card α - k : ℕ) : ℝ) * (∑ i, normSq (w i)) * mass k u
        - (Fintype.card α : ℝ) * form k w u) := by
  have hc : (k : ℝ) + ((Fintype.card α - k : ℕ) : ℝ) = (Fintype.card α : ℝ) := by
    exact_mod_cast Nat.add_sub_of_le hk
  simp_rw [defect_expand, hc]
  rw [sum_sub_distrib, sum_add_distrib, sum_rev, cost_sum, ← Finset.mul_sum]
  unfold form
  ring

/-- Upper bound for every test vector. -/
theorem bound (hk : k ≤ Fintype.card α) (w : α → ℂ) (u : Finset α → ℂ) :
    (Fintype.card α : ℝ) * form k w u ≤
      (k : ℝ) * ((Fintype.card α - k : ℕ) : ℝ) * (∑ i, normSq (w i)) * mass k u := by
  have h := sum_nonneg (s := darts α k) (fun e _ => defect_nonneg k w u e)
  rw [sos hk] at h
  linarith

lemma cross_eq (hk : 0 < k) (hn : k < Fintype.card α) (w : α → ℂ)
    (u : Finset α → ℂ) {S : Finset α} (hu : u S ≠ 0) {i j : α}
    (hd : defect k w u (S,i,j) = 0) : normSq (w i) = normSq (w j) := by
  have hp : 0 < (k : ℝ) := by exact_mod_cast hk
  have hq : 0 < ((Fintype.card α - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hn
  unfold defect at hd
  rcases (add_eq_zero_iff_of_nonneg
    (mul_nonneg hp.le (normSq_nonneg _)) (mul_nonneg hq.le (normSq_nonneg _))).mp hd
    with ⟨h1,h2⟩
  have ha := sub_eq_zero.mp (normSq_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hp.ne'))
  have hb := sub_eq_zero.mp (normSq_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hq.ne'))
  dsimp only at ha hb
  apply Complex.ofReal_injective
  rw [normSq_eq_conj_mul_self, normSq_eq_conj_mul_self]
  apply mul_right_cancel₀ hu
  calc
    _ = w i * (conj (w i) * u S) := by ring
    _ = conj (w j) * (w i * u (rev (S,i,j)).1) := by rw [ha]; ring
    _ = _ := by rw [← hb]; ring

/-- Sharpness with a nonzero vector is possible only at flat magnitudes. -/
theorem flat_of_equality (hk : 0 < k) (hn : k < Fintype.card α) (w : α → ℂ)
    (u : Finset α → ℂ) (hu : ∃ S ∈ vertices α k, u S ≠ 0)
    (heq : (Fintype.card α : ℝ) * form k w u =
      (k : ℝ) * ((Fintype.card α - k : ℕ) : ℝ) * (∑ i, normSq (w i)) * mass k u) :
    ∀ i j, normSq (w i) = normSq (w j) := by
  have hz := sos hn.le w u
  rw [heq, sub_self, mul_zero] at hz
  have hd := (sum_eq_zero_iff_of_nonneg (fun e _ => defect_nonneg k w u e)).mp hz
  obtain ⟨S,hS,hU⟩ := hu
  have hs := mem_vertices.mp hS
  have hx (i j : α) (hi : i ∈ S) (hj : j ∉ S) : normSq (w i) = normSq (w j) :=
    cross_eq hk hn w u hU (hd _ (mem_darts.mpr ⟨hs, hi, hj⟩))
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < S.card by rwa [hs])
  obtain ⟨b,hb⟩ := card_pos.mp
    (show 0 < Sᶜ.card by rw [card_compl, hs]; exact Nat.sub_pos_of_lt hn)
  have hb' := mem_compl.mp hb
  have h (i : α) : normSq (w i) = normSq (w a) := by
    by_cases hi : i ∈ S
    · exact (hx i b hi hb').trans (hx a b ha hb').symm
    · exact (hx a i ha hi).symm
  exact fun i j => (h i).trans (h j).symm

/-- The extremizing vector has exactly the appropriate vertex phases. -/
noncomputable def witness (w : α → ℂ) (S : Finset α) : ℂ := ∏ i ∈ S, w i

lemma witness_defect (k : ℕ) (w : α → ℂ) (hflat : ∀ i j, normSq (w i) = normSq (w j))
    (e : Dart α) (he : e ∈ darts α k) : defect k w (witness w) e = 0 := by
  rcases e with ⟨S,i,j⟩
  obtain ⟨_,hi,hj⟩ := mem_darts.mp he
  have hj' : j ∉ S.erase i := fun h => hj (mem_of_mem_erase h)
  have heq : conj (w i) * w i = conj (w j) * w j := by
    rw [← normSq_eq_conj_mul_self, ← normSq_eq_conj_mul_self, hflat i j]
  simp only [defect, rev, witness, prod_insert hj', ← mul_prod_erase S w hi]
  rw [← mul_assoc (conj (w i)), ← mul_assoc (conj (w j)), heq,
    mul_left_comm (w j) (w i)]
  simp

theorem equality_of_flat (hk : k ≤ Fintype.card α) (w : α → ℂ)
    (hflat : ∀ i j, normSq (w i) = normSq (w j)) :
    (Fintype.card α : ℝ) * form k w (witness w) =
      (k : ℝ) * ((Fintype.card α - k : ℕ) : ℝ) * (∑ i, normSq (w i)) *
        mass k (witness w) := by
  have hz := sos hk w (witness w)
  rw [sum_eq_zero (fun e he => witness_defect k w hflat e he)] at hz
  linarith

/-- For normalized complex weights the sharp Rayleigh bound is attained
    iff all |wᵢ|² coincide. The factor n is cleared on both sides. -/
theorem extremizers (hk : 0 < k) (hn : k < Fintype.card α) (w : α → ℂ)
    (hw : ∑ i, normSq (w i) = 1) :
    (∃ u : Finset α → ℂ, (∃ S ∈ vertices α k, u S ≠ 0) ∧
      (Fintype.card α : ℝ) * form k w u =
        (k : ℝ) * ((Fintype.card α - k : ℕ) : ℝ) * mass k u) ↔
      ∀ i j, normSq (w i) = normSq (w j) := by
  constructor
  · rintro ⟨u,hu,heq⟩
    apply flat_of_equality hk hn w u hu
    rwa [hw, mul_one]
  · intro hflat
    have hne (i : α) : w i ≠ 0 := by
      intro hi
      have hz : ∑ j, normSq (w j) = 0 := sum_eq_zero (fun j _ => by
        rw [hflat j i, hi, normSq_zero])
      exact zero_ne_one (hz.symm.trans hw)
    obtain ⟨S,hS⟩ := powersetCard_nonempty.mpr
      (show k ≤ (univ : Finset α).card by rw [card_univ]; exact hn.le)
    refine ⟨witness w, ⟨S, hS, prod_ne_zero_iff.mpr fun i _ => hne i⟩, ?_⟩
    simpa only [hw, mul_one] using equality_of_flat hn.le w hflat


/-! ## Quantitative stability -/

private lemma twoTerm (a b x y : ℂ) :
    normSq (a * x - conj b * y) ≤ (normSq a + normSq b) * (normSq x + normSq y) := by
  have h : normSq (a * x - conj b * y) + normSq (b * x + conj a * y) =
      (normSq a + normSq b) * (normSq x + normSq y) := by
    simp only [normSq_apply, sub_re, sub_im, add_re, add_im, mul_re, mul_im, conj_re, conj_im]
    ring
  exact (le_add_of_nonneg_right (normSq_nonneg _)).trans_eq h

private lemma localStability (a b x y : ℂ) (hab : normSq a + normSq b ≤ 1) :
    (normSq a - normSq b)^2 * normSq x ≤
    normSq (conj a * x - conj b * y) + normSq (b * x - a * y) := by
  have ht := twoTerm a b (conj a * x - conj b * y) (b * x - a * y)
  have hid : a * (conj a * x - conj b * y) - conj b * (b * x - a * y) =
      ((normSq a - normSq b : ℝ) : ℂ) * x := by
    rw [ofReal_sub, normSq_eq_conj_mul_self, normSq_eq_conj_mul_self]; ring
  rw [hid, normSq_mul, normSq_ofReal, ← pow_two] at ht
  exact ht.trans (mul_le_of_le_one_left
    (add_nonneg (normSq_nonneg _) (normSq_nonneg _)) hab)

/-- The complete bipartite cut controls the centered mass on its two sides. -/
private lemma cutStability (S : Finset α) (z : α → ℝ) (hz : ∑ i, z i = 0)
    (b : ℝ) (hb : b ≤ S.card) (hc : b ≤ Sᶜ.card) :
    b * ∑ i, z i ^ 2 ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, (z i - z j)^2 := by
  have hz' : (∑ i ∈ Sᶜ, z i) = -∑ i ∈ S, z i := by
    rw [eq_neg_iff_add_eq_zero, sum_compl_add_sum, hz]
  have hex : (∑ i ∈ S, ∑ j ∈ Sᶜ, (z i - z j)^2) =
      Sᶜ.card * (∑ i ∈ S, z i ^ 2) + S.card * (∑ i ∈ Sᶜ, z i ^ 2) +
      2 * (∑ i ∈ S, z i)^2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
      ← mul_sum, ← sum_mul, hz']
    ring
  rw [hex, ← sum_add_sum_compl S (fun i => z i ^ 2), mul_add]
  apply le_add_of_le_of_nonneg _ (by positivity)
  exact add_le_add (mul_le_mul_of_nonneg_right hc (sum_nonneg fun _ _ => sq_nonneg _))
    (mul_le_mul_of_nonneg_right hb (sum_nonneg fun _ _ => sq_nonneg _))

/-- Quantitative stability for normalized weights. For every test vector,
    the deficit controls the variance of the squared magnitudes, with
    coefficient min(k,n-k)^2/2 before division by n. -/
theorem stability (hk : k ≤ Fintype.card α) (hn : 0 < Fintype.card α)
    (w : α → ℂ) (u : Finset α → ℂ) (hw : ∑ i, normSq (w i) = 1) :
    ((min k (Fintype.card α - k) : ℕ) : ℝ)^2 *
        (∑ i, (normSq (w i) - (Fintype.card α : ℝ)⁻¹)^2) * mass k u ≤
      2 * ((k : ℝ) * ((Fintype.card α - k : ℕ) : ℝ) * mass k u -
          (Fintype.card α : ℝ) * form k w u) := by
  let z (i : α) := normSq (w i) - (Fintype.card α : ℝ)⁻¹
  let b : ℝ := (min k (Fintype.card α - k) : ℕ)
  have hz : ∑ i, z i = 0 := by
    have hn' : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [z, sum_sub_distrib, hw, sum_const, card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ hn', sub_self]
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hb1 : b ≤ k := by unfold b; exact_mod_cast min_le_left k (Fintype.card α - k)
  have hb2 : b ≤ ((Fintype.card α - k : ℕ) : ℝ) := by
    unfold b; exact_mod_cast min_le_right k (Fintype.card α - k)
  have hs := sos hk w u
  rw [hw, mul_one] at hs
  rw [← hs, sum_darts]
  unfold mass
  rw [mul_sum]
  apply sum_le_sum
  intro S hS
  have hc := mem_vertices.mp hS
  have hcut := cutStability S z hz b (by rwa [hc]) (by rwa [card_compl, hc])
  calc
    _ = b * (b * ∑ i, z i ^ 2) * normSq (u S) := by dsimp [b,z]; ring
    _ ≤ b * (∑ i ∈ S, ∑ j ∈ Sᶜ, (z i - z j)^2) * normSq (u S) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcut hb) (normSq_nonneg _)
    _ = ∑ i ∈ S, ∑ j ∈ Sᶜ, b * ((z i - z j)^2 * normSq (u S)) := by
      simp only [mul_sum, sum_mul, mul_assoc]
    _ ≤ _ := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      have hne : i ≠ j := by rintro rfl; exact (mem_compl.mp hj) hi
      have hw' : normSq (w i) + normSq (w j) ≤ 1 := by
        rw [← hw, ← sum_pair (f := fun a => normSq (w a)) hne]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => normSq_nonneg _)
      have hlocal := localStability (w i) (w j) (u S) (u (rev (S,i,j)).1) hw'
      have hz' : z i - z j = normSq (w i) - normSq (w j) := by dsimp [z]; ring
      rw [hz']
      apply (mul_le_mul_of_nonneg_left hlocal hb).trans
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right hb1 (normSq_nonneg _))
        (mul_le_mul_of_nonneg_right hb2 (normSq_nonneg _))

/-- Every nonzero equality vector is the same product-phase vector up to
    a scalar. The induction below proves the connectivity it needs. -/
theorem equality_vector (hk : 0 < k) (hn : k < Fintype.card α)
    (w : α → ℂ) (u : Finset α → ℂ) (hw : ∑ i, normSq (w i) = 1)
    (hu : ∃ S ∈ vertices α k, u S ≠ 0)
    (heq : (Fintype.card α : ℝ) * form k w u =
        (k : ℝ) * ((Fintype.card α - k : ℕ) : ℝ) * mass k u) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ S ∈ vertices α k, u S = c * witness w S := by
  have hflat := (extremizers hk hn w hw).mp ⟨u,hu,heq⟩
  have hne (i : α) : w i ≠ 0 := by
    intro hi
    have hz : ∑ j, normSq (w j) = 0 := sum_eq_zero (fun j _ => by
      rw [hflat j i, hi, normSq_zero])
    exact zero_ne_one (hz.symm.trans hw)
  have hz := sos hn.le w u
  rw [hw, mul_one, heq, sub_self, mul_zero] at hz
  have hd := (sum_eq_zero_iff_of_nonneg (fun e _ => defect_nonneg k w u e)).mp hz
  have transfer (v : Finset α → ℂ) (e : Dart α) (h : defect k w v e = 0) :
      w e.2.2 * v e.1 = w e.2.1 * v (rev e).1 := by
    have hp : 0 < ((Fintype.card α - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hn
    unfold defect at h
    have hh := ((add_eq_zero_iff_of_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (normSq_nonneg _))
      (mul_nonneg hp.le (normSq_nonneg _))).mp h).2
    exact sub_eq_zero.mp (normSq_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hp.ne'))
  obtain ⟨B,hB,hbu⟩ := hu
  have hbw : witness w B ≠ 0 := prod_ne_zero_iff.mpr fun i _ => hne i
  let c := u B / witness w B
  refine ⟨c, div_ne_zero hbu hbw, ?_⟩
  intro S hS
  induction depth : (S \ B).card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases he : S = B
    · subst S; exact (div_mul_cancel₀ _ hbw).symm
    have hc : S.card = B.card := (mem_vertices.mp hS).trans (mem_vertices.mp hB).symm
    obtain ⟨i,hi,hib⟩ := not_subset.mp
      (show ¬S ⊆ B from fun hs => he (eq_of_subset_of_card_le hs hc.ge))
    obtain ⟨j,hjb,hj⟩ := not_subset.mp
      (show ¬B ⊆ S from fun hs => he (eq_of_subset_of_card_le hs hc.le).symm)
    let e := (S,i,j)
    have hem : e ∈ darts α k := mem_darts.mpr ⟨mem_vertices.mp hS,hi,hj⟩
    have hT : (rev e).1 ∈ vertices α k := mem_vertices.mpr (mem_darts.mp (rev_mem e hem)).1
    have hdiff : (rev e).1 \ B = (S \ B).erase i := by
      unfold rev e
      dsimp only
      rw [insert_sdiff_of_mem _ hjb]
      ext a
      simp only [mem_sdiff, mem_erase, and_assoc]
    have hlt : ((rev e).1 \ B).card < n := by
      rw [hdiff, ← depth]
      exact card_erase_lt_of_mem (mem_sdiff.mpr ⟨hi,hib⟩)
    have hit := ih _ hlt (rev e).1 hT rfl
    have hv := transfer (witness w) e (witness_defect k w hflat e hem)
    have hU := transfer u e (hd e hem)
    apply mul_left_cancel₀ (hne j)
    change w e.2.2 * u e.1 = w e.2.2 * (c * witness w e.1)
    rw [hU, hit, mul_left_comm (w e.2.2) c, hv]
    ring

end WeightedJohnson

/- Chapter: JohnsonStability. -/

namespace MathResearch.JohnsonStability
theorem edge (a b u v x y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b=1) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    a*b*(u^2+v^2)*(x-y)^2 ≤ a*(v*x-u*y)^2+b*(u*x-v*y)^2 := by
  have e : (a+b)*(a*(v*x-u*y)^2+b*(u*x-v*y)^2) = a*b*(u^2+v^2)*(x-y)^2 + 2*a*b*u*v*(x-y)^2 + (a*(v*x-u*y)-b*(u*x-v*y))^2 := by ring
  rw [h, one_mul] at e
  rw [e]
  exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (sq_nonneg _))
/-- Aggregates the star, complete-graph, and projected wedge estimates
for the singleton rank. Discrete and spectral estimates are hypotheses. -/
theorem singleton_finish (n S r X V Hsq T D : ℝ)
    (hn : 3 ≤ n) (hS : 0 ≤ S) (hr : 0 ≤ r) (hX : 0 ≤ X)
    (hV : V = 1-S^2/n) (hCS : (S-r)^2 ≤ (n-1)*(1-r^2))
    (hT : Hsq ≤ (n-1)*T) (hH : Hsq ≤ V*X)
    (hD : (n-1)*(X+n*T+2*S*r*X+(n-1)*(V*X-Hsq)) ≤ n^2*D) :
    X/n ≤ D := by
  have hp : 0 < n := by linarith
  have hp' : 0 < n-1 := by linarith
  have hnV : n*V = n-S^2 := by
    rw [hV]
    field_simp
  have hbase : 1 ≤ n*V + 2*(n-1)*S*r := by
    rw [hnV]
    nlinarith only [hCS, mul_nonneg hp.le (sq_nonneg r),
      mul_nonneg (show 0 ≤ n-2 by linarith) (mul_nonneg hS hr)]
  have hcoeff : 0 ≤ (n-1)^2-n := by
    nlinarith only [hn, sq_nonneg (n-3)]
  have hpen : n*V*X ≤ (n-1)*(n*T+(n-1)*(V*X-Hsq)) := by
    nlinarith only [mul_le_mul_of_nonneg_left hT hp.le,
      mul_nonneg hcoeff (sub_nonneg.mpr hH)]
  have hsum : n*X ≤ n^2*D := by
    nlinarith only [hD, hpen, mul_le_mul_of_nonneg_right hbase hX]
  apply (div_le_iff₀ hp).2
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [hsum]

#print axioms singleton_finish
#print axioms edge
end MathResearch.JohnsonStability


/-!
## Sharp stability on singletons

Work in site coordinates, after removing the phases of the weights.
For a real vector x the singleton adjacency form is
(∑ uᵢ xᵢ)² - ∑ uᵢ² xᵢ². The projection argument below uses an explicit
variance instead of an exterior-square space.
-/
namespace MathResearch.JohnsonStability

open Finset

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
private lemma sum_sq_bound (s : Finset ι) (x : ι → ℝ) :
    (∑ i ∈ s, x i)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, (x i)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) x

private lemma omit_one [DecidableEq ι] (i : ι) (x : ι → ℝ) :
    ((∑ j, x j) - x i)^2 ≤
      ((Fintype.card ι : ℝ) - 1) * ((∑ j, x j ^ 2) - x i ^ 2) := by
  have h := sum_sq_bound (univ.erase i) x
  have hi : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  rwa [sum_erase_eq_sub (mem_univ i), sum_erase_eq_sub (mem_univ i),
    card_erase_of_mem (mem_univ i), card_univ, Nat.cast_sub hi, Nat.cast_one] at h

/-- Delete a summand opposing the sign of the sum, then apply Cauchy. -/
private lemma signed_bound [DecidableEq ι] [Nonempty ι] (u y : ι → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hy : ∑ i, y i = 0) :
    (∑ i, u i * y i)^2 ≤
      ((Fintype.card ι : ℝ) - 1) * ∑ i, u i ^ 2 * y i ^ 2 := by
  let H := ∑ i, u i * y i
  have hex : ∃ i, H * y i ≤ 0 := by
    by_contra! h
    have hpos : 0 < ∑ i, H * y i :=
      sum_pos (fun i _ => h i) univ_nonempty
    rw [← mul_sum, hy, mul_zero] at hpos
    exact (lt_irrefl _ hpos)
  obtain ⟨i, hi⟩ := hex
  have hsign : H * (u i * y i) ≤ 0 := by
    rw [mul_left_comm]
    exact mul_nonpos_of_nonneg_of_nonpos (hu i) hi
  have hcard : 1 ≤ (Fintype.card ι : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card ι from Fintype.card_pos)
  calc
    H^2 ≤ (H - u i * y i)^2 := by nlinarith only [hsign, sq_nonneg (u i * y i)]
    _ ≤ _ := (omit_one i (fun j => u j * y j)).trans (by
      simp only [mul_pow]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (sub_nonneg.mpr hcard))

private lemma centered_bound (u y : ι → ℝ) (hy : ∑ i, y i = 0)
    (hw : ∑ i, (u i)^2 = 1) (n S : ℝ) (hn : 0 < n)
    (hc : (Fintype.card ι : ℝ) = n) (hs : ∑ i, u i = S) :
    (∑ i, u i * y i)^2 ≤ (1 - S^2/n) * ∑ i, y i ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => u i - S/n) y
  have he : ∑ i, (u i - S/n)^2 = 1 - S^2/n := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
      hw, hs, sum_const, card_univ, nsmul_eq_mul, hc]
    field_simp
    ring
  rw [he] at h
  simpa only [sub_mul, sum_sub_distrib, ← mul_sum, hy, mul_zero, sub_zero] using h

/-- Weighted Cauchy applied to the nonnegative weights uᵢ - r. -/
private lemma shifted_bound (u y : ι → ℝ) (hy : ∑ i, y i = 0)
    (r S : ℝ) (hr : 0 ≤ r) (hu : ∀ i, r ≤ u i) (hs : ∑ i, u i = S) :
    (∑ i, u i * y i)^2 ≤ S * ((∑ i, u i * y i ^ 2) - r * ∑ i, y i ^ 2) := by
  have h := sum_sq_le_sum_mul_sum_of_sq_eq_mul (R := ℝ)
    (r := fun i => (u i - r) * y i) (f := fun i => u i - r)
    (g := fun i => (u i - r) * y i ^ 2) univ
    (fun i _ => sub_nonneg.mpr (hu i))
    (fun i _ => mul_nonneg (sub_nonneg.mpr (hu i)) (sq_nonneg _))
    (fun i _ => by ring)
  have hp : 0 ≤ ∑ i, (u i - r) * y i ^ 2 :=
    sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (hu i)) (sq_nonneg _)
  have hl : (∑ i, (u i - r)) ≤ S := by
    rw [← hs]
    exact sum_le_sum fun _ _ => sub_le_self _ hr
  have h' := h.trans (mul_le_mul_of_nonneg_right hl hp)
  simpa only [sub_mul, sum_sub_distrib, ← mul_sum, hy, mul_zero, sub_zero] using h'

/-- For two sites a centered vector has constant squared magnitude. -/
private lemma two_sites [DecidableEq ι] (u y : ι → ℝ)
    (hc : (Fintype.card ι : ℝ) = 2) (hy : ∑ i, y i = 0)
    (hw : ∑ i, u i ^ 2 = 1) :
    2 * (∑ i, u i^2 * y i^2) = ∑ i, y i^2 := by
  let X := ∑ i, y i^2
  have he : ∑ i, (X - 2 * y i^2) = 0 := by
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_univ, hc]
    exact sub_self _
  have hp (i : ι) : 0 ≤ X - 2 * y i^2 := by
    have h := omit_one i y
    rw [hy, hc] at h
    unfold X
    linarith
  have hl := (sum_eq_zero_iff_of_nonneg (fun i _ => hp i)).mp he
  calc
    _ = ∑ i, u i^2 * X := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_left_comm, ← sub_eq_zero.mp (hl i (mem_univ i))]
    _ = _ := by rw [← sum_mul, hw, one_mul]


/-- Real singleton Rayleigh deficit after removing the weight phases. -/
noncomputable def singleDeficit (u x : ι → ℝ) : ℝ :=
  ((Fintype.card ι : ℝ) - 1) / Fintype.card ι * (∑ i, x i ^ 2) -
    ((∑ i, u i * x i)^2 - ∑ i, u i^2 * x i^2)

set_option maxHeartbeats 1000000 in
/-- Real singleton stability in centered coordinates. -/
theorem singleton_centered (u y : ι → ℝ) (m : ℝ) (hnat : 2 ≤ Fintype.card ι)
    (hu : ∀ i, 0 ≤ u i) (hw : ∑ i, u i^2 = 1) (hy : ∑ i, y i = 0) :
    (∑ i, y i^2) / Fintype.card ι ≤ singleDeficit u (fun i => m + y i) := by
  classical
  letI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let n : ℝ := Fintype.card ι
  let S := ∑ i, u i
  let H := ∑ i, u i * y i
  let X := ∑ i, y i ^ 2
  let T := ∑ i, u i ^ 2 * y i ^ 2
  let U := ∑ i, u i * y i ^ 2
  let Z := ∑ i, u i ^ 2 * y i
  let V := 1 - S ^ 2 / n
  let p := (n-1) * S / n
  let D := singleDeficit u (fun i => m + y i)
  have hn : 2 ≤ n := by unfold n; exact_mod_cast hnat
  have hn' : 0 < n := by linarith
  have hS : 0 ≤ S := sum_nonneg fun i _ => hu i
  have hX : 0 ≤ X := sum_nonneg fun i _ => sq_nonneg _
  have hH : H ^ 2 ≤ V * X := centered_bound u y hy hw n S hn' rfl rfl
  obtain ⟨j, _, hj⟩ := exists_min_image univ u univ_nonempty
  let r := u j
  have hr : 0 ≤ r := hu j
  have hW : H^2 ≤ S * (U - r * X) :=
    shifted_bound u y hy r S hr (fun i => hj i (mem_univ i)) rfl
  let z (i : ι) := n*m*u i + u i*y i - p*y i
  have hz : (∑ i, z i) = n*m*S + H := by
    simp only [z, sum_sub_distrib, sum_add_distrib, ← mul_sum, hy, mul_zero, sub_zero]
    rfl
  have hzz : (∑ i, z i ^ 2) = (n*m)^2 + T + p^2*X + 2*n*m*Z - 2*n*m*p*H - 2*p*U := by
    calc
      _ = ∑ i, ((n*m)^2*u i^2 + u i^2*y i^2 + p^2*y i^2 +
          2*n*m*(u i^2*y i) - 2*n*m*p*(u i*y i) - 2*p*(u i*y i^2)) := by
        refine sum_congr rfl fun i _ => ?_
        unfold z
        ring
      _ = _ := by
        simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, hw, mul_one]
        rfl
  have hproj := sum_sq_bound univ z
  rw [hz, hzz, card_univ] at hproj
  have hxx : (∑ i, (m + y i)^2) = n * m^2 + X := by
    simp only [add_sq, sum_add_distrib, ← mul_sum, hy, mul_zero, add_zero,
      sum_const, nsmul_eq_mul, card_univ]
    rfl
  have hux : (∑ i, u i * (m + y i)) = m*S + H := by
    simp only [mul_add, sum_add_distrib, ← sum_mul]
    rw [mul_comm m S]
  have huxx : (∑ i, u i^2 * (m + y i)^2) = m^2 + 2*m*Z + T := by
    calc
      _ = ∑ i, (m^2 * u i^2 + 2*m*(u i^2*y i) + u i^2*y i^2) := by
        refine sum_congr rfl fun i _ => ?_
        ring
      _ = _ := by
        simp only [sum_add_distrib, ← mul_sum, hw, mul_one]
        rfl
  have hid : n^2*D =
      (n-1)*(X+n*T+2*(S*U-H^2)+(n-1)*(V*X-H^2)) +
      (n*((n*m)^2 + T + p^2*X + 2*n*m*Z - 2*n*m*p*H - 2*p*U) - (n*m*S+H)^2) := by
    unfold D singleDeficit
    rw [hxx, hux, huxx]
    change n^2*((n-1)/n*(n*m^2+X)-((m*S+H)^2-(m^2+2*m*Z+T))) = _
    unfold p V
    field_simp
    ring
  have hD : (n-1)*(X+n*T+2*S*r*X+(n-1)*(V*X-H^2)) ≤ n^2*D := by
    rw [hid]
    apply le_add_of_le_of_nonneg _ (sub_nonneg.mpr hproj)
    apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ n-1)
    linarith only [hW]
  by_cases hn2 : Fintype.card ι = 2
  · have he : n = 2 := by unfold n; exact_mod_cast hn2
    have ht : 2*T = X := two_sites u y he hy hw
    change X/n ≤ D
    rw [he] at hD ⊢
    linarith only [hD, ht, hH, mul_nonneg (mul_nonneg hS hr) hX]
  · have h3 : 3 ≤ n := by unfold n; exact_mod_cast (show 3 ≤ Fintype.card ι by omega)
    have hcs : (S-r)^2 ≤ (n-1)*(1-r^2) := by
      have h := omit_one j u
      rw [hw] at h
      exact h
    exact singleton_finish n S r X V (H^2) T D h3 hS hr hX rfl hcs
      (signed_bound u y hu hy) hH hD

/-- No centering hypothesis on the test vector. -/
theorem singleton_real (u x : ι → ℝ) (hnat : 2 ≤ Fintype.card ι)
    (hu : ∀ i, 0 ≤ u i) (hw : ∑ i, u i^2 = 1) :
    (∑ i, (x i - (∑ j, x j) / Fintype.card ι)^2) / Fintype.card ι ≤
      singleDeficit u x := by
  let m := (∑ j, x j) / Fintype.card ι
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast (show Fintype.card ι ≠ 0 by omega)
  have hy : ∑ i, (x i - m) = 0 := by
    unfold m
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, mul_div_cancel₀ _ hn, sub_self]
  have h := singleton_centered u (fun i => x i - m) m hnat hu hw hy
  simpa only [add_sub_cancel] using h


open Complex
open scoped ComplexConjugate

noncomputable def variance (x : ι → ℂ) : ℝ :=
  ∑ i, normSq (x i - ((Fintype.card ι : ℝ)⁻¹ : ℝ) * (∑ j, x j))

variable [DecidableEq ι]

/-- Ordered-pair form; the diagonal is omitted. -/
noncomputable def offForm (u : ι → ℝ) (x : ι → ℂ) : ℝ :=
  ∑ i, ∑ j ∈ univ.erase i, (conj (x i) * (u i : ℂ) * (u j : ℂ) * x j).re

private lemma off_real (u y : ι → ℝ) :
    (∑ i, ∑ j ∈ univ.erase i, ((u i * y i) * (u j * y j))) =
      (∑ i, u i * y i)^2 - ∑ i, u i^2 * y i^2 := by
  simp only [sum_erase_eq_sub (mem_univ _), ← mul_sum, ← sum_mul, sum_sub_distrib,
    ← pow_two, mul_pow]

private lemma off_complex (u : ι → ℝ) (x : ι → ℂ) :
    offForm u x =
    ((∑ i, u i * (x i).re)^2 - ∑ i, u i^2 * (x i).re^2) +
    ((∑ i, u i * (x i).im)^2 - ∑ i, u i^2 * (x i).im^2) := by
  rw [← off_real u (fun i => (x i).re), ← off_real u (fun i => (x i).im)]
  unfold offForm
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im]
  ring

theorem singleton_complex (u : ι → ℝ) (x : ι → ℂ) (hnat : 2 ≤ Fintype.card ι)
    (hu : ∀ i, 0 ≤ u i) (hw : ∑ i, u i^2 = 1) :
    variance x / Fintype.card ι ≤ ((Fintype.card ι : ℝ) - 1) / Fintype.card ι *
      (∑ i, normSq (x i)) - offForm u x := by
  have h₁ := singleton_real u (fun i => (x i).re) hnat hu hw
  have h₂ := singleton_real u (fun i => (x i).im) hnat hu hw
  unfold singleDeficit at h₁ h₂
  rw [off_complex]
  simp only [variance, normSq_apply, sub_re, sub_im, mul_re, mul_im,
    ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero, re_sum, im_sum,
    ← pow_two, sum_add_distrib, ← div_eq_inv_mul]
  rw [add_div, mul_add]
  linarith only [h₁, h₂]

open WeightedJohnson in
private lemma singleton_vertices :
    vertices ι 1 = univ.image (fun i : ι => ({i} : Finset ι)) := by
  ext S
  rw [mem_vertices, card_eq_one, mem_image]
  simp only [mem_univ, true_and]
  exact exists_congr fun _ => eq_comm

open WeightedJohnson in
/-- The sharp singleton lower bound for the original complex Johnson form.
Each factor θ is a phase, including at any site of weight zero. -/
theorem rank_one (θ : ι → ℂ) (u : ι → ℝ) (f : Finset ι → ℂ)
    (hnat : 2 ≤ Fintype.card ι) (hθ : ∀ i, normSq (θ i) = 1)
    (hu : ∀ i, 0 ≤ u i) (hw : ∑ i, u i^2 = 1) :
    variance (fun i => conj (θ i) * f {i}) / Fintype.card ι ≤
      ((Fintype.card ι : ℝ) - 1) / Fintype.card ι * mass 1 f -
        form 1 (fun i => θ i * (u i : ℂ)) f := by
  let x (i : ι) := conj (θ i) * f {i}
  have hm : mass 1 f = ∑ i, normSq (x i) := by
    unfold mass
    rw [singleton_vertices, sum_image Finset.singleton_injective.injOn]
    simp only [x, normSq_mul, normSq_conj, hθ, one_mul]
  have hf : form 1 (fun i => θ i * (u i : ℂ)) f = offForm u x := by
    unfold form offForm
    rw [sum_darts, singleton_vertices, sum_image Finset.singleton_injective.injOn]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_singleton, compl_singleton]
    refine sum_congr rfl fun j _ => ?_
    simp only [rev, erase_singleton, insert_empty_eq, x, map_mul, starRingEnd_self_apply,
      conj_ofReal]
    congr 1
    ring
  rw [hm, hf]
  exact singleton_complex u x hnat hu hw


open WeightedJohnson in
private lemma co_vertices (hnat : 2 ≤ Fintype.card ι) :
    vertices ι (Fintype.card ι - 1) = univ.image (fun i : ι => ({i} : Finset ι)ᶜ) := by
  ext S
  rw [mem_vertices, mem_image]
  constructor
  · intro hs
    have ht : Sᶜ.card = 1 := by rw [card_compl]; omega
    obtain ⟨i, hi⟩ := card_eq_one.mp ht
    exact ⟨i, mem_univ _, by rw [← hi, compl_compl]⟩
  · rintro ⟨i, _, rfl⟩
    rw [card_compl, card_singleton]

open WeightedJohnson in
/-- The complementary end rank, with the weights conjugated by the exchange. -/
theorem rank_co_one (θ : ι → ℂ) (u : ι → ℝ) (f : Finset ι → ℂ)
    (hnat : 2 ≤ Fintype.card ι) (hθ : ∀ i, normSq (θ i) = 1)
    (hu : ∀ i, 0 ≤ u i) (hw : ∑ i, u i^2 = 1) :
    variance (fun i => θ i * f ({i} : Finset ι)ᶜ) / Fintype.card ι ≤
      ((Fintype.card ι : ℝ) - 1) / Fintype.card ι * mass (Fintype.card ι - 1) f -
        form (Fintype.card ι - 1) (fun i => θ i * (u i : ℂ)) f := by
  let x (i : ι) := θ i * f ({i} : Finset ι)ᶜ
  have hinj : Function.Injective (fun i : ι => ({i} : Finset ι)ᶜ) := by
    intro i j h
    exact Finset.singleton_injective (compl_injective h)
  have hm : mass (Fintype.card ι - 1) f = ∑ i, normSq (x i) := by
    unfold mass
    rw [co_vertices hnat, sum_image hinj.injOn]
    simp only [x, normSq_mul, hθ, one_mul]
  have hf : form (Fintype.card ι - 1) (fun i => θ i * (u i : ℂ)) f = offForm u x := by
    unfold form offForm
    rw [sum_darts, co_vertices hnat, sum_image hinj.injOn]
    refine sum_congr rfl fun i _ => ?_
    rw [compl_compl, ← compl_singleton]
    refine sum_congr rfl fun j hj => ?_
    rw [sum_singleton]
    have hji : j ≠ i := by simpa using hj
    have he : insert i (({i} : Finset ι)ᶜ.erase j) = ({j} : Finset ι)ᶜ := by
      ext a
      simp only [mem_insert, mem_erase, mem_compl, mem_singleton]
      by_cases hai : a = i
      · subst a
        simp [Ne.symm hji]
      · simp [hai]
    simp only [rev, he, x, map_mul, conj_ofReal]
    congr 1
    ring
  rw [hm, hf]
  exact singleton_complex u x hnat hu hw


private lemma exceptional_site (j : ι) (a b : ℝ) (f : ι → ℝ)
    (hj : f j = a) (h : ∀ i, i ≠ j → f i = b) :
    ∑ i, f i = a + ((Fintype.card ι : ℝ) - 1) * b := by
  have hi : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨j⟩
  rw [← add_sum_erase univ f (mem_univ j), hj]
  have he : ∑ i ∈ univ.erase j, f i = ∑ _i ∈ univ.erase j, b :=
    sum_congr rfl fun i hmem => h i (mem_erase.mp hmem).1
  rw [he, sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ j), card_univ,
    Nat.cast_sub hi, Nat.cast_one]

/-- A real witness with a single zero weight realizes equality with nonzero
centered mass. Thus the constant 1/n cannot be increased. -/
theorem singleton_sharp (j : ι) (hnat : 2 ≤ Fintype.card ι) :
    ∃ u x : ι → ℝ, (∀ i, 0 ≤ u i) ∧ (∑ i, u i^2) = 1 ∧
      (∑ i, (x i - (∑ a, x a) / Fintype.card ι)^2) =
        (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ)-1) ∧
      singleDeficit u x = (Fintype.card ι : ℝ)-1 := by
  let n : ℝ := Fintype.card ι
  have hn : 2 ≤ n := by unfold n; exact_mod_cast hnat
  have hp : 0 < n-1 := by linarith
  have hn' : 0 < n := by linarith
  let r := Real.sqrt (1 / (n-1))
  have hr : r^2 = 1/(n-1) := Real.sq_sqrt (by positivity)
  let u (i : ι) := if i = j then 0 else r
  let x (i : ι) := if i = j then -1 else n-1
  refine ⟨u, x, ?_, ?_, ?_, ?_⟩
  · intro i
    unfold u
    split
    · exact le_rfl
    · exact Real.sqrt_nonneg _
  · rw [exceptional_site j 0 (r^2) (fun i => u i^2) (by simp [u])
      (fun i hi => by simp [u, hi]), hr]
    change 0 + (n-1)*(1/(n-1)) = 1
    rw [zero_add, mul_div_cancel₀ _ hp.ne']
  · have havg : (∑ i, x i) / n = n-2 := by
      rw [exceptional_site j (-1) (n-1) x (by simp [x]) (fun i hi => by simp [x, hi])]
      change (-1+(n-1)*(n-1))/n = n-2
      field_simp
      ring
    change (∑ i, (x i - (∑ a, x a) / n)^2) = n*(n-1)
    rw [havg, exceptional_site j ((-1-(n-2))^2) ((n-1-(n-2))^2)
      (fun i => (x i - (n-2))^2) (by simp [x]) (fun i hi => by simp [x, hi])]
    change (-1-(n-2))^2 + (n-1)*(n-1-(n-2))^2 = n*(n-1)
    ring
  · have hx : (∑ i, x i ^ 2) = 1 + (n-1)*(n-1)^2 := by
      exact exceptional_site j 1 ((n-1)^2) _ (by simp [x]) (fun i hi => by simp [x, hi])
    have hux : (∑ i, u i * x i) = (n-1)*(r*(n-1)) := by
      simpa only [zero_add] using exceptional_site j 0 (r*(n-1))
        (fun i => u i * x i) (by simp [u]) (fun i hi => by simp [u, x, hi])
    have ht : (∑ i, u i^2 * x i^2) = (n-1)*(r^2*(n-1)^2) := by
      simpa only [zero_add] using exceptional_site j 0 (r^2*(n-1)^2)
        (fun i => u i^2 * x i^2) (by simp [u]) (fun i hi => by simp [u, x, hi])
    unfold singleDeficit
    rw [hx, hux, ht, mul_pow, mul_pow r, hr]
    change (n-1)/n*(1+(n-1)*(n-1)^2) -
      ((n-1)^2*(1/(n-1)*(n-1)^2)-(n-1)*(1/(n-1)*(n-1)^2)) = n-1
    field_simp
    ring

end MathResearch.JohnsonStability

namespace MathResearch.JohnsonStability

open WeightedJohnson Finset Complex
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Slice variance, without normalization by the number of vertices. -/
noncomputable def sliceVariance (k : ℕ) (x : Finset ι → ℝ) : ℝ :=
  ∑ S ∈ vertices ι k, (x S - (∑ T ∈ vertices ι k, x T) / (vertices ι k).card)^2

noncomputable def edgeDiff (x : Finset ι → ℝ) (e : Dart ι) : ℝ :=
  (x e.1 - x (rev e).1)^2

/-- Each undirected edge at h is counted once, leaving the set containing h. -/
noncomputable def starEnergy (k : ℕ) (h : ι) (x : Finset ι → ℝ) : ℝ :=
  ∑ e ∈ darts ι k, if e.2.1 = h then edgeDiff x e else 0

def StarGap (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) : Prop :=
  ∀ (h : ι) (x : Finset ι → ℝ), sliceVariance k x ≤ starEnergy k h x

noncomputable def removePhase (θ : ι → ℂ) (f : Finset ι → ℂ) (S : Finset ι) : ℂ :=
  conj (witness θ S) * f S

omit [Fintype ι] [DecidableEq ι] in
private lemma phase_unit (θ : ι → ℂ) (hθ : ∀ i, normSq (θ i) = 1) (S : Finset ι) :
    normSq (witness θ S) = 1 := by
  simp only [witness, map_prod, hθ, prod_const_one]

private lemma phase_form (k : ℕ) (θ : ι → ℂ) (u : ι → ℝ) (f : Finset ι → ℂ)
    (hθ : ∀ i, normSq (θ i) = 1) :
    form k (fun i => θ i * (u i : ℂ)) f =
      form k (fun i => (u i : ℂ)) (removePhase θ f) := by
  unfold form
  refine sum_congr rfl fun e he => ?_
  rcases e with ⟨S,i,j⟩
  obtain ⟨_,hi,hj⟩ := mem_darts.mp he
  have hj' : j ∉ S.erase i := fun h => hj (mem_of_mem_erase h)
  have hu : conj (witness θ (S.erase i)) * witness θ (S.erase i) = 1 := by
    rw [← normSq_eq_conj_mul_self, phase_unit θ hθ, ofReal_one]
  have h1 : witness θ S = θ i * witness θ (S.erase i) := (mul_prod_erase S θ hi).symm
  have h2 : witness θ (insert j (S.erase i)) = θ j * witness θ (S.erase i) :=
    prod_insert hj'
  simp only [removePhase, rev, h1, h2, map_mul, starRingEnd_self_apply, conj_ofReal]
  congr 1
  conv_lhs => rw [← one_mul (conj (f S)), ← hu]
  ring

private lemma star_aggregate {k : ℕ} (hgap : StarGap ι k) (u : ι → ℝ)
    (hw : ∑ i, u i ^ 2 = 1) (x : Finset ι → ℝ) :
    2 * sliceVariance k x ≤
      ∑ e ∈ darts ι k, (u e.2.1 ^ 2 + u e.2.2 ^ 2) * edgeDiff x e := by
  have low : sliceVariance k x ≤ ∑ e ∈ darts ι k, u e.2.1 ^ 2 * edgeDiff x e := by
    calc
      _ = ∑ i, u i ^ 2 * sliceVariance k x := by rw [← sum_mul, hw, one_mul]
      _ ≤ ∑ i, u i ^ 2 * starEnergy k i x :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hgap i x) (sq_nonneg _)
      _ = _ := by
        simp only [starEnergy, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun e _ => ?_
        simp [mul_ite]
  have heq : (∑ e ∈ darts ι k, u e.2.2 ^ 2 * edgeDiff x e) =
      ∑ e ∈ darts ι k, u e.2.1 ^ 2 * edgeDiff x e := by
    rw [← sum_rev k (fun e : Dart ι => u e.2.1 ^ 2 * edgeDiff x e)]
    refine sum_congr rfl fun e he => ?_
    unfold edgeDiff
    rw [rev_rev e he]
    change u e.2.2 ^ 2 * (x e.1 - x (rev e).1)^2 =
      u e.2.2 ^ 2 * (x (rev e).1 - x e.1)^2
    ring
  simp only [add_mul, sum_add_distrib, heq]
  linarith only [low]

private lemma edge_scaled (a b u v x y : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    a*b*(u^2+v^2)*(x-y)^2 ≤ (a+b)*(a*(v*x-u*y)^2 + b*(u*x-v*y)^2) := by
  have h : 0 ≤ 2*a*b*u*v*(x-y)^2 + (a*(v*x-u*y)-b*(u*x-v*y))^2 := by positivity
  linarith only [h]

private lemma edge_complex (k : ℕ) (u : ι → ℝ) (x : Finset ι → ℂ)
    (hu : ∀ i, 0 ≤ u i) (hk : k ≤ Fintype.card ι) (e : Dart ι) :
    (k : ℝ) * ((Fintype.card ι - k : ℕ) : ℝ) *
      ((u e.2.1 ^ 2 + u e.2.2 ^ 2) * edgeDiff (fun S => (x S).re) e +
       (u e.2.1 ^ 2 + u e.2.2 ^ 2) * edgeDiff (fun S => (x S).im) e) ≤
      (Fintype.card ι : ℝ) * defect k (fun i => (u i : ℂ)) x e := by
  let l : ℝ := ((Fintype.card ι - k : ℕ) : ℝ)
  have hnl : l + (k : ℝ) = Fintype.card ι := by
    unfold l
    exact_mod_cast Nat.sub_add_cancel hk
  have h := edge_scaled l k (u e.2.1) (u e.2.2) (ha := Nat.cast_nonneg _)
    (hb := Nat.cast_nonneg _) (hu := hu _) (hv := hu _)
  have h₁ := h (x e.1).re (x (rev e).1).re
  have h₂ := h (x e.1).im (x (rev e).1).im
  rw [hnl] at h₁ h₂
  unfold l at h₁ h₂
  simp only [defect, edgeDiff, normSq_apply, conj_ofReal, sub_re, sub_im,
    mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]
  linarith only [h₁,h₂]

/-- The complex stability inequality reduced to the unweighted, real
Poincaré inequality for each fixed-site exchange graph. Both sides are
multiplied by n². The test vector need not be normalized. -/
theorem stability_of_star_gap {k : ℕ} (hk : k ≤ Fintype.card ι)
    (hgap : StarGap ι k) (θ : ι → ℂ) (u : ι → ℝ) (f : Finset ι → ℂ)
    (hθ : ∀ i, normSq (θ i) = 1) (hu : ∀ i, 0 ≤ u i) (hw : ∑ i, u i^2 = 1) :
    (k : ℝ) * ((Fintype.card ι - k : ℕ) : ℝ) *
      (sliceVariance k (fun S => (removePhase θ f S).re) +
       sliceVariance k (fun S => (removePhase θ f S).im)) ≤
    (Fintype.card ι : ℝ) *
      ((k : ℝ) * ((Fintype.card ι - k : ℕ) : ℝ) * mass k f -
       (Fintype.card ι : ℝ) * form k (fun i => θ i * (u i : ℂ)) f) := by
  let x := removePhase θ f
  have hm : mass k x = mass k f := by
    simp only [mass, x, removePhase, normSq_mul, normSq_conj, phase_unit θ hθ, one_mul]
  have hs := sos hk (fun i => (u i : ℂ)) x
  have hw' : ∑ i, normSq (u i : ℂ) = 1 := by
    simpa only [normSq_ofReal, ← pow_two] using hw
  rw [hw', mul_one, hm] at hs
  have h := sum_le_sum (s := darts ι k) fun e _ => edge_complex k u x hu hk e
  rw [← mul_sum, ← mul_sum, sum_add_distrib, hs] at h
  have a := star_aggregate hgap u hw (fun S => (x S).re)
  have b := star_aggregate hgap u hw (fun S => (x S).im)
  have r := (mul_le_mul_of_nonneg_left (add_le_add a b)
    (show 0 ≤ (k : ℝ) * ((Fintype.card ι - k : ℕ) : ℝ) by positivity)).trans h
  rw [phase_form k θ u f hθ]
  unfold x at r
  linarith only [r]

end MathResearch.JohnsonStability


namespace MathResearch.JohnsonStability.Star

open WeightedJohnson Finset Equiv
open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
abbrev Slice (ι : Type*) [Fintype ι] (k : ℕ) := ↥(vertices ι k)

def move (i j : ι) (s : Slice ι k) : Slice ι k :=
  ⟨s.val.map (swap i j).toEmbedding, mem_vertices.mpr (by
    rw [card_map, mem_vertices.mp s.property])⟩

@[simp] lemma mem_move (i j a : ι) (s : Slice ι k) :
    a ∈ (move i j s).val ↔ swap i j a ∈ s.val := by
  simp only [move, mem_map, Equiv.coe_toEmbedding, swap_apply_eq_iff, exists_eq_right]

@[simp] lemma move_twice (i j : ι) (s : Slice ι k) :
    move i j (move i j s) = s := by
  apply Subtype.ext
  ext a
  simp only [mem_move, swap_apply_self]

@[simp] lemma move_same (i : ι) (s : Slice ι k) : move i i s = s := by
  apply Subtype.ext
  ext a
  simp

lemma move_comm (i j : ι) (s : Slice ι k) : move i j s = move j i s := by
  apply Subtype.ext
  ext a
  rw [mem_move, mem_move, swap_comm i j]

lemma move_fixed {i j : ι} {s : Slice ι k} (he : i ∈ s.val ↔ j ∈ s.val) :
    move i j s = s := by
  apply Subtype.ext
  ext a
  rw [mem_move]
  by_cases hai : a = i
  · subst a
    rw [swap_apply_left, he]
  by_cases haj : a = j
  · subst a
    rw [swap_apply_right, he]
  rw [swap_apply_of_ne_of_ne hai haj]

lemma move_insert {i j : ι} {s : Slice ι k} (hi : i ∈ s.val) (hj : j ∉ s.val) :
    (move i j s).val = insert j (s.val.erase i) := by
  ext a
  rw [mem_move]
  have hij : i ≠ j := by rintro rfl; contradiction
  by_cases hai : a = i
  · subst a
    simp [hj, hij]
  by_cases haj : a = j
  · subst a
    simp [hi]
  rw [swap_apply_of_ne_of_ne hai haj]
  simp [hai, haj]

lemma intertwine (a b i j : ι) (s : Slice ι k) :
    move a b (move i j s) = move (swap a b i) (swap a b j) (move a b s) := by
  apply Subtype.ext
  ext t
  simp only [mem_move]
  rw [(swap a b).injective.map_swap (swap a b i) (swap a b j) t, swap_apply_self, swap_apply_self]

noncomputable def walk (h : ι) (x : Slice ι k → ℝ) (s : Slice ι k) : ℝ :=
  (∑ i, x (move h i s)) - (∑ t, x t) / Fintype.card (Slice ι k)

/-- Under a fixed noncentral transposition, the difference along the pair
is reproduced in the sum over moves, except that one move erases it. -/
lemma difference (h i j : ι) (hi : i ≠ h) (hj : j ≠ h)
    (x : Slice ι k → ℝ) (s : Slice ι k) :
    walk h x s - walk h x (move i j s) =
      ∑ a, (x (move h a s) - x (move i j (move h a s))) := by
  unfold walk
  rw [sub_sub_sub_cancel_right, sum_sub_distrib]
  congr 1
  rw [← Equiv.sum_comp (swap i j) (fun a => x (move h a (move i j s)))]
  refine sum_congr rfl fun a _ => ?_
  rw [intertwine i j, swap_apply_of_ne_of_ne (Ne.symm hi) (Ne.symm hj)]

lemma erase_move (h i j : ι) (hi : i ≠ h) (hj : j ≠ h) (s : Slice ι k) :
    ∃ a, move i j (move h a s) = move h a s := by
  by_cases hij : i = j
  · subst j
    exact ⟨h, move_same _ _⟩
  by_cases he : i ∈ s.val ↔ j ∈ s.val
  · exact ⟨h, by rw [move_same]; exact move_fixed he⟩
  by_cases hh : h ∈ s.val ↔ j ∈ s.val
  · refine ⟨i, move_fixed ?_⟩
    rw [mem_move, mem_move, swap_apply_right, swap_apply_of_ne_of_ne hj (Ne.symm hij)]
    exact hh
  · refine ⟨j, move_fixed ?_⟩
    rw [mem_move, mem_move, swap_apply_right, swap_apply_of_ne_of_ne hi hij]
    tauto

lemma fixed_off_center (h i j : ι) (hi : i ≠ h) (hj : j ≠ h)
    (x : Slice ι k → ℝ) (b : ℝ) (hb : (Fintype.card ι : ℝ)-1 < b)
    (he : ∀ s, walk h x s = b * x s) (s : Slice ι k) :
    x s = x (move i j s) := by
  let d (t : Slice ι k) := x t - x (move i j t)
  obtain ⟨t, _, ht⟩ := exists_max_image univ d ⟨s, mem_univ _⟩
  have hdt : d t ≤ 0 := by
    by_contra! hh
    obtain ⟨a, ha⟩ := erase_move h i j hi hj t
    have heq : b * d t = ∑ p, d (move h p t) := by
      unfold d
      rw [mul_sub, ← he, ← he, difference h i j hi hj]
    have ha0 : d (move h a t) = 0 := by unfold d; rw [ha, sub_self]
    have hc : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨h⟩
    have hle : b * d t ≤ ((Fintype.card ι : ℝ) - 1) * d t := by
      rw [heq, ← sum_erase_add _ _ (mem_univ a), ha0, add_zero]
      calc
        _ ≤ ∑ _p ∈ univ.erase a, d t := sum_le_sum fun p _ => ht _ (mem_univ _)
        _ = _ := by rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ a), card_univ,
          Nat.cast_sub hc, Nat.cast_one]
    exact (not_lt.mpr hle) (mul_lt_mul_of_pos_right hb hh)
  have h₁ := (ht s (mem_univ _)).trans hdt
  have h₂ := (ht (move i j s) (mem_univ _)).trans hdt
  unfold d at h₁ h₂
  rw [move_twice] at h₂
  linarith only [h₁,h₂]

lemma fixed_center (h j : ι) (x : Slice ι k → ℝ) (b : ℝ)
    (hb : (Fintype.card ι : ℝ)-1 < b)
    (he : ∀ s, walk h x s = b * x s) (s : Slice ι k) :
    x s = x (move h j s) := by
  have hc : 1 ≤ (Fintype.card ι : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card ι from Fintype.card_pos_iff.mpr ⟨h⟩)
  have hp : b ≠ 0 := by linarith
  apply mul_left_cancel₀ hp
  rw [← he, ← he]
  unfold walk
  rw [← Equiv.sum_comp (swap h j) (fun a => x (move h a (move h j s)))]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : a = h
  · subst a
    rw [swap_apply_left, move_same, move_twice]
  by_cases haj : a = j
  · subst a
    rw [swap_apply_right, move_same]
  rw [swap_apply_of_ne_of_ne ha haj, intertwine h a h j, swap_apply_left]
  by_cases hj : j = h
  · subst j; simp
  rw [swap_apply_of_ne_of_ne hj (Ne.symm haj)]
  exact fixed_off_center h a j ha hj x b hb he _

lemma constant_of_moves (x : Slice ι k → ℝ)
    (ht : ∀ i j s, x s = x (move i j s)) (s t : Slice ι k) : x s = x t := by
  induction depth : (s.val \ t.val).card using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases he : s.val = t.val
    · rw [Subtype.ext he]
    have hc : s.val.card = t.val.card :=
      (mem_vertices.mp s.property).trans (mem_vertices.mp t.property).symm
    obtain ⟨i,hi,hit⟩ := not_subset.mp
      (show ¬s.val ⊆ t.val from fun h => he (eq_of_subset_of_card_le h hc.ge))
    obtain ⟨j,hjt,hj⟩ := not_subset.mp
      (show ¬t.val ⊆ s.val from fun h => he (eq_of_subset_of_card_le h hc.le).symm)
    have hd : (move i j s).val \ t.val = (s.val \ t.val).erase i := by
      rw [move_insert hi hj, insert_sdiff_of_mem _ hjt]
      ext a
      simp only [mem_sdiff, mem_erase, and_assoc]
    have hl : ((move i j s).val \ t.val).card < n := by
      rw [hd, ← depth]
      exact card_erase_lt_of_mem (mem_sdiff.mpr ⟨hi,hit⟩)
    exact (ht i j s).trans (ih _ hl _ rfl)

lemma eigen_upper (h : ι) (x : Slice ι k → ℝ) (b : ℝ)
    (he : ∀ s, walk h x s = b * x s) (hx : ∃ s, x s ≠ 0) :
    b ≤ (Fintype.card ι : ℝ)-1 := by
  by_contra! hb
  have ht (i j : ι) (s : Slice ι k) : x s = x (move i j s) := by
    by_cases hi : i = h
    · subst i; exact fixed_center h j x b hb he s
    by_cases hj : j = h
    · subst j
      rw [move_comm]
      exact fixed_center h i x b hb he s
    exact fixed_off_center h i j hi hj x b hb he s
  obtain ⟨s,hs⟩ := hx
  have hcard : (Fintype.card (Slice ι k) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr (show Nonempty (Slice ι k) from ⟨s⟩)).ne'
  have heq := he s
  have hconst (t : Slice ι k) : x t = x s := constant_of_moves x ht t s
  unfold walk at heq
  conv_lhs at heq =>
    lhs
    arg 2
    ext i
    rw [hconst (move h i s)]
  rw [show (∑ t, x t) = ∑ _t : Slice ι k, x s from sum_congr rfl fun t _ => hconst t,
    sum_const, sum_const, card_univ, card_univ, nsmul_eq_mul, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hcard] at heq
  have : b = (Fintype.card ι : ℝ)-1 := mul_right_cancel₀ hs (by linarith only [heq])
  exact (ne_of_gt hb) this

abbrev Space (ι : Type*) [Fintype ι] (k : ℕ) := EuclideanSpace ℝ (Slice ι k)

noncomputable def op (k : ℕ) (h : ι) : Space ι k →ₗ[ℝ] Space ι k where
  toFun x := (WithLp.equiv 2 (Slice ι k → ℝ)).symm (walk h (fun t => x t))
  map_add' := by
    intro x y
    apply PiLp.ext
    intro s
    change walk h (fun t => x t + y t) s = walk h (fun t => x t) s + walk h (fun t => y t) s
    simp only [walk, sum_add_distrib, add_div]
    ring
  map_smul' := by
    intro a x
    apply PiLp.ext
    intro s
    change walk h (fun t => a * x t) s = a * walk h (fun t => x t) s
    simp only [walk, ← mul_sum, mul_div_assoc, mul_sub]

lemma op_apply (h : ι) (x : Space ι k) (s : Slice ι k) :
    op k h x s = walk h (fun t => x t) s := rfl

lemma move_sum (i j : ι) (g : Slice ι k → ℝ) :
    ∑ s, g (move i j s) = ∑ s, g s :=
  Fintype.sum_bijective (move i j) (Function.Involutive.bijective (move_twice i j))
    _ _ (fun _ => rfl)

lemma op_symmetric (k : ℕ) (h : ι) : (op k h).IsSymmetric := by
  intro x y
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, op_apply, walk,
    mul_sub, sub_mul, sum_sub_distrib]
  have hp : (∑ s, y s * (∑ i, x (move h i s))) =
      ∑ s, (∑ i, y (move h i s)) * x s := by
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← move_sum h i (fun s => y s * x (move h i s))]
    refine sum_congr rfl fun s _ => ?_
    rw [move_twice]
  rw [hp, ← sum_mul, ← mul_sum]
  ring

private lemma rayleigh_upper {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (T : E →ₗ[ℝ] E) (hs : T.IsSymmetric) (b : ℝ)
    (hb : ∀ x : E, x ≠ 0 → ∀ t : ℝ, T x = t • x → t ≤ b)
    (x : E) : ⟪T x, x⟫ ≤ b * ‖x‖^2 := by
  by_cases hx : x = 0
  · subst x; simp
  haveI := FiniteDimensional.proper_rclike ℝ E
  let T' := hs.toSelfAdjoint
  have H₁ := isCompact_sphere (0 : E) ‖x‖
  have hx' : x ∈ Metric.sphere (0 : E) ‖x‖ := by simp
  obtain ⟨z,hz,hzmax⟩ := H₁.exists_isMaxOn ⟨x,hx'⟩
    T'.val.reApplyInnerSelf_continuous.continuousOn
  have hn : ‖z‖ = ‖x‖ := by simpa using hz
  have hext : IsMaxOn T'.val.reApplyInnerSelf (Metric.sphere 0 ‖z‖) z := by
    rw [hn]; exact hzmax
  have he := T'.prop.eq_smul_self_of_isLocalExtrOn (Or.inr hext.localize)
  have hz' : z ≠ 0 := by rw [← norm_ne_zero_iff, hn, norm_ne_zero_iff]; exact hx
  have hq := hb z hz' (T'.val.rayleighQuotient z) he
  have hlt := (div_le_iff₀ (show 0 < ‖z‖^2 by positivity)).mp hq
  rw [hn] at hlt
  exact (hzmax hx').trans hlt

lemma walk_upper (h : ι) (x : Slice ι k → ℝ) :
    ∑ s, x s * walk h x s ≤ ((Fintype.card ι : ℝ)-1) * ∑ s, (x s)^2 := by
  let y : Space ι k := (WithLp.equiv 2 (Slice ι k → ℝ)).symm x
  have H := rayleigh_upper (op k h) (op_symmetric k h) ((Fintype.card ι : ℝ)-1)
  have hbound (z : Space ι k) (hz : z ≠ 0) (t : ℝ) (he : op k h z = t • z) :
      t ≤ (Fintype.card ι : ℝ)-1 := by
    apply eigen_upper h (fun s => z s) t
    · intro s
      rw [← op_apply h z, he]
      rfl
    · by_contra! hh
      exact hz (PiLp.ext hh)
  have hu := H hbound y
  rw [← real_inner_self_eq_norm_sq] at hu
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, op_apply, ← pow_two] at hu
  exact hu

noncomputable def forward (h : ι) (x : Slice ι k → ℝ) (s : Slice ι k) (i : ι) : ℝ :=
  if h ∈ s.val then if i ∉ s.val then (x s - x (move h i s))^2 else 0 else 0

lemma double_forward (h i : ι) (x : Slice ι k → ℝ) (s : Slice ι k) :
    (x s - x (move h i s))^2 = forward h x s i + forward h x (move h i s) i := by
  by_cases hh : h ∈ s.val <;> by_cases hi : i ∈ s.val
  · rw [move_fixed (iff_of_true hh hi)]
    simp [forward,hi]
  · simp [forward, hh, hi]
  · simp [forward, hh, hi]
    ring
  · rw [move_fixed (iff_of_false hh hi)]
    simp [forward, hh]

lemma dirichlet (h : ι) (x : Slice ι k → ℝ) :
    (∑ s, ∑ i, forward h x s i) =
      (Fintype.card ι : ℝ) * (∑ s, x s ^ 2) - ∑ s, x s * ∑ i, x (move h i s) := by
  have hx (i : ι) :
      (∑ s, forward h x s i) = ∑ s, (x s ^ 2 - x s * x (move h i s)) := by
    have hf := move_sum h i (fun s => forward h x s i)
    have hm := move_sum h i (fun s => x s ^ 2)
    have hd := sum_congr (s₁ := univ) rfl (fun s _ => double_forward h i x s)
    simp only [sum_add_distrib, sub_sq, sum_sub_distrib, mul_assoc, ← mul_sum] at hd
    rw [sum_sub_distrib]
    linarith only [hd,hf,hm]
  rw [sum_comm]
  simp only [hx]
  rw [sum_comm]
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]

lemma poincare (h : ι) (x : Slice ι k → ℝ) (hd : (Fintype.card (Slice ι k) : ℝ) ≠ 0) :
    ∑ s, (x s - (∑ t, x t) / Fintype.card (Slice ι k))^2 ≤
      ∑ s, ∑ i, forward h x s i := by
  rw [dirichlet]
  have hw := walk_upper h x
  simp only [walk, mul_sub, sum_sub_distrib, ← sum_mul] at hw
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul, ← sum_mul, ← mul_sum]
  have he : (Fintype.card (Slice ι k) : ℝ) *
      ((∑ t, x t) / (Fintype.card (Slice ι k) : ℝ))^2 =
      (∑ t, x t) * ((∑ t, x t) / (Fintype.card (Slice ι k) : ℝ)) := by
    rw [pow_two, ← mul_assoc, mul_div_cancel₀ _ hd]
  linarith only [he,hw]

lemma forward_sum (h : ι) (x : Finset ι → ℝ) :
    starEnergy k h x = ∑ s : Slice ι k, ∑ i, forward h (fun t => x t.val) s i := by
  unfold starEnergy
  rw [sum_darts, ← sum_coe_sort]
  refine sum_congr rfl fun s _ => ?_
  by_cases hh : h ∈ s.val
  · rw [sum_eq_single_of_mem h hh (by
      intro i _ hi
      simp only [hi, if_false, sum_const_zero])]
    simp only [forward, hh, if_true]
    rw [← sum_filter, show univ.filter (fun i => i ∉ s.val) = s.valᶜ by ext; simp]
    refine sum_congr rfl fun i hi => ?_
    simp only [edgeDiff, rev, move_insert hh (mem_compl.mp hi)]
  · simp only [forward, hh, if_false, sum_const_zero]
    refine sum_eq_zero fun i hi => ?_
    have hne : i ≠ h := by rintro rfl; contradiction
    simp [hne]

theorem starGap (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) (hk : k ≤ Fintype.card ι) :
    StarGap ι k := by
  intro h x
  have hd : (Fintype.card (Slice ι k) : ℝ) ≠ 0 := by
    have hc : 0 < (vertices ι k).card :=
      card_pos.mpr (powersetCard_nonempty.mpr (by simpa using hk))
    unfold Slice
    rw [Fintype.card_coe]
    exact_mod_cast hc.ne'
  have hp := poincare h (fun t : Slice ι k => x t.val) hd
  rw [forward_sum]
  unfold sliceVariance
  rw [← sum_coe_sort, ← sum_coe_sort (vertices ι k) x]
  unfold Slice at hp
  rw [Fintype.card_coe] at hp
  exact hp

end MathResearch.JohnsonStability.Star

namespace MathResearch.JohnsonStability

open WeightedJohnson Finset Complex
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Stability on every Johnson slice. The sum of the two real variances is
the squared distance to the phase-corrected constant line. -/
theorem vector_stability {k : ℕ} (hk : k ≤ Fintype.card ι)
    (θ : ι → ℂ) (u : ι → ℝ) (f : Finset ι → ℂ)
    (hθ : ∀ i, normSq (θ i) = 1) (hu : ∀ i, 0 ≤ u i) (hw : ∑ i, u i^2 = 1) :
    (k : ℝ) * ((Fintype.card ι - k : ℕ) : ℝ) *
      (sliceVariance k (fun S => (removePhase θ f S).re) +
       sliceVariance k (fun S => (removePhase θ f S).im)) ≤
    (Fintype.card ι : ℝ) *
      ((k : ℝ) * ((Fintype.card ι - k : ℕ) : ℝ) * mass k f -
       (Fintype.card ι : ℝ) * form k (fun i => θ i * (u i : ℂ)) f) := by
  exact stability_of_star_gap hk (Star.starGap ι k hk) θ u f hθ hu hw

#print axioms vector_stability

end MathResearch.JohnsonStability

namespace MathResearch.JohnsonStability

open WeightedJohnson Finset Complex
open scoped ComplexConjugate
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

private lemma marked_out (h : ι) (k : ℕ) :
    (∑ e ∈ darts ι k, if e.2.1 = h then (1:ℝ) else 0) =
      ∑ S ∈ vertices ι k, if h ∈ S then ((Fintype.card ι-k : ℕ) : ℝ) else 0 := by
  rw [sum_darts]
  refine sum_congr rfl fun S hS => ?_
  by_cases hh : h ∈ S
  · rw [sum_eq_single_of_mem h hh (by intro i _ hi; simp [hi])]
    simp [hh, card_compl, mem_vertices.mp hS]
  · simp only [hh, if_false]
    refine sum_eq_zero fun i hi => ?_
    have hne : i ≠ h := by rintro rfl; contradiction
    simp [hne]

private lemma marked_in (h : ι) (k : ℕ) :
    (∑ e ∈ darts ι k, if e.2.2 = h then (1:ℝ) else 0) =
      ∑ S ∈ vertices ι k, if h ∈ S then 0 else (k:ℝ) := by
  rw [sum_darts]
  refine sum_congr rfl fun S hS => ?_
  simp [mem_vertices.mp hS, mul_ite]

/-- Counting exchanges both ways gives the two block sizes without binomial arithmetic. -/
private lemma marked (h : ι) (hk : k ≤ Fintype.card ι) (a b : ℝ) (f : Finset ι → ℝ)
    (hf : ∀ S, f S = if h ∈ S then a else b) :
    (Fintype.card ι : ℝ) * (∑ S ∈ vertices ι k, f S) =
      ((vertices ι k).card : ℝ) * ((k:ℝ)*a + ((Fintype.card ι-k : ℕ):ℝ)*b) := by
  have hr := sum_rev k (fun e : Dart ι => if e.2.1 = h then 1 else 0)
  change (∑ e ∈ darts ι k, if e.2.2 = h then (1:ℝ) else 0) = _ at hr
  rw [marked_in, marked_out] at hr
  have hn : ((Fintype.card ι-k : ℕ):ℝ) = (Fintype.card ι:ℝ) - k := Nat.cast_sub hk
  calc
    _ = ∑ S ∈ vertices ι k,
        (((k:ℝ)*a + ((Fintype.card ι-k : ℕ):ℝ)*b) +
          (a-b)*(if h ∈ S then ((Fintype.card ι-k : ℕ):ℝ) else 0) -
          (a-b)*(if h ∈ S then 0 else (k:ℝ))) := by
      rw [mul_sum]
      refine sum_congr rfl fun S _ => ?_
      rw [hf, hn]
      split <;> ring
    _ = _ := by
      rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hr, add_sub_cancel_right,
        sum_const, nsmul_eq_mul]

private lemma one_hole_sos (h : ι) (hk : k ≤ Fintype.card ι) (t : ℝ)
    (u : ι → ℝ) (x : Finset ι → ℝ)
    (hu : ∀ i, u i = if i = h then 0 else t)
    (hx : ∀ S, x S = if h ∈ S then -(k:ℝ) else ((Fintype.card ι-k : ℕ):ℝ)) :
    (∑ e ∈ darts ι k, defect k (fun i => (u i:ℂ)) (fun S => (x S:ℂ)) e) =
      2 * ((vertices ι k).card : ℝ) * (k:ℝ)^2 * ((Fintype.card ι-k : ℕ):ℝ)^2 * t^2 := by
  let l : ℝ := ((Fintype.card ι-k : ℕ):ℝ)
  let n : ℝ := Fintype.card ι
  have hl : ((Fintype.card ι-k : ℕ):ℝ) = n - k := Nat.cast_sub hk
  have he (e : Dart ι) (he : e ∈ darts ι k) :
      defect k (fun i => (u i:ℂ)) (fun S => (x S:ℂ)) e =
      (k:ℝ)*l*t^2 * (n * ((if e.2.1 = h then 1 else 0) +
          (if e.2.2 = h then 1 else 0))) := by
    rcases e with ⟨S,i,j⟩
    obtain ⟨_,hi,hj⟩ := mem_darts.mp he
    by_cases hi' : i = h
    · subst i
      have hj' : j ≠ h := by rintro rfl; contradiction
      simp [defect, rev, hu, hx, hj', Ne.symm hj', hi, normSq_apply, l, hl]
      ring
    by_cases hj' : j = h
    · subst j
      simp [defect, rev, hu, hx, hi', hj, normSq_apply, l, hl]
      ring
    simp [defect, rev, hu, hx, hi', hj', Ne.symm hj', Ne.symm hi']
  have hm := marked h hk l 0
    (fun S => if h ∈ S then l else 0) (fun S => rfl)
  have rev_eq := sum_rev k (fun e : Dart ι => if e.2.1 = h then 1 else 0)
  change (∑ e ∈ darts ι k, if e.2.2 = h then (1:ℝ) else 0) = _ at rev_eq
  rw [sum_congr rfl he, ← mul_sum, ← mul_sum, sum_add_distrib, rev_eq, marked_out]
  change (k:ℝ)*l*t^2 * ((Fintype.card ι:ℝ) *
    ((∑ S ∈ vertices ι k, if h ∈ S then l else 0) +
      (∑ S ∈ vertices ι k, if h ∈ S then l else 0))) = _
  rw [mul_add (Fintype.card ι:ℝ), hm]
  unfold l
  ring

/-- A nonzero centered variance and the exact obstruction ratio kℓ/[n(n−1)]
for the graph itself, with the identity cleared of denominators. -/
theorem one_hole_witness (h : ι) (hk : 0 < k) (hn : k < Fintype.card ι) :
    ∃ (u : ι → ℝ) (x : Finset ι → ℝ), (∀ i, 0 ≤ u i) ∧ (∑ i, u i^2) = 1 ∧
      0 < sliceVariance k x ∧
      ((Fintype.card ι : ℝ) - 1) *
        ((k:ℝ)*((Fintype.card ι-k : ℕ):ℝ) * mass k (fun S => (x S:ℂ)) -
         (Fintype.card ι : ℝ) * form k (fun i => (u i:ℂ)) (fun S => (x S:ℂ))) =
      (k:ℝ)*((Fintype.card ι-k : ℕ):ℝ) * sliceVariance k x := by
  let n : ℝ := Fintype.card ι
  let l : ℝ := ((Fintype.card ι-k : ℕ):ℝ)
  let N : ℝ := (vertices ι k).card
  have hN : 0 < N := by
    have hc : 0 < (vertices ι k).card :=
      card_pos.mpr (powersetCard_nonempty.mpr (by simpa using hn.le))
    unfold N; exact_mod_cast hc
  have hn₂ : 2 ≤ n := by unfold n; exact_mod_cast (show 2 ≤ Fintype.card ι by omega)
  have hp : 0 < n-1 := by linarith
  have hn' : 0 < n := by linarith
  have hl : l = n-k := Nat.cast_sub hn.le
  have hl' : 0 < l := by unfold l; exact_mod_cast Nat.sub_pos_of_lt hn
  let t := Real.sqrt (1 / (n-1))
  have ht : t^2 = 1/(n-1) := Real.sq_sqrt (by positivity)
  let u (i : ι) := if i = h then 0 else t
  let x (S : Finset ι) := if h ∈ S then -(k:ℝ) else l
  have hw : ∑ i, u i^2 = 1 := by
    rw [← add_sum_erase univ (fun i => u i^2) (mem_univ h)]
    have he : ∑ i ∈ univ.erase h, u i^2 = ∑ _i ∈ univ.erase h, t^2 :=
      sum_congr rfl fun i hi => by simp [u, (mem_erase.mp hi).1]
    rw [he, sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ h), card_univ,
      Nat.cast_sub (show 1 ≤ Fintype.card ι by omega), Nat.cast_one, ht,
      show u h = 0 by simp [u], zero_pow (by decide : 2 ≠ 0), zero_add]
    exact mul_div_cancel₀ _ hp.ne'
  have hm : (∑ S ∈ vertices ι k, x S) / (vertices ι k).card = l-k := by
    have hs := marked h hn.le (-(k:ℝ)) l x (fun _ => rfl)
    apply (div_eq_iff hN.ne').mpr
    apply mul_left_cancel₀ hn'.ne'
    change n * (∑ S ∈ vertices ι k, x S) = N * ((k:ℝ)*(-(k:ℝ)) + l*l) at hs
    change n * (∑ S ∈ vertices ι k, x S) = n * ((l-k)*N)
    rw [hs, hl]; ring
  have hv : sliceVariance k x = N * k * l := by
    rw [sliceVariance, hm]
    have hs := marked h hn.le (l^2) ((k:ℝ)^2) (fun S => (x S - (l-k))^2)
      (fun S => by by_cases hd : h ∈ S <;> simp only [x, hd, if_true, if_false] <;> ring)
    apply mul_left_cancel₀ hn'.ne'
    change n * (∑ S ∈ vertices ι k, (x S - (l-k))^2) = N * ((k:ℝ)*l^2 + l*(k:ℝ)^2) at hs
    rw [hs, hl]; ring
  refine ⟨u, x, ?_, hw, ?_, ?_⟩
  · intro i
    unfold u
    split
    · exact le_rfl
    · exact Real.sqrt_nonneg _
  · rw [hv]; positivity
  · have hs := sos hn.le (fun i => (u i:ℂ)) (fun S => (x S:ℂ))
    have hw' : ∑ i, normSq (u i : ℂ) = 1 := by
      simpa only [normSq_ofReal, ← pow_two] using hw
    rw [one_hole_sos h hn.le t u x (fun _ => rfl) (fun _ => rfl), hw', mul_one, ht] at hs
    rw [hv]
    have a := congrArg (fun r : ℝ => r * (n-1)) hs
    dsimp only at a
    rw [mul_assoc _ (1/(n-1)), div_mul_cancel₀ _ hp.ne', mul_one] at a
    unfold N l
    unfold n at a
    linarith only [a]

#print axioms one_hole_witness

end MathResearch.JohnsonStability
