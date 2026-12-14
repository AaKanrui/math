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
