import Bapat.Four.Graph
import Bapat.Four.Checked
import Bapat.Four.Track
open Finset Matrix Equiv BigOperators ComplexConjugate
open scoped Matrix ComplexOrder
noncomputable section
namespace Bapat.Four
set_option maxHeartbeats 1200000


open Tape Registry
theorem validated : ∀ j : Fin 32, Valid (vertex j) (substitute j) := by decide +kernel

abbrev arg (i : ℕ) : Fin 32 := ⟨i%32, Nat.mod_lt _ (by decide)⟩
def swapLabels (i : ℕ) := (validated (arg i)).sigma

theorem rotate_sum (g i : ℕ) (hi : i < 32) (r : Field) :
    sum4 (fun x => ev x (rotate (substitute i) g)) r = sum4 (fun x => ev x g) r := by
  have h : Valid (vertex i) (substitute i) := validated ⟨i,hi⟩
  simpa only [h.ev_rotate] using sum4_right (fun x => ev x g) r h.sigma

def basis (r : Field) (i : ℕ) := sum4 (fun x => ev x (number i)) r
abbrev Observe (r : Field) (s : Score) (z : ℝ) := Tracks 256 (basis r) s z

theorem point_ok (r : Field) (g : ℕ) :
    Observe r (point atlas g) (sum4 (fun x => ev x g) r) := by
  let i := slot g (jump (bucket g))
  have hi : i < 1024 := Nat.mod_lt _ (by decide)
  have h := every_ok atlas.check 0 1024 all_ok i (by omega) hi
  change (rotate (substitute (tableMap (dictionary i))) (tableKey (dictionary i)) ==
    number (tableClass (dictionary i))) = true at h
  rw [beq_iff_eq] at h
  change Observe r (if tableKey (dictionary i) == g then
    ⟨1, (1 <<< (chunk * tableClass (dictionary i)) : Nat)⟩ else Score.bad) _
  split_ifs with hx
  · have he : tableKey (dictionary i) = g := beq_iff_eq.mp hx
    rw [he] at h
    have ee : basis r (tableClass (dictionary i)) = sum4 (fun x=> ev x g) r := by
      rw [basis, ← h]
      apply rotate_sum
      exact Nat.mod_lt _ (by decide)
    rw [← ee]
    exact Tracks.point _ (Nat.mod_lt _ (by decide))
  · exact Tracks.bad

theorem sum4_plus (r : Field) (f g : Field → ℝ) :
    sum4 f r + sum4 g r = sum4 (fun x => f x + g x) r := (sum_add_distrib).symm

theorem sum4_minus (r : Field) (f g : Field → ℝ) :
    sum4 f r - sum4 g r = sum4 (fun x => f x - g x) r := (sum_sub_distrib).symm

theorem sum4_const (r : Field) (c : ℝ) (f : Field → ℝ) :
    c * sum4 f r = sum4 (fun x => c * f x) r := by simp [sum4,mul_sum]

theorem sum4_sum {α : Type} (r : Field) (S : Finset α) (p : α → Field → ℝ) :
    (∑ i ∈ S, sum4 (p i) r) = sum4 (fun x => ∑ i ∈ S, p i x) r := by
  unfold sum4
  rw [sum_comm]

theorem sum4_list {α : Type} (r : Field) (S : List α) (p : α → Field → ℝ) :
    (S.map (fun i => sum4 (p i) r)).sum = sum4 (fun x => (S.map (fun i => p i x)).sum) r := by
  induction S with
  | nil => simp [sum4]
  | cons a S ih => rw [List.map_cons,List.sum_cons,ih,sum4_plus];rfl

theorem observe_rewrite {r : Field} (hr : UnitField r) {s : Score} {f g : Field → ℝ}
    (h : Observe r s (sum4 f r)) (he : ∀ x, UnitField x → f x = g x) :
    Observe r s (sum4 g r) := by
  have hh : sum4 f r = sum4 g r := sum_congr rfl fun σ _ => he _ (fun i=>hr (σ i))
  rw [←hh]
  exact h

theorem Tracks_fin {n : ℕ} {f : ℕ → ℝ} (k : ℕ) (p : ℕ → Score) (q : Fin k → ℝ)
    (h : ∀ i : Fin k, Tracks n f (p i) (q i)) :
    Tracks n f (sweep 0 p k) (∑ i, q i) := by
  let q' := fun i:ℕ => if hi : i<k then q ⟨i,hi⟩ else 0
  have e := Tracks.sweep_track k p q' (fun i hi => by simpa [q',hi] using h ⟨i,hi⟩)
  rw [←Fin.sum_univ_eq_sum_range q'] at e
  simpa [q'] using e

end Bapat.Four
#print axioms Bapat.Four.point_ok
