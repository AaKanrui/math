import Bapat.Five.Graph
import Bapat.Five.Checked
import Bapat.Five.Track
open Finset Matrix Equiv BigOperators ComplexConjugate
open scoped Matrix ComplexOrder
noncomputable section
namespace Bapat.Five
set_option maxHeartbeats 1200000


open Tape Registry
theorem validated : ∀ j : Fin 128, Valid (vertex j) (substitute j) := by decide +kernel

abbrev arg (i : ℕ) : Fin 128 := ⟨i%128, Nat.mod_lt _ (by decide)⟩
def swapLabels (i : ℕ) := (validated (arg i)).sigma

theorem rotate_sum (g i : ℕ) (hi : i < 128) (r : Field) :
    sum5 (fun x => ev x (rotate (substitute i) g)) r = sum5 (fun x => ev x g) r := by
  have h : Valid (vertex i) (substitute i) := validated ⟨i,hi⟩
  simpa only [h.ev_rotate] using sum5_right (fun x => ev x g) r h.sigma

def basis (r : Field) (i : ℕ) := sum5 (fun x => ev x (number i)) r
abbrev Observe (r : Field) (s : Score) (z : ℝ) := Tracks 256 (basis r) s z

theorem point_ok (r : Field) (g : ℕ) :
    Observe r (point atlas g) (sum5 (fun x => ev x g) r) := by
  let i := slot g (jump (bucket g))
  have hi : i < 16384 := Nat.mod_lt _ (by decide)
  have h := every_ok atlas.check 0 16384 all_ok i (by omega) hi
  change (rotate (substitute (tableMap (dictionary i))) (tableKey (dictionary i)) ==
    number (tableClass (dictionary i))) = true at h
  rw [beq_iff_eq] at h
  change Observe r (if tableKey (dictionary i) == g then
    ⟨1, (1 <<< (chunk * tableClass (dictionary i)) : Nat)⟩ else Score.bad) _
  split_ifs with hx
  · have he : tableKey (dictionary i) = g := beq_iff_eq.mp hx
    rw [he] at h
    have ee : basis r (tableClass (dictionary i)) = sum5 (fun x=> ev x g) r := by
      rw [basis, ← h]
      apply rotate_sum
      exact Nat.mod_lt _ (by decide)
    rw [← ee]
    exact Tracks.point _ (Nat.mod_lt _ (by decide))
  · exact Tracks.bad

theorem sum5_plus (r : Field) (f g : Field → ℝ) :
    sum5 f r + sum5 g r = sum5 (fun x => f x + g x) r := (sum_add_distrib).symm

theorem sum5_minus (r : Field) (f g : Field → ℝ) :
    sum5 f r - sum5 g r = sum5 (fun x => f x - g x) r := (sum_sub_distrib).symm

theorem sum5_const (r : Field) (c : ℝ) (f : Field → ℝ) :
    c * sum5 f r = sum5 (fun x => c * f x) r := by simp [sum5,mul_sum]

theorem sum5_sum {α : Type} (r : Field) (S : Finset α) (p : α → Field → ℝ) :
    (∑ i ∈ S, sum5 (p i) r) = sum5 (fun x => ∑ i ∈ S, p i x) r := by
  unfold sum5
  rw [sum_comm]

theorem sum5_list {α : Type} (r : Field) (S : List α) (p : α → Field → ℝ) :
    (S.map (fun i => sum5 (p i) r)).sum = sum5 (fun x => (S.map (fun i => p i x)).sum) r := by
  induction S with
  | nil => simp [sum5]
  | cons a S ih => rw [List.map_cons,List.sum_cons,ih,sum5_plus];rfl

theorem observe_rewrite {r : Field} (hr : UnitField r) {s : Score} {f g : Field → ℝ}
    (h : Observe r s (sum5 f r)) (he : ∀ x, UnitField x → f x = g x) :
    Observe r s (sum5 g r) := by
  have hh : sum5 f r = sum5 g r := sum_congr rfl fun σ _ => he _ (fun i=>hr (σ i))
  rw [←hh]
  exact h

theorem Tracks_fin {n : ℕ} {f : ℕ → ℝ} (k : ℕ) (p : ℕ → Score) (q : Fin k → ℝ)
    (h : ∀ i : Fin k, Tracks n f (p i) (q i)) :
    Tracks n f (sweep 0 p k) (∑ i, q i) := by
  let q' := fun i:ℕ => if hi : i<k then q ⟨i,hi⟩ else 0
  have e := Tracks.sweep_track k p q' (fun i hi => by simpa [q',hi] using h ⟨i,hi⟩)
  rw [←Fin.sum_univ_eq_sum_range q'] at e
  simpa [q'] using e

end Bapat.Five
#print axioms Bapat.Five.point_ok
