import Bapat.Five.Orbit
import Bapat.Five.Byte

/-! Arithmetic for the ten-edge graph coordinates. A nibble stores
one off-diagonal dot exponent. The capacity bounds are used only to
exclude carries, never to infer equality of polynomials. -/

open Finset Matrix Equiv BigOperators ComplexConjugate
open scoped Matrix ComplexOrder
noncomputable section
namespace Bapat.Five
set_option maxHeartbeats 1200000

open Tape

theorem digit_eq (x k : ℕ) : digit x k = x / 16^k % 16 := by
  rw [digit,Nat.shiftRight_eq_div_pow,pow_mul]
  rfl

theorem place_eq (k : ℕ) : place k = 16^k := by
  simp [place,Nat.shiftLeft_eq,pow_mul]

def pack {n : ℕ} (v : Fin n → ℕ) := ∑ i, v i * 16 ^ (i : ℕ)

theorem pack_zero (v : Fin 0 → ℕ) : pack v = 0 := by simp [pack]

theorem pack_succ {n : ℕ} (v : Fin (n+1) → ℕ) :
    pack v = v 0 + 16 * pack (fun i : Fin n => v i.succ) := by
  rw [pack, Fin.sum_univ_succ, pack, Finset.mul_sum]
  simp only [Fin.val_zero, Fin.val_succ, pow_zero, mul_one, pow_succ]
  apply congrArg
  apply sum_congr rfl
  intro i _
  ring

theorem digit_pack {n : ℕ} (v : Fin n → ℕ) (hv : ∀ i, v i < 16) (i : Fin n) :
    digit (pack v) i = v i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [pack_succ, digit_eq]
    induction i using Fin.cases with
    | zero => simp [Nat.mod_eq_of_lt (hv 0)]
    | succ i =>
      simp only [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
      rw [Nat.add_mul_div_left _ _ (by norm_num),
        Nat.div_eq_of_lt (hv 0), zero_add, ← digit_eq]
      exact ih _ (fun j => hv j.succ) i

theorem pack_digit {n : ℕ} (x : ℕ) (hx : x < 16^n) :
    pack (fun i : Fin n => digit x i) = x := by
  induction n generalizing x with
  | zero =>
    simp at hx
    simp [pack_zero, hx]
  | succ n ih =>
    have hb : 0 < 16 := by norm_num
    have hd : x / 16 < 16^n := by rw [Nat.div_lt_iff_lt_mul hb, ← pow_succ]; exact hx
    rw [pack_succ]
    have hh : (fun i : Fin n => digit x i.succ) = (fun i : Fin n => digit (x/16) i) := by
      funext i
      simp [digit_eq, Nat.div_div_eq_div_mul, pow_succ']
    rw [hh, ih _ hd]
    simpa only [digit_eq, Fin.val_zero, pow_zero, Nat.div_one] using Nat.mod_add_div x 16



theorem pack_small {n : ℕ} (v : Fin n → ℕ) (hv : ∀ i, v i < 16) :
    pack v < 16^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack_succ,pow_succ']
    have hh := ih (fun i => v i.succ) (fun i=>hv i.succ)
    have hz := hv 0
    omega

abbrev Edge := Fin 10

def readV (w k : ℕ) : Label := ⟨digit w k % 5, Nat.mod_lt _ (by decide)⟩

def lhs (e : Edge) : Label := readV aWord e
def rhs (e : Edge) : Label := readV bWord e

def ed (r : Field) (e : Edge) := dot3 (r (lhs e)) (r (rhs e))

def ev (r : Field) (g : ℕ) := ∏ e : Edge, ed r e ^ digit g e

def Small (g n : ℕ) := g < 16^10 ∧ ∀ i : Edge, digit g i ≤ n

theorem ev_pack (r : Field) (v : Edge → ℕ) (h : ∀ i, v i < 16) :
    ev r (pack v) = ∏ e, ed r e ^ v e := by
  simp [ev,digit_pack v h]

theorem small_zero : Small 0 0 := by simp [Small,digit_eq]

@[simp] theorem ev0 (r : Field) : ev r 0 = 1 := by simp [ev,digit_eq]

theorem Small.weaken {g n m : ℕ} (hg : Small g n) (h : n ≤ m) : Small g m :=
  ⟨hg.1,fun i => (hg.2 i).trans h⟩

theorem pack_add {g h m n : ℕ} (hg : Small g m) (hh : Small h n) :
    pack (fun i : Edge => digit g i + digit h i) = g+h := by
  conv_rhs =>
    lhs;rw [←pack_digit g hg.1]
  conv_rhs =>
    rhs;rw [←pack_digit h hh.1]
  simp [pack,add_mul,sum_add_distrib]

theorem Small.add {g h m n : ℕ} (hg : Small g m) (hh : Small h n)
    (hlt : m+n < 16) : Small (g+h) (m+n) := by
  have h1 (i : Edge) : digit g i + digit h i < 16 :=
    lt_of_le_of_lt (Nat.add_le_add (hg.2 i) (hh.2 i)) hlt
  rw [←pack_add hg hh]
  refine ⟨pack_small _ h1,fun i => ?_⟩
  rw [digit_pack _ h1]
  exact Nat.add_le_add (hg.2 i) (hh.2 i)

theorem ev_add (r : Field) {g h m n : ℕ} (hg : Small g m) (hh : Small h n)
    (hlt : m+n < 16) : ev r (g+h) = ev r g * ev r h := by
  rw [←pack_add hg hh,ev_pack r _ (fun i => lt_of_le_of_lt
    (Nat.add_le_add (hg.2 i) (hh.2 i)) hlt)]
  simp [pow_add,prod_mul_distrib,ev]

theorem dot_symm (x y : R3) : dot3 x y = dot3 y x := by unfold dot3;ring

theorem edge_table : ∀ i j : Label, i ≠ j →
    ∃ k : Edge, fromEdge i j = place k ∧
      ((lhs k = i ∧ rhs k = j) ∨ (lhs k = j ∧ rhs k = i)) := by decide +kernel

theorem single_pack (k : Edge) :
    pack (fun i : Edge => if i = k then 1 else 0) = place k := by
  simp [pack,place_eq,ite_mul]

theorem small_edge (i j : Label) : Small (fromEdge i j) 1 := by
  by_cases hi : i = j
  · subst j
    simp only [fromEdge,min_self,max_self,beq_self_eq_true,if_true]
    exact small_zero.weaken (by decide)
  obtain ⟨k,hk,-⟩ := edge_table i j hi
  have hu : ∀ a : Edge, (if a=k then 1 else 0 : ℕ) < 16 := fun a => by split <;> decide
  rw [hk,←single_pack]
  refine ⟨pack_small _ hu,fun a => ?_⟩
  rw [digit_pack _ hu];split <;>decide

theorem ev_edge {r : Field} (hr : UnitField r) (i j : Label) :
    ev r (fromEdge i j) = dot3 (r i) (r j) := by
  by_cases hi : i = j
  · subst j; simp [fromEdge,hr i]
  obtain ⟨k,hk,h⟩ := edge_table i j hi
  rw [hk,←single_pack,ev_pack r _ (fun a => by split <;>decide)]
  have hf (e : Edge) : ed r e ^ (if e=k then 1 else 0 : ℕ) = if e=k then ed r e else 1 := by split <;>simp
  simp_rw [hf]
  rw [prod_ite_eq' _ k,if_pos (mem_univ _)]
  rcases h with ⟨a,b⟩ | ⟨a,b⟩
  · simp [ed,a,b]
  · simp [ed,a,b,dot_symm (r i) (r j)]

theorem every_ok (f : Nat → Bool) (a n : ℕ) (h : every f a n) :
    ∀ i, a ≤ i → i < a+n → f i := by
  induction n with
  | zero => intros;omega
  | succ n ih =>
    simp only [every, Bool.and_eq_true] at h
    intro i ha hi
    by_cases hi' : i=a+n
    · simpa only [hi'] using h.2
    · exact ih h.1 i ha (by omega)

section relabel
def reV (v : ℕ) : Label → Label := fun i => readV v i
def reE (w : ℕ) : Edge → Edge := fun k => ⟨digit w k % 10,Nat.mod_lt _ (by decide)⟩

def Valid (v w : ℕ) : Prop :=
  (∀ i j : Label, reV v i = reV v j → i=j) ∧
  (∀ i j : Edge, reE w i = reE w j → i=j) ∧
  (∀ k : Edge, digit w k < 10) ∧ ∀ k : Edge,
    ((lhs (reE w k) = reV v (lhs k) ∧ rhs (reE w k) = reV v (rhs k)) ∨
     (lhs (reE w k) = reV v (rhs k) ∧ rhs (reE w k) = reV v (lhs k)))

instance (v w : ℕ) : Decidable (Valid v w) := by unfold Valid; infer_instance

noncomputable def Valid.sigma {v w : ℕ} (p : Valid v w) : Perm Label :=
  Equiv.ofBijective (reV v) (Finite.injective_iff_bijective.mp (fun {i j} => p.1 i j))

noncomputable def Valid.map {v w : ℕ} (p : Valid v w) : Perm Edge :=
  Equiv.ofBijective (reE w) (Finite.injective_iff_bijective.mp (fun {i j} => p.2.1 i j))

theorem spread_eq (w g n : ℕ) :
    spread w g n = ∑ k : Fin n, digit g k * 16^digit w k := by
  rw [Fin.sum_univ_eq_sum_range (fun k => digit g k * 16^digit w k)]
  induction n with
  | zero => simp [spread]
  | succ n ih => rw [spread, sum_range_succ, ih, place_eq]

theorem Valid.rotate_eq {v w : ℕ} (p : Valid v w) (g : ℕ) :
    rotate w g = pack (fun k : Edge => digit g (p.map.symm k)) := by
  unfold rotate pack
  rw [spread_eq]
  refine Fintype.sum_equiv p.map _ _ fun k=>?_
  simp only [Equiv.symm_apply_apply]
  simp [Valid.map,reE,Nat.mod_eq_of_lt (p.2.2.1 k)]

theorem Valid.ed_eq {v w : ℕ} (p : Valid v w) (r : Field) (k : Edge) :
    ed r (p.map k) = ed (r ∘ p.sigma) k := by
  change dot3 (r (lhs (reE w k))) (r (rhs (reE w k))) =
    dot3 (r (reV v (lhs k))) (r (reV v (rhs k)))
  rcases p.2.2.2 k with ⟨a,b⟩ | ⟨a,b⟩
  · rw [a,b]
  · rw [a,b,dot_symm]

theorem Valid.ev_rotate {v w : ℕ} (p : Valid v w) (r : Field) (g : ℕ) :
    ev r (rotate w g) = ev (r ∘ p.sigma) g := by
  rw [p.rotate_eq,ev_pack r (fun k : Edge => digit g (p.map.symm k)) (fun _ => Nat.mod_lt _ (by decide : 0 < 16))]
  unfold ev
  refine Fintype.prod_equiv p.map.symm _ _ fun k=>?_
  simp only [←p.ed_eq,Equiv.apply_symm_apply]

theorem Valid.small_rotate {v w : ℕ} (p : Valid v w) {g m : ℕ} (h : Small g m) :
    Small (rotate w g) m := by
  have hm (k : Edge) : digit g (p.map.symm k) < 16 := Nat.mod_lt _ (by decide)
  rw [p.rotate_eq]
  exact ⟨pack_small _ hm,fun i => by rw [digit_pack _ hm]; exact h.2 _⟩
end relabel
end Bapat.Five
#print axioms Bapat.Five.Valid.ev_rotate
