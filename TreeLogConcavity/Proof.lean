import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Std

/-!
# A multiplicative budget for failures of log concavity

A Boolean word of length n selects a subset of {0,...,n-1}. Rank counts
are computed by the two disjoint first-bit choices. The result holds for
*every* downward closed family, not just independence complexes.

For a positive prefix a₀,...,aₖ the conclusion of `budget` is

  ∏_{j=1}^k max(1,a_{j−1}a_{j+1}/a_j²) ≤ binom(n,k)/a_k.

We prove the cleared-denominator inequality over ℕ; it does not require
a positivity hypothesis. The same holds for directed graphs with loops.
-/
namespace Research.Shadow

abbrev Family := List Bool → Prop

/-- Every position selected in x is selected in y. -/
def Sub (x y : List Bool) : Prop :=
  ∀ i : Nat, x[i]? = some true → y[i]? = some true

def Down (f : Family) : Prop := ∀ x y, Sub x y → f y → f x

def tail (f : Family) (b : Bool) : Family := fun x => f (b :: x)

theorem sub_cons {x y : List Bool} (h : Sub x y) {b c : Bool}
    (hbc : b = true → c = true) : Sub (b :: x) (c :: y) := by
  intro i
  cases i with
  | zero => simpa using hbc
  | succ j => simpa using h j

theorem tail_down {f : Family} (hf : Down f) (b : Bool) : Down (tail f b) := by
  intro x y h
  exact hf _ _ (sub_cons h (b := b) (c := b) id)

theorem tail_le {f : Family} (hf : Down f) (x : List Bool) :
    tail f true x → tail f false x :=
  hf _ _ (sub_cons (x := x) (y := x) (fun _ => id)
    (b := false) (c := true) (fun _ => rfl))

open Classical in
noncomputable def count : Nat → Family → Nat → Nat
  | 0, f, 0 => if f [] then 1 else 0
  | 0, _, _ + 1 => 0
  | n + 1, f, 0 => count n (tail f false) 0
  | n + 1, f, k + 1 => count n (tail f false) (k + 1) + count n (tail f true) k

theorem count_mono (n : Nat) {f g : Family} (h : ∀ x, f x → g x) (k : Nat) :
    count n f k ≤ count n g k := by
  induction n generalizing f g k with
  | zero =>
    cases k with
    | zero =>
      simp only [count]
      split
      · rename_i hx; simp [h [] hx]
      · exact Nat.zero_le _
    | succ => simp [count]
  | succ n ih =>
    have hh (b : Bool) := fun x => show tail f b x → tail g b x from h _
    cases k with
    | zero => simpa only [count] using ih (hh false) 0
    | succ k =>
      simpa only [count] using Nat.add_le_add (ih (hh false) (k+1)) (ih (hh true) k)

/-- The shadow inequality in an additive form, avoiding truncated subtraction. -/
theorem shadow (n : Nat) {f : Family} (hf : Down f) (k : Nat) :
    (k+1)*count n f (k+1) + k*count n f k ≤ n*count n f k := by
  induction n generalizing f k with
  | zero => cases k <;> simp [count]
  | succ n ih =>
    have h₀ := ih (tail_down hf false) k
    have h₁ := count_mono n (tail_le hf) k
    cases k with
    | zero =>
      simp only [count, Nat.zero_mul, Nat.one_mul, Nat.add_mul, Nat.add_zero] at *
      omega
    | succ j =>
      have h₂ := ih (tail_down hf true) j
      simp only [count, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at *
      omega

/-- Pascal recursion, equal to the rank counts of the whole Boolean lattice. -/
def binom : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n+1, 0 => binom n 0
  | n+1, k+1 => binom n (k+1) + binom n k

theorem binom_zero (n : Nat) : binom n 0 = 1 := by
  induction n <;> simp_all [binom]

theorem binom_full (n k : Nat) : count n (fun _ => True) k = binom n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [count, binom]
  | succ n ih =>
    cases k with
    | zero => exact ih 0
    | succ j =>
      change count n (fun _ => True) (j+1) + count n (fun _ => True) j = binom n (j+1) + binom n j
      rw [ih, ih]

theorem binom_eq (n k : Nat) :
    (k+1)*binom n (k+1) + k*binom n k = n*binom n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [binom]
  | succ n ih =>
    have h := ih k
    cases k with
    | zero =>
      simp only [binom, Nat.zero_mul, Nat.one_mul, Nat.add_mul, Nat.add_zero] at *
      omega
    | succ j =>
      have h' := ih j
      simp only [binom, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at *
      omega

theorem binom_bound (n k : Nat) : binom n k ≤ 2^n := by
  induction n generalizing k with
  | zero => cases k <;> simp [binom]
  | succ n ih =>
    rw [Nat.pow_succ]
    have h := ih k
    cases k with
    | zero => rw [binom]; omega
    | succ j => rw [binom]; have h' := ih j; omega

theorem shift (n k x y : Nat) (h : (k+1)*y + k*x ≤ n*x) :
    binom n k * y ≤ binom n (k+1) * x := by
  have u := Nat.mul_le_mul_left (binom n k) h
  have v := congrArg (fun t => t*x) (binom_eq n k)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < k+1 from Nat.succ_pos k)
  simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one, Nat.mul_assoc,
    Nat.mul_left_comm, Nat.mul_comm] at u v ⊢
  omega

def numerator (a : Nat → Nat) : Nat → Nat
  | 0 => 1
  | k+1 => numerator a k * max (a (k+1) * a (k+1)) (a k * a (k+1+1))

def denominator (a : Nat → Nat) : Nat → Nat
  | 0 => 1
  | k+1 => denominator a k * (a (k+1) * a (k+1))

private theorem step (u v b c x y z : Nat) (h : u*x ≤ v*b)
    (h₁ : b*y ≤ c*x) (h₂ : b*z ≤ c*y) (hz : x = 0 → y = 0) :
    u * max (y*y) (x*z) * y ≤ v * (y*y) * c := by
  have L := Nat.le_trans (Nat.mul_le_mul_right y h) (by
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
      Nat.mul_le_mul_left v h₁ : v*b*y ≤ v*c*x)
  rcases Nat.le_total (y*y) (x*z) with hx | hx
  · rw [Nat.max_eq_right hx]
    have t := Nat.le_trans (Nat.mul_le_mul_right z h) (by
      simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
        Nat.mul_le_mul_left v h₂ : v*b*z ≤ v*c*y)
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
      Nat.mul_le_mul_right y t
  · rw [Nat.max_eq_left hx]
    by_cases hx0 : x = 0
    · subst x
      simp [hz rfl]
    · have h' : u*y ≤ v*c := Nat.le_of_mul_le_mul_right (by
        simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using L)
        (Nat.pos_of_ne_zero hx0)
      simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
        Nat.mul_le_mul_right (y*y) h'

theorem budget (n : Nat) {f : Family} (hf : Down f) (k : Nat) :
    numerator (count n f) k * count n f k ≤ denominator (count n f) k * binom n k := by
  induction k with
  | zero =>
    simp only [numerator, denominator, Nat.one_mul]
    rw [← binom_full]
    exact count_mono n (fun _ _ => True.intro) 0
  | succ k ih =>
    rw [numerator, denominator]
    apply step _ _ _ _ _ _ _ ih (shift n k _ _ (shadow n hf k))
    · apply shift
      have u := shadow n hf (k+1)
      simp only [Nat.add_mul, Nat.one_mul] at u ⊢
      omega
    · intro h
      have u := shadow n hf k
      simp only [h, Nat.mul_zero, Nat.add_mul, Nat.one_mul] at u
      omega

def independent (edge : Nat → Nat → Prop) : Family := fun x =>
  ∀ i j : Nat, x[i]? = some true → x[j]? = some true → ¬edge i j

theorem independent_down (edge : Nat → Nat → Prop) : Down (independent edge) := by
  intro x y h hy i j hi hj
  exact hy i j (h i hi) (h j hj)

/-- Taking base-2 logarithms for a positive prefix gives a sum at most n. -/
theorem graph_budget (n k : Nat) (edge : Nat → Nat → Prop)
    (h : 0 < count n (independent edge) k) :
    numerator (count n (independent edge)) k ≤
      denominator (count n (independent edge)) k * 2^n := by
  have u := budget n (independent_down edge) k
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ h) <|
    Nat.le_trans u <| Nat.mul_le_mul_left _ (binom_bound n k)

end Research.Shadow

/-!
# Exponential multiplicative failure in the reverse-polynomial recurrence

This verifies coefficient arithmetic, including the quantitative lower bound.
The rooted-tree dynamic program below derives the recurrence for the three
leading coefficients. A jet stores these in order of increasing deficit.
-/
namespace Research.TreeRatio

structure Jet where
  c : Nat
  b : Nat
  d : Nat
  deriving DecidableEq, Repr

def mul (f g : Jet) : Jet :=
  ⟨f.c*g.c, f.c*g.b + f.b*g.c, f.c*g.d + f.b*g.b + f.d*g.c⟩
def add (f g : Jet) : Jet := ⟨f.c+g.c, f.b+g.b, f.d+g.d⟩
def z (f : Jet) : Jet := ⟨0,f.c,f.b⟩
def sq (f : Jet) := mul f f
def cube (f : Jet) := mul (sq f) f

structure Branch where
  full : Jet
  excluded : Jet

def next (t : Branch) : Branch :=
  let p := mul t.full ⟨1,3,1⟩
  let q := mul t.excluded ⟨1,2,1⟩
  let e := sq (add p q)
  ⟨add (sq p) (z e), e⟩

def branch : Nat → Branch
  | 0 => ⟨⟨1,1,0⟩,⟨1,0,0⟩⟩
  | m+1 => next (branch m)

def A (m : Nat) := (branch m).excluded.c
def b (m : Nat) := (branch m).full.b
def F (m : Nat) := add (cube (branch m).full) (z (z (cube (branch m).excluded)))

theorem full_one (m : Nat) : (branch m).full.c = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [branch, next, add, sq, z, mul, ih]

theorem A_step (m : Nat) : A (m+1) = (A m + 1)^2 := by
  simp [A, branch, next, add, sq, mul, full_one, Nat.pow_two, Nat.add_comm]

theorem b_step (m : Nat) : b (m+1) = A (m+1) + 2*b m + 6 := by
  simp only [b, A, branch, next, add, sq, z, mul, full_one, Nat.one_mul, Nat.mul_one]
  omega

theorem A_growth (m : Nat) : 4^(2^m) ≤ A (m+1) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.pow_succ 2 m, Nat.pow_mul, A_step (m+1), Nat.pow_two, Nat.pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)

theorem A_large (m : Nat) : 4 ≤ A (m+1) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [A_step (m+1), Nat.pow_two]
    exact Nat.mul_le_mul (show 2 ≤ _ from by omega) (show 2 ≤ _ from by omega)

theorem b_bound (m : Nat) : b (m+1) ≤ 3*A (m+1) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [b_step (m+1), A_step (m+1), Nat.pow_two]
    have h := Nat.mul_le_mul_right (A (m+1)+1) (show 3 ≤ A (m+1)+1 by
      have := A_large m
      omega)
    omega

theorem top (m : Nat) : (F m).c = 1 ∧ (F m).b = 3*b m ∧ A m * A m * A m ≤ (F m).d := by
  simp only [F, cube, sq, z, add, mul, full_one, Nat.mul_one, Nat.one_mul, b, A]
  exact ⟨trivial, by omega, Nat.le_add_left _ _⟩

/-- At m=2, rank 56 fails the inequality by 70. -/
theorem example94 : F 2 = ⟨1,165,27295⟩ := by decide

/-- In particular, the ratio is at least 4^(2^m)/81 at index m+1. -/
theorem exponential (m : Nat) :
    4^(2^m) * ((F (m+1)).b * (F (m+1)).b) ≤
      81 * (F (m+1)).d * (F (m+1)).c := by
  obtain ⟨hu,hv,hw⟩ := top (m+1)
  rw [hu,hv,Nat.mul_one]
  have h : 3*b (m+1) ≤ 9*A (m+1) := by have := b_bound m; omega
  apply Nat.le_trans (Nat.mul_le_mul (A_growth m) (Nat.mul_le_mul h h))
  apply Nat.le_trans _ (Nat.mul_le_mul_left 81 hw)
  rw [show 81 = 9*9 by rfl]
  exact Nat.le_of_eq (by ac_rfl)


/-!
## Rooted-tree dynamic programming

A branch is a full binary tree. Giving its root one additional parent makes
every vertex have degree one or three. Each binary node is filled by either
leaving it out (children free) or taking it (child roots forbidden).
-/

inductive Tree where
  | leaf
  | fork (l r : Tree)

def vertices : Tree → Nat
  | .leaf => 1
  | .fork l r => vertices l + vertices r + 1

/-- Index both jets at their *own* maximum ranks. The blocked rank is
`base`; allowing the root adds either zero or one to this maximum. -/
structure State where
  base : Nat
  gain : Bool
  free : Jet
  blocked : Jet

def rank (s : State) := s.base + (if s.gain then 1 else 0)

/-- With both child roots forbidden, we may take the new root. Its one
extra vertex must be compared to the gains of the two free children. -/
def join (l r : State) : State :=
  let out := mul l.free r.free
  let inn := mul l.blocked r.blocked
  let k := rank l + rank r
  match l.gain, r.gain with
  | false, false => ⟨k, true, add inn (z out), out⟩
  | true, true => ⟨k, false, add out (z inn), out⟩
  | _, _ => ⟨k, false, add out inn, out⟩

def solve : Tree → State
  | .leaf => ⟨0, true, ⟨1,1,0⟩, ⟨1,0,0⟩⟩
  | .fork l r => join (solve l) (solve r)

def cherry := Tree.fork .leaf .leaf

def H : Nat → Tree
  | 0 => .leaf
  | m+1 =>
    let child := Tree.fork (H m) cherry
    .fork child child

/-- The central vertex joins three identical branches. -/
def vertexCount (m : Nat) := 3 * vertices (H m) + 1

theorem size_branch (m : Nat) : vertices (H m) + 9 = 10 * 2^m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [H, vertices, cherry, Nat.pow_succ]
    rw [← Nat.mul_assoc]
    omega

theorem size_tree (m : Nat) : vertexCount m + 26 = 30 * 2^m := by
  unfold vertexCount
  have h := size_branch m
  omega

def heightIndex : Nat → Nat
  | 0 => 0
  | m+1 => (heightIndex m + 1 + 2) + (heightIndex m + 1 + 2)

theorem branch_dp (m : Nat) :
    solve (H m) = ⟨heightIndex m, true, (branch m).full, (branch m).excluded⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [H, solve, ih]
    rfl

/-- At a ternary hub, including the hub wins one place if all gains
are zero, but loses two if all three gains are one. -/
def hub (s : State) : Nat × Jet :=
  if s.gain then
    (3 * rank s, add (cube s.free) (z (z (cube s.blocked))))
  else
    (3 * rank s + 1, add (cube s.blocked) (z (cube s.free)))

def treeTop (m : Nat) := hub (solve (H m))

theorem tree_dp (m : Nat) : treeTop m = (3 * (heightIndex m + 1), F m) := by
  unfold treeTop
  rw [branch_dp]
  rfl

theorem independence_rank (m : Nat) : (treeTop m).1 + 15 = 18 * 2^m := by
  have hh : heightIndex m + 6 = 6 * 2^m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [heightIndex, Nat.pow_succ, ← Nat.mul_assoc]
      omega
  rw [tree_dp]
  change 3 * (heightIndex m + 1) + 15 = 18 * 2^m
  omega

theorem tree_witness :
    vertexCount 2 = 94 ∧ treeTop 2 = (57, ⟨1,165,27295⟩) ∧ 165*165 < 27295*1 := by
  rw [tree_dp, example94]
  decide

theorem tree_exponential (m : Nat) :
    4^(2^m) * ((treeTop (m+1)).2.b * (treeTop (m+1)).2.b) ≤
      81 * (treeTop (m+1)).2.d * (treeTop (m+1)).2.c := by
  rw [tree_dp]
  exact exponential m

end Research.TreeRatio

namespace Research.TreeRatio.Actual
open Finset
open scoped Classical
noncomputable section

/-- Directed edges go from parent to child. A subset is its characteristic
function, with one Boolean per vertex. -/
structure Forest where
  V : Type
  [fin : Fintype V]
  edge : V → V → Prop
  roots : V → Prop

attribute [instance] Forest.fin

def empty : Forest := ⟨Empty, fun _ _ => False, fun _ => False⟩

def union (G K : Forest) : Forest where
  V := G.V ⊕ K.V
  edge
  | .inl i, .inl j => G.edge i j
  | .inr i, .inr j => K.edge i j
  | _, _ => False
  roots := Sum.elim G.roots K.roots

def node (G : Forest) : Forest where
  V := Option G.V
  edge
  | none, some j => G.roots j
  | some i, some j => G.edge i j
  | _, _ => False
  roots := fun v => v = none

abbrev Mask (G : Forest) := G.V → Bool

def independent (G : Forest) (x : Mask G) : Prop :=
  ∀ i j, G.edge i j → x i = true → x j = false

def valid (G : Forest) (blocked : Bool) (x : Mask G) : Prop :=
  independent G x ∧ (blocked = true → ∀ i, G.roots i → x i = false)

def wt (G : Forest) (x : Mask G) : ℕ := ∑ i, (x i).toNat

def splitU (G K : Forest) : Mask (union G K) ≃ Mask G × Mask K :=
  Equiv.sumArrowEquivProdArrow G.V K.V Bool

def splitN (G : Forest) : Mask (node G) ≃ Bool × Mask G where
  toFun x := (x none, fun i => x (some i))
  invFun p i := Option.elim i p.1 p.2
  left_inv x := by funext i; cases i <;> rfl
  right_inv p := rfl

theorem valid_union (G K : Forest) (b : Bool) (x : Mask G) (y : Mask K) :
    valid (union G K) b ((splitU G K).symm (x,y)) ↔ valid G b x ∧ valid K b y := by
  constructor
  · rintro ⟨he, hr⟩
    exact ⟨⟨fun i j => he (.inl i) (.inl j), fun h i => hr h (.inl i)⟩,
      ⟨fun i j => he (.inr i) (.inr j), fun h i => hr h (.inr i)⟩⟩
  · rintro ⟨⟨he,hr⟩,⟨he',hr'⟩⟩
    constructor
    · rintro (i|i) (j|j) hij
      · exact he i j hij
      · exact False.elim hij
      · exact False.elim hij
      · exact he' i j hij
    · rintro h (i|i)
      · exact hr h i
      · exact hr' h i

theorem valid_node (G : Forest) (b s : Bool) (x : Mask G) :
    valid (node G) b ((splitN G).symm (s,x)) ↔ valid G s x ∧ (b = true → s = false) := by
  constructor
  · rintro ⟨he, hr⟩
    exact ⟨⟨fun i j => he (some i) (some j), fun h i hi => he none (some i) hi h⟩,
      fun h => hr h none rfl⟩
  · rintro ⟨⟨he,hr⟩,hb⟩
    constructor
    · rintro (_|i) (_|j) hij
      · exact False.elim hij
      · exact fun h => hr h j hij
      · exact False.elim hij
      · exact he i j hij
    · intro h i hi
      change i = none at hi
      subst i
      exact hb h

theorem wt_union (G K : Forest) (x : Mask G) (y : Mask K) :
    wt (union G K) ((splitU G K).symm (x,y)) = wt G x + wt K y := by
  exact Fintype.sum_sum_type (fun i => (((splitU G K).symm (x,y)) i).toNat)

theorem wt_node (G : Forest) (s : Bool) (x : Mask G) :
    wt (node G) ((splitN G).symm (s,x)) = s.toNat + wt G x := by
  exact Fintype.sum_option (fun i => (((splitN G).symm (s,x)) i).toNat)

def zero : Jet := ⟨0,0,0⟩
def atom (n : ℕ) : Jet :=
  ⟨if n = 0 then 1 else 0, if n = 1 then 1 else 0, if n = 2 then 1 else 0⟩
def shift : ℕ → Jet → Jet
  | 0, f => f
  | n+1, f => z (shift n f)

theorem atom_mul (a b : ℕ) : atom (a+b) = mul (atom a) (atom b) := by
  rcases a with _|_|_|a <;> rcases b with _|_|_|b <;> simp [atom, mul] <;> omega

theorem atom_shift (n a : ℕ) : atom (a+n) = shift n (atom a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ, shift, ← ih]
    simp [z, atom]

def agg {α : Type} [Fintype α] (f : α → Jet) : Jet :=
  ⟨∑ i, (f i).c, ∑ i, (f i).b, ∑ i, (f i).d⟩

theorem agg_eq {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (f : α → Jet) :
    agg f = agg (fun z => f (e.symm z)) := by
  simp only [agg, e.symm.sum_comp (fun i => (f i).c), e.symm.sum_comp (fun i => (f i).b), e.symm.sum_comp (fun i => (f i).d)]

theorem agg_pair {α β : Type} [Fintype α] [Fintype β] (f : α → Jet) (g : β → Jet) :
    agg (fun p : α × β => mul (f p.1) (g p.2)) = mul (agg f) (agg g) := by
  simp only [agg, mul, Fintype.sum_prod_type, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]

theorem agg_shift {α : Type} [Fintype α] (f : α → Jet) (n : ℕ) :
    agg (fun x => shift n (f x)) = shift n (agg f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [shift, ← ih]
    simp [shift, agg, z]

def item (G : Forest) (b : Bool) (n : ℕ) (x : Mask G) : Jet :=
  if valid G b x then atom (n - wt G x) else zero

def Profile (G : Forest) (b : Bool) (n : ℕ) (j : Jet) : Prop :=
  (∀ x, valid G b x → wt G x ≤ n) ∧ agg (item G b n) = j


theorem ProductProfile {G K : Forest} {b : Bool} {n m : ℕ} {p q : Jet}
    (hG : Profile G b n p) (hK : Profile K b m q) :
    Profile (union G K) b (n + m) (mul p q) := by
  constructor
  · intro z
    obtain ⟨⟨x,y⟩,rfl⟩ := (splitU G K).symm.surjective z
    rw [valid_union, wt_union]
    exact fun h => Nat.add_le_add (hG.1 x h.1) (hK.1 y h.2)
  · rw [agg_eq (splitU G K), ← hG.2, ← hK.2, ← agg_pair]
    apply congrArg agg
    funext z
    obtain ⟨x,y⟩ := z
    by_cases ha : valid G b x
    · by_cases hb : valid K b y
      · have e : n+m-(wt G x+wt K y) = n-wt G x + (m-wt K y) := by
          have := hG.1 x ha
          have := hK.1 y hb
          omega
        simp [item, valid_union, wt_union, ha, hb, e, atom_mul]
      · simp [item, valid_union, ha, hb, zero, mul]
    · simp [item, valid_union, ha, zero, mul]

theorem node_slice {G : Forest} {s : Bool} {n : ℕ} {p : Jet}
    (h : Profile G s n p) (N k : ℕ) (e : N = s.toNat + n + k) :
    agg (fun x => item (node G) false N ((splitN G).symm (s,x))) = shift k p := by
  rw [← h.2, ← agg_shift]
  apply congrArg agg
  funext x
  by_cases hv : valid G s x
  · have he : N - (s.toNat + wt G x) = n - wt G x + k := by have := h.1 x hv; omega
    simp [item, valid_node, hv, wt_node, he, atom_shift]
  · have he : shift k zero = zero := by
      clear e
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [shift]
        exact congrArg z ih
    simp [item, valid_node, hv, he]

theorem agg_node {G : Forest} (f : Mask (node G) → Jet) :
    agg f = add (agg (fun x => f ((splitN G).symm (true,x))))
      (agg (fun x => f ((splitN G).symm (false,x)))) := by
  rw [agg_eq (splitN G)]
  simp only [agg, add, Fintype.sum_prod_type, Fintype.sum_bool]

theorem NodeFree {G : Forest} {n m : ℕ} {p q : Jet}
    (hout : Profile G false n p) (hin : Profile G true m q)
    (N i o : ℕ) (ei : N = 1 + m + i) (eo : N = n + o) :
    Profile (node G) false N (add (shift i q) (shift o p)) := by
  constructor
  · intro z
    obtain ⟨⟨s,x⟩,rfl⟩ := (splitN G).symm.surjective z
    rw [valid_node, wt_node]
    intro hv
    cases s
    · have := hout.1 x hv.1
      simp; omega
    · have := hin.1 x hv.1
      simp; omega
  · rw [agg_node, node_slice hin N i (by simpa using ei),
      node_slice hout N o (by simpa using eo)]

theorem NodeBlocked {G : Forest} {n : ℕ} {p : Jet}
    (hout : Profile G false n p) : Profile (node G) true n p := by
  constructor
  · intro z
    obtain ⟨⟨s,x⟩,rfl⟩ := (splitN G).symm.surjective z
    rw [valid_node, wt_node]
    intro hv
    have hs := hv.2 rfl
    subst s
    simpa using hout.1 x hv.1
  · have hei (x : Mask G) : item (node G) true n ((splitN G).symm (true,x)) = zero := by
      simp [item, valid_node]
    have heo (x : Mask G) : item (node G) true n ((splitN G).symm (false,x)) =
        item G false n x := by simp [item, valid_node, wt_node]
    rw [agg_node]
    simp only [hei, heo]
    rw [show agg (fun _ : Mask G => zero) = zero by simp [agg, zero]]
    simpa [add,zero,agg] using hout.2


theorem empty_profile (b : Bool) : Profile empty b 0 ⟨1,0,0⟩ := by
  have hv (x : Mask empty) : valid empty b x := by
    exact ⟨fun i => (nomatch i), fun _ i => nomatch i⟩
  have hw (x : Mask empty) : wt empty x = 0 := by simp [wt,empty]
  constructor
  · intro x _; rw [hw]
  · simp [agg, item, hv, hw, atom, show Fintype.card (Mask empty) = 1 by
      simp [Mask,empty]]

def graph : Tree → Forest
  | .leaf => node empty
  | .fork l r => node (union (graph l) (graph r))

def Fits (G : Forest) (s : State) :=
  Profile G false (rank s) s.free ∧ Profile G true s.base s.blocked

theorem add_swap (j k : Jet) : add j k = add k j := by simp [add, Nat.add_comm]

theorem join_fits {G K : Forest} {l r : State} (hl : Fits G l) (hr : Fits K r) :
    Fits (node (union G K)) (join l r) := by
  have hout := ProductProfile hl.1 hr.1
  have hin := ProductProfile hl.2 hr.2
  have hblock := NodeBlocked hout
  rcases l with ⟨x, u, p,q⟩
  rcases r with ⟨y, v, a,c⟩
  cases u <;> cases v <;> refine ⟨?_,hblock⟩
  · exact NodeFree hout hin _ 0 1 (by simp [join,rank]; omega) (by simp [join,rank])
  · simp only [join]
    rw [add_swap]
    exact NodeFree hout hin _ 0 0 (by simp [join,rank]; omega) (by simp [join,rank])
  · simp only [join]
    rw [add_swap]
    exact NodeFree hout hin _ 0 0 (by simp [join,rank]; omega) (by simp [join,rank])
  · simp only [join]
    rw [add_swap]
    exact NodeFree hout hin _ 1 0 (by simp [join,rank]; omega) (by simp [join,rank])

theorem solves (t : Tree) : Fits (graph t) (solve t) := by
  induction t with
  | leaf =>
    exact ⟨NodeFree (empty_profile false) (empty_profile true) 1 0 1 rfl rfl,
      NodeBlocked (empty_profile false)⟩
  | fork l r hl hr => exact join_fits hl hr

def triple (G : Forest) := union (union G G) G
def T (m : ℕ) := node (triple (graph (H m)))

theorem exact_profile (m : ℕ) :
    Profile (T m) false (treeTop m).1 (treeTop m).2 := by
  have h := solves (H m)
  rw [branch_dp] at h
  have hout := ProductProfile (ProductProfile h.1 h.1) h.1
  have hin := ProductProfile (ProductProfile h.2 h.2) h.2
  rw [tree_dp]
  unfold F
  rw [add_swap]
  exact NodeFree hout hin _ 2 0 (by dsimp; omega) (by simp [rank]; omega)

theorem order (t : Tree) : Fintype.card (graph t).V = vertices t := by
  induction t with
  | leaf => simp [graph, node, empty, vertices]
  | fork l r hl hr => simp [graph, vertices, node, union, hl, hr]

theorem size_exact (m : ℕ) : Fintype.card (T m).V + 26 = 30 * 2^m := by
  have := size_tree m
  unfold vertexCount at this
  simp [T,node, triple,union,order]
  omega


/-- Cardinality of the independent vertex subsets of size k. -/
def actual (G : Forest) (k : ℕ) : ℕ :=
  (univ.filter (fun x : Mask G => independent G x ∧ wt G x = k)).card

theorem layer {G : Forest} {n : ℕ} {p : Jet}
    (h : Profile G false n p) (j : ℕ) (hj : j ≤ n) :
    (∑ x : Mask G, if valid G false x then
      (if n - wt G x = j then 1 else 0 : ℕ) else 0) = actual G (n-j) := by
  unfold actual
  rw [Finset.card_filter]
  apply sum_congr rfl
  intro x _
  by_cases hi : independent G x
  · have hv : valid G false x := ⟨hi, by simp⟩
    have he : n - wt G x = j ↔ wt G x = n - j := by have := h.1 x hv; omega
    simp [hi,hv,he]
  · simp [valid,hi]

theorem exact_counts (m : ℕ) :
    let n := (treeTop m).1
    actual (T m) n = 1 ∧
    actual (T m) (n-1) = (treeTop m).2.b ∧
    actual (T m) (n-2) = (treeTop m).2.d ∧
    (∀ x : Mask (T m), independent (T m) x → wt (T m) x ≤ n) := by
  let n := (treeTop m).1
  have hn : 2 ≤ n := by unfold n; rw [tree_dp]; dsimp; omega
  have h := exact_profile m
  have hc : (treeTop m).2.c = 1 := by rw [tree_dp]; exact (top m).1
  have he := h.2
  refine ⟨?_,?_,?_,fun x hx => h.1 x ⟨hx,by simp⟩⟩
  · rw [← hc]
    have ha := layer h 0 (Nat.zero_le _)
    simp only [Nat.sub_zero] at ha
    rw [← ha, ← he]
    simp only [agg]
    apply sum_congr rfl
    intro x _
    unfold item
    by_cases hv : valid (T m) false x <;> simp only [hv, if_true, if_false,atom,zero]
  · rw [← layer h 1 (by omega), ← he]
    simp only [agg]
    apply sum_congr rfl
    intro x _
    unfold item
    by_cases hv : valid (T m) false x <;> simp only [hv, if_true, if_false,atom,zero]
  · rw [← layer h 2 hn, ← he]
    simp only [agg]
    apply sum_congr rfl
    intro x _
    unfold item
    by_cases hv : valid (T m) false x <;> simp only [hv, if_true, if_false,atom,zero]

theorem actual_exponential (m : ℕ) :
    let G := T (m+1)
    let n := (treeTop (m+1)).1
    4^(2^m) * (actual G (n-1) * actual G (n-1)) ≤
      81 * actual G (n-2) * actual G n := by
  obtain ⟨hc,hb,hd,_⟩ := exact_counts (m+1)
  have ht : (treeTop (m+1)).2.c = 1 := by rw [tree_dp]; exact (top _).1
  dsimp only
  rw [hc,hb,hd]
  simpa only [ht] using tree_exponential m


def rc (G : Forest) := ∑ i, if G.roots i then 1 else 0
def inc (G : Forest) (v : G.V) := ∑ i, if G.edge i v then 1 else 0
def out (G : Forest) (v : G.V) := ∑ i, if G.edge v i then 1 else 0

def Graded (G : Forest) :=
  ∃ d : G.V → ℕ, (∀ i, G.roots i → d i = 0) ∧ ∀ i j, G.edge i j → d j = d i + 1

def Parent (G : Forest) :=
  ∀ i, inc G i + (if G.roots i then 1 else 0) = 1

def Branching (G : Forest) := ∀ i, out G i = 0 ∨ out G i = 2

structure Shape (G : Forest) (k : ℕ) : Prop where
  roots : rc G = k
  parent : Parent G
  grade : Graded G
  children : Branching G

theorem shape_union {G K : Forest} {m n : ℕ} (h : Shape G m) (k : Shape K n) :
    Shape (union G K) (m+n) := by
  constructor
  · rw [← h.roots, ← k.roots]
    simp [-Finset.sum_boole, rc, union, Fintype.sum_sum_type]
  · rintro (v|v)
    · simpa [-Finset.sum_boole,inc,union,Fintype.sum_sum_type] using h.parent v
    · simpa [-Finset.sum_boole,inc,union,Fintype.sum_sum_type] using k.parent v
  · obtain ⟨a,ha,ea⟩ := h.grade
    obtain ⟨b,hb,eb⟩ := k.grade
    refine ⟨Sum.elim a b, ?_, ?_⟩
    · rintro (v|v)
      · exact ha v
      · exact hb v
    · rintro (i|i) (j|j) he
      · exact ea i j he
      · exact False.elim he
      · exact False.elim he
      · exact eb i j he
  · rintro (v|v)
    · simpa [-Finset.sum_boole,out,union,Fintype.sum_sum_type] using h.children v
    · simpa [-Finset.sum_boole,out,union,Fintype.sum_sum_type] using k.children v

theorem node_parent {G : Forest} (h : Parent G) : Parent (node G) := by
  rintro (_|v)
  · simp [-Finset.sum_boole,inc,node,Fintype.sum_option]
  · simpa [-Finset.sum_boole,inc,node,Fintype.sum_option,Nat.add_comm] using h v

theorem node_grade {G : Forest} (h : Graded G) : Graded (node G) := by
  obtain ⟨d,hr,he⟩ := h
  refine ⟨fun v => Option.elim v 0 (fun i => d i + 1), ?_, ?_⟩
  · intro i hi
    change i = none at hi
    subst i
    rfl
  · rintro (_|i) (_|j) hij
    · exact False.elim hij
    · exact congrArg Nat.succ (hr j hij)
    · exact False.elim hij
    · exact congrArg Nat.succ (he i j hij)

theorem node_shape {G : Forest} {k : ℕ} (h : Shape G k) (hk : k = 0 ∨ k = 2) :
    Shape (node G) 1 := by
  refine ⟨by simp [rc,node,Fintype.sum_option], node_parent h.parent, node_grade h.grade, ?_⟩
  rintro (_|v)
  · have hh : out (node G) none = rc G := by simp [-Finset.sum_boole,out,rc,node,Fintype.sum_option]
    rw [hh,h.roots]; exact hk
  · simpa [-Finset.sum_boole,out,node,Fintype.sum_option] using h.children v

theorem shape_graph (t : Tree) : Shape (graph t) 1 := by
  induction t with
  | leaf =>
    apply node_shape (k := 0) _ (Or.inl rfl)
    exact ⟨by simp [rc,empty], fun i => (nomatch i),
      ⟨fun _ => 0,fun i => (nomatch i), fun i => nomatch i⟩,fun i => nomatch i⟩
  | fork _ _ hl hr => exact node_shape (shape_union hl hr) (Or.inr rfl)

theorem shape_arms (m : ℕ) : Shape (triple (graph (H m))) 3 :=
  shape_union (shape_union (shape_graph _) (shape_graph _)) (shape_graph _)

theorem oriented (m : ℕ) : Graded (T m) := node_grade (shape_arms m).grade
theorem t_parent (m : ℕ) : Parent (T m) := node_parent (shape_arms m).parent

def undirected (G : Forest) (h : Graded G) : SimpleGraph G.V where
  Adj i j := G.edge i j ∨ G.edge j i
  symm := fun _ _ h => h.symm
  loopless i := by
    obtain ⟨d,_,he⟩ := h
    rintro (hi|hi) <;> have := he i i hi <;> omega

def tree (m : ℕ) := undirected (T m) (oriented m)


theorem degree_formula (G : Forest) (h : Graded G) (v : G.V) :
    (undirected G h).degree v = out G v + inc G v := by
  let g := undirected G h
  have he : g.neighborFinset v = univ.filter (fun w => g.Adj v w) := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, mem_filter, mem_univ, true_and]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, he, Finset.card_filter]
  unfold out inc
  rw [← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro w _
  obtain ⟨d,_,hs⟩ := h
  by_cases h1 : G.edge v w
  · have h2 : ¬G.edge w v := by intro hw; have := hs v w h1; have := hs w v hw; omega
    simp [g,undirected,h1,h2]
  · simp [g,undirected,h1]

theorem degrees (m : ℕ) (v : (T m).V) :
    (tree m).degree v = 1 ∨ (tree m).degree v = 3 := by
  unfold tree
  rw [degree_formula]
  let G := triple (graph (H m))
  have h := t_parent m v
  cases v with
  | none =>
    have hr : out (T m) none = rc G := by
      simp [-Finset.sum_boole,G,T,out,rc,node,Fintype.sum_option]
    rw [hr,show rc G = 3 from (shape_arms m).roots]
    have he : inc (T m) none = 0 := by simp [T,inc,node]
    rw [he]; decide
  | some i =>
    have hi : inc (T m) (some i) = 1 := by simpa [T,node] using h
    have ho : out (T m) (some i) = out G i := by
      simp [-Finset.sum_boole,G,T,out,node,Fintype.sum_option]
    rw [hi,ho]
    rcases (shape_arms m).children i with hl|hl <;> unfold G <;> rw [hl] <;> decide

theorem connected (m : ℕ) : (tree m).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨none, ?_⟩
  obtain ⟨d,_,hd⟩ := oriented m
  intro v
  induction v using WellFounded.induction (measure d).wf with
  | h v ih =>
    by_cases hr : (T m).roots v
    · change v = none at hr
      subst v
      exact SimpleGraph.Reachable.refl _
    have hp : ∃ i, (T m).edge i v := by
      apply Classical.byContradiction
      intro hn
      have hn : ∀ i, ¬(T m).edge i v := fun i h => hn ⟨i,h⟩
      have h := t_parent m v
      simp [inc,hr,hn] at h
    obtain ⟨i,hi⟩ := hp
    have hlt : d i < d v := by rw [hd i v hi]; omega
    exact (ih i hlt).trans (SimpleGraph.Adj.reachable (show (tree m).Adj i v from Or.inl hi))

theorem isTree (m : ℕ) : (tree m).IsTree := by
  refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨connected m, ?_⟩
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (tree m)
  have hcard : rc (T m) = 1 := by simp [T,node,rc]
  have he : (∑ i, out (T m) i) = ∑ i, inc (T m) i := by
    unfold out inc
    exact Finset.sum_comm
  have hp : (∑ i, inc (T m) i) + rc (T m) = Fintype.card (T m).V := by
    unfold rc
    rw [← sum_add_distrib]
    have hpp := t_parent m
    unfold Parent at hpp
    simp only [hpp, sum_const,card_univ,smul_eq_mul,mul_one]
  rw [SimpleGraph.edgeFinset_card] at hsum
  simp only [tree,degree_formula,sum_add_distrib,he] at hsum
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  unfold tree
  omega


def chosen (G : Forest) (x : Mask G) : Finset G.V := univ.filter (fun i => x i = true)

theorem chosen_card (G : Forest) (x : Mask G) : (chosen G x).card = wt G x := by
  unfold chosen wt
  rw [Finset.card_filter]
  apply sum_congr rfl
  intro i _
  cases x i <;> decide

theorem chosen_mem (G : Forest) (x : Mask G) (i : G.V) : i ∈ chosen G x ↔ x i = true := by
  simp [chosen]

theorem masks (G : Forest) (S : Finset G.V) : ∃ x, chosen G x = S := by
  refine ⟨fun i => decide (i ∈ S), ?_⟩
  ext i
  simp [chosen]

theorem selected (G : Forest) (h : Graded G) (x : Mask G) :
    (undirected G h).IsIndepSet (chosen G x) ↔ independent G x := by
  constructor
  · intro hs i j he hi
    have ha : (undirected G h).Adj i j := Or.inl he
    by_cases hj : x j = true
    · exact (hs ((chosen_mem _ _ i).mpr hi) ((chosen_mem _ _ j).mpr hj) ha.ne ha).elim
    · exact Bool.eq_false_iff.mpr hj
  · intro hi i hi' j hj' _ ha
    have hx := (chosen_mem _ _ i).mp hi'
    have hy := (chosen_mem _ _ j).mp hj'
    rcases ha with he|he
    · exact Bool.false_ne_true ((hi i j he hx).symm.trans hy)
    · exact Bool.false_ne_true ((hi j i he hy).symm.trans hx)

theorem count_eq (m j : ℕ) :
    ((tree m).indepSetFinset j).card = actual (T m) j := by
  symm
  unfold actual
  apply Finset.card_bij (fun x _ => chosen (T m) x)
  · intro x hx
    obtain ⟨hi,hw⟩ := (mem_filter.mp hx).2
    exact SimpleGraph.mem_indepSetFinset_iff.mpr
      ⟨(selected (T m) (oriented m) x).mpr hi,(chosen_card _ _).trans hw⟩
  · intro x _ y _ he
    funext i
    have h : x i = true ↔ y i = true := by rw [← chosen_mem, ← chosen_mem, he]
    exact Bool.eq_iff_iff.mpr h
  · intro S hS
    obtain ⟨x,rfl⟩ := masks (T m) S
    have hs := SimpleGraph.mem_indepSetFinset_iff.mp hS
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,(selected (T m) (oriented m) x).mp hs.isIndepSet,
      (chosen_card _ _).symm.trans hs.card_eq⟩,rfl⟩

theorem alpha (m : ℕ) : (tree m).indepNum = (treeTop m).1 := by
  obtain ⟨hc,_,_,hb⟩ := exact_counts m
  apply Nat.le_antisymm
  · obtain ⟨S,hS⟩ := (tree m).exists_isNIndepSet_indepNum
    obtain ⟨x,rfl⟩ := masks (T m) S
    rw [← hS.card_eq, chosen_card]
    exact hb x ((selected (T m) (oriented m) x).mp hS.isIndepSet)
  · have h : 0 < ((tree m).indepSetFinset (treeTop m).1).card := by rw [count_eq,hc]; decide
    obtain ⟨S,hS⟩ := Finset.card_pos.mp h
    have hs := SimpleGraph.mem_indepSetFinset_iff.mp hS
    rw [← hs.card_eq]
    exact hs.isIndepSet.card_le_indepNum

def coefficient (m j : ℕ) : ℕ := ((tree m).indepSetFinset j).card

/-- The actual independent-set coefficients of the 94-vertex tree. -/
theorem example_tree :
    Fintype.card (T 2).V = 94 ∧ (tree 2).indepNum = 57 ∧
    coefficient 2 57 = 1 ∧ coefficient 2 56 = 165 ∧ coefficient 2 55 = 27295 := by
  have hs := size_exact 2
  obtain ⟨hc,hb,hd,_⟩ := exact_counts 2
  rw [tree_witness.2.1] at hc hb hd
  unfold coefficient
  rw [alpha,tree_witness.2.1,count_eq,count_eq,count_eq]
  exact ⟨by omega,rfl,hc,hb,hd⟩

/-- Nonzero denominator and the exponential lower bound, for the independent
sets enumerated by Mathlib's SimpleGraph.indepSetFinset, not a DP hypothesis. -/
theorem degree_three_family (m : ℕ) :
    let G := tree (m+1)
    let n := G.indepNum
    let a := coefficient (m+1)
    G.IsTree ∧ (∀ v, G.degree v = 1 ∨ G.degree v = 3) ∧
      Fintype.card (T (m+1)).V + 26 = 30 * 2^(m+1) ∧
      n + 15 = 18 * 2^(m+1) ∧
      0 < a (n-1) ∧
      4^(2^m) * (a (n-1) * a (n-1)) ≤ 81 * a (n-2) * a n := by
  refine ⟨isTree _,degrees _,size_exact _,?_,?_,?_⟩
  · rw [alpha]; exact independence_rank _
  · unfold coefficient
    rw [count_eq,alpha,(exact_counts (m+1)).2.1,tree_dp]
    change 0 < (F (m+1)).b
    rw [(top _).2.1,b_step]
    omega
  · unfold coefficient
    simp only [count_eq,alpha]
    exact actual_exponential m

end
end Research.TreeRatio.Actual

