import Bapat.Five.Lookup
import Bapat.Five.Closed
import Bapat.Five.Evidence
import Bapat.Five.Valid0
import Bapat.Five.Valid1
import Bapat.Five.Valid2
import Bapat.Five.Block0
import Bapat.Five.Block1
import Bapat.Five.Block2
import Bapat.GramMinor

/-! # Order five for the rank-two Bapat–Sunder eigenvalue problem

We certify a stronger fourth-moment inequality. The arithmetic modules
check a finite identity using balanced digits; the real interpretation
below proves that this is an identity of the actual Gram and Bloch
expressions for every family of five unit spinors.

All orbits use sums, not normalized averages. Terms in each orbit may be
folded by a permutation of the labels. The three Gram matrices act on
scalars, vectors and symmetric traceless two-tensors, respectively.
-/

/-! ## Checking pair products, including signed volumes -/
open Finset Matrix Equiv BigOperators ComplexConjugate
open scoped Matrix ComplexOrder
noncomputable section
namespace Bapat.Five
set_option maxHeartbeats 1200000

open Tape Registry

def value3 (r : Field) (x : ℕ) := vol3 (r (readV x 0)) (r (readV x 1)) (r (readV x 2))

theorem shift_small {w : ℕ} (hw : Small w 8) (a b i j k : ℕ) :
    Small (shift3 w a b i j k) 11 := by
  exact ((hw.add (small_edge (readV a 0) (readV b i)) (by decide)).add
    (small_edge (readV a 1) (readV b j)) (by decide)).add
    (small_edge (readV a 2) (readV b k)) (by decide)

theorem shift_ev {w : ℕ} (hw : Small w 8) (a b i j k : ℕ) {r : Field} (hr : UnitField r) :
    ev r (shift3 w a b i j k) = ev r w *
      dot3 (r (readV a 0)) (r (readV b i)) *
      dot3 (r (readV a 1)) (r (readV b j)) *
      dot3 (r (readV a 2)) (r (readV b k)) := by
  let x := small_edge (readV a 0) (readV b i)
  let y := small_edge (readV a 1) (readV b j)
  let z := small_edge (readV a 2) (readV b k)
  change ev r (w+fromEdge (readV a 0) (readV b i)+fromEdge (readV a 1) (readV b j)+
       fromEdge (readV a 2) (readV b k)) = _
  rw [ev_add r ((hw.add x (by decide)).add y (by decide)) z (by decide),
      ev_add r (hw.add x (by decide)) y (by decide),ev_add r hw x (by decide)]
  simp only [ev_edge hr]

theorem detVal (u v w : R3) :
    (Matrix.of ![u,v,w] : Matrix (Fin 3) (Fin 3) ℝ).det = vol3 u v w := by
  simp [Matrix.det_fin_three,vol3];ring

theorem expansion (u v w x y z : R3) : vol3 u v w * vol3 x y z =
    dot3 u x*dot3 v y*dot3 w z + dot3 u y*dot3 v z*dot3 w x + dot3 u z*dot3 v x*dot3 w y -
      (dot3 u x*dot3 v z*dot3 w y + dot3 u y*dot3 v x*dot3 w z + dot3 u z*dot3 v y*dot3 w x) := by
  have hg := Orthogonal.gram3_product (Matrix.of ![u,v,w]) (Matrix.of ![x,y,z])
  rw [detVal,detVal] at hg
  rw [←hg, Matrix.det_fin_three]
  simp [dot3]
  ring!

theorem minor3_ok {n : ℕ} {v : ℕ → ℝ} {κ : Type} [Fintype κ]
    {r : κ → Field} (h : ∀ i, UnitField (r i)) (q : ℕ → Score)
    (hq : ∀ w, Small w 11 → Tracks n v (q w) (∑ i, ev (r i) w)) {w : ℕ}
    (hw : Small w 8) (a b : ℕ) : Tracks n v (minor3 q w a b)
      (∑ i, ev (r i) w * (value3 (r i) a * value3 (r i) b)) := by
  let p (i j k : ℕ) := hq _ (shift_small hw a b i j k)
  have hh := (((p 0 1 2).plus (p 1 2 0)).plus (p 2 0 1)).minus
    (((p 0 2 1).plus (p 1 0 2)).plus (p 2 1 0))
  simp only [←sum_add_distrib,←sum_sub_distrib] at hh
  apply Eq.mp _ hh
  unfold minor3
  dsimp only
  congr 1
  exact sum_congr rfl fun i _ => by simp only [shift_ev hw _ _ _ _ _ (h i),value3,expansion];ring

def scalar3 (r : Field) (x : ℕ) := if x=0 then 1 else value3 r x
def mon (r : Field) (g x : ℕ) := ev r g * scalar3 r x
def page (r : Field) (u : Pixel) := (u.c:ℝ) * mon r u.w u.v
def ink (r : Field) (L : Strip) := (L.map (page r)).sum

@[simp] theorem ink_nil (r : Field) : ink r [] = 0 := rfl
@[simp] theorem ink_cons (r : Field) (a : Pixel) (L : Strip) :
    ink r (a::L) = page r a + ink r L := rfl
@[simp] theorem ink_append (r : Field) (L K : Strip) :
    ink r (L++K) = ink r L + ink r K := by simp [ink]

def Bounded (L : Strip) : Prop := ∀ p ∈ L, Small p.w 4

theorem pair_ok {n : ℕ} {v : ℕ → ℝ} {κ : Type} [Fintype κ]
    {r : κ → Field} (h : ∀ i, UnitField (r i)) (q : Mapper)
    (hq : ∀ w t, Small w 11 → Tracks n v (q w t) (∑ i, mon (r i) w t)) {a b : Pixel}
    (ha : Small a.w 4) (hb : Small b.w 4) : Tracks n v (pairProd q a b)
      (∑ i, page (r i) a * page (r i) b) := by
  have hw := ha.add hb (by decide)
  let f := fun z => q z 0
  have hf (w : ℕ) (h0 : Small w 11) : Tracks n v (f w) (∑ i, ev (r i) w) := by
    simpa [f,mon,scalar3] using hq w 0 h0
  have hc : ∑ i, page (r i) a * page (r i) b =
      ((a.c*b.c:ℤ):ℝ) * ∑ i, ev (r i) (a.w+b.w) * (scalar3 (r i) a.v * scalar3 (r i) b.v) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by simp only [page,mon,ev_add _ ha hb (by decide),Int.cast_mul];ring
  rw [hc]
  unfold pairProd
  apply Tracks.mul
  by_cases h1 : a.v = 0
  · simpa [h1,mon,scalar3] using hq _ b.v (hw.weaken (by decide : 4+4 ≤ 11))
  by_cases h2 : b.v = 0
  · simpa [h1,h2,mon,scalar3] using hq _ a.v (hw.weaken (by decide : 4+4 ≤ 11))
  simpa [h1,h2,scalar3,f] using minor3_ok h f hf hw a.v b.v

theorem paint_ok {n : ℕ} {v : ℕ → ℝ} {κ : Type} [Fintype κ]
    {r : κ → Field} (q : Mapper)
    (hq : ∀ w t, Small w 11 → Tracks n v (q w t) (∑ i, mon (r i) w t)) {L : Strip}
    (hL : Bounded L) : Tracks n v (paint q L) (∑ i, ink (r i) L) := by
  induction L with
  | nil => simpa [paint,scores] using (Tracks.zero (n:=n) (f:=v))
  | cons a L ih =>
    have h1 := (hq _ a.v ((hL a (by simp)).weaken (by decide : 4 ≤ 11))).mul a.c
    rw [paint,scores]
    have h2 := ih (fun i hi => hL i (by simp [hi]))
    simp only [ink_cons,page,sum_add_distrib,←mul_sum]
    exact h1.plus h2

theorem blend_ok {n : ℕ} {v : ℕ → ℝ} {κ : Type} [Fintype κ]
    {r : κ → Field} (h : ∀ i, UnitField (r i)) (q : Mapper)
    (hq : ∀ w t, Small w 11 → Tracks n v (q w t) (∑ i, mon (r i) w t)) {L K : Strip}
    (hL : Bounded L) (hK : Bounded K) : Tracks n v (blend q L K)
      (∑ i, ink (r i) L * ink (r i) K) := by
  induction L with
  | nil => simpa [blend,scores] using (Tracks.zero (n:=n) (f:=v))
  | cons a L ih =>
    have h1 : Tracks n v (scores (pairProd q a) K)
        (∑ i, page (r i) a * ink (r i) K) := by
      clear ih
      induction K with
      | nil => simpa [scores] using (Tracks.zero (n:=n) (f:=v))
      | cons b K ik =>
        rw [scores]
        simp only [ink_cons,mul_add,sum_add_distrib]
        exact (pair_ok h q hq (hL a (by simp)) (hK b (by simp))).plus
          (ik (fun j hj => hK j (by simp [hj])))
    rw [blend,scores]
    simp only [ink_cons,add_mul,sum_add_distrib]
    exact h1.plus (ih (fun i hi => hL i (by simp [hi])))

end Bapat.Five
end

/-! ## Vanishing four-by-four Gram corrections -/
open Finset Matrix Equiv BigOperators ComplexConjugate
open scoped Matrix ComplexOrder
noncomputable section
namespace Bapat.Five
set_option maxHeartbeats 1200000

open Tape Registry

theorem box_ok {g n : ℕ} (h : box g n) : Small g n := by
  simp only [Tape.box,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1,fun i => of_decide_eq_true (every_ok _ 0 10 h.2 i (by omega) i.isLt)⟩

theorem closed4 (a b c d e f g h : R3) :
    dot3 a e*(vol3 b c d * vol3 f g h) -
    dot3 a f*(vol3 b c d * vol3 e g h) +
    dot3 a g*(vol3 b c d * vol3 e f h) -
    dot3 a h*(vol3 b c d * vol3 e f g) = 0 := by
  have k : dot3 a e * vol3 f g h - dot3 a f * vol3 e g h +
      dot3 a g * vol3 e f h - dot3 a h * vol3 e f g = 0 := by
    unfold dot3 vol3
    ring
  linear_combination (vol3 b c d) * k

theorem minor4_eval {w : ℕ} (hw : Small w 4) (b : Bool) {r : Field} (hr : UnitField r) :
    Observe r (minor4 (point atlas) w b) 0 := by
  let d : Label := if b then 4 else 3
  have h (j : Label) (v : ℕ) := minor3_ok (r:=fun σ : Perm Label => r ∘ σ)
    (fun σ i=>hr (σ i)) (point atlas) (fun g _ => point_ok r g)
    ((hw.add (small_edge 0 j) (by decide)).weaken (by decide : 4+1 ≤ 8)) 0x321 v
  have hh := (((h 0 (256*d.val+0x21)).minus (h 1 (256*d.val+0x20))).plus
    (h 2 (256*d.val+0x10))).minus (h d 0x210)
  simp only [←sum_sub_distrib,←sum_add_distrib] at hh
  have e : (if b then 4 else 3 : ℕ) = d.val := by unfold d; cases b <;>rfl
  unfold minor4
  rw [e]
  have hd1 (s : Field) : value3 s (256*d.val+0x21) = vol3 (s 1) (s 2) (s d) := by
    unfold d; cases b <;>rfl
  have hd2 (s : Field) : value3 s (256*d.val+0x20) = vol3 (s 0) (s 2) (s d) := by
    unfold d; cases b <;>rfl
  have hd3 (s : Field) : value3 s (256*d.val+0x10) = vol3 (s 0) (s 1) (s d) := by
    unfold d; cases b <;>rfl
  have he (s : Field) (hs : UnitField s) (i : Label) : ev s (w+fromEdge (0:Label) i) =
      ev s w * dot3 (s 0) (s i) := by
    rw [ev_add s hw (small_edge 0 i) (by decide),ev_edge hs]
  convert hh using 1
  symm
  refine sum_eq_zero fun σ _ => ?_
  simp only [he _ (show UnitField (r ∘ σ) from fun i => hr (σ i)),hd1,hd2,hd3]
  let s := r ∘ σ
  have v := closed4 (s 0) (s 1) (s 2) (s 3) (s 0) (s 1) (s 2) (s d)
  change ev s w * dot3 (s 0) (s 0) * (vol3 (s 1) (s 2) (s 3) * vol3 (s 1) (s 2) (s d)) -
      ev s w * dot3 (s 0) (s 1) * (vol3 (s 1) (s 2) (s 3) * vol3 (s 0) (s 2) (s d)) +
      ev s w * dot3 (s 0) (s 2) * (vol3 (s 1) (s 2) (s 3) * vol3 (s 0) (s 1) (s d)) -
      ev s w * dot3 (s 0) (s d) * (vol3 (s 1) (s 2) (s 3) * vol3 (s 0) (s 1) (s 2)) = 0
  linear_combination ev s w * v

theorem min4bound : Equations.rel.all (fun p => box p.w 4) := by decide +kernel

theorem residual_ok {r : Field} (hr : UnitField r) : Observe r Equations.value 0 := by
  rw [←scoreEq Equations.exact_rel]
  have hb := List.all_eq_true.mp min4bound
  have h := Tracks.list Equations.rel (fun p => Score.mul p.c (minor4 (point atlas) p.w p.b))
    (fun _ => (0:ℝ)) (fun i hi => by
      simpa only [mul_zero] using (minor4_eval (box_ok (hb i hi)) i.b hr).mul i.c)
  simpa [Tape.residual] using h

end Bapat.Five
end

/-! ## Positive regular-orbit kernels -/
open Finset Matrix Equiv BigOperators ComplexConjugate
open scoped Matrix ComplexOrder
noncomputable section
namespace Bapat.Five
set_option maxHeartbeats 1200000

/-! Averaging one factor of a matrix coefficient suffices, provided
the right translates form a finite regular action. -/
variable {m n : ℕ} {δ : Type} [Fintype δ]

def corr (r : Field) (H : Fin m → Perm Label) (f g : Field → ℝ) :=
  ∑ b, sum5 (fun x => f x * g (x ∘ H b)) r

def roll (H : Fin m → Perm Label) (f : Field → ℝ) (x : Field) := ∑ a, f (x ∘ H a)

def Regular (H : Fin m → Perm Label) : Prop :=
  ∀ a, ∃ p : Perm (Fin m), ∀ b, H a * H b = H (p b)

theorem paired_roll (r : Field) {H : Fin m → Perm Label} (hH : Regular H) (f g : Field → ℝ) :
    (m:ℝ) * corr r H f g = sum5 (fun x => roll H f x * roll H g x) r := by
  have eh (a : Fin m) : corr r H f g =
      ∑ b, sum5 (fun x => f (x ∘ H a) * g (x ∘ H b)) r := by
    obtain ⟨p,hp⟩ := hH a
    refine Fintype.sum_equiv p _ _ fun b => ?_
    rw [←hp]
    exact (sum5_right (fun x => f x * g (x ∘ H b)) r (H a)).symm
  calc
    _ = ∑ _ : Fin m, corr r H f g := by simp
    _ = ∑ a, ∑ b, sum5 (fun x => f (x ∘ H a) * g (x ∘ H b)) r :=
      sum_congr rfl fun a _ => eh a
    _ = _ := by
      unfold sum5 roll
      simp only [sum_mul,mul_sum]
      simp_rw [show ∀ a, (∑ b, ∑ σ : Perm Label, f ((r ∘ σ) ∘ H a) * g ((r ∘ σ) ∘ H b)) =
        ∑ σ : Perm Label, ∑ b, f ((r ∘ σ) ∘ H a) * g ((r ∘ σ) ∘ H b) from fun a => sum_comm]
      rw [sum_comm]
      exact sum_congr rfl fun σ _ => sum_comm

theorem congr_roll (r : Field) {H : Fin m → Perm Label} (hH : Regular H) (hm : 0 < m)
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosSemidef)
    (Q : Fin n → Fin n → ℝ) (Z : Fin n → δ → Field → ℝ)
    (hq : ∀ i j, 6 * Q i j = ∑ d, corr r H (Z i d) (Z j d)) :
    (∀ i j, M i j * Q i j = M j i * Q j i) ∧ 0 ≤ ∑ i, ∑ j, M i j * Q i j := by
  have pos : 0 < (m:ℝ) * 6 := by positivity
  have hq' (i j) : ((m:ℝ) * 6) * Q i j =
      ∑ d, sum5 (fun z => roll H (Z i d) z * roll H (Z j d) z) r := by
    rw [mul_assoc,hq,mul_sum]
    exact sum_congr rfl fun d _ => paired_roll r hH _ _
  constructor
  · intro i j
    have e : Q i j = Q j i := by
      apply mul_left_cancel₀ pos.ne'
      rw [hq',hq']
      simp [mul_comm]
    rw [e]
    have eh : M i j = M j i := by simpa using hM.1.apply j i
    rw [eh]
  apply nonneg_of_mul_nonneg_right _ pos
  let val (d : δ) (σ : Perm Label) (i : Fin n) := roll H (Z i d) (r ∘ σ)
  have hh (i j) : ((m:ℝ)*6)*(M i j * Q i j) =
      ∑ d, ∑ σ, val d σ i * (M i j * val d σ j) := by
    rw [mul_left_comm,hq']
    simp only [sum5,mul_sum,val]
    exact sum_congr rfl fun d _ => sum_congr rfl fun σ _ => by ring
  rw [mul_sum]
  simp only [mul_sum,hh]
  have reorder {ι κ : Type} [Fintype ι] [Fintype κ]
      (f : Fin n → Fin n → ι → κ → ℝ) :
      (∑ i, ∑ j, ∑ a, ∑ b, f i j a b) = ∑ a, ∑ b, ∑ i, ∑ j, f i j a b := by
    let g := fun p : Fin n × Fin n => fun q : ι × κ => f p.1 p.2 q.1 q.2
    have eq : (∑ p, ∑ q, g p q) = ∑ q, ∑ p, g p q := sum_comm
    simpa only [Fintype.sum_prod_type,g] using eq
  rw [reorder (fun i j d σ => val d σ i * (M i j * val d σ j))]
  exact sum_nonneg fun d _ => sum_nonneg fun σ _ => by
    have hv := hM.2 (val d σ)
    simpa [Matrix.mulVec,dotProduct,mul_sum] using hv

def lower (x : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  if i=j then x i j else 2*x i j

theorem doubled (x : ℕ → ℕ → ℝ) (h : ∀ i j : Fin n, x i j = x j i) :
    (∑ i ∈ range n, ∑ j ∈ range (i+1), lower x i j) = ∑ i : Fin n, ∑ j : Fin n, x i j := by
  let y : Fin n → Fin n → ℝ := fun i j => if j.val ≤ i.val then lower x i j else 0
  have row (i : Fin n) : (∑ j, y i j) = ∑ j ∈ range (i.val+1), lower x i j := by
    unfold y
    rw [Fin.sum_univ_eq_sum_range (fun j => if j ≤ i.val then lower x i j else 0), ←sum_filter]
    have e : (range n).filter (fun j => j ≤ i.val) = range (i.val+1) := by ext; simp;omega
    rw [e]
  rw [←Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range (i+1), lower x i j)]
  simp_rw [← row]
  have twin (i j : Fin n) : y i j + y j i = 2*x i j := by
    simp only [y,lower,h j i]
    split_ifs <;> first | omega | ring
  have eq : (∑ i, ∑ j, y j i) = ∑ i, ∑ j, y i j := sum_comm
  have q : (∑ i, ∑ j, (y i j + y j i)) = ∑ i : Fin n, ∑ j : Fin n, 2 * x i j :=
    sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => twin i j))
  simp only [sum_add_distrib,←mul_sum,eq] at q
  linarith

end Bapat.Five
end

/-! ## Certificate of a regular permutation action -/
open Finset Matrix Equiv BigOperators ComplexConjugate
open scoped Matrix ComplexOrder
noncomputable section
namespace Bapat.Five
set_option maxHeartbeats 1200000

open Tape Registry
theorem raw_valid (H : Act) (i : ℕ) : Valid (H.lbl i) (H.edg i) :=
  validated ⟨H.key i % 120, by have hh := Nat.mod_lt (H.key i) (by decide : 0 < 120);omega⟩

def acts (H : Act) (i : Fin H.m) := (raw_valid H i).sigma

theorem acts_apply (H : Act) (i : Fin H.m) (j : Label) :
    (acts H i j).val = H.image i j := rfl

theorem action_regular {H : Act} (h : H.checked) : Regular (acts H) := by
  rw [Act.checked,Bool.and_eq_true] at h
  intro a
  have hv (b : Fin H.m) := every_ok _ 0 H.m (every_ok _ 0 H.m h.2 a (by omega) (by omega)) b
    (by omega) (by omega)
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hv
  let f := fun b : Fin H.m => (⟨H.mul a b,(hv b).1.1⟩ : Fin H.m)
  have inj : Function.Injective f := by
    intro i j hij
    have he : H.mul a i = H.mul a j := congrArg Fin.val hij
    exact Fin.ext (((hv i).1.2).symm.trans ((congrArg (H.div a) he).trans (hv j).1.2))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),fun b => ?_⟩
  ext p
  exact (beq_iff_eq.mp (every_ok _ 0 5 (hv b).2 p (by omega) p.isLt)).symm

def idxA (u : ℕ) : Label := ⟨x0 u%5, Nat.mod_lt _ (by decide)⟩
def idxB (u : ℕ) : Label := ⟨y0 u%5, Nat.mod_lt _ (by decide)⟩
def safe (u : ℕ) := Small (tableKey u) 2 ∧ x0 u < 5 ∧ y0 u < 5

theorem stone_ok {u : ℕ} (h : stone u) : safe u := by
  simp only [stone,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨box_ok h.1.1,h.1.2,h.2⟩

theorem idxA_eq {x : ℕ} (hx : safe x) : (idxA x).val = x0 x := Nat.mod_eq_of_lt hx.2.1
theorem idxB_eq {x : ℕ} (hx : safe x) : (idxB x).val = y0 x := Nat.mod_eq_of_lt hx.2.2

def Aligned (t : ℕ) (f : Perm Label) (a b : ℕ) : Prop := safe a ∧
  Small (tableKey b) 2 ∧ (∀ r, ev r (tableKey b) = ev (r ∘ f) (tableKey a)) ∧
  (t ≠ 0 → x0 b = (f (idxA a)).val) ∧ (t ≠ 0 → t ≠ 1 → y0 b = (f (idxB a)).val)

theorem aligned {H : Act} {X : Frame} (h : H.valid X) (a : Fin X.n) (b : Fin H.m) :
    Aligned X.t (acts H b) (X.rep a) (X.turn a b) := by
  rw [Act.valid,Bool.and_eq_true] at h
  have hh := every_ok _ 0 X.n h.2 a (by omega) (by omega)
  rw [Bool.and_eq_true] at hh
  have hx := stone_ok hh.1
  have kk := every_ok _ 0 H.m hh.2 b (by omega) (by omega)
  simp only [Bool.and_eq_true, Bool.or_eq_true,beq_iff_eq] at kk
  refine ⟨hx, ?_, ?_, ?_, ?_⟩
  · rw [kk.1.1]
    exact (raw_valid H b).small_rotate hx.1
  · intro r;rw [kk.1.1]
    exact (raw_valid H b).ev_rotate r _
  · intro e;rw [acts_apply,idxA_eq hx];exact kk.1.2.resolve_left e
  · intro e f;rw [acts_apply,idxB_eq hx];exact kk.2.resolve_left (not_or.mpr ⟨e,f⟩)

end Bapat.Five
end

/-! ## Three contraction kernels -/
open Finset Matrix Equiv BigOperators ComplexConjugate
open scoped Matrix ComplexOrder
noncomputable section
namespace Bapat.Five
set_option maxHeartbeats 1200000

open Tape Registry

abbrev Component := Fin 3 × Fin 3

def mix (i : Fin 3) : ℝ := if i=0 then 2 else 1

def harm (t : ℕ) (u v : R3) (z : Component) : ℝ :=
  if t=0 then (if z.1=0 then mix z.2 else 0)
  else if t=1 then u z.1 * mix z.2
  else 3*(u z.1*v z.2+u z.2*v z.1) -
    (if z.1=z.2 then 2*dot3 u v else 0)

def pairH (t : ℕ) (u v x y : R3) : ℝ :=
  if t=0 then 1 else if t=1 then dot3 u x
  else 3*(dot3 u x*dot3 v y + dot3 u y*dot3 v x)-2*(dot3 u v*dot3 x y)

theorem harm_pair (t : ℕ) (u v x y : R3) :
    6 * pairH t u v x y = ∑ z : Component, harm t u v z * harm t x y z := by
  by_cases h0 : t=0
  · norm_num [show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide,show (1:Fin 3) ≠ 2 by decide,show (0:Fin 3) ≠ 2 by decide,pairH,harm,mix,h0,Component,Fintype.sum_prod_type,Fin.sum_univ_three]
  by_cases h1 : t=1
  · norm_num [show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide,show (1:Fin 3) ≠ 2 by decide,show (0:Fin 3) ≠ 2 by decide,pairH,harm,mix,h0,h1,Component,Fintype.sum_prod_type,Fin.sum_univ_three,dot3];ring
  norm_num [show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide,show (1:Fin 3) ≠ 2 by decide,show (0:Fin 3) ≠ 2 by decide,pairH,harm,h0,h1,Component,Fintype.sum_prod_type,Fin.sum_univ_three,dot3]
  ring

def phi (t u : ℕ) (z : Component) (r : Field) :=
  ev r (tableKey u)*harm t (r (idxA u)) (r (idxB u)) z

def en (t u v : ℕ) (r : Field) := ev r (tableKey u) * ev r (tableKey v) *
  pairH t (r (idxA u)) (r (idxB u)) (r (idxA v)) (r (idxB v))

theorem local_sym (t u v : ℕ) (r : Field) :
    6 * en t u v r = ∑ z, phi t u z r * phi t v z r := by
  rw [en,mul_left_comm,harm_pair,mul_sum]
  exact sum_congr rfl fun z _ => by unfold phi;ring

theorem aligned_phi {t u v : ℕ} {σ : Perm Label} (h : Aligned t σ u v)
    (z : Component) (r : Field) : phi t v z r = phi t u z (r ∘ σ) := by
  rw [phi,h.2.2.1,phi]
  by_cases h0 : t=0
  · simp [harm,h0]
  have ha : idxA v = σ (idxA u) := Fin.ext (by
    change x0 v%5=_
    rw [h.2.2.2.1 h0,Nat.mod_eq_of_lt (σ (idxA u)).isLt])
  by_cases h1 : t=1
  · simp [harm,h1,ha]
  have hb : idxB v = σ (idxB u) := Fin.ext (by
    change y0 v%5=_
    rw [h.2.2.2.2 h0 h1,Nat.mod_eq_of_lt (σ (idxB u)).isLt])
  rw [ha,hb];rfl

theorem term_ok {t u a b : ℕ} {r : Field} {σ : Perm Label}
    (hr : UnitField r) (hu : safe u) (h : Aligned t σ a b) :
    Observe r (Tape.term t u b) (sum5 (en t u b) r) := by
  let g := tableKey u + tableKey b
  have hg : Small g 4 := hu.1.add h.2.1 (by decide)
  have eg (s : Field) : ev s g = ev s (tableKey u) * ev s (tableKey b) :=
    ev_add s hu.1 h.2.1 (by decide)
  by_cases e0 : t=0
  · unfold en
    simp [Tape.term,e0,pairH,←eg]
    exact point_ok r g
  have ea : (idxA b).val = x0 b := Nat.mod_eq_of_lt (by rw [h.2.2.2.1 e0];exact Fin.isLt _)
  have h1 (i j : Label) :
      Observe r (point atlas (g+fromEdge i j))
        (sum5 (fun x=> ev x g * dot3 (x i) (x j)) r) := by
    apply observe_rewrite hr (point_ok r _)
    intro s hs
    rw [ev_add _ hg (small_edge i j) (by decide),ev_edge hs]
  by_cases e1 : t=1
  · have p := h1 (idxA u) (idxA b)
    simp only [idxA_eq hu,ea] at p
    unfold en
    simpa [Tape.term,e1,pairH,eg] using p
  have eb : (idxB b).val = y0 b := Nat.mod_eq_of_lt (by rw [h.2.2.2.2 e0 e1];exact Fin.isLt _)
  have h2 (i j k l : Label) :
      Observe r (point atlas (g+fromEdge i j+fromEdge k l))
        (sum5 (fun x=> ev x g * dot3 (x i) (x j) * dot3 (x k) (x l)) r) := by
    apply observe_rewrite hr (point_ok r _)
    intro s hs
    rw [ev_add _ (hg.add (small_edge i j) (by decide)) (small_edge k l) (by decide),
      ev_add _ hg (small_edge i j) (by decide), ev_edge hs,ev_edge hs]
  have p := (((h2 (idxA u) (idxA b) (idxB u) (idxB b)).plus
    (h2 (idxA u) (idxB b) (idxB u) (idxA b))).mul 3).minus
    ((h2 (idxA u) (idxB u) (idxA b) (idxB b)).mul 2)
  simp only [idxA_eq hu,idxB_eq hu,ea,eb,sum5_plus,sum5_const,sum5_minus] at p
  simp only [Tape.term,beq_iff_eq,e0,e1,if_false]
  apply observe_rewrite hr p
  intro s _
  simp [en,pairH,e0,e1,eg];ring
end Bapat.Five
end

/-! ## Positivity of the three projected Gram blocks -/
open Finset Matrix Equiv BigOperators ComplexConjugate
open scoped Matrix ComplexOrder
noncomputable section
namespace Bapat.Five
set_option maxHeartbeats 1200000

open Tape Registry
def Qof (r : Field) (H : Act) (X : Frame) (i j : ℕ) :=
  ∑ b : Fin H.m, sum5 (en X.t (X.rep i) (X.turn j b)) r

theorem Qof_pair (r : Field) {H : Act} {X : Frame} (h : H.valid X) (i j : Fin X.n) :
    6 * Qof r H X i j = ∑ z, corr r (acts H) (phi X.t (X.rep i) z) (phi X.t (X.rep j) z) := by
  unfold Qof corr
  rw [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum5_const, sum5_sum]
  exact sum_congr rfl fun σ _ => by
    dsimp only
    rw [local_sym]
    exact sum_congr rfl fun z _ => by rw [aligned_phi (aligned h j b)]

theorem accepted {H : Act} {X : Frame} (h : H.valid X) (i : Fin X.n) : safe (X.rep i) := by
  rw [Act.valid,Bool.and_eq_true] at h
  have hi := every_ok _ 0 X.n h.2 i (by omega) (by omega)
  rw [Bool.and_eq_true] at hi
  exact stone_ok hi.1

theorem entry_observe {H : Act} {X : Frame} (h : H.valid X) {r : Field} (hr : UnitField r)
    (i j : Fin X.n) : Observe r (X.entry i j) (lower (fun a b =>
       (X.coeff a b:ℝ) * Qof r H X a b) i j) := by
  have hM : X.m = H.m := by
    have he := h
    rw [Act.valid,Bool.and_eq_true] at he
    exact beq_iff_eq.mp he.1
  have p := Tracks_fin H.m (fun b => Tape.term X.t (X.rep i) (X.turn j b))
    (fun b => sum5 (en X.t (X.rep i) (X.turn j b)) r)
    (fun b => term_ok hr (accepted h i) (aligned h j b))
  rw [Frame.entry,hM,lower]
  by_cases e : i.val = j.val
  · simp only [e, beq_self_eq_true, if_true] at p ⊢
    exact p.mul _
  · simp only [beq_iff_eq,e,if_false]
    simpa only [Int.cast_mul,Int.cast_ofNat, mul_assoc,Qof] using p.mul (2*X.coeff i j)

set_option exponentiation.threshold 300 in
theorem positive {H : Act} {X : Frame} (hh : H.checked) (h : H.valid X)
    (hM : (Packed.realMat (Packed.unmat X.n X.mat)).PosSemidef)
    {r : Field} (hr : UnitField r) : ∃ z : ℝ, 0 ≤ z ∧ Observe r X.total z := by
  let T (i j : ℕ) := (X.coeff i j:ℝ) * Qof r H X i j
  have hm : 0 < H.m := by
    have he := hh
    rw [Act.checked,Bool.and_eq_true] at he
    exact of_decide_eq_true he.1
  have hproof := congr_roll r (action_regular hh) hm _ hM (fun i j => Qof r H X i j)
    (fun i z => phi X.t (X.rep i) z) (Qof_pair r h)
  have sym : ∀ i j : Fin X.n, T i j = T j i := hproof.1
  refine ⟨∑ i ∈ range X.n, ∑ j ∈ range (i+1), lower T i j, ?_, ?_⟩
  · rw [doubled T sym]
    exact hproof.2
  · apply Tracks.sweep_track
    intro i hi
    apply Tracks.sweep_track
    intro j hj
    exact entry_observe h hr ⟨i,hi⟩ ⟨j,by omega⟩

theorem grams {r : Field} (hr : UnitField r) :
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
    Observe r Data0.total a ∧ Observe r Data1.total b ∧ Observe r Data2.total c := by
  obtain ⟨a,ha,pa⟩ := positive Action12.ok Data0.coded Block0.checked hr
  obtain ⟨b,hb,pb⟩ := positive Action12.ok Data1.coded Block1.checked hr
  obtain ⟨c,hc,pc⟩ := positive Action24.ok Data2.coded Block2.checked hr
  rw [Data0.checked] at pa
  rw [Data1.checked] at pb
  rw [Data2.checked] at pc
  exact ⟨a,b,c,ha,hb,hc,pa,pb,pc⟩

end Bapat.Five
end

/-! ## Averaging each square over a stabilizer -/
open Finset Matrix Equiv BigOperators ComplexConjugate
open scoped Matrix ComplexOrder
noncomputable section
namespace Bapat.Five
set_option maxHeartbeats 1200000

open Tape Registry

theorem entry_uncast (a b c : Label) :
    readV (trip a b c) 0 = a ∧ readV (trip a b c) 1 = b ∧
    readV (trip a b c) 2 = c ∧ (trip a b c = 0 → a=b ∧ b=c) := by
  revert a b c
  decide +kernel

theorem scalar_trip (r : Field) (a b c : Label) (h : ¬ (a=b ∧ b=c)) :
    scalar3 r (trip a b c) = vol3 (r a) (r b) (r c) := by
  obtain ⟨h0,h1,h2,h3⟩ := entry_uncast a b c
  rw [scalar3, if_neg (mt h3 h),value3,h0,h1,h2]

theorem tag_valid (i : ℕ) :
    Valid (vertex (i%120)) (substitute (i%120)) :=
  validated ⟨i%120,by have := Nat.mod_lt i (by decide : 0 < 120);omega⟩

def tauLabel (i : ℕ) := (tag_valid i).sigma

theorem tag_sel (i v : ℕ) :
    alter (i%120) v =
      if v=0 then 0 else trip (tauLabel i (readV v 0)) (tauLabel i (readV v 1))
        (tauLabel i (readV v 2)) := by
  unfold alter
  by_cases h : v=0
  · simp [h]
  simp only [beq_iff_eq,h,if_false]
  have ex (j : ℕ) : sel (i%120) (v >>> (4*j)) = (tauLabel i (readV v j)).val := by
    simp [sel,tauLabel,Valid.sigma,reV,readV,arg5,digit]
  change sel _ (v >>> (4*0)) + 16*sel _ (v >>> (4*1)) + 256*sel _ (v >>> (4*2)) = _
  simp only [ex,trip]

theorem pose_eq (i : ℕ) (r : Field) (u : Bundle) (h : Evidence.healthy u) :
    page r (pose u.w i) = page (r ∘ tauLabel i) u.w := by
  simp only [page,pose,mon,(tag_valid i).ev_rotate,tag_sel]
  by_cases e : u.w.v = 0
  · simp [e,scalar3,tauLabel]
  have hu : readV u.w.v 0 ≠ readV u.w.v 1 := by
    simp [Evidence.healthy,e] at h
    exact fun he => h (congrArg Fin.val he)
  rw [if_neg e,scalar_trip _ _ _ _ (fun he => hu ((tauLabel i).injective he.1)),
     scalar3,if_neg e]
  rfl

theorem copies_ok {L K : Strip} (hc : copies L K) : L = K := by
  induction L generalizing K with
  | nil =>
    cases K <;>simp_all [copies]
  | cons a L ih =>
    cases K with
    | nil => simp [copies] at hc
    | cons b K =>
      simp only [copies,Bool.and_eq_true,beq_iff_eq,List.length_cons,Nat.add_right_cancel_iff,
        List.zip_cons_cons,List.all_cons] at hc
      have h1 : a=b := by
        rcases hc.2.1 with ⟨⟨ha,hb⟩,hc⟩
        cases a;cases b;simp_all
      rw [h1,ih (by simp only [copies,Bool.and_eq_true,beq_iff_eq];exact ⟨hc.1,hc.2.2⟩)]

def InvariantAt (r : Field) (V : Field → ℝ) (c : ℕ) : Prop :=
  ∀ i, keep c i → ∀ σ : Perm Label, V ((r ∘ σ) ∘ tauLabel i) = V (r ∘ σ)

def mixed (r : Field) (V : Field → ℝ) (L : Strip) := sum5 (fun x => ink x L * V x) r

theorem mixed_nil (r : Field) (V : Field → ℝ) : mixed r V [] = 0 := by simp [mixed,sum5]
theorem mixed_app (r : Field) (V : Field → ℝ) (L K : Strip) :
    mixed r V (L++K) = mixed r V L + mixed r V K := by
  simp [mixed,sum5,add_mul,sum_add_distrib]
theorem mixed_cons (r : Field) (V : Field → ℝ) (u : Pixel) (L : Strip) :
    mixed r V (u::L) = sum5 (fun x=> page x u * V x) r + mixed r V L := by
  simp [mixed,sum5,add_mul,sum_add_distrib]

theorem rolling_one {r : Field} {V : Field → ℝ} {c : ℕ} (hv : InvariantAt r V c)
    (u : Bundle) (hh : Evidence.healthy u) (hc : u.tags.all (keep c)) :
    mixed r V u.pieces = sum5 (fun x=> page x u.merged * V x) r := by
  have he (i : ℕ) (hi : keep c i) : sum5 (fun x => page x (pose u.w i)*V x) r =
      sum5 (fun x=> page x u.w * V x) r := by
    rw [←sum5_right (fun x => page x u.w * V x) r (tauLabel i)]
    refine sum_congr rfl fun σ _ => ?_
    dsimp only
    rw [pose_eq _ _ _ hh,hv _ hi σ]
  have A (L : List ℕ) (h : L.all (keep c)) : mixed r V (L.map (pose u.w)) =
      L.length * sum5 (fun x => page x u.w * V x) r := by
    induction L with
    | nil => simp [mixed_nil]
    | cons i L ih =>
      rw [List.all_cons,Bool.and_eq_true] at h
      rw [List.map_cons,mixed_cons,he _ h.1,ih h.2,List.length_cons]
      push_cast;ring
  rw [Bundle.pieces,A _ hc,sum5_const]
  exact sum_congr rfl fun σ _ => by simp [page,Bundle.merged];ring

theorem rolling_eq {r : Field} {V : Field → ℝ} {c : ℕ} (hv : InvariantAt r V c)
    (L : List Bundle) (hh : L.all Evidence.healthy) (hc : tagcheck c L) :
    mixed r V (rolling L) = mixed r V (compact L) := by
  unfold tagcheck at hc
  induction L with
  | nil => rfl
  | cons u L ih =>
    rw [List.all_cons,Bool.and_eq_true] at hh hc
    rw [rolling,List.flatMap_cons,mixed_app,rolling_one hv u hh.1 hc.1,←rolling,
        ih hh.2 hc.2,compact,compact,List.map_cons,mixed_cons]

theorem orb_semantics (r : Field) (w t : ℕ) : Observe r (orb w t)
    (∑ σ : Perm Label, mon (r ∘ σ) w t) := by
  by_cases ht : t=0
  · simpa [orb,ht,mon,scalar3,sum5] using point_ok r w
  · simp only [orb,beq_iff_eq,ht,if_false];exact Tracks.bad

theorem raw_square {r : Field} {V : Field → ℝ} {c : ℕ} (hr : UnitField r)
    (hv : InvariantAt r V c) {L : List Bundle} (hh : L.all Evidence.healthy)
    (hc : tagcheck c L) {K M : Strip} (e : copies (rolling L) K)
    (f : copies (compact L) M) (hk : Bounded K) (hm : Bounded M)
    (hV : ∀ σ : Perm Label, ink (r ∘ σ) K = V (r ∘ σ)) :
    Observe r (blend orb M K) (sum5 (fun x=> (V x)^2) r) := by
  have h := blend_ok (r:=fun σ : Perm Label => r ∘ σ) (fun σ i=>hr (σ i))
    orb (fun g t _=>orb_semantics r g t) hm hk
  have hmixed : mixed r V K = mixed r V M := by
    rw [←copies_ok e,←copies_ok f,rolling_eq hv L hh hc]
  have he : sum5 (fun x => V x ^ 2) r = mixed r V K := by
    unfold mixed sum5
    refine sum_congr rfl fun σ _ => ?_
    dsimp only;rw [sq,hV σ]
  rw [he,hmixed,mixed,sum5]
  simpa only [hV] using h

end Bapat.Five
end

/-! ## Closed expressions for diagonal and off-diagonal entries -/
open Finset Matrix Equiv BigOperators ComplexConjugate
open scoped Matrix ComplexOrder
noncomputable section
namespace Bapat.Five
set_option maxHeartbeats 1200000

def face (r : Field) (i j a b c d : Label) : ℂ :=
   5*tau r i j a*tau r i j b*tau r i j c*tau r i j d +
   10*rho r i j a b*tau r i j c*tau r i j d + rho r i j a b*rho r i j c d

def widen {n : ℕ} (a : Fin (n+1)) (p : Fin n → Fin n) : Fin (n+1) → Fin (n+1) :=
  Fin.cases a fun i => Equiv.swap 0 a (p i).succ

theorem widen_eq {n : ℕ} (a : Fin (n+1)) (p : Perm (Fin n)) :
    widen a p = (Perm.decomposeFin.symm (a,p) : Perm (Fin (n+1))) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp [widen]
  · intro j; simp [widen]

theorem widen_sum {n : ℕ} (f : (Fin (n+1) → Fin (n+1)) → ℂ) :
    (∑ σ : Perm (Fin (n+1)), f σ) =
    ∑ a, ∑ p : Perm (Fin n), f (widen a p) := by
  rw [← (Perm.decomposeFin (n:=n)).symm.sum_comp (fun σ => f σ),Fintype.sum_prod_type]
  simp only [widen_eq]

theorem four_sum (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ) :
    (∑ σ : Perm (Fin 4), f (σ 0) (σ 1) (σ 2) (σ 3)) =
      ((f 0 1 2 3 + f 0 1 3 2) + (f 0 2 1 3 + f 0 2 3 1) + (f 0 3 2 1 + f 0 3 1 2)) +
      ((f 1 0 2 3 + f 1 0 3 2) + (f 1 2 0 3 + f 1 2 3 0) + (f 1 3 2 0 + f 1 3 0 2)) +
      ((f 2 1 0 3 + f 2 1 3 0) + (f 2 0 1 3 + f 2 0 3 1) + (f 2 3 0 1 + f 2 3 1 0)) +
      ((f 3 1 2 0 + f 3 1 0 2) + (f 3 2 1 0 + f 3 2 0 1) + (f 3 0 2 1 + f 3 0 1 2)) := by
  have e : (⇑(default : Perm (Fin 1))) = id := by funext i;exact Subsingleton.elim _ _
  have s2 (g : (Fin 2 → Fin 2) → ℂ) :
      (∑ σ : Perm (Fin 2), g σ) = g (widen 0 id) + g (widen 1 id) := by
    rw [widen_sum g, Fin.sum_univ_two]
    simp only [Fintype.sum_unique,e]
  have s3 (g : (Fin 3 → Fin 3) → ℂ) :
      (∑ σ : Perm (Fin 3), g σ) =
      (g (widen 0 (widen 0 id)) + g (widen 0 (widen 1 id))) +
      (g (widen 1 (widen 0 id)) + g (widen 1 (widen 1 id))) +
      (g (widen 2 (widen 0 id)) + g (widen 2 (widen 1 id))) := by
    rw [widen_sum g,Fin.sum_univ_three]
    exact congrArg₂ (·+·)
      (congrArg₂ (·+·) (s2 (fun p=>g (widen 0 p))) (s2 (fun p=>g (widen 1 p))))
      (s2 (fun p=>g (widen 2 p)))
  let g := fun p : Fin 4 → Fin 4 => f (p 0) (p 1) (p 2) (p 3)
  rw [widen_sum g,Fin.sum_univ_four]
  exact congrArg₂ (·+·)
    (congrArg₂ (·+·) (congrArg₂ (·+·) (s3 (fun p=>g (widen 0 p))) (s3 (fun p=>g (widen 1 p))))
      (s3 (fun p=>g (widen 2 p))))
    (s3 (fun p=>g (widen 3 p)))

def diagFormula (r : Field) (a b c d : Label) : ℝ :=
   120 + 40*(dot3 (r a) (r b) + dot3 (r a) (r c) + dot3 (r a) (r d) +
             dot3 (r b) (r c) + dot3 (r b) (r d) + dot3 (r c) (r d)) +
   8*(dot3 (r a) (r b)*dot3 (r c) (r d) + dot3 (r a) (r c)*dot3 (r b) (r d) +
      dot3 (r a) (r d)*dot3 (r b) (r c))

def stemFormula (r : Field) (x y a b c : Label) : ℝ :=
   20*((1+dot3 (r x) (r y))*dot3 (r b) (r c) + dot3 (r x) (r a) + dot3 (r y) (r a)) +
   4*(dot3 (r x) (r a)+dot3 (r y) (r a))*dot3 (r b) (r c)

def plainFormula (r : Field) (x y a b c : Label) : ℝ :=
   60*(1+dot3 (r x) (r y)) + stemFormula r x y a b c +
      stemFormula r x y b a c + stemFormula r x y c a b

def twistFormula (r : Field) (x y a b c : Label) : ℝ :=
   vol3 (r x) (r y) (r a)*(20+4*dot3 (r b) (r c)) +
   vol3 (r x) (r y) (r b)*(20+4*dot3 (r a) (r c)) +
   vol3 (r x) (r y) (r c)*(20+4*dot3 (r a) (r b))

theorem dotflip (a b : R3) : dot3 a b = dot3 b a := by unfold dot3;ring

set_option maxHeartbeats 2400000 in
theorem face00 (r : Field) : D r 0 0 = (diagFormula r 1 2 3 4 : ℂ) := by
  let f := fun a b c d : Fin 4 => face r 0 0 ((0:Label).succAbove a)
    ((0:Label).succAbove b) ((0:Label).succAbove c) ((0:Label).succAbove d)
  change (∑ σ : Perm (Fin 4), f (σ 0) (σ 1) (σ 2) (σ 3)) = _
  rw [four_sum]
  have e0 : (0:Label).succAbove 0 = 1 := rfl
  have e1 : (0:Label).succAbove 1 = 2 := rfl
  have e2 : (0:Label).succAbove 2 = 3 := rfl
  have e3 : (0:Label).succAbove 3 = 4 := rfl
  simp only [f,e0,e1,e2,e3,face,diagFormula,tau,rho,dotflip]
  norm_num
  push_cast
  ring

set_option maxHeartbeats 2600000 in
theorem face01 (r : Field) :
    D r 0 1 = (plainFormula r 0 1 2 3 4 : ℂ) + Complex.I * twistFormula r 0 1 2 3 4 := by
  let f := fun a b c d : Fin 4 => face r 0 1 ((1:Label).succAbove a)
    ((1:Label).succAbove b) ((1:Label).succAbove c) ((1:Label).succAbove d)
  change (∑ σ : Perm (Fin 4), f (σ 0) (σ 1) (σ 2) (σ 3)) = _
  rw [four_sum]
  have e0 : (1:Label).succAbove 0 = 0 := rfl
  have e1 : (1:Label).succAbove 1 = 2 := rfl
  have e2 : (1:Label).succAbove 2 = 3 := rfl
  have e3 : (1:Label).succAbove 3 = 4 := rfl
  simp only [f,e0,e1,e2,e3,face,plainFormula,stemFormula,twistFormula,tau,rho,joined,dotflip]
  norm_num
  push_cast
  simp only [dotflip (r 2) (r 0),dotflip (r 2) (r 1),dotflip (r 3) (r 0),
    dotflip (r 3) (r 1),dotflip (r 4) (r 0),dotflip (r 4) (r 1)]
  ring
end Bapat.Five
end

/-! ## Reading the entry polynomials -/
open Finset Matrix Equiv BigOperators ComplexConjugate
open scoped Matrix ComplexOrder
noncomputable section
namespace Bapat.Five
set_option maxHeartbeats 1200000
open Tape Registry

theorem two_edges {r : Field} (hr : UnitField r) (a b c d : Label) :
    ev r (fromEdge a b + fromEdge c d) = dot3 (r a) (r b) * dot3 (r c) (r d) := by
  rw [ev_add _ (small_edge a b) (small_edge c d) (by decide),ev_edge hr,ev_edge hr]

theorem ink_diag {r : Field} (hr : UnitField r) (a b c d : Label) :
    ink r (Tape.diag a b c d) = diagFormula r a b c d := by
  simp only [Tape.diag,diagFormula,ink_cons,ink_nil,page,mon,scalar3,if_true,ev0,two_edges hr,ev_edge hr]
  norm_num;ring

theorem ink_stem {r : Field} (hr : UnitField r) (x y a b c : Label) :
    ink r (stem x y a b c) = stemFormula r x y a b c := by
  simp only [stem,stemFormula,ink_cons,ink_nil,page,mon,scalar3,if_true,ev0,two_edges hr,ev_edge hr]
  norm_num;ring

theorem ink_plain {r : Field} (hr : UnitField r) (x y a b c : Label) :
    ink r (plain x y a b c) = plainFormula r x y a b c := by
  simp only [plain,plainFormula,ink_append,ink_stem hr,ink_cons,ink_nil,page,mon,scalar3,if_true,ev0,ev_edge hr]
  norm_num;ring

theorem oriented (r : Field) (w : ℕ) (c : ℤ) (x y a : Label) (h : x ≠ y) :
    page r (orient w x y a c) = (c:ℝ) * (ev r w * vol3 (r x) (r y) (r a)) := by
  unfold orient
  split_ifs <;> simp only [page,mon,Int.cast_neg]
  all_goals simp only [scalar_trip r x y a (fun he => h he.1),
      scalar_trip r x a y (fun he => h (he.1.trans he.2)),
      scalar_trip r a x y (fun he => h he.2),
      scalar_trip r y x a (fun he => h he.1.symm),
      scalar_trip r y a x (fun he => h (he.1.trans he.2).symm),
      scalar_trip r a y x (fun he => h he.2.symm)]
  all_goals unfold vol3; ring

theorem ink_twist {r : Field} (hr : UnitField r) (x y a b c : Label) (h : x ≠ y) :
    ink r (twist x y a b c) = twistFormula r x y a b c := by
  simp only [twist,twistFormula,ink_cons,ink_nil,oriented _ _ _ _ _ _ h,ev0,ev_edge hr]
  norm_num;ring

abbrev atL (u : Address) (i : Label) : Label := tauLabel u.key i

theorem atL_val (u : Address) (i : Label) : (atL u i).val = u.atV i := rfl

theorem entry_addr {u : Label → Fin 2 → ℂ} (hu : Units u) (p : Address) :
    let r := fromSpin u
    let z := D r (atL p 0) (atL p (if p.self then 0 else 1))
    ink r p.real = z.re ∧ ink r p.imag = z.im := by
  let hr := fromSpin_unit hu
  dsimp only
  rw [←D_perm hu (tauLabel p.key)]
  unfold Address.real Address.imag
  have hv : ∀ i : Label, p.atV i = (atL p i).val := fun i=>rfl
  have v0 : p.atV 0 = (atL p 0).val := rfl
  have v1 : p.atV 1 = (atL p 1).val := rfl
  have v2 : p.atV 2 = (atL p 2).val := rfl
  have v3 : p.atV 3 = (atL p 3).val := rfl
  have v4 : p.atV 4 = (atL p 4).val := rfl
  have ne : atL p 0 ≠ atL p 1 := (tauLabel p.key).injective.ne (by decide)
  by_cases h : p.self
  · simp only [h,if_true,face00,v0,v1,v2,v3,v4,ink_diag hr,ink_nil,Complex.ofReal_re,Complex.ofReal_im]
    exact ⟨rfl,trivial⟩
  · simp only [h,Bool.false_eq_true,if_false,face01,v0,v1,v2,v3,v4,ink_plain hr,ink_twist hr _ _ _ _ _ ne,
        Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
        Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,add_zero,zero_add,sub_zero]
    exact ⟨rfl,rfl⟩

theorem addr_hits : ∀ i : Label,
    atL (left i) 0 = 0 ∧ atL (left i) (if (left i).self then 0 else 1) = i ∧
    atL (right i) 0 = i ∧ atL (right i) (if (right i).self then 0 else 1) = 1 := by
  decide +kernel

theorem entries {u : Label → Fin 2 → ℂ} (hu : Units u) (i : Label) :
    let r := fromSpin u
    (ink r (left i).real = (D r 0 i).re ∧ ink r (left i).imag = (D r 0 i).im) ∧
    (ink r (right i).real = (D r i 1).re ∧ ink r (right i).imag = (D r i 1).im) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := addr_hits i
  simpa only [h₀,h₁,h₂,h₃] using And.intro (entry_addr hu (left i)) (entry_addr hu (right i))

end Bapat.Five
end

/-! ## Checking all four polynomials before squaring -/
open Finset Matrix Equiv BigOperators ComplexConjugate
open scoped Matrix ComplexOrder
noncomputable section
namespace Bapat.Five
set_option maxHeartbeats 1200000
open Tape Registry

open Symbols
theorem span_ok {L : Strip} (h : Evidence.span L) : Bounded L :=
  fun p hp => box_ok (List.all_eq_true.mp h p hp)

theorem edge_spans (i : Label) :
    (Bounded (left i).real ∧ Bounded (left i).imag) ∧
    (Bounded (right i).real ∧ Bounded (right i).imag) := by
  have h := every_ok _ 0 5 Evidence.strips i (by omega) i.isLt
  simp only [Bool.and_eq_true] at h
  exact ⟨⟨span_ok h.1.1,span_ok h.1.2⟩,⟨span_ok h.2.1,span_ok h.2.2⟩⟩

def coord (z : Chart) (r : Field) (i : ℕ) := mon r (tableKey (z.table i)) (z.table i >>> 40)

theorem chart_ok {z : Chart} (hw : 0 < z.width) (r : Field) (w v : ℕ) :
    Tracks z.width (coord z r) (z.ink w v) (mon r w v) := by
  have hi : z.pin w v < z.width := Nat.mod_lt _ hw
  unfold Chart.ink
  dsimp only
  split_ifs with h
  · have hv := Tracks.point (n:=z.width) (f:=coord z r) _ hi
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    simpa only [coord,h.1,h.2] using hv
  · exact Tracks.bad

abbrev Validated (r : Field) := Tracks chart.width (coord chart r)

theorem inking (r : Field) {L : Strip} (h : Bounded L) :
    Validated r (paint chart.ink L) (ink r L) := by
  have hv : 0 < chart.width := by decide
  simpa only [Fintype.sum_unique] using paint_ok (r:= fun _ : Unit => r) chart.ink
    (fun w t _ => by simpa only [Fintype.sum_unique] using chart_ok hv r w t) h

theorem blending {r : Field} (hr : UnitField r) {L K : Strip} (h : Bounded L) (g : Bounded K) :
    Validated r (blend chart.ink L K) (ink r L * ink r K) := by
  have hv : 0 < chart.width := by decide
  simpa only [Fintype.sum_unique] using blend_ok (r:= fun _ : Unit => r) (fun _ => hr) chart.ink
    (fun w t _ => by simpa only [Fintype.sum_unique] using chart_ok hv r w t) h g

theorem strip_Q {u : Label → Fin 2 → ℂ} (hu : Units u) :
    ink (fromSpin u) Q = P (fromSpin u) := by
  let r := fromSpin u
  have p : Validated r (qPaint chart.ink) (P r) := by
    rw [P,Complex.re_sum]
    refine Tracks_fin 5 _ (fun i => (D r 0 i).re) fun i => ?_
    change Tracks _ _ (paint _ (left i).real) (D (fromSpin u) 0 i).re
    rw [←(entries hu i).1.1]
    exact inking _ (edge_spans i).1.1
  exact (sub_eq_zero.mp ((p.minus (inking r (span_ok Evidence.smallQ))).conclude checkQ)).symm

theorem oks0 :
    Bounded Left0.base ∧ Bounded Left0.reduced ∧ Left0.groups.all Evidence.healthy := by
  have h := Evidence.row0
  simp only [Bool.and_eq_true] at h
  exact ⟨span_ok h.1.1, span_ok h.1.2, h.2⟩

theorem oks1 :
    Bounded Left1.base ∧ Bounded Left1.reduced ∧ Left1.groups.all Evidence.healthy := by
  have h := Evidence.row1
  simp only [Bool.and_eq_true] at h
  exact ⟨span_ok h.1.1, span_ok h.1.2, h.2⟩

theorem oks2 :
    Bounded Left2.base ∧ Bounded Left2.reduced ∧ Left2.groups.all Evidence.healthy := by
  have h := Evidence.row2
  simp only [Bool.and_eq_true] at h
  exact ⟨span_ok h.1.1, span_ok h.1.2, h.2⟩

theorem oks3 :
    Bounded Left3.base ∧ Bounded Left3.reduced ∧ Left3.groups.all Evidence.healthy := by
  have h := Evidence.row3
  simp only [Bool.and_eq_true] at h
  exact ⟨span_ok h.1.1, span_ok h.1.2, h.2⟩

theorem strip_0 {u : Label → Fin 2 → ℂ} (hu : Units u) :
    ink (fromSpin u) Left0.base = P (fromSpin u) ^ 2 := by
  have h := span_ok Evidence.smallQ
  have v := (blending (fromSpin_unit hu) h h).minus (inking _ oks0.1)
  rw [sq,←strip_Q hu]
  exact (sub_eq_zero.mp (v.conclude check0)).symm

theorem strip_1 {u : Label → Fin 2 → ℂ} (hu : Units u) :
    ink (fromSpin u) Left1.base = ((D (fromSpin u) ^ 2) 0 0).re := by
  let r := fromSpin u
  have h : Validated r (sweep 0 (diagonalPaint chart.ink) 5) ((D r ^ 2) 0 0).re := by
    rw [sq, Matrix.mul_apply, Complex.re_sum]
    refine Tracks_fin 5 (diagonalPaint chart.ink) (fun i => (D r 0 i * D r i 0).re) fun i => ?_
    have he := entries hu i
    have hs := edge_spans i
    have hr := fromSpin_unit hu
    have k := (blending hr hs.1.1 hs.1.1).plus (blending hr hs.1.2 hs.1.2)
    simp only [he.1.1,he.1.2,he.2.1,he.2.2] at k
    dsimp only [r]
    have hc : D (fromSpin u) i 0 = conj (D (fromSpin u) 0 i) :=
      ((D_herm hu).apply i 0).symm
    rw [hc, Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
    exact k
  exact (sub_eq_zero.mp ((h.minus (inking r oks1.1)).conclude check1)).symm

theorem strip_2 {u : Label → Fin 2 → ℂ} (hu : Units u) :
    ink (fromSpin u) Left2.base = ((D (fromSpin u) ^ 2) 0 1).re := by
  let r := fromSpin u
  have h : Validated r (sweep 0 (realPaint chart.ink) 5) ((D r ^ 2) 0 1).re := by
    rw [sq, Matrix.mul_apply, Complex.re_sum]
    refine Tracks_fin 5 (realPaint chart.ink) (fun i => (D r 0 i * D r i 1).re) fun i => ?_
    have he := entries hu i
    have hs := edge_spans i
    have hr := fromSpin_unit hu
    have k := (blending hr hs.1.1 hs.2.1).minus (blending hr hs.1.2 hs.2.2)
    simp only [he.1.1,he.1.2,he.2.1,he.2.2] at k
    dsimp only [r]
    rw [Complex.mul_re]
    exact k
  exact (sub_eq_zero.mp ((h.minus (inking r oks2.1)).conclude check2)).symm

theorem strip_3 {u : Label → Fin 2 → ℂ} (hu : Units u) :
    ink (fromSpin u) Left3.base = ((D (fromSpin u) ^ 2) 0 1).im := by
  let r := fromSpin u
  have h : Validated r (sweep 0 (imagPaint chart.ink) 5) ((D r ^ 2) 0 1).im := by
    rw [sq, Matrix.mul_apply, Complex.im_sum]
    refine Tracks_fin 5 (imagPaint chart.ink) (fun i => (D r 0 i * D r i 1).im) fun i => ?_
    have he := entries hu i
    have hs := edge_spans i
    have hr := fromSpin_unit hu
    have k := (blending hr hs.1.1 hs.2.2).plus (blending hr hs.1.2 hs.2.1)
    simp only [he.1.1,he.1.2,he.2.1,he.2.2] at k
    dsimp only [r]
    rw [Complex.mul_im]
    exact k
  exact (sub_eq_zero.mp ((h.minus (inking r oks3.1)).conclude check3)).symm

end Bapat.Five
end

/-! ## Recovering the invariant and the eigenvalue bound -/
open Finset Matrix Equiv BigOperators ComplexConjugate
open scoped Matrix ComplexOrder
noncomputable section
namespace Bapat.Five
set_option maxHeartbeats 1200000
open Tape Registry

theorem fixed1 {i : ℕ} (h : Tape.keep 1 i) : tauLabel i 0 = 0 := by
  apply Fin.ext
  exact beq_iff_eq.mp (show arg5 (vertex (i%120)) 0 == 0 from h)

theorem fixed2 {i : ℕ} (h : Tape.keep 2 i) : tauLabel i 0 = 0 ∧ tauLabel i 1 = 1 := by
  change ((arg5 (vertex (i%120)) 0 == 0) && (arg5 (vertex (i%120)) 1 == 1)) = true at h
  rw [Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at h
  exact ⟨Fin.ext h.1,Fin.ext h.2⟩

def measure (i : ℕ) (r : Field) : ℝ :=
  if i=0 then P r ^ 2 else if i=1 then ((D r^2) 0 0).re
  else if i=2 then ((D r^2) 0 1).re else ((D r^2) 0 1).im

theorem stays {u : Label → Fin 2 → ℂ} (hu : Units u) (k : ℕ) :
    InvariantAt (fromSpin u) (measure k) (min k 2) := by
  intro i hi σ
  have hv : Units (u ∘ σ) := fun j => hu (σ j)
  change measure k (fromSpin (u ∘ σ) ∘ tauLabel i) = measure k (fromSpin (u ∘ σ))
  by_cases h0 : k=0
  · simp only [measure,h0,if_true,P_perm hv]
  by_cases h1 : k=1
  · subst k; simp only [measure,if_true,square_perm hv, fixed1 hi]
    norm_num
  have hh : min k 2 = 2 := by omega
  rw [hh] at hi
  simp only [measure,h0,h1,if_false,square_perm hv,(fixed2 hi).1,(fixed2 hi).2]

theorem raw_measures {u : Label → Fin 2 → ℂ} (hu : Units u) :
    let r := fromSpin u
    raw r = 2 * (measure 0 r)^2 -
      (5 * (measure 1 r)^2 + 20 * ((measure 2 r)^2 + (measure 3 r)^2)) := by
  have he := congrArg Complex.im (((D_herm hu).pow 2).apply 0 0)
  simp only [Complex.star_def,Complex.conj_im] at he
  have hz : ((D (fromSpin u)^2) 0 0).im = 0 := by linarith
  norm_num [raw,measure,Complex.normSq_apply,hz]
  ring

theorem raw_score {u : Label → Fin 2 → ℂ} (hu : Units u) :
    Observe (fromSpin u) Equations.lhs (sum5 raw (fromSpin u)) := by
  have p0 := raw_square (fromSpin_unit hu) (stays hu 0)
    oks0.2.2 Left0.tags Left0.unfolded Left0.shortened oks0.1 oks0.2.1
    (fun σ => strip_0 (u:=u ∘ σ) (fun i => hu (σ i)))
  rw [Left0.checked] at p0
  have p1 := raw_square (fromSpin_unit hu) (stays hu 1)
    oks1.2.2 Left1.tags Left1.unfolded Left1.shortened oks1.1 oks1.2.1
    (fun σ => strip_1 (u:=u ∘ σ) (fun i => hu (σ i)))
  rw [Left1.checked] at p1
  have p2 := raw_square (fromSpin_unit hu) (stays hu 2)
    oks2.2.2 Left2.tags Left2.unfolded Left2.shortened oks2.1 oks2.2.1
    (fun σ => strip_2 (u:=u ∘ σ) (fun i => hu (σ i)))
  rw [Left2.checked] at p2
  have p3 := raw_square (fromSpin_unit hu) (stays hu 3)
    oks3.2.2 Left3.tags Left3.unfolded Left3.shortened oks3.1 oks3.2.1
    (fun σ => strip_3 (u:=u ∘ σ) (fun i => hu (σ i)))
  rw [Left3.checked] at p3
  have t := (p0.mul 2).minus ((p1.mul 5).plus ((p2.plus p3).mul 20))
  simp only [Int.cast_ofNat,sum5_plus,sum5_const,sum5_minus] at t
  have e : sum5 raw (fromSpin u) =
      sum5 (fun r => 2 * (measure 0 r)^2 -
      (5 * (measure 1 r)^2 + 20 * ((measure 2 r)^2 + (measure 3 r)^2))) (fromSpin u) := by
    unfold sum5
    exact sum_congr rfl fun σ _ => raw_measures (u:=u ∘ σ) (fun i => hu (σ i))
  rw [e]
  exact t

theorem nonnegative {u : Label → Fin 2 → ℂ} (hu : Units u) :
    0 ≤ sum5 raw (fromSpin u) := by
  have hr := fromSpin_unit hu
  obtain ⟨a,b,c,ha,hb,hc,pa,pb,pc⟩ := grams hr
  have q := (((pa.mul 2).plus ((pb.mul 2).plus pc)).mul (Equations.denominator:ℤ)).plus
    ((residual_ok hr).mul 24)
  have p := (raw_score hu).mul (24 * Equations.denominator * Equations.scale : ℤ)
  have h := sub_eq_zero.mp ((p.minus q).conclude Equations.closed)
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) <
      ((24 * Equations.denominator * Equations.scale : ℤ):ℝ) by
    norm_num [Equations.denominator,Equations.scale])
  rw [h]
  positivity

end Bapat.Five

namespace Bapat
/-- The complex Bapat–Sunder eigenvalue bound at order five and rank at most two. -/
theorem bound_five {A : Matrix (Fin 5) (Fin 5) ℂ} (ha : A.PosSemidef)
    (hr : A.rank ≤ 2) : Bound A :=
  Five.of_orbit (fun _ => Five.nonnegative) ha hr
end Bapat

#print axioms Bapat.bound_five
end
