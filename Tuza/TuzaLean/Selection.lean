import TuzaLean.Graph
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Two-coloring rules, counted on all colorings

Each rule has its cost measured in eighths of an edge. Joint independence
of different rules is unnecessary. Flipping one color while fixing the
others proves the exact weights; hence the same proof includes graphs
with fewer than four vertices without a separate division convention.
-/
noncomputable section
namespace Tuza
open scoped Classical BigOperators

variable {V : Type*} {G : SimpleGraph V} {a x y z : V} {e : Sym2 V}

def Cross (χ : V → Bool) : Sym2 V → Prop :=
  Sym2.lift ⟨fun u v => χ u ≠ χ v, fun _ _ => propext ne_comm⟩

@[simp] theorem cross_pair (χ : V → Bool) (u v : V) :
    Cross χ s(u,v) ↔ χ u ≠ χ v := Iff.rfl

def selectWhen (e : Sym2 V) (trigger : (V → Bool) → Prop) (χ : V → Bool) :
    Finset (Sym2 V) := if trigger χ then {e} else ∅

@[simp] theorem mem_selectWhen {f : Sym2 V} {p : (V → Bool) → Prop} {χ : V → Bool} :
    f ∈ selectWhen e p χ ↔ p χ ∧ f = e := by
  by_cases h : p χ <;> simp [selectWhen,h]

variable [Fintype V]

structure Rate (G : SimpleGraph V) (select : (V → Bool) → Finset (Sym2 V))
    (cost : ℕ) : Prop where
  graph : ∀ χ, ∀ e ∈ select χ, e ∈ G.edgeSet
  weight : 8 * (∑ χ, (select χ).card) ≤ Fintype.card (V → Bool) * cost

variable {r t : (V → Bool) → Finset (Sym2 V)} {n m tau : ℕ}

theorem Rate.weaken (hr : Rate G r n) (hle : n ≤ m) : Rate G r m :=
  ⟨hr.graph,hr.weight.trans (Nat.mul_le_mul_left _ hle)⟩

theorem Rate.empty (G : SimpleGraph V) : Rate G (fun _ => ∅) 0 :=
  ⟨by simp,by simp⟩

theorem Rate.union (hr : Rate G r n) (ht : Rate G t m) :
    Rate G (fun χ => r χ ∪ t χ) (n + m) := by
  refine ⟨?_,?_⟩
  · intro χ e he
    exact (Finset.mem_union.mp he).elim (hr.graph χ e) (ht.graph χ e)
  · have h : ∑ χ, (r χ ∪ t χ).card ≤ ∑ χ, ((r χ).card + (t χ).card) :=
      Finset.sum_le_sum (fun _ _ => Finset.card_union_le _ _)
    rw [Finset.sum_add_distrib] at h
    rw [Nat.mul_add]
    exact (Nat.mul_le_mul_left 8 h).trans (by rw [Nat.mul_add]; exact Nat.add_le_add hr.weight ht.weight)

theorem Rate.biUnion {ι : Type*} {s : Finset ι} {u : ι → (V → Bool) → Finset (Sym2 V)}
    {w : ι → ℕ} (hu : ∀ i ∈ s, Rate G (u i) (w i)) :
    Rate G (fun χ => s.biUnion (fun i => u i χ)) (∑ i ∈ s, w i) := by
  refine ⟨?_,?_⟩
  · intro χ e he
    obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp he
    exact (hu i hi).graph χ _ he
  · apply (Nat.mul_le_mul_left 8 (Finset.sum_le_sum
      (fun χ _ => Finset.card_biUnion_le (s := s) (t := fun i => u i χ)))).trans
    rw [Finset.sum_comm,Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => (hu i hi).weight

theorem Rate.biUnion_const {ι : Type*} {s : Finset ι} {u : ι → (V → Bool) → Finset (Sym2 V)}
    (hu : ∀ i ∈ s, Rate G (u i) n) :
    Rate G (fun χ => s.biUnion (fun i => u i χ)) (n * s.card) := by
  simpa only [Finset.sum_const, smul_eq_mul, Nat.mul_comm s.card] using
    Rate.biUnion (w := fun _ => n) hu

theorem Rate.coverNumber (hr : Rate G r n) (htau : CoverNumber G tau)
    (h : ∀ χ T, G.IsNClique 3 T → ∃ e ∈ r χ, Supports T e) : 8 * tau ≤ n := by
  have hmin : ∑ _χ : V → Bool, tau ≤ ∑ χ, (r χ).card :=
    Finset.sum_le_sum fun χ _ => htau.2 _ ⟨hr.graph χ,h χ⟩
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at hmin
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := V → Bool))
  rw [Nat.mul_left_comm]
  exact (Nat.mul_le_mul_left 8 hmin).trans hr.weight

namespace Coloring

def toggle (x : V) (χ : V → Bool) (v : V) : Bool :=
  if v = x then !χ v else χ v

omit [Fintype V] in
theorem toggle_involutive (x : V) : Function.Involutive (toggle x) := by
  intro χ
  funext v
  by_cases h : v = x <;> simp [toggle,h]

def indicator (p : Prop) : ℕ := if p then 1 else 0

def count (p : (V → Bool) → Prop) : ℕ := ∑ χ, indicator (p χ)

theorem half (p : (V → Bool) → Prop) (ε : Prop) (hx : a ≠ x)
    (hp : ∀ χ, p (toggle x χ) ↔ p χ) :
    2 * count (fun χ => p χ ∧ (Cross χ s(a,x) ↔ ε)) = count p := by
  let f (χ : V → Bool) : ℕ := indicator (p χ ∧ (Cross χ s(a,x) ↔ ε))
  have hsum : (∑ χ, f (toggle x χ)) = ∑ χ, f χ :=
    Equiv.sum_comp (Function.Involutive.toPerm _ (toggle_involutive x)) f
  change 2 * (∑ χ, f χ) = ∑ χ, indicator (p χ)
  rw [two_mul]
  conv_lhs => lhs; rw [← hsum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun χ _ => ?_
  by_cases h : p χ
  · by_cases hε : ε <;> by_cases H : χ a = χ x <;> simp [f,hp,h,hε,toggle,hx,Bool.not_eq, Bool.eq_not,H,indicator]
  · simp [f,hp,h,indicator]

theorem single (ε : Prop) (hx : a ≠ x) :
    2 * count (fun χ => Cross χ s(a,x) ↔ ε) = Fintype.card (V → Bool) := by
  simpa [count,indicator] using half (fun _ => True) ε hx (fun _ => Iff.rfl)

theorem pair (ε δ : Prop) (hx : a ≠ x) (hy : a ≠ y) (hxy : x ≠ y) :
    4 * count (fun χ => (Cross χ s(a,x) ↔ ε) ∧ (Cross χ s(a,y) ↔ δ))
      = Fintype.card (V → Bool) := by
  have h := half (fun χ => Cross χ s(a,x) ↔ ε) δ hy (by intro χ; simp [toggle,hy,hxy])
  dsimp only at h
  have k := single ε hx
  omega

theorem triple (ε : Prop) (hx : a ≠ x) (hy : a ≠ y) (hz : a ≠ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    8 * count (fun χ => (Cross χ s(a,x) ↔ ε) ∧ (Cross χ s(a,y) ∨ Cross χ s(a,z)))
      = Fintype.card (V → Bool) * 3 := by
  have h := half (fun χ => (Cross χ s(a,x) ↔ ε) ∧ (Cross χ s(a,y) ↔ False)) False hz
    (by intro χ; simp [toggle,hz,hxz,hyz])
  dsimp only at h
  have k := pair ε False hx hy hxy
  have s := single ε hx
  have part :
      count (fun χ => (Cross χ s(a,x) ↔ ε) ∧ (Cross χ s(a,y) ∨ Cross χ s(a,z))) +
      count (fun χ => ((Cross χ s(a,x) ↔ ε) ∧ (Cross χ s(a,y) ↔ False)) ∧
        (Cross χ s(a,z) ↔ False)) = count (fun χ => (Cross χ s(a,x) ↔ ε)) := by
    unfold count
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun χ _ => ?_
    by_cases h₁ : (Cross χ s(a,x) ↔ ε) <;>
      by_cases h₂ : Cross χ s(a,y) <;> by_cases h₃ : Cross χ s(a,z) <;>
      simp only [h₁,h₂,h₃] <;> simp [indicator]
  omega

theorem of_count {p : (V → Bool) → Prop} (he : e ∈ G.edgeSet)
    (h : 8 * count p ≤ Fintype.card (V → Bool) * n) : Rate G (selectWhen e p) n := by
  refine ⟨?_,?_⟩
  · intro χ f hf
    exact (mem_selectWhen.mp hf).2.symm ▸ he
  · have hc (χ : V → Bool) : (selectWhen e p χ).card = if p χ then 1 else 0 := by
      by_cases hp : p χ <;> simp [selectWhen,hp]
    simp_rw [hc]
    exact h

end Coloring

theorem rate_cross (he : e ∈ G.edgeSet) :
    Rate G (selectWhen e (fun χ => Cross χ e)) 4 := by
  induction e using Sym2.inductionOn with
  | _ a x =>
    have h := Coloring.single True (G.mem_edgeSet.mp he).ne
    simp only [iff_true] at h
    apply Coloring.of_count he
    omega

theorem rate_same (he : e ∈ G.edgeSet) :
    Rate G (selectWhen e (fun χ => ¬ Cross χ e)) 4 := by
  induction e using Sym2.inductionOn with
  | _ a x =>
    have h := Coloring.single False (G.mem_edgeSet.mp he).ne
    simp only [iff_false] at h
    apply Coloring.of_count he
    omega

theorem rate_two (he : e ∈ G.edgeSet) (hx : a ≠ x) (hy : a ≠ y) (hxy : x ≠ y) :
    Rate G (selectWhen e (fun χ => Cross χ s(a,x) ∧ Cross χ s(a,y))) 2 := by
  have h := Coloring.pair True True hx hy hxy
  simp only [iff_true] at h
  apply Coloring.of_count he
  omega

theorem rate_three (he : e ∈ G.edgeSet) (ε : Prop) (hx : a ≠ x) (hy : a ≠ y)
    (hz : a ≠ z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Rate G (selectWhen e (fun χ => (Cross χ s(a,x) ↔ ε) ∧
        (Cross χ s(a,y) ∨ Cross χ s(a,z)))) 3 :=
  Coloring.of_count he (Coloring.triple ε hx hy hz hxy hxz hyz).le

#print axioms rate_three
#print axioms Rate.coverNumber

end Tuza
