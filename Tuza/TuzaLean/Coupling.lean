import TuzaLean.PortCoupling
import TuzaLean.Conditional
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod

/-!
# Two complementary outcomes suffice for the critical inequality

A root has some fixed occupied edges, together with incidences to variable
opposite pairs. Every incidence on a double-variable unpaired root is
represented in the auxiliary graph. We derive the finite average of
Addendum E directly from the root data. No independence assumptions on
different root occupancies or on grouping choices are needed.
-/

noncomputable section
namespace Tuza
open scoped Classical BigOperators

/-- The variable edges on root `r` are the pairs
`(p, side r p)` with `p ∈ ports r`. A variable edge lies on one root. -/
structure RootData (P R : Type*) where
  ports : R → Finset P
  side : R → P → Bool
  paired : R → Prop
  fixed : R → ℕ
  fixed_pos : ∀ r, 1 ≤ fixed r
  room : ∀ r, fixed r + (ports r).card ≤ 3
  covers : ∀ p b, ∃! r, p ∈ ports r ∧ side r p = b
  separate : ∀ {r t p q}, r ≠ t → p ∈ ports r → p ∈ ports t →
    q ∈ ports r → q ∈ ports t → p = q
  triangleFree : ∀ {r t u p q z}, r ≠ t → r ≠ u → t ≠ u →
    p ∈ ports r → p ∈ ports t → q ∈ ports r → q ∈ ports u →
    z ∈ ports t → z ∈ ports u → False

namespace RootData

variable {P R : Type*} (A : RootData P R)

def Double (r : R) : Prop := ¬ A.paired r ∧ (A.ports r).card = 2

/-- Double-variable unpaired roots are the auxiliary edges. -/
def graph : PortGraph P {r // A.Double r} where
  inc e v := v ∈ A.ports e.val
  side e v := A.side e.val v
  ends e := by
    obtain ⟨v,w,hvw,h⟩ := Finset.card_eq_two.mp e.property.2
    exact ⟨v,w,hvw,fun t => by simp [h]⟩
  separate h := A.separate (fun heq => h (Subtype.ext heq))
  opposite := by
    intro e f v hne he hf h
    have huniq := A.covers v (A.side e.val v)
    exact hne (Subtype.ext (huniq.unique ⟨he,rfl⟩ ⟨hf,h.symm⟩))
  triangleFree h₁ h₂ h₃ :=
    A.triangleFree (fun h => h₁ (Subtype.ext h)) (fun h => h₂ (Subtype.ext h))
      (fun h => h₃ (Subtype.ext h))

/-- Number of occupied variable edges at one root. -/
def occ (s : P → Bool) (r : R) : ℕ := ((A.ports r).filter (fun p => s p = A.side r p)).card

def total (s : P → Bool) (r : R) : ℕ := A.fixed r + A.occ s r

def rev (s : P → Bool) (p : P) := !(s p)

theorem both (s : P → Bool) (r : R) :
    A.occ s r + A.occ (rev s) r = (A.ports r).card := by
  have heq : (A.ports r).filter (fun p => rev s p = A.side r p) =
      (A.ports r).filter (fun p => ¬ s p = A.side r p) := by
    ext p
    simp only [Finset.mem_filter, rev]
    cases s p <;> cases A.side r p <;> simp
  unfold occ
  rw [heq]
  exact Finset.filter_card_add_filter_neg_card_eq_card _

theorem good_occ (s : P → Bool) (e : {r // A.Double r}) (h : A.graph.Good s e) :
    A.occ s e.val = 0 ∨ A.occ s e.val = 2 := by
  unfold occ
  by_cases hzero : ∀ p ∈ A.ports e.val, ¬ s p = A.side e.val p
  · exact .inl (by rw [Finset.filter_eq_empty_iff.mpr hzero, Finset.card_empty])
  push_neg at hzero
  obtain ⟨p,hp,hocc⟩ := hzero
  have hfull : ∀ q ∈ A.ports e.val, s q = A.side e.val q :=
    fun q hq => (h p q hp hq).mp hocc
  exact .inr (by rw [Finset.filter_eq_self.mpr hfull, e.property.2])

/-- All occupied variable incidences on paired roots, plus
the weighted counts on unpaired roots (also count all saturated roots). -/
def cost (s : P → Bool) (r : R) : ℝ :=
  (if A.paired r then (A.occ s r : ℝ) else 0) +
  (if ¬ A.paired r ∧ A.total s r = 1 then 1 else 0) +
  (3 / 2) * (if A.total s r = 3 then 1 else 0)

theorem cost_nonneg (s : P → Bool) (r : R) : 0 ≤ A.cost s r := by
  unfold cost
  split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) (A.occ s r)]

theorem paired_cost (s : P → Bool) {r : R} (h : A.paired r) :
    ((A.ports r).card : ℝ) ≤ A.cost s r + A.cost (rev s) r := by
  have hboth : (A.occ s r : ℝ) + (A.occ (rev s) r : ℝ) = (A.ports r).card := by
    exact_mod_cast A.both s r
  unfold cost
  simp only [h, if_true, not_true_eq_false, false_and, if_false]
  split_ifs <;> linarith

theorem single_cost (s : P → Bool) {r : R} (h : ¬ A.paired r) (hn : ¬ A.Double r) :
    ((A.ports r).card : ℝ) ≤ A.cost s r + A.cost (rev s) r := by
  have hboth := A.both s r
  have hroom := A.room r
  have hpos := A.fixed_pos r
  have hne : (A.ports r).card ≠ 2 := fun hh => hn ⟨h,hh⟩
  by_cases hz : (A.ports r).card = 0
  · rw [hz, Nat.cast_zero]
    exact add_nonneg (A.cost_nonneg s r) (A.cost_nonneg _ r)
  have hone : (A.ports r).card = 1 := by omega
  rw [hone]
  have hf : A.fixed r = 1 ∨ A.fixed r = 2 := by omega
  have hb : (A.occ s r = 0 ∧ A.occ (rev s) r = 1) ∨
      (A.occ s r = 1 ∧ A.occ (rev s) r = 0) := by omega
  rcases hf with hf|hf <;> rcases hb with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
    norm_num [cost,total,h,hf,h₁,h₂]

theorem double_cost (s : P → Bool) (e : {r // A.Double r}) (h : A.graph.Good s e) :
    A.cost s e.val + A.cost (rev s) e.val = 5 / 2 := by
  have hroom := A.room e.val
  have hpos := A.fixed_pos e.val
  have hboth := A.both s e.val
  have hn := e.property.2
  have hf : A.fixed e.val = 1 := by omega
  rcases A.good_occ s e h with h₁|h₁
  · have h₂ : A.occ (rev s) e.val = 2 := by omega
    norm_num [cost,total,e.property.1,hf,h₁,h₂]
  · have h₂ : A.occ (rev s) e.val = 0 := by omega
    norm_num [cost,total,e.property.1,hf,h₁,h₂]

variable [Fintype R]

def defects (s : P → Bool) : Finset R := (A.graph.bad s).image Subtype.val

theorem local_cost (s : P → Bool) (r : R) :
    ((A.ports r).card : ℝ) + (1 / 2) * (if A.Double r then 1 else 0) ≤
    A.cost s r + A.cost (rev s) r + (5 / 2) * (if r ∈ A.defects s then 1 else 0) := by
  by_cases hd : A.Double r
  · let e : {t // A.Double t} := ⟨r,hd⟩
    rw [hd.2, if_pos hd]
    by_cases hg : A.graph.Good s e
    · have hh : A.cost s r + A.cost (rev s) r = 5/2 := A.double_cost s e hg
      rw [hh]
      split_ifs <;> norm_num
    · have hr : r ∈ A.defects s := Finset.mem_image.mpr ⟨e,A.graph.mem_bad.mpr hg,rfl⟩
      rw [if_pos hr]
      norm_num
      linarith [A.cost_nonneg s r,A.cost_nonneg (rev s) r]
  · have hbound := if hp : A.paired r then A.paired_cost s hp else A.single_cost s hp hd
    rw [if_neg hd]
    split_ifs <;> linarith

theorem sum_cost_bound (s : P → Bool)
    (h : 5 * (A.graph.bad s).card ≤ Fintype.card {r // A.Double r}) :
    (∑ r, ((A.ports r).card : ℝ)) ≤ (∑ r, A.cost s r) + (∑ r, A.cost (rev s) r) := by
  have hv := Finset.sum_le_sum (s := Finset.univ) (fun r _ => A.local_cost s r)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole] at hv
  have hbad : (Finset.univ.filter (fun r => r ∈ A.defects s)).card = (A.graph.bad s).card := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter, defects,
      Finset.card_image_of_injective _ Subtype.val_injective]
  have hd : (Finset.univ.filter A.Double).card = Fintype.card {r // A.Double r} := by
    rw [Fintype.card_subtype]
  rw [hbad, hd] at hv
  have hh : 5 * ((A.graph.bad s).card : ℝ) ≤ (Fintype.card {r // A.Double r} : ℝ) := by
    exact_mod_cast h
  linarith

/-- Number of variable blue edges occupying paired roots; every one must
be charged to a distinct private link in the graph application. -/
def pairedOccupied (s : P → Bool) : ℕ :=
  ∑ r, if A.paired r then A.occ s r else 0

def oneUnpaired (s : P → Bool) : ℕ :=
  (Finset.univ.filter fun r => ¬ A.paired r ∧ A.total s r = 1).card

def saturated (s : P → Bool) : ℕ :=
  (Finset.univ.filter fun r => A.total s r = 3).card

theorem sum_cost (s : P → Bool) :
    (∑ r, A.cost s r) = (A.pairedOccupied s : ℝ) + A.oneUnpaired s + (3 / 2) * A.saturated s := by
  simp only [cost, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole,
    pairedOccupied, Nat.cast_sum, oneUnpaired, saturated, Nat.cast_ite, Nat.cast_zero]

variable [Fintype P]

theorem count_ports :
    (∑ r, (A.ports r).card) = 2 * Fintype.card P := by
  let F (r : R) := (A.ports r).image (fun p => (p, A.side r p))
  have hinj (r : R) : (F r).card = (A.ports r).card :=
    Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
  have hmem (r : R) (p : P) (b : Bool) :
      (p,b) ∈ F r ↔ p ∈ A.ports r ∧ A.side r p = b := by simp [F]
  have hd : (Finset.univ : Finset R).toSet.PairwiseDisjoint F := by
    intro r _ t _ hne
    apply Finset.disjoint_left.mpr
    rintro ⟨p,b⟩ hr ht
    exact hne ((A.covers p b).unique ((hmem _ _ _).mp hr) ((hmem _ _ _).mp ht))
  have hall : Finset.univ.biUnion F = Finset.univ := by
    apply Finset.eq_univ_of_forall
    rintro ⟨p,b⟩
    obtain ⟨r,hr,_⟩ := A.covers p b
    exact Finset.mem_biUnion.mpr ⟨r,Finset.mem_univ _,(hmem _ _ _).mpr hr⟩
  simp_rw [← hinj]
  rw [← Finset.card_biUnion hd, hall, Finset.card_univ, Fintype.card_prod,
      Fintype.card_bool, Nat.mul_comm]

theorem exists_average :
    ∃ s : P → Bool, 2 * (Fintype.card P : ℝ) ≤
      ((A.pairedOccupied s : ℝ) + A.oneUnpaired s + (3 / 2) * A.saturated s) +
      ((A.pairedOccupied (rev s) : ℝ) + A.oneUnpaired (rev s) + (3 / 2) * A.saturated (rev s)) := by
  obtain ⟨s,hs⟩ := A.graph.exists_coupling
  have hh := A.sum_cost_bound s hs
  rw [A.sum_cost, A.sum_cost, ← Nat.cast_sum, A.count_ports] at hh
  exact ⟨s,by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hh⟩

open ChargedCertificate

/-- A pointwise correspondence between selected faces and a state of G.
The four fields describe counts and the private-link injection, not
an averaged inequality. In particular, grouping choices may depend on `s`. -/
structure Matches (k tau : ℝ) (s : P → Bool) (y : State) : Prop where
  links : (A.pairedOccupied s : ℝ) ≤ y.v
  unpaired : (A.oneUnpaired s : ℝ) = cu k tau y
  full : (A.saturated s : ℝ) = y.c₃
  pairs : (Fintype.card P : ℝ) = 2 * (j k tau y - y.D₀)

/-- For any realization of the counts, there are two complementary
outcomes on which the critical term is nonnegative **on average**. -/
theorem critical_average {k tau : ℝ} {state : (P → Bool) → State}
    (h : ∀ s, A.Matches k tau s (state s)) :
    ∃ s, 0 ≤ (1 / 2) * critical k tau (state s) +
          (1 / 2) * critical k tau (state (rev s)) := by
  obtain ⟨s,hs⟩ := A.exists_average
  obtain ⟨hv,hu,hc,hp⟩ := h s
  obtain ⟨hv',hu',hc',hp'⟩ := h (rev s)
  refine ⟨s,?_⟩
  unfold critical
  linarith

/-- Pointwise graph inequalities and agreement with the root counts give
the additive certificate, with two equally weighted outcomes. -/
theorem certificate {k tau : ℕ} {state : (P → Bool) → State}
    (h : ∀ s, A.Matches k tau s (state s))
    (hpoint : ∀ s, Pointwise k tau (state s)) :
    HasChargedCertificate k tau := by
  obtain ⟨s,hs⟩ := A.critical_average h
  let pick (i : Fin 2) := if i = 0 then s else rev s
  refine ⟨2, fun _ => 1/2, fun i => state (pick i), fun _ => by norm_num,
    by rw [Fin.sum_univ_two]; norm_num, fun i => hpoint (pick i), ?_⟩
  rw [Fin.sum_univ_two]
  simpa [pick] using hs

theorem conditional_bound {k tau : ℕ} {state : (P → Bool) → State}
    (h : ∀ s, A.Matches k tau s (state s))
    (hpoint : ∀ s, Pointwise k tau (state s)) :
    235 * tau ≤ 624 * k :=
  nat_bound_of_charged_certificate (A.certificate h hpoint)

#print axioms exists_average
#print axioms critical_average
#print axioms conditional_bound

end RootData
end Tuza
