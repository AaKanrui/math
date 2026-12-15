import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Tauto

/-!
# Coupling opposite pairs without classifying paths and cycles

Each auxiliary edge is an unpaired root having two variable incidences.
At a pair of opposite blue edges (a port vertex) at most one incidence uses
each side. One bit at each vertex chooses its occupied side. An edge is bad
if exactly one of its two incidences is occupied.

Minimize the number of bad edges. A bad edge can then be moved across any
incident vertex without changing the minimum. It follows that a component
contains at most one bad edge. Such a component has at least five edges:
leaves are impossible, triangles are excluded by hypothesis, and a 4-cycle
cannot have exactly one mismatch. Thus at least four fifths of the edges
agree. In the averaging application we need only this assignment and its
global complement; no independent coin flips are necessary.
-/

noncomputable section
namespace Tuza

open scoped Classical BigOperators

/-- `E` indexes double-variable unpaired roots, and `P` indexes the
opposite pairs. These are the combinatorial hypotheses of Addendum B §2. -/
structure PortGraph (P E : Type*) where
  inc : E → P → Prop
  side : E → P → Bool
  ends : ∀ e, ∃ v w, v ≠ w ∧ ∀ t, inc e t ↔ t = v ∨ t = w
  separate : ∀ {e f v w}, e ≠ f → inc e v → inc f v → inc e w → inc f w → v = w
  opposite : ∀ {e f v}, e ≠ f → inc e v → inc f v → side e v ≠ side f v
  triangleFree : ∀ {e f g v w z}, e ≠ f → e ≠ g → f ≠ g →
    inc e v → inc f v → inc e w → inc g w → inc f z → inc g z → False

namespace PortGraph

variable {P E : Type*} (G : PortGraph P E)
variable {e f g : E} {v w : P}

/-- Occupied at this incidence. -/
def onSide (s : P → Bool) (e : E) (v : P) : Prop := s v = G.side e v

/-- The two incidences of an auxiliary edge agree. -/
def Good (s : P → Bool) (e : E) : Prop :=
  ∀ v w, G.inc e v → G.inc e w → (G.onSide s e v ↔ G.onSide s e w)

def Adj (e f : E) : Prop := e ≠ f ∧ ∃ v, G.inc e v ∧ G.inc f v

def Reach := Relation.ReflTransGen G.Adj

theorem reach_symm : Symmetric G.Reach := by
  apply Relation.ReflTransGen.symmetric
  rintro e f ⟨hne, v, he, hf⟩
  exact ⟨hne.symm, v, hf, he⟩

theorem reach_trans {x y z : E} (h : G.Reach x y) (h' : G.Reach y z) :
    G.Reach x z := Relation.ReflTransGen.trans h h'

theorem reaches (h : e ≠ f) (he : G.inc e v) (hf : G.inc f v) : G.Reach e f :=
  Relation.ReflTransGen.single (r := G.Adj) ⟨h,v,he,hf⟩

theorem other_end (hv : G.inc e v) :
    ∃ w, v ≠ w ∧ G.inc e w ∧ ∀ t, G.inc e t → t = v ∨ t = w := by
  obtain ⟨x,y,hxy,h⟩ := G.ends e
  rcases (h v).mp hv with rfl|rfl
  · exact ⟨y,hxy,(h y).mpr (Or.inr rfl),fun t ht => (h t).mp ht⟩
  · exact ⟨x,hxy.symm,(h x).mpr (Or.inl rfl),fun t ht => ((h t).mp ht).symm⟩

theorem incident_unique (hef : e ≠ f) (heg : e ≠ g)
    (he : G.inc e v) (hf : G.inc f v) (hg : G.inc g v) : f = g := by
  by_contra hfg
  apply G.opposite hfg hf hg
  rw [Bool.eq_not_of_ne (G.opposite hef.symm hf he),
      Bool.eq_not_of_ne (G.opposite heg.symm hg he)]

theorem side_complement (s : P → Bool) (hef : e ≠ f) (he : G.inc e v) (hf : G.inc f v) :
    G.onSide s e v ↔ ¬ G.onSide s f v := by
  unfold onSide
  rw [Bool.eq_not_of_ne (G.opposite hef he hf)]
  exact ⟨fun h hn => Bool.not_eq_not.mpr hn h, fun h => Bool.eq_not_of_ne h⟩

variable [Fintype E]

def bad (s : P → Bool) : Finset E := Finset.univ.filter fun e => ¬G.Good s e

@[simp] theorem mem_bad {s : P → Bool} {e : E} : e ∈ G.bad s ↔ ¬G.Good s e := by
  simp [bad]

def Optimal (s : P → Bool) : Prop := ∀ t : P → Bool, (G.bad s).card ≤ (G.bad t).card

def flip (s : P → Bool) (v : P) (t : P) : Bool := if t = v then !(s t) else s t

omit [Fintype E] in
theorem flipped (s : P → Bool) (e : E) (v : P) :
    G.onSide (flip s v) e v ↔ ¬ G.onSide s e v := by
  simp only [onSide, flip, if_true]
  cases s v <;> cases G.side e v <;> simp

omit [Fintype E] in
theorem unchanged (s : P → Bool) (e : E) (h : w ≠ v) :
    G.onSide (flip s v) e w ↔ G.onSide s e w := by simp [onSide, flip, h]

theorem inactive_flip (s : P → Bool) (h : ¬ G.inc e v) :
    e ∈ G.bad (flip s v) ↔ e ∈ G.bad s := by
  have hn : ∀ t, G.inc e t → t ≠ v := by
    intro t ht heq; subst t; contradiction
  simp only [mem_bad, Good]
  apply not_congr
  constructor <;> intro hh x y hx hy
  · simpa only [G.unchanged s e (hn x hx), G.unchanged s e (hn y hy)] using hh x y hx hy
  · rw [G.unchanged s e (hn x hx), G.unchanged s e (hn y hy)]
    exact hh x y hx hy

omit [Fintype E] in
theorem good_ends (s : P → Bool) (hv : G.inc e v) (hw : G.inc e w) (hne : v ≠ w) :
    G.Good s e ↔ (G.onSide s e v ↔ G.onSide s e w) := by
  refine ⟨fun h => h v w hv hw, ?_⟩
  intro h
  obtain ⟨z, _, _, hend⟩ := G.other_end hv
  have : w = z := (hend w hw).resolve_left hne.symm
  subst z
  intro x y hx hy
  rcases hend x hx with rfl|rfl <;> rcases hend y hy with rfl|rfl <;> tauto

theorem active_flip (s : P → Bool) (hv : G.inc e v) :
    e ∈ G.bad (flip s v) ↔ e ∉ G.bad s := by
  obtain ⟨w,hne,hw,_⟩ := G.other_end hv
  rw [mem_bad, mem_bad, G.good_ends _ hv hw hne, G.good_ends _ hv hw hne,
      G.flipped, G.unchanged s e hne.symm]
  tauto

/-- At a minimum, a bad edge has a partner at either end. Flipping that
end transfers the defect to the partner without losing optimality. -/
theorem move {s : P → Bool} (hopt : G.Optimal s) (he : e ∈ G.bad s) (hv : G.inc e v) :
    ∃ f, e ≠ f ∧ G.inc f v ∧ f ∉ G.bad s ∧
      G.Optimal (flip s v) ∧ G.bad (flip s v) = insert f ((G.bad s).erase e) := by
  have hnot : e ∉ G.bad (flip s v) := by rw [G.active_flip s hv]; exact not_not.mpr he
  have hcount : ((G.bad s).erase e).card < (G.bad (flip s v)).card :=
    lt_of_lt_of_le (Finset.card_erase_lt_of_mem he) (hopt _)
  obtain ⟨f,hf',hf⟩ := Finset.exists_mem_not_mem_of_card_lt_card hcount
  have hne : e ≠ f := by rintro rfl; contradiction
  have hgood : f ∉ G.bad s := fun h => hf (Finset.mem_erase.mpr ⟨hne.symm,h⟩)
  have hfinc : G.inc f v := by
    by_contra hn; exact hgood ((G.inactive_flip s hn).mp hf')
  have hsub : G.bad (flip s v) ⊆ insert f ((G.bad s).erase e) := by
    intro g hg
    have heg : e ≠ g := by rintro rfl; contradiction
    by_cases hn : G.inc g v
    · exact Finset.mem_insert.mpr (Or.inl (G.incident_unique heg hne hv hn hfinc))
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr
      ⟨heg.symm,(G.inactive_flip s hn).mp hg⟩))
  have hcard : (insert f ((G.bad s).erase e)).card = (G.bad s).card := by
    rw [Finset.card_insert_of_not_mem hf, Finset.card_erase_of_mem he]
    have hpos := Finset.card_pos.mpr ⟨e,he⟩
    omega
  have hEq := Finset.eq_of_subset_of_card_le hsub (hcard ▸ hopt _)
  refine ⟨f,hne,hfinc,hgood,?_,hEq⟩
  intro t
  rw [hEq,hcard]
  exact hopt t

/-- An optimal assignment leaves at most one defect per component. -/
theorem unique_bad (h : G.Reach e f) :
    ∀ {s}, G.Optimal s → e ∈ G.bad s → f ∈ G.bad s → e = f := by
  unfold Reach at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun _ _ _ => rfl
  | @head a c h' _ ih =>
    intro s hopt ha hf
    by_contra hne
    obtain ⟨hAC,v,hav,hcv⟩ := h'
    obtain ⟨d,had,hdv,hn,hop',hh⟩ := G.move hopt ha hav
    have hcd := G.incident_unique hAC had hav hcv hdv
    subst d
    have hcf := ih hop' (by rw [hh]; exact Finset.mem_insert_self _ _)
      (by rw [hh]; exact Finset.mem_insert.mpr (.inr (Finset.mem_erase.mpr ⟨Ne.symm hne,hf⟩)))
    subst c
    contradiction

def component (e : E) : Finset E := Finset.univ.filter (G.Reach e)

@[simp] theorem mem_component : f ∈ G.component e ↔ G.Reach e f := by simp [component]

/-- Looking two steps out in both directions finds five distinct edges.
The only potential collision at distance two would give a four-cycle
with a single defect, ruled out by parity. -/
theorem component_large {s : P → Bool} (hopt : G.Optimal s) (he : e ∈ G.bad s) :
    5 ≤ (G.component e).card := by
  obtain ⟨v,w,hvw,hend⟩ := G.ends e
  have hev := (hend v).mpr (Or.inl rfl)
  have hew := (hend w).mpr (Or.inr rfl)
  obtain ⟨f,hef,hfv,hf,hoptv,hv⟩ := G.move hopt he hev
  obtain ⟨g,heg,hgw,hg,hoptw,hw⟩ := G.move hopt he hew
  have hfg : f ≠ g := by
    rintro rfl
    exact hvw (G.separate hef hev hfv hew hgw)
  obtain ⟨x,hvx,hfx,_⟩ := G.other_end hfv
  obtain ⟨y,hwy,hgy,_⟩ := G.other_end hgw
  obtain ⟨a,hfa,hax,_⟩ := G.move (e := f) hoptv
    (by rw [hv]; exact Finset.mem_insert_self _ _) hfx
  obtain ⟨b,hgb,hby,_⟩ := G.move (e := g) hoptw
    (by rw [hw]; exact Finset.mem_insert_self _ _) hgy
  have hea : e ≠ a := by
    rintro rfl
    exact hvx (G.separate hef hev hfv hax hfx)
  have heb : e ≠ b := by
    rintro rfl
    exact hwy (G.separate heg hew hgw hby hgy)
  have hga : g ≠ a := by
    rintro rfl
    exact G.triangleFree hef heg hfg hev hfv hew hgw hfx hax
  have hfb : f ≠ b := by
    rintro rfl
    exact G.triangleFree hef heg hfg hev hfv hew hgw hby hgy
  have ref' := G.reaches hef hev hfv
  have reg := G.reaches heg hew hgw
  have rea := G.reach_trans ref' (G.reaches hfa hfx hax)
  have reb := G.reach_trans reg (G.reaches hgb hgy hby)
  have hab : a ≠ b := by
    rintro rfl
    have hgood : G.Good s a := by
      by_contra hneg
      exact hea (G.unique_bad rea hopt he (G.mem_bad.mpr hneg))
    have hgoodf : G.Good s f := not_not.mp (G.mem_bad.not.mp hf)
    have hgoodg : G.Good s g := not_not.mp (G.mem_bad.not.mp hg)
    apply G.mem_bad.mp he
    rw [G.good_ends s hev hew hvw, G.side_complement s hef hev hfv,
        hgoodf v x hfv hfx, G.side_complement s hfa hfx hax, hgood x y hax hby,
        G.side_complement s hgb.symm hby hgy, hgoodg y w hgy hgw,
        G.side_complement s heg hew hgw]
    simp
  have hsub : ({e,f,g,a,b} : Finset E) ⊆ G.component e := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_component]
    exact ⟨Relation.ReflTransGen.refl,ref',reg,rea,reb⟩
  have hc : ({e,f,g,a,b} : Finset E).card = 5 := by
    simp [hef,heg,hea,heb,hfg,hfa,hfb,hga,hgb,hab]
  exact hc ▸ Finset.card_le_card hsub

/-- At most one fifth of the double-variable unpaired roots disagree. -/
theorem optimal_bound {s : P → Bool} (hopt : G.Optimal s) :
    5 * (G.bad s).card ≤ Fintype.card E := by
  have hd : (G.bad s : Set E).PairwiseDisjoint G.component := by
    intro a ha b hb hne
    apply Finset.disjoint_left.mpr
    intro z hza hzb
    exact hne (G.unique_bad (G.reach_trans (G.mem_component.mp hza)
      (G.reach_symm (G.mem_component.mp hzb))) hopt ha hb)
  calc
    _ = ∑ _e ∈ G.bad s, 5 := by simp [Nat.mul_comm]
    _ ≤ ∑ e ∈ G.bad s, (G.component e).card :=
      Finset.sum_le_sum (fun _ he => G.component_large hopt he)
    _ = ((G.bad s).biUnion G.component).card := (Finset.card_biUnion hd).symm
    _ ≤ _ := Finset.card_le_univ _

theorem exists_coupling [Fintype P] :
    ∃ s : P → Bool, 5 * (G.bad s).card ≤ Fintype.card E := by
  obtain ⟨s,_,h⟩ := Finset.exists_min_image (Finset.univ : Finset (P → Bool))
    (fun t => (G.bad t).card) Finset.univ_nonempty
  exact ⟨s,G.optimal_bound (fun t => h t (Finset.mem_univ _))⟩

#print axioms exists_coupling

end PortGraph
end Tuza
