import TuzaLean.Local.Small
import TuzaLean.Local.WingA
import TuzaLean.Local.WingB
import TuzaLean.Local.WingC

/-! # Lifting a row to an arbitrary list of distinct graph vertices -/

noncomputable section
namespace Tuza
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {a b c : V} {T : Finset V}
  {P : Finset (Finset V)}

theorem edges_insert : edges G (insert T P) = triangleEdges G T ∪ edges G P := by
  rw [edges,Finset.biUnion_insert,edges]

theorem triangle_ne (ht : G.IsNClique 3 {a,b,c}) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have hk := ht.card_eq
  have small (x y : V) : ({x,y} : Finset V).card ≤ 2 := Finset.card_le_two
  constructor
  · rintro rfl
    rw [Finset.insert_idem] at hk
    have := small a c
    omega
  constructor
  · rintro rfl
    rw [Finset.insert_eq_of_mem (show a ∈ ({b,a} : Finset V) by simp)] at hk
    have := small b a
    omega
  rintro rfl
  rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self b)] at hk
  have := small a b
  omega

theorem triangle_adj (ht : G.IsNClique 3 {a,b,c}) :
    G.Adj a b ∧ G.Adj a c ∧ G.Adj b c := by
  obtain ⟨h₁,h₂,h₃⟩ := triangle_ne ht
  exact ⟨ht.isClique (by simp : a ∈ ({a,b,c} : Finset V)) (by simp) h₁,
    ht.isClique (by simp : a ∈ ({a,b,c} : Finset V)) (by simp) h₂,
    ht.isClique (by simp : b ∈ ({a,b,c} : Finset V)) (by simp) h₃⟩

namespace Local

variable {r : Row} {f : ℕ → V} {Q : Faces}

theorem evalL_support_eq (h : ∀ T ∈ evalP f Q, G.IsNClique 3 T) :
    evalL f (support Q) = edges G (evalP f Q) := by
  induction Q with
  | nil => simp [support,evalP]
  | cons T Q ih =>
    have he : evalP f (T::Q) = insert (evalT f T) (evalP f Q) := List.toFinset_cons
    rw [he] at h ⊢
    have ht := h _ (Finset.mem_insert_self _ _)
    have hh := ih (fun _ hq => h _ (Finset.mem_insert_of_mem hq))
    have hsup : support (T::Q) = sides T ++ support Q := List.flatMap_cons
    rw [hsup,evalL_append,hh,edges_insert]
    obtain ⟨a,b,c⟩ := T
    obtain ⟨ha,hb,hc⟩ := triangle_adj ht
    simp only [sides,evalL_cons,evalL_nil,eval_side,evalT,triangleEdges_triple ha hb hc]
    rfl

def chart (L : List V) (a : V) (i : ℕ) : V := L.getD i a

theorem chart_labels {L : List V} (h : L.Nodup) :
    Labels L.length (chart L a) (fun v => L.idxOf v) := by
  intro i hi
  rw [chart,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  exact List.idxOf_getElem h _ hi

theorem lift_row (r : Row) (Q : Faces) (L : List V) (a : V)
    (hd : r.dom = support Q) (hn : r.n = L.length)
    (hcheck : Checked r)
    (hpay : ∀ {f : ℕ → V} {g : V → ℕ}, Embedded G r f g →
      Affordable G (evalL f r.dom) r.d r.cost)
    (hl : L.Nodup) (ht : ∀ T ∈ evalP (chart L a) Q, G.IsNClique 3 T) :
    Affordable G (edges G (evalP (chart L a) Q)) r.d r.cost := by
  have he : evalL (chart L a) r.dom = edges G (evalP (chart L a) Q) := by
    rw [hd]; exact evalL_support_eq ht
  rw [← he]
  refine hpay (g := fun v => L.idxOf v) ⟨hcheck,by rw [hn]; exact chart_labels hl,?_⟩
  rw [he]
  exact fun _ h => edges_graph h

end Local
end Tuza
