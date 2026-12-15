import TuzaLean.Local.Checks

/-!
# Local packing and contact certificates
Labels start at zero in the order printed above each entry. All finite
calculations reduce in the kernel. No external checker or oracle is used.
-/

namespace Tuza.Local

set_option synthInstance.maxSize 4096
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

variable {V : Type*} {G : SimpleGraph V} {f : ℕ → V} {g : V → ℕ}

/-- abcuvwx : abu acv bcw abc aux cvu -/
def row_acxu : Row where
  n := 7
  d := 3
  cost := 6
  dom := support [(0,1,3),(0,2,4),(1,2,5),(0,1,2),(0,3,6),(2,4,3)]
  fixed := [(0,3),(1,2),(2,4)]
  opts := [[(0,1,3),(0,2,4),(1,2,5)],[(0,1,3),(2,4,3),(1,2,5)],[(0,3,6),(0,2,4),(1,2,5)],[(0,3,6),(2,4,3),(1,2,5)],[(0,3,6),(2,4,3),(0,1,2)]]
  wedges := [(0,1,5),(0,2,3),(0,2,5),(0,4,3),(1,0,6),(1,3,6),(3,2,0),(3,2,5),(3,4,0),(5,1,0),(5,2,0),(5,2,3),(6,0,1),(6,3,1)]
  bridges := [[(1,3,6),(1,2,5),(0,2,4)],[(0,3,6),(2,4,3),(0,2,5)]]

theorem checked_acxu : Checked row_acxu := by decide +kernel

theorem pay_acxu (h : Embedded G row_acxu f g) :
    Affordable G (evalL f row_acxu.dom) row_acxu.d row_acxu.cost := by
  refine h.afford ?_
  intro S hs hb
  exact h.pay_all (A := [(0,1),(1,3),(2,5)]) hs (by decide +kernel)

#print axioms checked_acxu
#print axioms pay_acxu

/-- abcuvwx : abu acv bcw abc aux cvx -/
def row_acxx : Row where
  n := 7
  d := 3
  cost := 6
  dom := support [(0,1,3),(0,2,4),(1,2,5),(0,1,2),(0,3,6),(2,4,6)]
  fixed := [(0,3),(0,6),(1,2),(2,4)]
  opts := [[(0,1,3),(0,2,4),(1,2,5)],[(0,1,3),(2,4,6),(1,2,5)],[(0,3,6),(0,2,4),(1,2,5)],[(0,3,6),(2,4,6),(1,2,5)],[(0,3,6),(2,4,6),(0,1,2)]]
  wedges := [(0,1,5),(0,2,5),(0,2,6),(0,4,6),(1,3,6),(5,1,0),(5,2,0),(5,2,6),(6,2,0),(6,2,5),(6,3,1),(6,4,0)]
  bridges := []

theorem checked_acxx : Checked row_acxx := by decide +kernel

theorem pay_acxx (h : Embedded G row_acxx f g) :
    Affordable G (evalL f row_acxx.dom) row_acxx.d row_acxx.cost := by
  refine h.afford ?_
  intro S hs hb
  by_cases haw : Available G S (evalE f (0,5))
  · by_cases hwx : Available G S (evalE f (5,6))
    · by_cases hbx : Available G S (evalE f (1,6))
      · exact False.elim (h.noPath hb 0 5 6 1 [(0,1,3),(0,2,4),(0,5,6),(1,2,5)] [(2,5,6),(0,1,2),(1,3,6),(0,4,6)] haw hwx hbx (by decide +kernel))
      · exact h.pay (X := [(1,6)]) (A := [(0,5),(2,5)]) hs (by
          intro e he
          simp at he
          rcases he with rfl; assumption) (by decide +kernel)
    · exact h.pay (X := [(5,6)]) (A := [(0,5),(1,3)]) hs (by
        intro e he
        simp at he
        rcases he with rfl; assumption) (by decide +kernel)
  · exact h.pay (X := [(0,5)]) (A := [(1,3),(2,5)]) hs (by
      intro e he
      simp at he
      rcases he with rfl; assumption) (by decide +kernel)

#print axioms checked_acxx
#print axioms pay_acxx

/-- abcuvwxy : abu acv bcw abc aux cvy -/
def row_acxy : Row where
  n := 8
  d := 3
  cost := 6
  dom := support [(0,1,3),(0,2,4),(1,2,5),(0,1,2),(0,3,6),(2,4,7)]
  fixed := [(0,3),(1,2),(2,4)]
  opts := [[(0,1,3),(0,2,4),(1,2,5)],[(0,1,3),(2,4,7),(1,2,5)],[(0,3,6),(0,2,4),(1,2,5)],[(0,3,6),(2,4,7),(1,2,5)],[(0,3,6),(2,4,7),(0,1,2)]]
  wedges := [(0,1,5),(0,2,5),(0,2,7),(0,4,7),(1,0,6),(1,3,6),(5,1,0),(5,2,0),(5,2,7),(6,0,1),(6,3,1),(7,2,0),(7,2,5),(7,4,0)]
  bridges := [[(1,3,6),(1,2,5),(0,2,4)],[(0,3,6),(2,4,7),(0,2,5)]]

theorem checked_acxy : Checked row_acxy := by decide +kernel

theorem pay_acxy (h : Embedded G row_acxy f g) :
    Affordable G (evalL f row_acxy.dom) row_acxy.d row_acxy.cost := by
  refine h.afford ?_
  intro S hs hb
  by_cases haw : Available G S (evalE f (0,5))
  · by_cases hay : Available G S (evalE f (0,7))
    · by_cases hwy : Available G S (evalE f (5,7))
      · exact False.elim (h.no3 hb 0 5 7 [(0,1,5),(0,2,4),(0,3,6),(2,5,7)] [(0,1,2),(0,3,6),(0,4,7),(2,5,7)] haw hwy hay (by decide +kernel))
      · exact h.pay (X := [(5,7)]) (A := [(0,5),(0,7),(1,6)]) hs (by
          intro e he
          simp at he
          rcases he with rfl; assumption) (by decide +kernel)
    · exact h.pay (X := [(0,7)]) (A := [(0,5),(1,6),(5,7)]) hs (by
        intro e he
        simp at he
        rcases he with rfl; assumption) (by decide +kernel)
  · exact h.pay (X := [(0,5)]) (A := [(0,7),(1,6),(5,7)]) hs (by
      intro e he
      simp at he
      rcases he with rfl; assumption) (by decide +kernel)

#print axioms checked_acxy
#print axioms pay_acxy

end Tuza.Local
