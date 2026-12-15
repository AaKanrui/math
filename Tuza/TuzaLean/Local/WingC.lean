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

/-- abcuvwx : abu acv bcw abc buv cvx -/
def row_bcvx : Row where
  n := 7
  d := 3
  cost := 6
  dom := support [(0,1,3),(0,2,4),(1,2,5),(0,1,2),(1,3,4),(2,4,6)]
  fixed := [(0,4),(1,2),(1,3),(2,4),(2,6)]
  opts := [[(0,1,3),(0,2,4),(1,2,5)],[(0,1,3),(2,4,6),(1,2,5)],[(1,3,4),(0,2,4),(1,2,5)],[(1,3,4),(2,4,6),(1,2,5)],[(1,3,4),(2,4,6),(0,1,2)]]
  wedges := [(0,1,4),(0,1,5),(0,2,5),(0,3,4),(4,1,0),(4,1,5),(4,3,0),(5,1,0),(5,1,4),(5,2,0)]
  bridges := []

theorem checked_bcvx : Checked row_bcvx := by decide +kernel

theorem pay_bcvx (h : Embedded G row_bcvx f g) :
    Affordable G (evalL f row_bcvx.dom) row_bcvx.d row_bcvx.cost := by
  refine h.afford ?_
  intro S hs hb
  by_cases hvw : Available G S (evalE f (4,5))
  · exact False.elim (hb.single _ hvw (h.raise1 [(0,1,2),(0,3,4),(1,4,5),(2,4,6)] hvw (by decide +kernel)))
  · exact h.pay (X := [(4,5)]) (A := [(0,5)]) hs (by
      intro e he
      simp at he
      rcases he with rfl; assumption) (by decide +kernel)

#print axioms checked_bcvx
#print axioms pay_bcvx

/-- abcuvwx : abu acv bcw abc bux cvx -/
def row_bcxx : Row where
  n := 7
  d := 3
  cost := 6
  dom := support [(0,1,3),(0,2,4),(1,2,5),(0,1,2),(1,3,6),(2,4,6)]
  fixed := [(1,2),(1,3),(2,4)]
  opts := [[(0,1,3),(0,2,4),(1,2,5)],[(0,1,3),(2,4,6),(1,2,5)],[(1,3,6),(0,2,4),(1,2,5)],[(1,3,6),(2,4,6),(1,2,5)],[(1,3,6),(2,4,6),(0,1,2)]]
  wedges := [(0,1,5),(0,1,6),(0,2,5),(0,2,6),(0,3,6),(0,4,6),(5,1,0),(5,1,6),(5,2,0),(5,2,6),(6,1,0),(6,1,5),(6,2,0),(6,2,5),(6,3,0),(6,4,0)]
  bridges := []

theorem checked_bcxx : Checked row_bcxx := by decide +kernel

theorem pay_bcxx (h : Embedded G row_bcxx f g) :
    Affordable G (evalL f row_bcxx.dom) row_bcxx.d row_bcxx.cost := by
  refine h.afford ?_
  intro S hs hb
  exact h.pay_all (A := [(0,5),(0,6),(5,6)]) hs (by decide +kernel)

#print axioms checked_bcxx
#print axioms pay_bcxx

/-- abcuvwxy : abu acv bcw abc bux cvy -/
def row_bcxy : Row where
  n := 8
  d := 3
  cost := 6
  dom := support [(0,1,3),(0,2,4),(1,2,5),(0,1,2),(1,3,6),(2,4,7)]
  fixed := [(1,2),(1,3),(2,4)]
  opts := [[(0,1,3),(0,2,4),(1,2,5)],[(0,1,3),(2,4,7),(1,2,5)],[(1,3,6),(0,2,4),(1,2,5)],[(1,3,6),(2,4,7),(1,2,5)],[(1,3,6),(2,4,7),(0,1,2)]]
  wedges := [(0,1,5),(0,1,6),(0,2,5),(0,2,7),(0,3,6),(0,4,7),(5,1,0),(5,1,6),(5,2,0),(5,2,7),(6,1,0),(6,1,5),(6,3,0),(7,2,0),(7,2,5),(7,4,0)]
  bridges := []

theorem checked_bcxy : Checked row_bcxy := by decide +kernel

theorem pay_bcxy (h : Embedded G row_bcxy f g) :
    Affordable G (evalL f row_bcxy.dom) row_bcxy.d row_bcxy.cost := by
  refine h.afford ?_
  intro S hs hb
  by_cases haw : Available G S (evalE f (0,5))
  · by_cases hax : Available G S (evalE f (0,6))
    · by_cases hwx : Available G S (evalE f (5,6))
      · exact False.elim (h.no3 hb 0 5 6 [(0,1,3),(0,2,5),(1,5,6),(2,4,7)] [(0,1,2),(0,3,6),(1,5,6),(2,4,7)] haw hwx hax (by decide +kernel))
      · by_cases hay : Available G S (evalE f (0,7))
        · by_cases hwy : Available G S (evalE f (5,7))
          · exact False.elim (h.no3 hb 0 5 7 [(0,1,5),(0,2,4),(1,3,6),(2,5,7)] [(0,1,2),(0,4,7),(1,3,6),(2,5,7)] haw hwy hay (by decide +kernel))
          · exact h.pay (X := [(5,6),(5,7)]) (A := [(0,5),(0,6),(0,7)]) hs (by
              intro e he
              simp at he
              rcases he with rfl|rfl <;> assumption) (by decide +kernel)
        · exact h.pay (X := [(5,6),(0,7)]) (A := [(0,5),(0,6),(5,7)]) hs (by
            intro e he
            simp at he
            rcases he with rfl|rfl <;> assumption) (by decide +kernel)
    · by_cases hwx : Available G S (evalE f (5,6))
      · by_cases hay : Available G S (evalE f (0,7))
        · by_cases hwy : Available G S (evalE f (5,7))
          · exact False.elim (h.no3 hb 0 5 7 [(0,1,5),(0,2,4),(1,3,6),(2,5,7)] [(0,1,2),(0,4,7),(1,3,6),(2,5,7)] haw hwy hay (by decide +kernel))
          · exact h.pay (X := [(0,6),(5,7)]) (A := [(0,5),(0,7),(5,6)]) hs (by
              intro e he
              simp at he
              rcases he with rfl|rfl <;> assumption) (by decide +kernel)
        · exact h.pay (X := [(0,6),(0,7)]) (A := [(0,5),(5,6),(5,7)]) hs (by
            intro e he
            simp at he
            rcases he with rfl|rfl <;> assumption) (by decide +kernel)
      · exact h.pay (X := [(0,6),(5,6)]) (A := [(0,5),(0,7),(5,7)]) hs (by
          intro e he
          simp at he
          rcases he with rfl|rfl <;> assumption) (by decide +kernel)
  · by_cases hax : Available G S (evalE f (0,6))
    · by_cases hwx : Available G S (evalE f (5,6))
      · by_cases hay : Available G S (evalE f (0,7))
        · by_cases hwy : Available G S (evalE f (5,7))
          · exact False.elim (h.no4 hb 0 6 5 7 [(0,1,2),(0,3,6),(1,5,6),(2,4,7)] [(0,1,3),(0,2,4),(1,5,6),(2,5,7)] [(0,1,2),(0,4,7),(1,3,6),(2,5,7)] hax hwx hwy hay (by decide +kernel))
          · exact h.pay (X := [(0,5),(5,7)]) (A := [(0,6),(0,7),(5,6)]) hs (by
              intro e he
              simp at he
              rcases he with rfl|rfl <;> assumption) (by decide +kernel)
        · exact h.pay (X := [(0,5),(0,7)]) (A := [(0,6),(5,6),(5,7)]) hs (by
            intro e he
            simp at he
            rcases he with rfl|rfl <;> assumption) (by decide +kernel)
      · exact h.pay (X := [(0,5),(5,6)]) (A := [(0,6),(0,7),(5,7)]) hs (by
          intro e he
          simp at he
          rcases he with rfl|rfl <;> assumption) (by decide +kernel)
    · exact h.pay (X := [(0,5),(0,6)]) (A := [(0,7),(5,6),(5,7)]) hs (by
        intro e he
        simp at he
        rcases he with rfl|rfl <;> assumption) (by decide +kernel)

#print axioms checked_bcxy
#print axioms pay_bcxy

end Tuza.Local
