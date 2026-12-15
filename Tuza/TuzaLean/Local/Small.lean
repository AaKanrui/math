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

/-- abc : abc -/
def row_alone : Row where
  n := 3
  d := 1
  cost := 3
  dom := support [(0,1,2)]
  fixed := [(0,1),(0,2),(1,2)]
  opts := [[(0,1,2)]]
  wedges := []
  bridges := []

theorem checked_alone : Checked row_alone := by decide +kernel

theorem pay_alone (h : Embedded G row_alone f g) :
    Affordable G (evalL f row_alone.dom) row_alone.d row_alone.cost := by
  refine h.afford ?_
  intro S hs hb
  exact h.pay_all (A := []) hs (by decide +kernel)

#print axioms checked_alone
#print axioms pay_alone

/-- abcd : abc abd -/
def row_two : Row where
  n := 4
  d := 1
  cost := 2
  dom := support [(0,1,2),(0,1,3)]
  fixed := [(0,1)]
  opts := [[(0,1,2)],[(0,1,3)]]
  wedges := [(2,0,3),(2,1,3),(3,0,2),(3,1,2)]
  bridges := []

theorem checked_two : Checked row_two := by decide +kernel

theorem pay_two (h : Embedded G row_two f g) :
    Affordable G (evalL f row_two.dom) row_two.d row_two.cost := by
  refine h.afford ?_
  intro S hs hb
  exact h.pay_all (A := [(2,3)]) hs (by decide +kernel)

#print axioms checked_two
#print axioms pay_two

/-- abcdxy : acx abc abd bdy -/
def row_distinct : Row where
  n := 6
  d := 2
  cost := 4
  dom := support [(0,2,4),(0,1,2),(0,1,3),(1,3,5)]
  fixed := [(0,2),(1,3)]
  opts := [[(0,2,4),(0,1,3)],[(0,2,4),(1,3,5)],[(0,1,2),(1,3,5)]]
  wedges := [(0,1,5),(0,3,5),(1,0,4),(1,2,4),(4,0,1),(4,2,1),(5,1,0),(5,3,0)]
  bridges := [[(0,2,4),(0,3,5)],[(1,2,4),(1,3,5)]]

theorem checked_distinct : Checked row_distinct := by decide +kernel

theorem pay_distinct (h : Embedded G row_distinct f g) :
    Affordable G (evalL f row_distinct.dom) row_distinct.d row_distinct.cost := by
  refine h.afford ?_
  intro S hs hb
  exact h.pay_all (A := [(1,4),(0,5)]) hs (by decide +kernel)

#print axioms checked_distinct
#print axioms pay_distinct

/-- abcdx : acx abc abd bdx -/
def row_equal : Row where
  n := 5
  d := 2
  cost := 4
  dom := support [(0,2,4),(0,1,2),(0,1,3),(1,3,4)]
  fixed := [(0,2),(0,4),(1,3),(2,4)]
  opts := [[(0,2,4),(0,1,3)],[(0,2,4),(1,3,4)],[(0,1,2),(1,3,4)]]
  wedges := [(0,1,4),(0,3,4),(4,1,0),(4,3,0)]
  bridges := []

theorem checked_equal : Checked row_equal := by decide +kernel

theorem pay_equal (h : Embedded G row_equal f g) :
    Affordable G (evalL f row_equal.dom) row_equal.d row_equal.cost := by
  refine h.afford ?_
  intro S hs hb
  exact h.pay_all (A := []) hs (by decide +kernel)

#print axioms checked_equal
#print axioms pay_equal

/-- abcdxy : acx abc abd ady -/
def row_fan : Row where
  n := 6
  d := 2
  cost := 4
  dom := support [(0,2,4),(0,1,2),(0,1,3),(0,3,5)]
  fixed := [(0,2),(0,3)]
  opts := [[(0,2,4),(0,1,3)],[(0,2,4),(0,3,5)],[(0,1,2),(0,3,5)]]
  wedges := [(1,0,4),(1,0,5),(1,2,4),(1,3,5),(4,0,1),(4,0,5),(4,2,1),(5,0,1),(5,0,4),(5,3,1)]
  bridges := []

theorem checked_fan : Checked row_fan := by decide +kernel

theorem pay_fan (h : Embedded G row_fan f g) :
    Affordable G (evalL f row_fan.dom) row_fan.d row_fan.cost := by
  refine h.afford ?_
  intro S hs hb
  by_cases hbx : Available G S (evalE f (1,4))
  · by_cases hby : Available G S (evalE f (1,5))
    · by_cases hxy : Available G S (evalE f (4,5))
      · exact False.elim (h.no3 hb 1 4 5 [(0,4,5),(0,1,3),(1,2,4)] [(0,4,5),(0,1,2),(1,3,5)] hbx hxy hby (by decide +kernel))
      · exact h.pay (X := [(4,5)]) (A := [(1,4),(1,5)]) hs (by
          intro e he
          simp at he
          rcases he with rfl; assumption) (by decide +kernel)
    · exact h.pay (X := [(1,5)]) (A := [(1,4),(4,5)]) hs (by
        intro e he
        simp at he
        rcases he with rfl; assumption) (by decide +kernel)
  · exact h.pay (X := [(1,4)]) (A := [(1,5),(4,5)]) hs (by
      intro e he
      simp at he
      rcases he with rfl; assumption) (by decide +kernel)

#print axioms checked_fan
#print axioms pay_fan

end Tuza.Local
