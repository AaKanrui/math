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

/-- abcuvwx : abu acv bcw abc auw avx -/
def row_aawx : Row where
  n := 7
  d := 3
  cost := 6
  dom := support [(0,1,3),(0,2,4),(1,2,5),(0,1,2),(0,3,5),(0,4,6)]
  fixed := [(0,3),(0,4),(1,2),(1,5),(2,5)]
  opts := [[(0,1,3),(0,2,4),(1,2,5)],[(0,1,3),(0,4,6),(1,2,5)],[(0,3,5),(0,2,4),(1,2,5)],[(0,3,5),(0,4,6),(1,2,5)],[(0,3,5),(0,4,6),(0,1,2)]]
  wedges := [(1,0,5),(1,3,5),(2,0,6),(2,4,6),(5,0,1),(5,3,1),(6,0,2),(6,4,2)]
  bridges := []

theorem checked_aawx : Checked row_aawx := by decide +kernel

theorem pay_aawx (h : Embedded G row_aawx f g) :
    Affordable G (evalL f row_aawx.dom) row_aawx.d row_aawx.cost := by
  refine h.afford ?_
  intro S hs hb
  exact h.pay_all (A := [(2,6)]) hs (by decide +kernel)

#print axioms checked_aawx
#print axioms pay_aawx

/-- abcuvwxy : abu acv bcw abc aux avy -/
def row_aaxy : Row where
  n := 8
  d := 3
  cost := 6
  dom := support [(0,1,3),(0,2,4),(1,2,5),(0,1,2),(0,3,6),(0,4,7)]
  fixed := [(0,3),(0,4),(1,2)]
  opts := [[(0,1,3),(0,2,4),(1,2,5)],[(0,1,3),(0,4,7),(1,2,5)],[(0,3,6),(0,2,4),(1,2,5)],[(0,3,6),(0,4,7),(1,2,5)],[(0,3,6),(0,4,7),(0,1,2)]]
  wedges := [(0,1,5),(0,2,5),(1,0,6),(1,3,6),(2,0,7),(2,4,7),(5,1,0),(5,2,0),(6,0,1),(6,3,1),(7,0,2),(7,4,2)]
  bridges := [[(1,3,6),(1,2,5),(0,2,4)],[(2,4,7),(1,2,5),(0,1,3)],[(0,3,6),(0,4,7),(0,2,5)],[(0,4,7),(0,3,6),(0,1,5)]]

theorem checked_aaxy : Checked row_aaxy := by decide +kernel

theorem pay_aaxy (h : Embedded G row_aaxy f g) :
    Affordable G (evalL f row_aaxy.dom) row_aaxy.d row_aaxy.cost := by
  refine h.afford ?_
  intro S hs hb
  exact h.pay_all (A := [(0,5),(1,6),(2,7)]) hs (by decide +kernel)

#print axioms checked_aaxy
#print axioms pay_aaxy

/-- abcuvw : abu acv bcw abc auw cvu -/
def row_acwu : Row where
  n := 6
  d := 3
  cost := 6
  dom := support [(0,1,3),(0,2,4),(1,2,5),(0,1,2),(0,3,5),(2,4,3)]
  fixed := [(0,3),(1,2),(1,5),(2,4),(2,5)]
  opts := [[(0,1,3),(0,2,4),(1,2,5)],[(0,1,3),(2,4,3),(1,2,5)],[(0,3,5),(0,2,4),(1,2,5)],[(0,3,5),(2,4,3),(1,2,5)],[(0,3,5),(2,4,3),(0,1,2)]]
  wedges := [(0,2,3),(0,4,3),(1,0,5),(1,3,5),(3,2,0),(3,4,0),(5,0,1),(5,3,1)]
  bridges := []

theorem checked_acwu : Checked row_acwu := by decide +kernel

theorem pay_acwu (h : Embedded G row_acwu f g) :
    Affordable G (evalL f row_acwu.dom) row_acwu.d row_acwu.cost := by
  refine h.afford ?_
  intro S hs hb
  exact h.pay_all (A := []) hs (by decide +kernel)

#print axioms checked_acwu
#print axioms pay_acwu

/-- abcuvwx : abu acv bcw abc auw cvx -/
def row_acwx : Row where
  n := 7
  d := 3
  cost := 6
  dom := support [(0,1,3),(0,2,4),(1,2,5),(0,1,2),(0,3,5),(2,4,6)]
  fixed := [(0,3),(1,2),(1,5),(2,4),(2,5)]
  opts := [[(0,1,3),(0,2,4),(1,2,5)],[(0,1,3),(2,4,6),(1,2,5)],[(0,3,5),(0,2,4),(1,2,5)],[(0,3,5),(2,4,6),(1,2,5)],[(0,3,5),(2,4,6),(0,1,2)]]
  wedges := [(0,2,6),(0,4,6),(1,0,5),(1,3,5),(5,0,1),(5,3,1),(6,2,0),(6,4,0)]
  bridges := []

theorem checked_acwx : Checked row_acwx := by decide +kernel

theorem pay_acwx (h : Embedded G row_acwx f g) :
    Affordable G (evalL f row_acwx.dom) row_acwx.d row_acwx.cost := by
  refine h.afford ?_
  intro S hs hb
  exact h.pay_all (A := [(0,6)]) hs (by decide +kernel)

#print axioms checked_acwx
#print axioms pay_acwx

end Tuza.Local
