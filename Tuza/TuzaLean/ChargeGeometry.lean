import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic

/-! Local geometry for the charged-opposite exchange (Addendum F, §1).
The graph's colors, existing triangles and extremal packing choices are external
hypotheses. These lemmas check the unordered-edge collisions in the exchange. -/

namespace Tuza.ChargeGeometry

variable {V : Type*}

/-- A triangle's three unordered edges. The caller supplies its distinct vertices. -/
def Face (a b c : V) (e : Sym2 V) : Prop :=
  e = s(a, b) ∨ e = s(a, c) ∨ e = s(b, c)

/-- The two sides of the page on base `ab` with apex `f`. -/
def Side (a b f : V) (e : Sym2 V) : Prop :=
  e = s(a, f) ∨ e = s(b, f)

private theorem cross_edges_of_gates {a b f q v z w y : V}
    (hwv : w ≠ v) (hwz : w ≠ z) (hyv : y ≠ v) (hyz : y ≠ z)
    (hf : Side a b f s(v,z)) (hq : Side a b q s(w,y)) :
    Face a b q s(v,w) ∨ Face a b q s(z,w) := by
  simp only [Side, Face, Sym2.eq_iff] at *
  aesop

/-- If the link meets the boundary triangle on `uy` or `xy`, its free page
cannot meet the receiving root on `vz`. At least one edge of the source
would belong to `{uv,vx,uz,xz}`. It can be the base or the other gate. -/
theorem charged_page_not_on_vz {a b f q u v x y z : V}
    (huv : u ≠ v) (huz : u ≠ z) (hxv : x ≠ v) (hxz : x ≠ z)
    (hyv : y ≠ v) (hyz : y ≠ z)
    (hq : Side a b q s(u,y) ∨ Side a b q s(x,y))
    (hvu : ¬ Face a b q s(v,u)) (hzu : ¬ Face a b q s(z,u))
    (hvx : ¬ Face a b q s(v,x)) (hzx : ¬ Face a b q s(z,x)) :
    ¬ Side a b f s(v,z) := by
  intro hF
  rcases hq with hu | hx
  · exact (cross_edges_of_gates huv huz hyv hyz hF hu).elim hvu hzu
  · exact (cross_edges_of_gates hxv hxz hyv hyz hF hx).elim hvx hzx

/-- The page can only reach the receiving root on `uz`; it then cannot
contain `xz`, or it would also contain the forbidden outer gate `ux`. -/
theorem charged_page_avoids_opposite {a b f u x z : V}
    (hux : u ≠ x)
    (hu : Side a b f s(u,z)) (hg : ¬ Face a b f s(u,x)) :
    ¬ Face a b f s(x,z) := by
  simp only [Side, Face, Sym2.eq_iff] at *
  aesop

/-- The free page and `vxz` do not collide in the blue-opposite switch.
The page base is red, hence not equal to the old-root edge `vz`.
The outer gate `vx` is excluded because the page lies outside the old outer
family. The antecedents also exclude `ux`, the other outer gate. -/
theorem free_page_disjoint_from_inserted_face {a b f q u v x y z : V}
    (huv : u ≠ v) (huz : u ≠ z) (hxu : x ≠ u) (hxv : x ≠ v) (hxz : x ≠ z)
    (hyv : y ≠ v) (hyz : y ≠ z)
    (he : Side a b f s(u,z) ∨ Side a b f s(v,z))
    (hq : Side a b q s(u,y) ∨ Side a b q s(x,y))
    (hvu : ¬ Face a b q s(v,u)) (hzu : ¬ Face a b q s(z,u))
    (hvx : ¬ Face a b q s(v,x)) (hzx : ¬ Face a b q s(z,x))
    (hbase : s(v,z) ≠ s(a,b))
    (hg1 : ¬ Face a b f s(u,x)) (hg2 : ¬ Face a b f s(v,x)) :
    ∀ e, Face v x z e → ¬ Face a b f e := by
  have hVz := charged_page_not_on_vz huv huz hxv hxz hyv hyz hq hvu hzu hvx hzx (f := f)
  have hUz := he.resolve_right hVz
  have hXz := charged_page_avoids_opposite hxu.symm hUz hg1
  intro e hFace
  rcases hFace with (rfl | rfl | rfl)
  · exact hg2
  · intro h
    exact h.elim hbase hVz
  · exact hXz

/-- The two alternative faces in F's red-opposite branch are edge-disjoint:
the boundary triangle `uxy` and the candidate `vxz` share only vertex `x`. -/
theorem boundary_disjoint_from_inserted_face {u v x y z : V}
    (huv : u ≠ v) (huz : u ≠ z) (hux : u ≠ x)
    (hyv : y ≠ v) (hyz : y ≠ z) (hyx : y ≠ x)
    (hxv : x ≠ v) (hxz : x ≠ z) :
    ∀ e, Face u x y e → ¬ Face v x z e := by
  intro e he he'
  rcases he with (rfl | rfl | rfl) <;>
    simp only [Face, Sym2.eq_iff] at he' <;> aesop

#print axioms free_page_disjoint_from_inserted_face
#print axioms boundary_disjoint_from_inserted_face

end Tuza.ChargeGeometry

