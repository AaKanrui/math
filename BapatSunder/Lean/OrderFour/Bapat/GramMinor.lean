import Mathlib

namespace Bapat.Orthogonal

theorem gram4_vanish (u v : Fin 4 → Fin 3 → ℝ) :
    (Matrix.of (fun i j => u i 0 * v j 0 + u i 1 * v j 1 + u i 2 * v j 2)).det = 0 := by
  let U : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of (fun i k => (Fin.snoc (fun t : Fin 3 => u i t) (0 : ℝ) : Fin 4 → ℝ) k)
  let W : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of (fun k j => (Fin.snoc (fun t : Fin 3 => v j t) (0 : ℝ) : Fin 4 → ℝ) k)
  have hUW : U * W =
      Matrix.of (fun i j => u i 0 * v j 0 + u i 1 * v j 1 + u i 2 * v j 2) := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp only [U, W, Matrix.of_apply, Fin.snoc_castSucc, Fin.snoc_last]
    rw [Fin.sum_univ_three]
    simp
  rw [← hUW, Matrix.det_mul]
  have hW : W.det = 0 := by
    apply Matrix.det_eq_zero_of_row_eq_zero (Fin.last 3)
    intro j
    dsimp only [W, Matrix.of_apply]
    rfl
  rw [hW, mul_zero]

theorem gram3_product (u v : Matrix (Fin 3) (Fin 3) ℝ) :
    (Matrix.of (fun i j => u i 0 * v j 0 + u i 1 * v j 1 + u i 2 * v j 2)).det =
      u.det * v.det := by
  have hmul : u * v.transpose =
      Matrix.of (fun i j => u i 0 * v j 0 + u i 1 * v j 1 + u i 2 * v j 2) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  rw [← hmul, Matrix.det_mul, Matrix.det_transpose]

#print axioms gram4_vanish
#print axioms gram3_product

end Bapat.Orthogonal
