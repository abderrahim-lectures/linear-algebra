/-
# LinearAlgebraBook.Chapter2.Inverses

Lean 4 companion for Chapter 2: inverse matrices and the adjugate formula.
-/
import Mathlib

open scoped BigOperators

namespace LinearAlgebraBook.Chapter2

/-- Uniqueness of the inverse of a square matrix. -/
theorem inverse_unique {n : Type*} [Fintype n] [DecidableEq n]
    (A B C : Matrix n n ℝ) (hAB : A * B = 1) (hCA : C * A = 1) : B = C := by
  calc B = 1 * B := (Matrix.one_mul B).symm
    _ = (C * A) * B := by rw [hCA]
    _ = C * (A * B) := Matrix.mul_assoc C A B
    _ = C * 1 := by rw [hAB]
    _ = C := Matrix.mul_one C

/-- Example 4: the adjugate identity for a 2 x 2 matrix. -/
theorem two_by_two_mul_adjugate (a b c d : ℝ) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ) * !![d, -b; -c, a] =
      (a * d - b * c) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Example 4: the inverse of a 2 x 2 matrix with nonzero determinant. -/
theorem two_by_two_inverse (a b c d : ℝ) (h : a * d - b * c ≠ 0) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
      (a * d - b * c)⁻¹ • !![d, -b; -c, a] := by
  -- Multiply on the right by the adjugate formula, then cancel the determinant.
  rw [Matrix.inv_eq_right_inv (B := (a * d - b * c)⁻¹ • !![d, -b; -c, a])]
  rw [Matrix.mul_smul, two_by_two_mul_adjugate, smul_smul,
    inv_mul_cancel₀ h, one_smul]

/-- Proposition 3.4: the inverse of a product reverses the order. -/
theorem inv_mul_rev {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) : (A * B)⁻¹ = B⁻¹ * A⁻¹ :=
  Matrix.mul_inv_rev A B

end LinearAlgebraBook.Chapter2
