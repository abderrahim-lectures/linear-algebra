/-
# LinearAlgebraBook.Chapter7.AffineTransformations

Affine maps in homogeneous coordinates (Section 2 of Chapter 7).
-/
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

namespace LinearAlgebraBook.Chapter7

open scoped Matrix

/-- The `(n+1) × (n+1)` matrix that encodes the affine map `x ↦ A x + a` in
homogeneous coordinates. (Equation (7.18) in Section 2.) -/
def affineMatrix {R : Type*} [CommRing R] {n : Type*} (A : Matrix n n R) (a : n → R) :
    Matrix (Option n) (Option n) R :=
  -- The index none is the extra homogeneous coordinate.
  Matrix.of fun i j =>
    match i, j with
    | none, none => 1
    | none, some _ => 0
    | some i, none => a i
    | some i, some j => A i j

/-- In homogeneous coordinates the matrix of an affine map sends `(x, 1)` to
`(A x + a, 1)`. -/
theorem affineMatrix_mulVec {R : Type*} [CommRing R] {n : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix n n R) (a : n → R) (x : n → R) :
    affineMatrix A a *ᵥ (fun i => match i with | none => 1 | some j => x j) =
      fun i => match i with
        | none => 1
        | some j => (A *ᵥ x) j + a j := by
  funext i
  cases i with
  | none =>
    -- Only the none entry is nonzero, and its value is 1.
    rw [Matrix.mulVec, dotProduct, Fintype.sum_option]
    simp only [affineMatrix, Matrix.of_apply, mul_one, zero_mul,
      Finset.sum_const_zero, add_zero]
  | some i =>
    -- Split the sum into the constant term a i and the row (A x) i.
    rw [Matrix.mulVec, dotProduct, Fintype.sum_option]
    simp only [affineMatrix, Matrix.of_apply, mul_one, Matrix.mulVec,
      dotProduct]
    -- Put the linear term first, as on the right side.
    rw [add_comm]

end LinearAlgebraBook.Chapter7
