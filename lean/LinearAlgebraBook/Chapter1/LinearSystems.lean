/-
# LinearAlgebraBook.Chapter1.LinearSystems

Lean 4 companion for Chapter 1: matrix-vector products and linear systems.
-/
import Mathlib

open scoped BigOperators

namespace LinearAlgebraBook.Chapter1

/-- Proposition 5.2: multiplication by a matrix distributes over sums and
scalars. -/
theorem mulVec_add_smul {m n : Type*} [Fintype n] (A : Matrix m n ℝ)
    (x y : n → ℝ) (c : ℝ) :
    A.mulVec (x + y) = A.mulVec x + A.mulVec y ∧
    A.mulVec (c • x) = c • A.mulVec x := by
  exact ⟨Matrix.mulVec_add A x y, Matrix.mulVec_smul A c x⟩

/-- Theorem 5.3: solutions of an inhomogeneous system are translates of the
solutions of the homogeneous system. -/
theorem inhomogeneous_solution_iff {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (u₁ u : n → ℝ)
    (hu₁ : A.mulVec u₁ = b) :
    (∃ v, A.mulVec v = 0 ∧ u = u₁ + v) ↔ A.mulVec u = b := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [Matrix.mulVec_add, hu₁, hv, add_zero]
  · intro hu
    -- The difference `u - u₁` solves the homogeneous system.
    refine ⟨u - u₁, ?_, by abel⟩
    rw [Matrix.mulVec_sub, hu, hu₁, sub_self]

/-- Proposition 5.5, parts (1) and (2): a square matrix is nonsingular exactly
when its homogeneous system has only the trivial solution. -/
theorem nonsingular_iff_trivial_kernel {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    IsUnit A.det ↔ ∀ x, A.mulVec x = 0 → x = 0 := by
  constructor
  · intro h x hx
    by_contra hx0
    -- A nonzero vector in the kernel forces the determinant to vanish.
    have hdet : A.det = 0 :=
      (Matrix.exists_mulVec_eq_zero_iff).mp ⟨x, hx0, hx⟩
    exact (isUnit_iff_ne_zero.mp h) hdet
  · intro h
    rw [isUnit_iff_ne_zero]
    intro hdet
    -- A zero determinant gives a nonzero vector in the kernel.
    obtain ⟨v, hv, hv0⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hdet
    exact hv (h v hv0)

end LinearAlgebraBook.Chapter1
