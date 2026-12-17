/-
# LinearAlgebraBook.Chapter6

Lean 4 companion for Chapter 6 of *Linear Algebra: A Geometric Approach*:
eigenvalues, eigenvectors, diagonalizability, the spectral theorem, and
stochastic matrices. Every declaration is proved with Lean 4 and Mathlib.

This file holds the real spectral theorem for symmetric matrices.
-/
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

namespace LinearAlgebraBook.Chapter6

open scoped Matrix

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The characteristic polynomial of a real symmetric matrix splits into
linear factors over `ℝ`, so all its roots are real. (Theorem 6.42, part 1.)
-/
theorem symmetric_charpoly_splits {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : A.IsSymm) : A.charpoly.Splits :=
  ((Matrix.isHermitian_iff_isSymm).mpr hA).splits_charpoly

/-- The spectral theorem: a real symmetric matrix has an orthonormal basis of
eigenvectors whose eigenvalues are real. (Theorem 6.42, part 2.) -/
theorem spectral_theorem {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : A.IsSymm) :
    ∃ (b : OrthonormalBasis n ℝ (EuclideanSpace ℝ n)) (μ : n → ℝ),
      ∀ i, A *ᵥ ⇑(b i) = μ i • ⇑(b i) := by
  -- View the symmetric matrix as a Hermitian operator and take its basis.
  have hH : Matrix.IsHermitian A := (Matrix.isHermitian_iff_isSymm).mpr hA
  exact ⟨hH.eigenvectorBasis, hH.eigenvalues,
    fun i => hH.mulVec_eigenvectorBasis i⟩

end LinearAlgebraBook.Chapter6
