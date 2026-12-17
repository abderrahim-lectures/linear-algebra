/-
# LinearAlgebraBook.Chapter6

Lean 4 companion for Chapter 6 of *Linear Algebra: A Geometric Approach*:
eigenvalues, eigenvectors, diagonalizability, the spectral theorem, and
stochastic matrices. Every declaration is proved with Lean 4 and Mathlib.

This file holds the eigenvalue `1` of a stochastic matrix.
-/
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

namespace LinearAlgebraBook.Chapter6

open scoped Matrix

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A stochastic matrix, whose columns each sum to `1`, has `1` as an
eigenvalue. (Lemma 6.49.) -/
theorem one_hasEigenvector_of_stochastic {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n]
    (A : Matrix n n ℝ) (hA : ∀ j, ∑ i, A i j = 1) :
    ∃ v : n → ℝ, v ≠ 0 ∧ A *ᵥ v = v := by
  -- The all-ones vector lies in the kernel of `Aᵀ - 1`.
  have hsum : (Aᵀ - 1) *ᵥ (fun _ => (1 : ℝ)) = 0 := by
    funext i
    rw [Matrix.mulVec, dotProduct]
    simp only [Matrix.sub_apply, Matrix.transpose_apply, Matrix.one_apply,
      mul_one, Pi.zero_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, hA i, sub_self]
  -- A nonzero kernel vector forces `det (Aᵀ - 1) = 0`.
  have hdetT : (Aᵀ - 1).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun _ => (1 : ℝ), one_ne_zero, hsum⟩
  -- The transpose has the same determinant as `A - 1`.
  have hdet : (A - 1).det = 0 := by
    rw [← Matrix.det_transpose (A - 1), Matrix.transpose_sub, Matrix.transpose_one]
    exact hdetT
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨v, hv0, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
  exact hv

end LinearAlgebraBook.Chapter6
