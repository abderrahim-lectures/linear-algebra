/-
# LinearAlgebraBook.Chapter6

Lean 4 companion for Chapter 6 of *Linear Algebra: A Geometric Approach*:
eigenvalues, eigenvectors, diagonalizability, the spectral theorem, and
stochastic matrices. Every declaration is proved with Lean 4 and Mathlib.

This file holds the independence of eigenvectors for distinct eigenvalues.
-/
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import LinearAlgebraBook.Chapter6.Eigenvectors

namespace LinearAlgebraBook.Chapter6

open scoped Matrix

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Eigenvectors of `T` with distinct eigenvalues are linearly independent.
(Theorem 6.7.) -/
theorem eigenvectors_linearIndependent {ι : Type*} (T : V →ₗ[K] V) (lam : ι → K)
    (v : ι → V) (hlam : Function.Injective lam)
    (hv : ∀ i, IsEigenvector T (lam i) (v i)) : LinearIndependent K v := by
  -- Apply Mathlib's version and convert the eigenvector predicate.
  apply Module.End.eigenvectors_linearIndependent' T lam hlam v
  intro i
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  exact ⟨(hv i).2, (hv i).1⟩

end LinearAlgebraBook.Chapter6
