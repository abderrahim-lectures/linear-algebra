/-
# LinearAlgebraBook.Chapter6

Lean 4 companion for Chapter 6 of *Linear Algebra: A Geometric Approach*:
eigenvalues, eigenvectors, diagonalizability, the spectral theorem, and
stochastic matrices. Every declaration is proved with Lean 4 and Mathlib.

This file holds eigenvectors, eigenspaces, and the eigenvalue criterion.
-/
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

namespace LinearAlgebraBook.Chapter6

open scoped Matrix

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- An eigenvector of `T` with eigenvalue `lam` is a nonzero vector `v` with
`T v = lam v`. (Definition 6.1.) -/
def IsEigenvector (T : V →ₗ[K] V) (lam : K) (v : V) : Prop :=
  v ≠ 0 ∧ T v = lam • v

/-- The `lam`-eigenspace of `T` is the kernel of `T - lam I`. (Lemma 6.2.) -/
def eigenspace (T : V →ₗ[K] V) (lam : K) : Submodule K V :=
  LinearMap.ker (T - lam • LinearMap.id)

/-- A vector lies in the `lam`-eigenspace exactly when `T v = lam v`. -/
theorem mem_eigenspace_iff (T : V →ₗ[K] V) (lam : K) (v : V) :
    v ∈ eigenspace T lam ↔ T v = lam • v := by
  -- Unfold the eigenspace and the kernel membership condition.
  rw [eigenspace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero]

/-- A scalar is an eigenvalue exactly when its eigenspace is nonzero. -/
theorem hasEigenvalue_iff_eigenspace_ne_bot (T : V →ₗ[K] V) (lam : K) :
    (∃ v, IsEigenvector T lam v) ↔ eigenspace T lam ≠ ⊥ := by
  constructor
  · rintro ⟨v, hv0, hv⟩ hbot
    -- A nonzero eigenvector lies in a nonzero eigenspace.
    have hmem : v ∈ eigenspace T lam := (mem_eigenspace_iff T lam v).mpr hv
    rw [hbot] at hmem
    exact hv0 (by simpa using hmem)
  · intro hne
    -- A nonzero eigenspace contains a nonzero eigenvector.
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨v, hv0, (mem_eigenspace_iff T lam v).mp hv⟩

end LinearAlgebraBook.Chapter6
