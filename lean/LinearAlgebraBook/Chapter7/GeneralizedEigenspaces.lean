/-
# LinearAlgebraBook.Chapter7.GeneralizedEigenspaces

Invariant subspaces and generalized eigenspaces of a linear map (Section 1
of Chapter 7).
-/
import Mathlib.LinearAlgebra.Eigenspace.Basic

namespace LinearAlgebraBook.Chapter7

open scoped Matrix

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The column space `C(A - lam I)` is invariant under `A`. (Lemma 7.4.) -/
theorem range_sub_smul_invariant (T : V →ₗ[K] V) (lam : K) :
    ∀ v ∈ LinearMap.range (T - lam • LinearMap.id),
      T v ∈ LinearMap.range (T - lam • LinearMap.id) := by
  -- Write v as (T - lam I) x for some x.
  rintro v ⟨x, rfl⟩
  -- Use T x as the preimage.
  refine ⟨T x, ?_⟩
  -- Both sides equal T (T x) - lam • T x by linearity.
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub,
    map_smul]

/-- The generalized `lam`-eigenspace of `T` for exponent `k`. (Exercise 7.1.14.)
-/
def generalizedEigenspace (T : V →ₗ[K] V) (lam : K) (k : ℕ) : Submodule K V :=
  LinearMap.ker ((T - lam • LinearMap.id) ^ k)

/-- `T` maps every generalized eigenspace into itself. (Exercise 7.1.14.) -/
theorem map_mem_generalizedEigenspace (T : V →ₗ[K] V) (lam : K) (k : ℕ) {v : V}
    (hv : v ∈ generalizedEigenspace T lam k) :
    T v ∈ generalizedEigenspace T lam k := by
  -- Write N for the shifted map T - lam I.
  let N : V →ₗ[K] V := T - lam • LinearMap.id
  -- Membership means N^k v = 0.
  have hv' : (N ^ k) v = 0 := by
    simpa only [generalizedEigenspace, LinearMap.mem_ker, N] using hv
  -- N and T commute by linearity.
  have hcomm : ∀ w : V, N (T w) = T (N w) := by
    intro w
    dsimp only [N]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub,
      map_smul]
  -- By induction, N^j (T v) = T (N^j v) for every j.
  have hiter : ∀ j : ℕ, (N ^ j) (T v) = T ((N ^ j) v) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      -- Rewrite N^(j + 1) as N applied to N^j.
      rw [pow_succ']
      change N ((N ^ j) (T v)) = T (N ((N ^ j) v))
      rw [ih, hcomm]
  -- Apply the commutation at j = k, where N^k v = 0.
  have hzero : (N ^ k) (T v) = 0 := by rw [hiter k, hv', map_zero]
  -- Turn the zero value back into membership in the kernel.
  simpa only [generalizedEigenspace, LinearMap.mem_ker, N] using hzero

end LinearAlgebraBook.Chapter7
