import Mathlib

open scoped Matrix RealInnerProductSpace InnerProductSpace
open Matrix

namespace LinearAlgebraBook.Chapter4

noncomputable section

/-! ## Linear transformations on abstract spaces -/

/-- Proposition 4.43: an isomorphism of vector spaces is a bijective linear
map, equivalently a linear map with a linear inverse. -/
theorem isIsomorphism_iff_linearInverse {V W : Type*} [AddCommGroup V]
    [Module ℝ V] [AddCommGroup W] [Module ℝ W] (T : V →ₗ[ℝ] W) :
    (Function.Injective T ∧ Function.Surjective T) ↔
      ∃ S : W →ₗ[ℝ] V, S ∘ₗ T = LinearMap.id ∧ T ∘ₗ S = LinearMap.id := by
  constructor
  · rintro ⟨hinj, hsurj⟩
    let e : V ≃ₗ[ℝ] W := LinearEquiv.ofBijective T ⟨hinj, hsurj⟩
    refine ⟨e.symm.toLinearMap, ?_, ?_⟩
    · ext v
      exact e.symm_apply_apply v
    · ext w
      exact e.apply_symm_apply w
  · rintro ⟨S, hST, hTS⟩
    constructor
    · intro x y hxy
      calc x = (S ∘ₗ T) x := by rw [hST]; rfl
        _ = S (T x) := rfl
        _ = S (T y) := by rw [hxy]
        _ = (S ∘ₗ T) y := rfl
        _ = y := by rw [hST]; rfl
    · intro w
      refine ⟨S w, ?_⟩
      have h := congrFun (congrArg (fun f : W →ₗ[ℝ] W => (f : W → W)) hTS) w
      simpa only [LinearMap.comp_apply, LinearMap.id_apply] using h

/-- The rank-nullity theorem for a linear map (Exercise 4.35). -/
theorem rank_nullity_linearMap {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ V] (T : V →ₗ[ℝ] W) :
    Module.finrank ℝ T.ker + Module.finrank ℝ T.range = Module.finrank ℝ V := by
  rw [add_comm]
  exact LinearMap.finrank_range_add_finrank_ker T

end

end LinearAlgebraBook.Chapter4
