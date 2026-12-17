import Mathlib
import LinearAlgebraBook.Chapter4.Projections

open scoped Matrix RealInnerProductSpace InnerProductSpace
open Matrix

namespace LinearAlgebraBook.Chapter4

noncomputable section

/-! ## Orthogonal bases and Gram-Schmidt -/

/-- Proposition 4.13: a family of nonzero, pairwise orthogonal vectors is
linearly independent. -/
theorem linearIndependent_of_orthogonal_ne_zero {m : ℕ} {ι : Type*}
    {v : ι → Vec m} (hne : ∀ i, v i ≠ 0)
    (horth : Pairwise fun i j => ⟪v i, v j⟫_ℝ = 0) :
    LinearIndependent ℝ v :=
  linearIndependent_of_ne_zero_of_inner_eq_zero hne horth

/-- The expansion of a vector in an orthonormal basis. -/
theorem orthonormal_basis_expansion {n : ℕ} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (Vec n)) (x : Vec n) :
    ∑ i, ⟪b i, x⟫_ℝ • b i = x := by
  calc ∑ i, ⟪b i, x⟫_ℝ • b i
      = ∑ i, (b.toBasis.repr x i) • b i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have h : b.toBasis.repr x i = ⟪b i, x⟫_ℝ := by
          have happ := OrthonormalBasis.repr_apply_apply b x i
          have hrepr : b.toBasis.repr x i = (b.repr x).ofLp i :=
            OrthonormalBasis.coe_toBasis_repr_apply b x i
          rw [hrepr]
          exact happ
        rw [← h]
    _ = x := b.toBasis.sum_repr x

/-- Proposition 4.15: the projection onto a subspace is the sum of its
projections onto an orthonormal basis. -/
theorem starProjection_eq_sum_inner_smul {m : ℕ} {ι : Type*} [Fintype ι]
    (U : Submodule ℝ (Vec m)) (b : OrthonormalBasis ι ℝ U) (x : Vec m) :
    U.starProjection x = ∑ i, ⟪(b i : Vec m), x⟫_ℝ • (b i : Vec m) := by
  have h := b.orthogonalProjectionOnto_apply_eq_sum x
  have h' := congrArg Subtype.val h
  simpa only [Submodule.coe_orthogonalProjectionOnto_apply,
    Submodule.coe_sum, Submodule.coe_smul_of_tower,
    Submodule.coe_subtype] using h'

/-- Theorem 4.17 (Gram-Schmidt): the Gram-Schmidt process keeps the same
span and produces pairwise orthogonal vectors. -/
theorem gramSchmidt_orthogonal_span {n : ℕ} {ι : Type*} [LinearOrder ι]
    [LocallyFiniteOrderBot ι] (v : ι → Vec n) :
    (∀ a b : ι, a ≠ b →
      ⟪InnerProductSpace.gramSchmidt ℝ v a,
        InnerProductSpace.gramSchmidt ℝ v b⟫_ℝ = 0) ∧
    Submodule.span ℝ (Set.range (InnerProductSpace.gramSchmidt ℝ v)) =
      Submodule.span ℝ (Set.range v) :=
  ⟨fun _ _ h => InnerProductSpace.gramSchmidt_orthogonal ℝ v h,
    InnerProductSpace.span_gramSchmidt ℝ v⟩

/-- Every finite-dimensional subspace of ℝⁿ has an orthonormal basis. -/
theorem exists_orthonormalBasis_subspace (m : ℕ) (U : Submodule ℝ (Vec m)) :
    Nonempty (OrthonormalBasis (Fin (Module.finrank ℝ U)) ℝ U) :=
  ⟨stdOrthonormalBasis ℝ U⟩

end

end LinearAlgebraBook.Chapter4
