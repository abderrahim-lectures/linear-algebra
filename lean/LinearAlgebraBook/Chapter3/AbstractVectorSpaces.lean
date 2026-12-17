import Mathlib

open scoped Matrix RealInnerProductSpace InnerProductSpace
open Matrix

namespace LinearAlgebraBook.Chapter3

noncomputable section

/-! ## Abstract vector spaces -/

/-- Proposition 3.82: the polynomials 1, t, ..., t^k form a basis of the
space of polynomials of degree at most k. -/
theorem finrank_degreeLT (k : ℕ) :
    Module.finrank ℝ (Polynomial.degreeLT ℝ (k + 1)) = k + 1 := by
  rw [Module.finrank_eq_card_basis (Polynomial.degreeLT.basis ℝ (k + 1))]
  exact Fintype.card_fin (k + 1)

/-- Theorem 3.88 (Lagrange interpolation): given k + 1 distinct points
(t_i, b_i), there is exactly one polynomial of degree at most k through
them. -/
theorem lagrange_interpolation_unique {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ι → ℝ) (ht : Set.InjOn t Set.univ) (b : ι → ℝ) :
    ∃! p : Polynomial.degreeLT ℝ (Fintype.card ι),
      ∀ i, (p : Polynomial ℝ).eval (t i) = b i := by
  have hvs : Set.InjOn t (Finset.univ : Finset ι) := by
    simpa only [Finset.coe_univ] using ht
  let P : Polynomial ℝ := Lagrange.interpolate Finset.univ t b
  have hlt : P.degree < Fintype.card ι :=
    Lagrange.degree_interpolate_lt (s := Finset.univ) (v := t) b hvs
  refine ⟨⟨P, Polynomial.mem_degreeLT.mpr hlt⟩, ?_, ?_⟩
  · intro i
    exact Lagrange.eval_interpolate_at_node b hvs (Finset.mem_univ i)
  · intro p hp
    apply Subtype.ext
    have hpdeg : (p : Polynomial ℝ).degree <
        Finset.card (Finset.univ : Finset ι) := by
      have hmem : (p : Polynomial ℝ) ∈
          Polynomial.degreeLT ℝ (Fintype.card ι) := p.property
      simpa using (Polynomial.mem_degreeLT.mp hmem)
    exact Lagrange.eq_interpolate_of_eval_eq b hvs hpdeg (fun i _ => hp i)

/-- Cauchy-Schwarz inequality in a real inner product space. -/
theorem cauchy_schwarz {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : |⟪x, y⟫_ℝ| ≤ ‖x‖ * ‖y‖ :=
  abs_real_inner_le_norm x y

end

end LinearAlgebraBook.Chapter3
