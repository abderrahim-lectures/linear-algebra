/-
# LinearAlgebraBook.Chapter7.ComplexNumbers

Complex numbers in polar form and Euler's formula (Section 1 of Chapter 7).
-/
import Mathlib.Analysis.Complex.Trigonometric

namespace LinearAlgebraBook.Chapter7

open scoped Matrix

/-- Multiplication of complex numbers in polar form multiplies the moduli
and adds the angles. (Proposition 7.1.) -/
theorem mul_polar (r rho theta phi : ℝ) :
    ((r : ℂ) * ((Real.cos theta : ℂ) + (Real.sin theta : ℂ) * Complex.I)) *
      ((rho : ℂ) * ((Real.cos phi : ℂ) + (Real.sin phi : ℂ) * Complex.I)) =
    ((r * rho : ℝ) : ℂ) *
      ((Real.cos (theta + phi) : ℂ) +
        (Real.sin (theta + phi) : ℂ) * Complex.I) := by
  -- Expand the cosine and sine of the sum.
  rw [Real.cos_add, Real.sin_add]
  -- Push the casts of the real numbers into the complex numbers.
  push_cast
  -- Expand the product into a polynomial in i.
  ring_nf
  -- Replace i^2 by -1, then close the identity.
  rw [Complex.I_sq]
  ring

/-- Euler's formula: `e^{i theta} = cos theta + i sin theta`. -/
theorem euler_identity (theta : ℝ) :
    Complex.exp ((theta : ℂ) * Complex.I) =
      (Real.cos theta : ℂ) + (Real.sin theta : ℂ) * Complex.I := by
  -- Mathlib proves Euler's formula with the real casts already in place.
  simpa only [Complex.ofReal_cos, Complex.ofReal_sin] using Complex.exp_mul_I theta

end LinearAlgebraBook.Chapter7
