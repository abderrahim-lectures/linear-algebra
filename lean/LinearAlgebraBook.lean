import LinearAlgebraBook.Chapter1.InnerProduct
import LinearAlgebraBook.Chapter1.LinearSystems
import LinearAlgebraBook.Chapter1.Projections
import LinearAlgebraBook.Chapter1.RowOperations
import LinearAlgebraBook.Chapter2.Inverses
import LinearAlgebraBook.Chapter2.LinearMaps
import LinearAlgebraBook.Chapter2.Matrices
import LinearAlgebraBook.Chapter2.Transpose
import LinearAlgebraBook.Chapter3.AbstractVectorSpaces
import LinearAlgebraBook.Chapter3.Dimension
import LinearAlgebraBook.Chapter3.FundamentalSubspaces
import LinearAlgebraBook.Chapter3.IncidenceMatrices
import LinearAlgebraBook.Chapter3.IndependenceAndBases
import LinearAlgebraBook.Chapter3.Subspaces
import LinearAlgebraBook.Chapter4.AbstractLinearMaps
import LinearAlgebraBook.Chapter4.ChangeOfBasis
import LinearAlgebraBook.Chapter4.LeastSquares
import LinearAlgebraBook.Chapter4.OrthonormalBases
import LinearAlgebraBook.Chapter4.Projections
import LinearAlgebraBook.Chapter5.CofactorExpansion
import LinearAlgebraBook.Chapter5.CramersRule
import LinearAlgebraBook.Chapter5.DeterminantProperties
import LinearAlgebraBook.Chapter5.RowOperations
import LinearAlgebraBook.Chapter5.SpecialDeterminants
import LinearAlgebraBook.Chapter5.VolumeScaling
import LinearAlgebraBook.Chapter6.Diagonalizability
import LinearAlgebraBook.Chapter6.Eigenvectors
import LinearAlgebraBook.Chapter6.SpectralTheorem
import LinearAlgebraBook.Chapter6.StochasticMatrices
import LinearAlgebraBook.Chapter7.AffineTransformations
import LinearAlgebraBook.Chapter7.ComplexNumbers
import LinearAlgebraBook.Chapter7.GeneralizedEigenspaces
import LinearAlgebraBook.Chapter7.MatrixExponentials

/-!
# LinearAlgebraBook

Lean 4 companion for *Linear Algebra: A Geometric Approach*.

Each chapter is split into one file per topic under `LinearAlgebraBook/`,
and declarations stay in the `LinearAlgebraBook` namespace. The package
path-requires the shared `Research` library, which uses the one global Mathlib
and TauCeti build.
-/
