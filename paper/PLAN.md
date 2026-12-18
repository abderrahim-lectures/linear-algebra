# Linear Algebra: A Geometric Approach — undergraduate rewrite: plan

## Objective
Rewrite Theodore Shifrin's *Linear Algebra: A Geometric Approach* (2nd ed.,
W. H. Freeman, 2010) for undergraduates in the rigor and style of Rotman's
*An Introduction to Homological Algebra*. The book is LaTeX text, with Lean 4
code for each proof and example.

## Source
Affiliation: Mohammed V University in Rabat, Morocco
Source PDF: paper/reference-papers/Linear Algebra - A Geometric Approach (Shifrin 2010).pdf

The real book (2nd ed., W. H. Freeman, 2010; the copyright page says 2011) is
the reference. Statements, examples and proofs are checked against its pages.
The rewrite adds motivation, worked examples and complete step-by-step proofs
in the style of Rotman's textbook.

## Chapter map (Shifrin, 2nd ed.)
| Ch | Shifrin title | status |
|----|---------------|--------|
| 1 | Vectors and Matrices | written (v0.1) |
| 2 | Matrix Algebra | written (v0.1) |
| 3 | Vector Spaces | written (v0.1) |
| 4 | Projections and Linear Transformations | written (v0.1) |
| 5 | Determinants | written (v0.1) |
| 6 | Eigenvalues and Eigenvectors | written (v0.1) |
| 7 | Further Topics | written (v0.1) |

### Section map
- Chapter 1: Vectors; Dot Product; Hyperplanes in R^n; Systems of Linear
  Equations and Gaussian Elimination; The Theory of Linear Systems; Some
  Applications.
- Chapter 2: Matrix Operations; Linear Transformations: An Introduction;
  Inverse Matrices; Elementary Matrices: Rows Get Equal Time; The Transpose.
- Chapter 3: Subspaces of R^n; The Four Fundamental Subspaces; Linear
  Independence and Basis; Dimension and Its Consequences; A Graphic Example;
  Abstract Vector Spaces.
- Chapter 4: Inconsistent Systems and Projection; Orthogonal Bases; The Matrix
  of a Linear Transformation and the Change-of-Basis Formula; Linear
  Transformations on Abstract Vector Spaces.
- Chapter 5: Properties of Determinants; Cofactors and Cramer's Rule; Signed
  Area in R^2 and Signed Volume in R^3.
- Chapter 6: The Characteristic Polynomial; Diagonalizability; Applications;
  The Spectral Theorem.
- Chapter 7: Complex Eigenvalues and Jordan Canonical Form; Computer Graphics
  and Geometry; Matrix Exponentials and Differential Equations.

## Style guide (Rotman model)
- B2 US academic English: short sentences (at most 30 words), one idea each,
  common words. Define each technical term at first use; list genuine terms in
  `style/terms.txt`.
- Modern mathematical language: current standard terms such as linear
  transformation, subspace, orthogonal complement, basis and eigenvalue. No
  archaic words.
- Rotman rigor: meet each definition first in a concrete example; state every
  hypothesis in full; give the reason for each proof step; close each section
  with exercises and selected answers.
- The text follows Shifrin's plan, order and notation. It is free of the
  conventions of Golan's *Torsion Theories* and of Mac Lane's *Categories for
  the Working Mathematician*; the style model is Rotman (2008).

## Lean binding
- Every definition, theorem, proposition and example carries `\lean{Name}`.
- The declaration with that name lives in `lean/LinearAlgebraBook/...`.
- The package `lean/` path-requires the shared `Research` library (one global
  Mathlib and TauCeti). `.lake` is a symlink to the shared cache.
- Check with `bash tools/scripts/book/check-book.sh book/linear-algebra` and
  `lake build` in `lean/`.

Lean files: significant names
