# Corrections to Shifrin's original text

Errors found in *Linear Algebra: A Geometric Approach* (2nd ed., W. H. Freeman,
2010) and corrected in this rewrite are listed here, with a remark at the place
in the book.

| Chapter | Page | Original text | Correction | Remark |
|---------|------|---------------|------------|--------|

## Corrections made in this rewrite

The v0.2 revision fixed two errors in the rewrite itself. Neither error is
in Shifrin's book.

- Chapter 3, Section 3.5: the path $1\to2\to4\to3$ of the four-node graph
  now has boundary $A^\top z=(-1,0,1,0)^\top$. The path starts at node 1
  and ends at node 3, as Shifrin states on p. 172.
- Chapter 1, Section 1.6: the selected answer for Exercise 1.6.5 now shows
  nonsingularity by row reduction, so the determinant is not used before
  Chapter 5.

The v0.3 revision fixed one more error in the rewrite itself. It is not
in Shifrin's book.

- Chapter 7, Example 7.19: the product
  $B=P\Lambda P^{-1}$ for the rotation through $\pi/3$ about $(1,0)$
  has top-right entry $\tfrac12$, not $1$. The translation vector in the
  display is $(\tfrac12,-\tfrac{\sqrt3}{2})$, not
  $(1,-\sqrt3/2)$. With these entries $B(1,0,1)^\top=(1,0,1)^\top$, so
  the point $(1,0)$ is fixed as the example states.
- v0.4 (2026-12-19): fixed LaTeX listings Unicode ordering (non-ASCII symbols adjacent to ASCII characters were moved by listings under LuaLaTeX); added a newunicodechar/literate table for all Lean code symbols in style/bookstyle.sty.
