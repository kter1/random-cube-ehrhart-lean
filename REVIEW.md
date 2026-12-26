# Reading the proof

Start with [Theorem.lean](CubeCrossing/Theorem.lean). Read the fields of `Structural`, then the statement of `deterministic_one_crossing`. Check separately that the intended application supplies every field. The most consequential distinction is between proving that many single-hull estimates hold simultaneously and deriving the two permanent transitions once they do.

## From vertices to coefficient increments

1. [Cube](CubeCrossing/Cube.lean) and [Coverage](CubeCrossing/Coverage.lean) define a face center as a point on the halves mesh, with dimension equal to its number of non-endpoint coordinates. Freezing one coordinate and averaging proves coverage in all higher dimensions. [Thirds](CubeCrossing/Thirds.lean) represents a thirds point with $j$ free coordinates and $2j\ge3k$ as the average of three covered centers.
2. [Incident](CubeCrossing/Incident.lean) shows that every endpoint coordinate of a newly acquired point agrees with the inserted vertex. [Counting](CubeCrossing/Counting.lean) bounds the number of such points with fewer than $d$ free coordinates by $B(n,r,d)=\sum_{j<d}\binom nj r^j$, where $r$ counts the choices strictly between 0 and 1.
3. [Vertices](CubeCrossing/Vertices.lean) proves that the integral points in a binary hull are exactly the selected vertices. [Numerator](CubeCrossing/Numerator.lean) uses $L(0)=1$ and the mesh counts to compute the low coefficients by finite convolution. The [mesh bounds](CubeCrossing/Meshes.lean) give $B_2=B(n,1,k)$ and $B_3=B(n,2,\lceil3k/2\rceil)$ as upper bounds for the respective count increments.
4. With $N=n+1$, [Increment](CubeCrossing/Increment.lean) uses $B_2+N\le S/10$ and $B_3+NB_2+\binom N2\le S^2/36$. Write $F(u)=P(-u/S)=1-au+bu^2+R(u)$ and $T(u)=R(u)/u$ for $0<u\le3$. The individual bound $|T(u)+h_3u^2/S^3|\le1/(8S)$ controls the terms after the cubic. Lean derives $\Delta a=1/S$, $|\Delta b|\le1/(10S)$ and $|\Delta T|\le1/(2S)$.

## Two changes from the paper's proof

**Keep the witness.** [Comparisons](CubeCrossing/Comparisons.lean) proves $F_{m+1}(u)\le F_m(u)-u/(5S)$ for each admissible $u$. A negative witness persists. This is the sign test in §2b without the need to formalize a moving minimum. The first coefficient comparison $b<a^2$ also persists once attained. The remaining comparisons at indices at least two are inputs.

**Use three points.** In the absence of a negative witness, [Dichotomy](CubeCrossing/Dichotomy.lean) shows $F(1)\ge0$ and $F(3)>F(1)^3$. The latter follows from $F(1)\le2.1$ and $F(3)-3F(1)\ge3.4$. An interior zero would be a local minimum, hence a repeated root. [Arithmetic](CubeCrossing/Arithmetic.lean) rules this out using the minimal polynomial over the integers. It has degree at least two for a nonintegral root in $(-1,0)$, divides both the polynomial and its derivative, and its removal would leave too many distinct roots for the remaining degree.

Consequently $F$ is strictly positive on the interval. For a polynomial split over the reals, [ThreePoint](CubeCrossing/ThreePoint.lean) proves $F(0)^2 F(3)\le F(1)^3$ by multiplying the inequalities for linear factors. Since $F(0)=1$, this is impossible. This proof avoids the second-derivative estimate in the manuscript.

## Root count, ordering and limits

[Grid](CubeCrossing/Grid.lean) extracts distinct roots from open sign brackets using the intermediate value theorem. A negative witness gives two additional distinct roots. In the other case [Roots](CubeCrossing/Roots.lean) supplies the complex conjugate pair and proves equality of the full root multiset.

[Crossing](CubeCrossing/Crossing.lean) finds the first successful ranks, bounds each one using its predecessor and orders the two. [Hulls](CubeCrossing/Hulls.lean) converts these bounds into

$$
1-\varepsilon+\frac{n+1}{S}<\frac{K_1}{S}\le1+\varepsilon+\frac{n+2}{S},
$$

$$
2-4\varepsilon+\frac{n+1}{S}<\frac{K_2}{S}\le2+2\varepsilon+\frac{n+2}{S}.
$$

[Limits](CubeCrossing/Limits.lean) applies a squeeze argument when these inequalities hold eventually and $\varepsilon\to0$. The proof supplies no rate for the probability of the initial coverage event.

## Questions for a reviewer

- Are the grid brackets and single-hull inequalities in the manuscript strong enough to supply `Structural` for every covered set in the stated range?
- Does the mesh definition model the intended ambient lattice even at the boundary? Check the shift between the number of interior choices and the dilation.
- Do the conclusions in `Crossings` and `OnePair` capture strictness, multiplicities, boundary ranks and quantifiers correctly?
- Which remaining inputs can be discharged without introducing any new hypotheses? The two explicit binomial sums are a self-contained next target.
