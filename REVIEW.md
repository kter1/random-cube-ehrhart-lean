# Reading the proof

Start with [Signs](CubeCrossing/Signs.lean) for the unconditional Part C result and [Effective](CubeCrossing/Effective.lean) for the application. The two crossing statements share the same conclusion. `crossing_from_structural` applies directly to the older [Structural](CubeCrossing/Theorem.lean) interface. `crossing_from_deficits` constructs its grid from the error estimates.

## Eulerian sign lemma

1. [Descent](CubeCrossing/Descent.lean) defines $A_0=1$ and $A_{n+1}=(1+nX)A_n+X(1-X)A'_n$. It proves positive coefficients through degree $n-1$, exact degree, reciprocity and the generating series for $|z|<1$. This identifies the family analytically. No enumeration of permutations is needed in the proof. [Representation](CubeCrossing/Representation.lean) separates the two series identities from the analytic estimates. [Signs](CubeCrossing/Signs.lean) supplies both sets of identities for the actual polynomials.
2. [Angles](CubeCrossing/Angles.lean) proves the order and reflection of the cotangent nodes. On $2j\le n+1$ and $9j^2\le n$, [Ends](CubeCrossing/Ends.lean) bounds each tail of $m^n e^{-mx_j}$ by one eighth of the $j$th term. This gives a signed ratio of at least $3/5$.
3. Elsewhere on this half of the grid, $x_j^2+\pi^2<(n+1)\pi^2$. [QExpansion](CubeCrossing/QExpansion.lean) specializes Mathlib's `EisensteinSeries.qExpansion_identity` at $t/2+ix/(2\pi)$ for $t=0,1$ and $x>0$. [Phase](CubeCrossing/Phase.lean) evaluates the nearest odd pair. Writing $N=n+1$ and $r=\sqrt{x^2+\pi^2}$, [PoleBounds](CubeCrossing/PoleBounds.lean) limits the remaining odd contribution in real part to $r^{-N}$ and the full even real part to $3x^{-N}$. A telescoping comparison proves both bounds.
4. [Central](CubeCrossing/Central.lean) needs only $7/(4r^N)$ from the leading pair, which gives $2/r^N$ at a node after adjusting the sign. The slack makes this inequality persist on a neighborhood of the midpoint. The proof takes the right limit of the polynomial ratio at zero, so it never applies the Fourier expansion at a pole. [Hyperbolic](CubeCrossing/Hyperbolic.lean) gives the two bounds for the base using differentiation. Reciprocity then handles the other half of the grid.
5. [Coefficients](CubeCrossing/Coefficients.lean) proves an evaluation error estimate with a separate version for an exceptional linear coefficient. [Transfer](CubeCrossing/Transfer.lean) orders the adjacent brackets. [Perturbation](CubeCrossing/Perturbation.lean) proves the sufficient relative radius and yields simple negative roots for the Eulerian polynomials themselves. The asymptotically optimal perturbation radius in Theorem C is outside this development.

## From coefficient errors to the hull grid

[HullGrid](CubeCrossing/HullGrid.lean) takes two quantitative inputs from Part A. At $|x_j|\le R$ it uses the evaluation error implied by (6) and nonnegative deficits, including the reversed polynomial for negative $x_j$. At $|x_j|>R$ it uses the coefficient estimate (7) with a reduced decay rate. It takes no signs of hull evaluations as inputs.

[Effective](CubeCrossing/Effective.lean) bounds the absolute linear deficit by $2^n$ using the exact first coefficient and a binary encoding of the vertices. [Quadratic](CubeCrossing/Quadratic.lean) gives $A_n(z)\ge3^n z^2/2$ for positive $z$ and $n\ge512$. At index three and later, [Linear](CubeCrossing/Linear.lean) bounds the relative cost of the linear deficit by $0.99^n$. [Clearance](CubeCrossing/Clearance.lean) shows that both error bounds fit strictly inside the respective margins under the displayed window conditions in the [README](README.md). This supplies the $n-3$ brackets, the positive evaluation at $-z_3$ and, with [Endpoints](CubeCrossing/Endpoints.lean), the separation $-z_3<-3/S$.

## From vertices to coefficient increments

1. [Cube](CubeCrossing/Cube.lean) and [Coverage](CubeCrossing/Coverage.lean) define a face center as a point on the halves mesh, with dimension equal to its number of non-endpoint coordinates. Freezing one coordinate and averaging proves coverage in all higher dimensions. [Thirds](CubeCrossing/Thirds.lean) represents a thirds point with $j$ free coordinates and $2j\ge3k$ as the average of three covered centers.
2. [Incident](CubeCrossing/Incident.lean) shows that every endpoint coordinate of a newly acquired point agrees with the inserted vertex. [Counting](CubeCrossing/Counting.lean) bounds the number of such points with fewer than $d$ free coordinates by $B(n,r,d)=\sum_{j<d}\binom nj r^j$, where $r$ counts the choices strictly between 0 and 1.
3. [Vertices](CubeCrossing/Vertices.lean) proves that the integral points in a binary hull are exactly the selected vertices. [Numerator](CubeCrossing/Numerator.lean) uses $L(0)=1$ and the mesh counts to compute the low coefficients by finite convolution. The [mesh bounds](CubeCrossing/Meshes.lean) give $B_2=B(n,1,k)$ and $B_3=B(n,2,\lceil3k/2\rceil)$ as upper bounds for the respective count increments.
4. With $N=n+1$, [Increment](CubeCrossing/Increment.lean) uses $B_2+N\le S/10$ and $B_3+NB_2+\binom N2\le S^2/36$. Write $F(u)=P(-u/S)=1-au+bu^2+R(u)$ and $T(u)=R(u)/u$ for $0<u\le3$. The individual bound $|T(u)+h_3u^2/S^3|\le1/(8S)$ controls the terms after the cubic. Lean derives $\Delta a=1/S$, $|\Delta b|\le1/(10S)$ and $|\Delta T|\le1/(2S)$.

[Budgets](CubeCrossing/Budgets.lean) multiplies each term by $3^{-j}3^j$ and bounds $3^j$ by $3^d$. The binomial theorem gives $B(n,r,d)\le3^d(1+r/3)^n$. For the two cutoffs this yields $B_2\le(128/75)^n$ and $B_3\le(5/2)^n$ for $n\ge150$. For $n\ge512$, the inequality $(99/100)^n\le1/108$ leaves room for the extra terms in both budgets. [Endpoints](CubeCrossing/Endpoints.lean) separately proves the upper endpoint inequality at 512 and the lower endpoint inequality at 4096.

## Two changes from the paper's crossing proof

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

- Do the estimates (6) and (7), with reversal, supply `Deficits` uniformly over the covered hulls? Check the reduced exponent and the dependence of the central width on dimension.
- Does the mesh definition model the intended ambient lattice even at the boundary? Check the shift between the number of interior choices and the dilation.
- Do the conclusions in `Crossings` and `OnePair` capture strictness, multiplicities, boundary ranks and quantifiers correctly?
- Can the coverage argument alone supply the monicity, degree and error fields of `SingleHull`? The coefficient comparisons at indices at least two also require a quantitative margin.
