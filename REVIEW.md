# Reading the proof

Start with [Probabilistic](CubeCrossing/Probabilistic.lean). Its central statement is

~~~lean
theorem probabilistic_one_crossing :
    Tendsto (fun n => chance (@Success n)) atTop (𝓝 1)
~~~

## What is random?

[Orderings](CubeCrossing/Orderings.lean) identifies an outcome with a bijection from the $2^n$ positions to the binary vertices. [Uniform](CubeCrossing/Uniform.lean) divides the number of outcomes satisfying a predicate by the size of this finite space. Positions start at zero, so the prefix of length $m$ uses exactly the indices $i<m$.

The event named **Success** quantifies over all observed ranks of that one ordering. At each rank, **EhrhartPrefix** supplies interior membership of the cube center, degree $n-1$ and the series identity for $0<z<1$. A unique pair of ranks satisfies [Crossings](CubeCrossing/Crossing.lean) and [RankLocation](CubeCrossing/Hulls.lean). Uniqueness already holds for the crossing predicates alone. Before the second crossing, [OnePair](CubeCrossing/Roots.lean) gives the full complex root multiset. Its negative real subset has cardinality $n-3$ because adding two gives the degree. The last step follows by evaluating at $K_2-1$ and $K_2$.

## Compare the statement with the supplement

Open the [v0.2.0 supplement (PDF)](https://github.com/kter1/random-cube-ehrhart/blob/55f7e503560ac1319d39ae467e606b40a403fc0c/paper/fixed-size.pdf) at page 1. For a line-by-line comparison, the links below point to the exact [paper revision](https://github.com/kter1/random-cube-ehrhart/commit/55f7e503560ac1319d39ae467e606b40a403fc0c) used for the review.

| Paper passage | Lean counterpart |
| --- | --- |
| [Proposed Theorem 1](https://github.com/kter1/random-cube-ehrhart/blob/55f7e503560ac1319d39ae467e606b40a403fc0c/paper/fixed-size.tex#L51-L62) | [PaperEvent](review/Manuscript.lean#L15-L40) and [the probability bound and limit](review/Manuscript.lean#L72-L88) |
| [Monicity and positive coefficients](https://github.com/kter1/random-cube-ehrhart/blob/55f7e503560ac1319d39ae467e606b40a403fc0c/paper/fixed-size.tex#L132-L138) | [PositiveEvent](review/Positive.lean#L17-L21) and [its limiting probability](review/Positive.lean#L67-L74) |
| [Locations of the two crossings](https://github.com/kter1/random-cube-ehrhart/blob/55f7e503560ac1319d39ae467e606b40a403fc0c/paper/fixed-size.tex#L173-L174) | [rank_concentration](CubeCrossing/Probabilistic.lean#L69-L82) |

The supplement also proposes [Gaussian limits and correlations](https://github.com/kter1/random-cube-ehrhart/blob/55f7e503560ac1319d39ae467e606b40a403fc0c/paper/fixed-size.tex#L64-L78). These claims remain outside the Lean formalization.

The seven Lean modules in [review](review/) are separate from the library import graph. Run the [review checker](review/check_review.py) after the main verifier.

1. [SampleCheck](review/SampleCheck.lean) writes the floor and ceiling as in the paper, identifies the prefix hull directly from the ordering and verifies that the sample space has $(2^n)!$ outcomes.
2. [Lattice](review/Lattice.lean) proves a bijection with integer vectors in each positive dilation and treats dilation zero separately. [SeriesCheck](review/SeriesCheck.lean) recovers the coefficient identity for every index from the analytic series.
3. [RootCheck](review/RootCheck.lean) checks the two full complex root multisets. [Stress](review/Stress.lean) shows why the fixed degree matters, tests the ranks immediately before and at both crossings, and proves the bound on the degree of the reversed deficit.
4. [Manuscript](review/Manuscript.lean) states the crossing claim as `Referee.PaperEvent`. For $n\ge3$, `Referee.translation` proves that the library's success event implies this event. That direction transfers the probability lower bound. The library also specifies quantitative rank locations.
5. [Positive](review/Positive.lean) uses initial coverage to prove the crossing event and the two extra coefficient properties together. At each observed rank the crossing event supplies a numerator. The second clause applies to every polynomial satisfying the same count identity, including that witness. The identity also makes the witness unique. The proof transfers the initial coverage bound directly to this joint event. The denominator in `positiveFraction` counts all $(2^n)!$ orderings.

The original checks were developed during an AI-assisted review of v0.4.0. The series check adapts private lemmas from [Identify](CubeCrossing/Identify.lean). The comparison tests the meaning of the conclusion and uses the library to prove it.

## Why a union bound is enough

1. [Faces](CubeCrossing/Faces.lean) encodes each center with three symbols per coordinate. [FaceMap](CubeCrossing/FaceMap.lean) embeds a $k$-cube by filling the free coordinates of a given face. If the chosen corners of this smaller cube contain its midpoint in their hull, the full sample contains the face center in its hull.
2. For a nonempty sample on that face missing its midpoint $o$, [Projection](CubeCrossing/Projection.lean) minimizes squared distance to $o$. A Carathéodory support of a minimizer has at most $k+1$ vertices. The nearest point $y$ fixed in advance for that support also minimizes over the full face sample, since the support already attains the minimum. Every sampled corner $v$ has $(v-y)\cdot(y-o)\ge0$ by comparing the squared distances along a short segment.
3. [Obstruction](CubeCrossing/Obstruction.lean) enumerates words of length $k+1$ in the $2^k$ corners. Repeating a vertex pads short supports. Each word specifies the corners where the score is negative. The two scores for antipodes sum to $-2\lVert y-o\rVert^2$, so at least half the corners are forbidden if $y\ne o$. When $y=o$, the forbidden set is defined to be the whole face. An empty sample on the face avoids any of these sets, including for $k=0$.
4. [FaceCandidates](CubeCrossing/FaceCandidates.lean) lifts the forbidden sets to the original cube. A missed center implies that the sample avoids at least one of at most $3^n(2^k)^{k+1}$ fixed sets. Each contains at least $2^k/2$ vertices. This argument never conditions on a random support.
5. [Avoidance](CubeCrossing/Avoidance.lean) counts permutations by swapping the entry at the next position with any vertex and recording the old entry. Write $N_m$ for the number of orderings that avoid a prescribed set of size $d$ for $m$ positions. The swap is injective with the recorded entry, giving $2^n N_{m+1}\le(2^n-d)N_m$. Iteration gives a miss probability at most $\exp(-md/2^n)$. For independent inclusion, [Independent](CubeCrossing/Independent.lean) factors the sum of product weights to obtain $(1-p)^d$ exactly.
6. [RandomCoverage](CubeCrossing/RandomCoverage.lean) applies the union bound in both models. At the initial rank the negative exponent is $-n^3/2$, and the log of the prefactor is at most $n^2+3n$. [CoverageRate](CubeCrossing/CoverageRate.lean) bounds the total by $\exp(-n^3/4)$ and checks $m_0\le2^n$ when $n\ge4096$. Inclusion preserves coverage, so there is no additional factor from later ranks.

## From coverage to the deterministic theorem

[covered_crossing](CubeCrossing/CoveredCrossing.lean) takes the dimension bound and [Growth](CubeCrossing/Hulls.lean). [DeficitBounds](CubeCrossing/Deficit.lean) states (5)–(7) for any covered binary hull, independently of the growth process. The [proof of the deficit estimates](COVERAGE.md) explains the alternative to invoking Ehrhart reciprocity and coefficient monotonicity.

1. [Divide](CubeCrossing/Divide.lean), [Atoms](CubeCrossing/Atoms.lean) and [Identify](CubeCrossing/Identify.lean) express the missing numerator as a sum of monomials. Reversing the degrees gives an injection at dilation $m+2$.
2. [LossBounds](CubeCrossing/LossBounds.lean) and [Extract](CubeCrossing/Extract.lean) turn the two mesh counts into relative coefficient errors and evaluation errors. The linear coefficient has a separate bound.
3. [Signs](CubeCrossing/Signs.lean) proves both Part C inequalities for the Eulerian polynomial. [HullGrid](CubeCrossing/HullGrid.lean) transfers these signs from index three on.
4. [Shape](CubeCrossing/Shape.lean) and [TailEstimates](CubeCrossing/TailEstimates.lean) discharge the remaining inputs of [Effective](CubeCrossing/Effective.lean). The one-insertion comparison then gives both permanent transitions.

## Eulerian sign lemma

1. [Descent](CubeCrossing/Descent.lean) defines $A_0=1$ and $A_{n+1}=(1+nX)A_n+X(1-X)A'_n$. It proves positive coefficients through degree $n-1$, exact degree, reciprocity and the generating series for $|z|<1$. This identifies the family analytically. No enumeration of permutations is needed in the proof. [Representation](CubeCrossing/Representation.lean) separates the two series identities from the analytic estimates. [Signs](CubeCrossing/Signs.lean) supplies both sets of identities for the actual polynomials.
2. [Angles](CubeCrossing/Angles.lean) proves the order and reflection of the cotangent nodes. On $2j\le n+1$ and $9j^2\le n$, [Ends](CubeCrossing/Ends.lean) bounds each tail of $m^n e^{-mx_j}$ by one eighth of the $j$th term. This gives a signed ratio of at least $3/5$.
3. Elsewhere on this half of the grid, $x_j^2+\pi^2<(n+1)\pi^2$. [QExpansion](CubeCrossing/QExpansion.lean) specializes Mathlib's `EisensteinSeries.qExpansion_identity` at $t/2+ix/(2\pi)$ for $t=0,1$ and $x>0$. [Phase](CubeCrossing/Phase.lean) evaluates the nearest odd pair. Writing $N=n+1$ and $r=\sqrt{x^2+\pi^2}$, [PoleBounds](CubeCrossing/PoleBounds.lean) limits the remaining odd contribution in real part to $r^{-N}$ and the full even real part to $3x^{-N}$. A telescoping comparison proves both bounds.
4. [Central](CubeCrossing/Central.lean) needs only $7/(4r^N)$ from the leading pair, which gives $2/r^N$ at a node after adjusting the sign. The slack makes this inequality persist on a neighborhood of the midpoint. The proof takes the right limit of the polynomial ratio at zero, so it never applies the Fourier expansion at a pole. [Hyperbolic](CubeCrossing/Hyperbolic.lean) gives the two bounds for the base using differentiation. Reciprocity then handles the other half of the grid.
5. [Coefficients](CubeCrossing/Coefficients.lean) proves an evaluation error estimate with a separate version for an exceptional linear coefficient. [Transfer](CubeCrossing/Transfer.lean) orders the adjacent brackets. [Perturbation](CubeCrossing/Perturbation.lean) proves the sufficient relative radius and yields simple negative roots for the Eulerian polynomials themselves. The asymptotically optimal perturbation radius in Theorem C is outside this development.

## From coefficient errors to the hull grid

[HullGrid](CubeCrossing/HullGrid.lean) takes two quantitative inputs from Part A. At $|x_j|\le R$ it uses the evaluation error implied by (6) and nonnegative deficits, including the reversed polynomial for negative $x_j$. At $|x_j|>R$ it uses the coefficient estimate (7) with a reduced decay rate. It takes no signs of hull evaluations as inputs.

[Effective](CubeCrossing/Effective.lean) bounds the absolute linear deficit by $2^n$ using the exact first coefficient and a binary encoding of the vertices. [Quadratic](CubeCrossing/Quadratic.lean) gives $A_n(z)\ge3^n z^2/2$ for positive $z$ and $n\ge512$. At index three and later, [Linear](CubeCrossing/Linear.lean) bounds the relative cost of the linear deficit by $0.99^n$. [Clearance](CubeCrossing/Clearance.lean) shows that both error bounds fit strictly inside the respective margins with $\gamma=1/100$ and $R=n/4000$. [covered_window](CubeCrossing/CoveredCrossing.lean) verifies $6\le\gamma n$ and $2\pi^2\le\gamma R^2$ at the stated cutoff. This supplies the $n-3$ brackets, the positive evaluation at $-z_3$ and, with [Endpoints](CubeCrossing/Endpoints.lean), the separation $-z_3<-3/S$.

## From vertices to coefficient increments

1. [Cube](CubeCrossing/Cube.lean) and [Coverage](CubeCrossing/Coverage.lean) define a face center as a point on the halves mesh, with dimension equal to its number of non-endpoint coordinates. Freezing one coordinate and averaging proves coverage in all higher dimensions. [Thirds](CubeCrossing/Thirds.lean) represents a thirds point with $j$ free coordinates and $2j\ge3k$ as the average of three covered centers.
2. [Incident](CubeCrossing/Incident.lean) shows that every endpoint coordinate of a newly acquired point agrees with the inserted vertex. [Counting](CubeCrossing/Counting.lean) bounds the number of such points with fewer than $d$ free coordinates by $B(n,r,d)=\sum_{j<d}\binom nj r^j$, where $r$ counts the choices strictly between 0 and 1.
3. [Vertices](CubeCrossing/Vertices.lean) proves that the integral points in a binary hull are exactly the selected vertices. [Numerator](CubeCrossing/Numerator.lean) uses $L(0)=1$ and the mesh counts to compute the low coefficients by finite convolution. The [mesh bounds](CubeCrossing/Meshes.lean) give $B_2=B(n,1,k)$ and $B_3=B(n,2,\lceil3k/2\rceil)$ as upper bounds for the respective count increments.
4. With $N=n+1$, [Increment](CubeCrossing/Increment.lean) uses $B_2+N\le S/10$ and $B_3+NB_2+\binom N2\le S^2/36$. Write $F(u)=P(-u/S)=1-au+bu^2+R(u)$ and $T(u)=R(u)/u$ for $0<u\le3$. The individual bound $|T(u)+h_3u^2/S^3|\le1/(8S)$ controls the terms after the cubic. Lean derives $\Delta a=1/S$, $|\Delta b|\le1/(10S)$ and $|\Delta T|\le1/(2S)$.

[Budgets](CubeCrossing/Budgets.lean) multiplies each term by $3^{-j}3^j$ and bounds $3^j$ by $3^d$. The binomial theorem gives $B(n,r,d)\le3^d(1+r/3)^n$. For the two cutoffs this yields $B_2\le(128/75)^n$ and $B_3\le(5/2)^n$ for $n\ge150$. For $n\ge512$, the inequality $(99/100)^n\le1/108$ leaves room for the extra terms in both budgets. [Endpoints](CubeCrossing/Endpoints.lean) separately proves the upper endpoint inequality at 512 and the lower endpoint inequality at 4096.

## Two changes from the paper's crossing proof

**Keep the witness.** [Comparisons](CubeCrossing/Comparisons.lean) proves $F_{m+1}(u)\le F_m(u)-u/(5S)$ for each admissible $u$. A negative witness persists. This is the sign test in §2b without the need to formalize a moving minimum. The first coefficient comparison $b<a^2$ also persists once attained. At indices at least two, [Shape](CubeCrossing/Shape.lean) supplies the strict comparisons.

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

[Limits](CubeCrossing/Limits.lean) applies a squeeze argument when these inequalities hold eventually and $\varepsilon\to0$. [covered_rank_limits](CubeCrossing/CoveredCrossing.lean) applies it with $\varepsilon=1/n$ and only eventual growth and coverage. For each fixed tolerance, `location_close` supplies a common dimension threshold for every admissible pair. [rank_concentration](CubeCrossing/Probabilistic.lean) therefore bounds both deviations on the success event without assigning ranks to orderings where a crossing fails.

## Questions for a reviewer

- Does the boundary convention in [Divide](CubeCrossing/Divide.lean) correctly separate the selected cone from the missing points? Trace a zero barycentric coordinate through both signs of the generic shift.
- Does the mesh definition model the intended ambient lattice even at the boundary? Check the shift between the number of interior choices and the dilation.
- Do the conclusions in `Crossings` and `OnePair` capture strictness, multiplicities, boundary ranks and quantifiers correctly?
- Can the forbidden sets be fixed before sampling, including the cases of an empty face and a word whose hull contains the center?
- Does the swapping map count the correct prefix length when the swapped vertex is already among the first $m$ entries?
- Are the full-dimensionality, root and threshold assertions all inside a single event under the uniform ordering law?
