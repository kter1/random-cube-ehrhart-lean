# One crossing for cube-hull Ehrhart numerators

**kter1 · Lean 4.31.0 · v0.4.2 · Probabilistic one-crossing theorem**

[Main theorem](CubeCrossing/Probabilistic.lean) · [Random coverage](CubeCrossing/RandomCoverage.lean) · [Deterministic theorem](CubeCrossing/CoveredCrossing.lean) · [Manuscript statement](review/Manuscript.lean) · [Proof guide](REVIEW.md) · [Verifier](verify.py) · [Citation](CITATION.cff)

Add the vertices of a cube in a uniformly random order. Once the Ehrhart numerator of the growing hull becomes strictly log-concave, can it lose that property at the next step? With high probability, from the starting rank below, the property begins exactly once and persists. The same holds for simple negative roots, at a rank asymptotically twice as large.

This library formalizes Proposed Theorem 1 of *Gaussian windows at fixed size and the growth of random cube hulls*. It includes the coefficient estimates from Part A of *Two transitions for Ehrhart numerators of random 0/1 polytopes*. The reference is the two-paper v0.2.0 snapshot at commit `55f7e503560ac1319d39ae467e606b40a403fc0c`. The formalization is AI-assisted and open for mathematical review.

**New in v0.4.2.** The [strengthened theorem](review/Positive.lean) includes monicity and strict positivity of every coefficient through degree $n-1$ at every observed rank. It uses the same orderings and lattice counts as the [manuscript statement](review/Manuscript.lean). The 80 library modules are unchanged from v0.4.1.

## Main theorem

Choose a uniformly random ordering of all $2^n$ cube vertices. Let $P_m$ be the convex hull of the first $m$ vertices. Set $S=(\sqrt{3})^n$, $k=\lfloor 11n/50\rfloor$ and $m_0=n^3 2^{n-k}$.

[probabilistic_one_crossing](CubeCrossing/Probabilistic.lean) proves that the probability of the following **single event** tends to one. For $n\ge10^6$, [one_crossing_probability](CubeCrossing/Probabilistic.lean) gives the explicit lower bound $1-\exp(-n^3/4)$.

There are unique ranks $m_0<K_1<K_2\le2^n$. Simultaneously for every $m_0\le m\le2^n$, the hull $P_m$ is full dimensional, its Ehrhart numerator has degree $n-1$, and

- the Ehrhart numerator is strictly log-concave exactly when $m\ge K_1$,
- its roots are all simple and negative exactly when $m\ge K_2$,
- before $K_2$ there are $n-3$ distinct negative roots and exactly one nonreal conjugate pair, all simple.

[PositiveEvent](review/Positive.lean) combines the manuscript's crossing event with the additional requirement that every numerator in the observed interval be monic and have positive coefficients. [positive_fraction_bound and positive_fraction_limit](review/Positive.lean) prove that the fraction of all $(2^n)!$ orderings satisfying this stronger event is at least $1-\exp(-n^3/4)$ for $n\ge10^6$ and tends to one.

[Crossings.unique and Crossings.last_step](CubeCrossing/Crossing.lean) give uniqueness and the exact change at $K_2$. [RankLocation](CubeCrossing/Hulls.lean) gives the finite bounds

$$
1-\frac1n+\frac{n+1}S<\frac{K_1}S\le1+\frac1n+\frac{n+2}S,
\qquad
2-\frac4n+\frac{n+1}S<\frac{K_2}S\le2+\frac2n+\frac{n+2}S.
$$

[rank_concentration](CubeCrossing/Probabilistic.lean) proves that, for every $\delta>0$, both ratios are within $\delta$ of 1 and 2 respectively with probability tending to one. [firstRank_small](CubeCrossing/Endpoints.lean) proves $m_0/S\to0$. The cutoff is sufficient. There is no assertion about earlier prefixes.

## Probability of simultaneous coverage

For any face dimension $k$, [prefix_failure and independent_failure](CubeCrossing/RandomCoverage.lean) prove

$$
\Pr(\text{some }k\text{-face center is missing from the hull})
\le 3^n (2^k)^{k+1}\exp\!\left(-\frac{\mu 2^k}{2\cdot 2^n}\right).
$$

Here $\mu=m$ for the first $0\le m\le 2^n$ positions of a uniform ordering, or $\mu=p\,2^n$ for independent inclusion with probability $0\le p\le1$. The [witness count](CubeCrossing/FaceCandidates.lean) improves the manuscript's prefactor by allowing repeated vertices and handling an empty face with the same list.

For $n\ge4096$, [sustained_coverage](CubeCrossing/RandomCoverage.lean) gives the following guarantee for a uniform ordering. With probability at least $1-\exp(-n^3/4)$, every prefix from $m_0$ onward covers all face centers of dimension at least $\lfloor11n/50\rfloor$. One initial coverage event suffices for [covered_crossing](CubeCrossing/CoveredCrossing.lean).

## From a covered hull to (5)–(7)

[covered_deficits](CubeCrossing/Deficit.lean) applies to **any** binary hull with all $k$-face centers covered, $0\le k\le0.22n$ and $n\ge10^6$. It has no sample-size or insertion-order assumption. [Centers.covered](CubeCrossing/Coverage.lean) extends coverage at exactly dimension $k$ to all larger dimensions.

Let $H$ be the numerator and $A_n$ the Eulerian polynomial. Write $e_i=[t^i]A_n$, $h_i=[t^i]H$, $D=A_n-H$ and $D^\vee(z)=z^{n-1}D(1/z)$. The exponent $n-1$ comes from the degree of $H$. Since $D_0=0$, the [reversed deficit has degree at most $n-2$](review/Stress.lean) for $n\ge2$ under the degree hypothesis on $H$. Lean proves monicity and degree $n-1$ for $H$, coefficientwise nonnegativity of $D$, and the following estimates.

| Part A | Range | Bound |
| --- | --- | --- |
| (5) | $0<z\le1$ | $\max(D(z)-D_1z,D^\vee(z))\le0.98^n A_n(z)$ |
| (6) | $1/n\le z\le1$ | $\max(D(z),D^\vee(z))\le0.62^n A_n(z)$ |
| (7) | $2\le i<n$ | $0\le1-h_i/e_i\le n\,0.98^n$ |

The [proof](CubeCrossing/LossBounds.lean) extends (6) down to $z=e^{-n/4000}$. This permits the wider central grid $|x|\le n/4000$ at the finite cutoff. The [half-open partition](CubeCrossing/Divide.lean) gives a [direct proof for cube hulls](COVERAGE.md). Its reverse injection suffices for the inequalities. The full reversed series equality in (3) is outside the proof.

## Eulerian sign estimates and insertion bounds

For $n\ge3$, let $A_n$ be the [Eulerian polynomial](CubeCrossing/Descent.lean) defined by the ordinary descent recurrence. Set $N=n+1$, $x_j=\pi\cot(\pi j/N)$ and $z_j=e^{-x_j}$. The $z_j$ increase strictly. For $1\le j\le n$, [sign_uniform and sign_local](CubeCrossing/Signs.lean) prove both bounds from Part C.

$$
(-1)^{j-1}\frac{A_n(-z_j)}{A_n(z_j)}
\ge \frac14(2/\pi)^N,
\qquad
(-1)^{j-1}\frac{A_n(-z_j)}{A_n(z_j)}
\ge \frac14 e^{-\pi^2 N/(2x_j^2)}\quad(x_j\ne0).
$$

The first includes $x_j=0$. [Perturbation](CubeCrossing/Perturbation.lean) proves that every real polynomial of degree $n-1$ with all relative coefficient errors strictly below $\frac14(2/\pi)^N$ has $n-1$ distinct negative roots. This includes $A_n$ itself.

For $n\ge512$, [budgets_of_ge](CubeCrossing/Budgets.lean) proves both binomial-sum bounds for the stated cutoff, including the lower-order terms. The [endpoint inequalities](CubeCrossing/Endpoints.lean) all hold for $n\ge4096$. These cutoffs are sufficient for the indicated estimates only.

## Scope and assumptions

The limit theorem is unconditional. [chance](CubeCrossing/Uniform.lean) is the number of successful orderings divided by the total number of orderings. [prefix_growth](CubeCrossing/Orderings.lean) derives [Growth](CubeCrossing/Hulls.lean) from coverage at the first observed rank. [covered_single_hull](CubeCrossing/CoveredCrossing.lean) proves the coefficient bounds, tail estimates and higher log-concavity comparisons that the earlier [conditional results](CubeCrossing/Effective.lean) required. The root brackets follow from the grid estimates.

The [numerator](CubeCrossing/Numerator.lean) is defined by binomial convolution through degree $n$. [covered_series](CubeCrossing/Deficit.lean) proves its generating identity for the entire counting sequence at every real $0<z<1$. [Growth.prefix_series](CubeCrossing/CoveredCrossing.lean) also proves that every observed hull has the cube center in its interior.

The ordering theorem covers Proposed Theorem 1. Independent sampling is treated through face coverage. The full fixed-parameter table in Theorem A, the Gaussian windows and their correlations, the sharp perturbation radius in Theorem C and the finite example in Part D remain outside this formalization. The [translation proof](review/Manuscript.lean) connects two explicit Lean statements. Mathematical review of how they represent the paper and questions of priority remain open.

## Reproduce

With Elan, Git and Python 3.10+ installed, run these commands from the repository root. A fresh installation needs network access to obtain the pinned toolchain, packages and compiled Mathlib cache.

~~~sh
lake exe cache get
python3 -I -B verify.py
lake env python3 -I -B review/check_review.py
~~~

The [library verifier](verify.py) uses only the Python standard library. It builds the library and checks 156 axiom reports against `propext`, `Classical.choice` and `Quot.sound`. Positive controls cover the finite probability bound, limit, budget cutoff and $n=3$ midpoint. Five negative controls require Lean to reject two shifted ranks, a flipped midpoint sign, an attempt to use (7) at the exceptional linear coefficient and the wrong probability limit. Finally it runs `lake env leanchecker -v CubeCrossing`.

The [separate review checker](review/check_review.py) compiles seven modules, checks 23 theorem reports, tests the strengthened fraction and its limit, and replays the review declarations. Both verifiers use Lean's kernel with the imported Mathlib environment. The [GitHub workflow](.github/workflows/verify.yml) runs both commands.

The toolchain and dependency lockfile are committed. Mathlib is pinned to `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`. Local dependency caches, compiled objects and manuscripts are excluded.

## A concrete test

For $P_m(X)=X^3+100X^2+(m-5)X+1$ and $6\le m\le31$, [`demo_crossings`](CubeCrossing/Example.lean) proves the abstract theorem applies with $S=10$ and $\varepsilon=1/100$. The exact ranks are 16 and 25. At 15 the first coefficient comparison is an equality, so strict log-concavity fails. This is a polynomial example. No cube-hull realization is asserted.
