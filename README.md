# One crossing for cube-hull Ehrhart numerators

**Lean 4.31.0 · v1.0.0 · kter1**

[Theorem](CubeCrossing/Probabilistic.lean) · [Manuscript statement](review/Manuscript.lean) · [Positive coefficients](review/Positive.lean) · [Preprints](https://github.com/kter1/random-cube-ehrhart/releases/tag/v0.2.0) · [Proof guide](REVIEW.md) · [Citation](CITATION.cff)

Reveal the vertices of the unit cube in a uniformly random order. How many vertices does it take for the Ehrhart numerator of their convex hull to have only simple negative roots?

With probability tending to one, strict log-concavity begins near $3^{n/2}$ vertices and all roots become simple and negative near $2\cdot 3^{n/2}$ vertices. **Each transition happens exactly once** over the observed ranks. Both properties persist through the full cube.

## Main theorem

Let $P_m$ be the convex hull of the first $m$ vertices of $\{0,1\}^n$. For a full-dimensional hull its Ehrhart numerator $H_m$ records the lattice counts of all dilations through

$$
H_m(t)=(1-t)^{n+1}\sum_{r\ge 0}\lvert rP_m\cap\mathbb Z^n\rvert\,t^r.
$$

Set $S=3^{n/2}$, $k=\lfloor 11n/50\rfloor$ and $m_0=n^3 2^{n-k}$. Observation starts at $m_0$, and [firstRank_small](CubeCrossing/Endpoints.lean) proves $m_0/S\to0$. The theorem makes no assertion about earlier ranks.

With probability tending to one there are unique ranks $m_0<K_1<K_2\le 2^n$ for which the table holds **simultaneously for every observed rank** in the same ordering. Throughout this interval, $P_m$ is full dimensional and $H_m$ is monic of degree $n-1$ with strictly positive coefficients.

| Rank | Strictly log-concave coefficients | Zeros of $H_m$ |
| --- | --- | --- |
| $m_0\le m<K_1$ | No | $n-3$ simple negative zeros and one nonreal conjugate pair |
| $K_1\le m<K_2$ | Yes | $n-3$ simple negative zeros and one nonreal conjugate pair |
| $K_2\le m\le 2^n$ | Yes | $n-1$ simple negative zeros |

Strict log-concavity means $h_i^2>h_{i-1}h_{i+1}$ at every interior index of $H_m(t)=\sum_i h_i t^i$. The [last step](CubeCrossing/Crossing.lean) compares the root multisets immediately before and after one insertion at $K_2$.

[PositiveEvent](review/Positive.lean) expresses the table and coefficient conditions using integer lattice points and complex root multisets. For $n\ge 10^6$, [positive_fraction_bound](review/Positive.lean) gives the explicit guarantee

$$
\frac{\lvert\{\text{orderings satisfying the event}\}\rvert}{(2^n)!}
\ge 1-\exp(-n^3/4).
$$

The [library theorem](CubeCrossing/Probabilistic.lean) proves uniqueness and [quantitative bounds](CubeCrossing/Hulls.lean) on the crossing ranks. Both proofs start from the same initial coverage event. In particular, [rank_concentration](CubeCrossing/Probabilistic.lean) gives joint convergence in probability of $(K_1/S,K_2/S)$ to $(1,2)$. On the library success event the finite bounds are

$$
1-\frac1n+\frac{n+1}S<\frac{K_1}S\le1+\frac1n+\frac{n+2}S,
\qquad
2-\frac4n+\frac{n+1}S<\frac{K_2}S\le2+\frac2n+\frac{n+2}S.
$$

## Check the proofs

With Elan, Git and Python 3.10 or later, run these commands from the repository root. The first run needs network access for the pinned toolchain, packages and Mathlib cache. The two verification commands run sequentially.

~~~sh
export LEAN_NUM_THREADS=1
lake exe cache get
python3 -I -B verify.py
lake env python3 -I -B review/check_review.py
~~~

| Check | Expected result |
| --- | --- |
| [Library](verify.py) | 80 modules replayed, 156 selected declarations checked, five deliberately false statements rejected |
| [Manuscript comparison](review/check_review.py) | Seven modules replayed, 23 theorem reports checked, the factorial denominator and limit verified |

Both verifiers allow only `propext`, `Classical.choice` and `Quot.sound` in the axiom reports. LeanChecker replays project declarations against the imported environment. Mathlib is pinned to `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f` in the [dependency manifest](lake-manifest.json). The [GitHub workflow](.github/workflows/verify.yml) runs both verifiers.

## What the formalization covers

This AI-assisted project formalizes [Proposed Theorem 1](https://github.com/kter1/random-cube-ehrhart/blob/55f7e503560ac1319d39ae467e606b40a403fc0c/paper/fixed-size.tex#L51-L62) on the first page of the [supplement (PDF)](https://github.com/kter1/random-cube-ehrhart/blob/55f7e503560ac1319d39ae467e606b40a403fc0c/paper/fixed-size.pdf). The [rank concentration theorem](CubeCrossing/Probabilistic.lean#L69-L82) proves the joint limit $(1,2)$ derived in the supplement's [localization argument](https://github.com/kter1/random-cube-ehrhart/blob/55f7e503560ac1319d39ae467e606b40a403fc0c/paper/fixed-size.tex#L173-L174).

For the [main paper (PDF)](https://github.com/kter1/random-cube-ehrhart/blob/55f7e503560ac1319d39ae467e606b40a403fc0c/paper/random-cube-ehrhart.pdf), Lean proves the [coefficient bounds in Part A](https://github.com/kter1/random-cube-ehrhart/blob/55f7e503560ac1319d39ae467e606b40a403fc0c/paper/random-cube-ehrhart.tex#L137-L152) and the [Eulerian sign estimates in Part C](https://github.com/kter1/random-cube-ehrhart/blob/55f7e503560ac1319d39ae467e606b40a403fc0c/paper/random-cube-ehrhart.tex#L349-L371). The [citation file](CITATION.cff) records the exact [v0.2.0 revision](https://github.com/kter1/random-cube-ehrhart/commit/55f7e503560ac1319d39ae467e606b40a403fc0c) of both preprints.

The ordering theorem concerns uniform random permutations. For independent inclusion this library proves simultaneous face-center coverage. The full fixed-parameter table, Gaussian windows, joint correlations, sharp radius in Theorem C and finite example in Part D remain outside the formalization.

For independent review, start with [PaperEvent and translation](review/Manuscript.lean), then check [PositiveEvent](review/Positive.lean). The [proof guide](REVIEW.md) follows the arguments back to the definitions. Reports on the mathematics, earlier work and reproducibility are welcome through the [review template](.github/ISSUE_TEMPLATE/review.md).

## Related work

[Füredi, Theorem 1.2](https://www.renyi.hu/~furedi/PUBS3/furedi_054_random_in_d_cube.pdf#page=2) and [Gillmann, §3.1.2](https://d-nb.info/983177910/34#page=54) study when a random hull contains the center of a cube. The [coverage argument](CubeCrossing/RandomCoverage.lean) here controls the centers of all faces of a prescribed dimension simultaneously. Once the hull contains these centers at the starting rank, every later hull contains them too.

The cotangent grid and estimates for the odd poles have close precedents in [Bhattacharjee, §8](https://doi.org/10.5281/zenodo.24169702) and [Schubr, Lemmas 3–6](https://doi.org/10.5281/zenodo.25508481). The [sign estimates](CubeCrossing/Signs.lean) here also control the denominator $A_n(z_j)$, giving bounds on $|A_n(-z_j)|/A_n(z_j)$ that can be compared with relative coefficient errors.

Both preprints await independent peer review. Mathematical priority remains open.

## How the proof works

The limit theorem is unconditional. [chance](CubeCrossing/Uniform.lean) is the number of successful orderings divided by the total number of orderings. [prefix_growth](CubeCrossing/Orderings.lean) derives [Growth](CubeCrossing/Hulls.lean) from coverage at the first observed rank. [covered_single_hull](CubeCrossing/CoveredCrossing.lean) proves the coefficient bounds, tail estimates and higher log-concavity comparisons that the earlier [conditional results](CubeCrossing/Effective.lean) required. The root brackets follow from the grid estimates.

The [numerator](CubeCrossing/Numerator.lean) is defined by binomial convolution through degree $n$. [covered_series](CubeCrossing/Deficit.lean) proves its generating identity for the entire counting sequence at every real $0<z<1$. [Growth.prefix_series](CubeCrossing/CoveredCrossing.lean) also proves that every observed hull has the cube center in its interior.

### Probability of simultaneous coverage

For any face dimension $k$, [prefix_failure and independent_failure](CubeCrossing/RandomCoverage.lean) prove

$$
\Pr(\text{some }k\text{-face center is missing from the hull})
\le 3^n (2^k)^{k+1}\exp\!\left(-\frac{\mu 2^k}{2\cdot 2^n}\right).
$$

Here $\mu=m$ for the first $0\le m\le 2^n$ positions of a uniform ordering, or $\mu=p\,2^n$ for independent inclusion with probability $0\le p\le1$. The [witness count](CubeCrossing/FaceCandidates.lean) improves the manuscript's prefactor by allowing repeated vertices and handling an empty face with the same list.

For $n\ge4096$, [sustained_coverage](CubeCrossing/RandomCoverage.lean) gives the following guarantee for a uniform ordering. With probability at least $1-\exp(-n^3/4)$, every prefix from $m_0$ onward covers all face centers of dimension at least $\lfloor11n/50\rfloor$. One initial coverage event suffices for [covered_crossing](CubeCrossing/CoveredCrossing.lean).

### From a covered hull to (5)–(7)

[covered_deficits](CubeCrossing/Deficit.lean) applies to **any** binary hull with all $k$-face centers covered, $0\le k\le0.22n$ and $n\ge10^6$. It has no sample-size or insertion-order assumption. [Centers.covered](CubeCrossing/Coverage.lean) extends coverage at exactly dimension $k$ to all larger dimensions.

Let $H$ be the numerator and $A_n$ the Eulerian polynomial. Write $e_i=[t^i]A_n$, $h_i=[t^i]H$, $D=A_n-H$ and $D^\vee(z)=z^{n-1}D(1/z)$. The exponent $n-1$ comes from the degree of $H$. Since $D_0=0$, the [reversed deficit has degree at most $n-2$](review/Stress.lean) for $n\ge2$ under the degree hypothesis on $H$. Lean proves monicity and degree $n-1$ for $H$, coefficientwise nonnegativity of $D$, and the following estimates.

| Part A | Range | Bound |
| --- | --- | --- |
| (5) | $0<z\le1$ | $\max(D(z)-D_1z,D^\vee(z))\le0.98^n A_n(z)$ |
| (6) | $1/n\le z\le1$ | $\max(D(z),D^\vee(z))\le0.62^n A_n(z)$ |
| (7) | $2\le i<n$ | $0\le1-h_i/e_i\le n\,0.98^n$ |

The [proof](CubeCrossing/LossBounds.lean) extends (6) down to $z=e^{-n/4000}$. This permits the wider central grid $|x|\le n/4000$ at the finite cutoff. The [half-open partition](CubeCrossing/Divide.lean) gives a [direct proof for cube hulls](COVERAGE.md). Its reverse injection suffices for the inequalities. The full reversed series equality in (3) is outside the proof.

### Eulerian sign estimates and insertion bounds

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

### A concrete test

For $P_m(X)=X^3+100X^2+(m-5)X+1$ and $6\le m\le31$, [`demo_crossings`](CubeCrossing/Example.lean) proves the abstract theorem applies with $S=10$ and $\varepsilon=1/100$. The exact ranks are 16 and 25. At 15 the first coefficient comparison is an equality, so strict log-concavity fails. This is a polynomial example. No cube-hull realization is asserted.

## License

The original contents of this repository are licensed under the [Apache License, Version 2.0](LICENSE). This includes v1.0.0 at commit `b0d2c9497702bcbe2411b1fb83477dee657781a7`.

Third-party dependencies retain their own licenses. The two separately distributed manuscripts are outside this grant.
