# One crossing for cube-hull Ehrhart numerators

**Lean 4.31.0 · v0.3.0 · Deterministic theorem from face-center coverage**

[Main theorem](CubeCrossing/CoveredCrossing.lean) · [Deficit bounds](CubeCrossing/Deficit.lean) · [Counting argument](COVERAGE.md) · [Conclusions](CubeCrossing/Crossing.lean) · [Proof guide](REVIEW.md) · [Verifier](verify.py)

The library proves the deterministic part of Proposed Theorem 1 in *Gaussian windows at fixed size and the growth of random cube hulls*, including the coefficient estimates from Part A of *Two transitions for Ehrhart numerators of random 0/1 polytopes*. The reference is the two-paper v0.2.0 snapshot at commit `55f7e503560ac1319d39ae467e606b40a403fc0c`. The formalization is AI-assisted and open for mathematical review.

## Main theorem

Put $S=(\sqrt{3})^n$, $k=\lfloor11n/50\rfloor$ and $m_0=n^3 2^{n-k}$. For every $n\ge10^6$, start with $m_0$ binary vertices whose convex hull contains the centers of all $k$-dimensional cube faces. Add one fresh binary vertex at each step through rank $2^n$.

[covered_crossing](CubeCrossing/CoveredCrossing.lean) proves there are two unique ranks $m_0<K_1<K_2\le2^n$. Throughout $m_0\le m\le2^n$,

- the Ehrhart numerator is strictly log-concave exactly when $m\ge K_1$,
- its roots are all simple and negative exactly when $m\ge K_2$,
- before $K_2$ there are $n-3$ distinct negative roots and exactly one nonreal conjugate pair, all simple.

[Crossings.unique and Crossings.last_step](CubeCrossing/Crossing.lean) give uniqueness and the exact change at $K_2$. [RankLocation](CubeCrossing/Hulls.lean) gives the finite bounds

$$
1-\frac1n+\frac{n+1}S<\frac{K_1}S\le1+\frac1n+\frac{n+2}S,
\qquad
2-\frac4n+\frac{n+1}S<\frac{K_2}S\le2+\frac2n+\frac{n+2}S.
$$

For sequences of chains satisfying [Growth](CubeCrossing/Hulls.lean) eventually, `covered_rank_limits` gives the limits 1 and 2. The dimension cutoff is a sufficient bound. The proof makes no assertion about earlier prefixes.

## From a covered hull to (5)–(7)

[covered_deficits](CubeCrossing/Deficit.lean) applies to **any** binary hull with all $k$-face centers covered, $0\le k\le0.22n$ and $n\ge10^6$. It has no sample-size or insertion-order assumption. [Centers.covered](CubeCrossing/Coverage.lean) extends coverage at exactly dimension $k$ to all larger dimensions.

Let $H$ be the numerator and $A_n$ the Eulerian polynomial. Write $e_i=[t^i]A_n$, $h_i=[t^i]H$, $D=A_n-H$ and $D^\vee(z)=z^{n-1}D(1/z)$. Lean proves monicity and degree $n-1$ for $H$, coefficientwise nonnegativity of $D$, and the following estimates.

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

For $n\ge512$, [budgets_of_ge](CubeCrossing/Budgets.lean) proves both binomial-sum bounds for the cutoff below, including the lower-order terms. The [endpoint inequalities](CubeCrossing/Endpoints.lean) all hold for $n\ge4096$. These cutoffs are sufficient for the indicated estimates only.

## Scope and assumptions

The main theorem takes only the dimension bound and [Growth](CubeCrossing/Hulls.lean). The initial face coverage and ordering assumptions are explicit. [covered_single_hull](CubeCrossing/CoveredCrossing.lean) proves the coefficient bounds, tail estimates and higher log-concavity comparisons that the earlier [conditional results](CubeCrossing/Effective.lean) required. The root brackets follow from the grid estimates.

The [numerator](CubeCrossing/Numerator.lean) is defined by binomial convolution through degree $n$. [covered_series](CubeCrossing/Deficit.lean) proves its generating identity for the entire counting sequence at every real $0<z<1$. [Growth.prefix_series](CubeCrossing/CoveredCrossing.lean) also proves that every observed hull has the cube center in its interior.

The probability of initial coverage under random sampling, the Gaussian windows and their correlations remain outside this library. The formal proof does not establish originality or certify the translation of the paper.

## Reproduce

With Elan, Git and Python 3.10+ installed, run these commands from the repository root. A fresh installation needs network access to obtain the pinned toolchain, packages and compiled Mathlib cache.

~~~sh
lake exe cache get
lake build
python3 -I -B verify.py
~~~

The [verifier](verify.py) uses only the Python standard library. It runs the build, checks 120 axiom reports against `propext`, `Classical.choice` and `Quot.sound`, tests the budget cutoff and the $n=3$ midpoint, checks that Lean rejects two shifted ranks, a flipped midpoint sign and an attempt to use (7) at the exceptional linear coefficient, then runs `lake env leanchecker -v CubeCrossing`. Replay uses Lean's kernel with the imported environment. It does not independently check Mathlib from first principles or validate the translation from the manuscript.

The toolchain and dependency lockfile are committed. Mathlib is pinned to `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`. Local dependency caches, compiled objects and manuscripts are excluded.

## A concrete test

For $P_m(X)=X^3+100X^2+(m-5)X+1$ and $6\le m\le31$, [`demo_crossings`](CubeCrossing/Example.lean) proves the abstract theorem applies with $S=10$ and $\varepsilon=1/100$. The exact ranks are 16 and 25. At 15 the first coefficient comparison is an equality, so strict log-concavity fails. This is a polynomial example. No cube-hull realization is asserted.
