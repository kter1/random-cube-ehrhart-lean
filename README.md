# One crossing for cube-hull Ehrhart numerators

**Lean 4.31.0 · v0.2.0 · Eulerian sign estimates and conditional one-crossing theorem**

This repository checks the Eulerian sign lemma in Part C of the main paper and the deterministic transition argument in §§2–2b of *Gaussian windows at fixed size and the growth of random cube hulls*, companion to *Two transitions for Ehrhart numerators of random 0/1 polytopes*. The target is the two-paper v0.2.0 snapshot at commit `55f7e503560ac1319d39ae467e606b40a403fc0c`. The development is AI-assisted and open for mathematical review.

[Sign estimates](CubeCrossing/Signs.lean) · [Binomial sums](CubeCrossing/Budgets.lean) · [Crossing theorem](CubeCrossing/Effective.lean) · [Exact conclusion](CubeCrossing/Crossing.lean) · [Proof guide](REVIEW.md) · [Worked example](CubeCrossing/Example.lean)

## Unconditional results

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

## Conditional crossing theorem

Consider a chain of cube-vertex sets that grows by one fresh vertex at every rank from $m_0$ to $2^n$. Assume the first hull covers every $k$-face center. Use

$$
S=(\sqrt{3})^n,\qquad k=\lfloor 11n/50\rfloor,\qquad m_0=n^3 2^{n-k}.
$$

Under the [finite input bounds below](#what-remains-assumed), `CubeCrossing.crossing_from_deficits` gives ranks $m_0<K_1<K_2\le 2^n$. Throughout this interval of observation, including both endpoints,

- the numerator is strictly log-concave exactly at ranks $m\ge K_1$,
- every root is simple and negative exactly at ranks $m\ge K_2$,
- at each earlier rank $m_0\le m<K_2$, the roots consist of $n-3$ distinct negative roots and one nonreal conjugate pair, with multiplicities accounted for.

`Crossings.unique` proves uniqueness of both ranks. `Crossings.last_step` specializes the root conclusions to $K_2-1$ and $K_2$. The theorem also bounds both normalized ranks. Given those bounds eventually and errors tending to zero, [`rank_limits`](CubeCrossing/Limits.lean) proves convergence to 1 and 2.

## What remains assumed

[Effective.lean](CubeCrossing/Effective.lean) offers two ways to apply the crossing theorem for $n\ge4096$ and $\varepsilon\le1/20$. Both take [Growth](CubeCrossing/Hulls.lean), which specifies the initial rank, binary vertices, initial center coverage and fresh insertions. Both require uniform single-hull estimates for all covered sets of at least $m_0$ vertices.

- `crossing_from_structural` retains the [original structural assumptions](CubeCrossing/Theorem.lean), including the disjoint root brackets. It supplies the binomial sums, scale and endpoint inequalities internally.
- `crossing_from_deficits` derives the brackets. It uses [SingleHull](CubeCrossing/Effective.lean) for monicity, degree, the normalized quadratic error, the two tail estimates, strict coefficient comparisons at indices at least two, and [Deficits](CubeCrossing/HullGrid.lean). The latter bounds the normalized evaluation error by $0.62^n$ at central grid points with $j\ge3$ and the relative coefficient errors by $e^{-\gamma n}$ except at index one. The large linear error is handled in the proof.

The second formulation also takes explicit [Window](CubeCrossing/HullGrid.lean) inequalities on the rate $\gamma$ and central width $R$. It requires $0<\gamma\le0.01$, $\gamma n\ge6$, $R\ge0$ and $\gamma R^2\ge2\pi^2$. For fixed $\gamma$ and the manuscript's $R=\log n$, these additional conditions hold only for sufficiently large $n$. At $n=4096$ even $\gamma=0.01$ gives $\gamma(\log n)^2<1$, below the required $2\pi^2$. A smaller positive rate can absorb the factor $n$ in (7) for large $n$. This application still needs a derivation of the single-hull estimates from coverage.

The [numerator](CubeCrossing/Numerator.lean) is defined by the binomial convolution of the counting series through degree $n$. Counts use rational meshes in the original hull. The proof includes the first four coefficient identities. A general Ehrhart theorem identifying the full series beyond degree $n$, the probability statements, Gaussian windows and originality are outside the formalization.

## Reproduce

With Elan, Git and Python 3.10+ installed, run these commands from the repository root. A fresh installation needs network access to obtain the pinned toolchain, packages and compiled Mathlib cache.

~~~sh
lake exe cache get
lake build
python3 -I -B verify.py
~~~

The [verifier](verify.py) uses only the Python standard library. It runs the build, checks 70 axiom reports against `propext`, `Classical.choice` and `Quot.sound`, tests the budget cutoff and the $n=3$ midpoint, checks that Lean rejects two shifted ranks and a flipped midpoint sign, then runs `lake env leanchecker -v CubeCrossing`. Replay uses Lean's kernel with the imported environment. It does not independently check Mathlib from first principles or validate the translation from the manuscript.

The toolchain and dependency lockfile are committed. Mathlib is pinned to `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`. Local dependency caches, compiled objects and manuscripts are excluded.

## A concrete test

For $P_m(X)=X^3+100X^2+(m-5)X+1$ and $6\le m\le31$, [`demo_crossings`](CubeCrossing/Example.lean) proves the abstract theorem applies with $S=10$ and $\varepsilon=1/100$. The exact ranks are 16 and 25. At 15 the first coefficient comparison is an equality, so strict log-concavity fails. This is a polynomial example. No cube-hull realization is asserted.
