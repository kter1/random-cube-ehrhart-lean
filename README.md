# One crossing for cube-hull Ehrhart numerators

**Lean 4.31.0 · v0.1.0 · Conditional deterministic theorem**

This repository checks the deterministic transition argument in §§2–2b of *Gaussian windows at fixed size and the growth of random cube hulls*, companion to *Two transitions for Ehrhart numerators of random 0/1 polytopes*. The target is the two-paper v0.2.0 snapshot at commit `55f7e503560ac1319d39ae467e606b40a403fc0c`. The development is AI-assisted and open for mathematical review.

[Main statement](CubeCrossing/Theorem.lean) · [Exact conclusion](CubeCrossing/Crossing.lean) · [Proof guide](REVIEW.md) · [Worked example](CubeCrossing/Example.lean)

## Result

Consider a chain of cube-vertex sets that grows by one fresh vertex at every rank from $m_0$ to $2^n$. Assume the first hull covers every $k$-face center. Use

$$
S=(\sqrt{3})^n,\qquad k=\lfloor 11n/50\rfloor,\qquad m_0=n^3 2^{n-k}.
$$

Under the [finite input bounds below](#what-remains-assumed), `CubeCrossing.deterministic_one_crossing` gives ranks $m_0<K_1<K_2\le 2^n$. Throughout this interval of observation, including both endpoints,

- the numerator is strictly log-concave exactly at ranks $m\ge K_1$,
- every root is simple and negative exactly at ranks $m\ge K_2$,
- at each earlier rank $m_0\le m<K_2$, the roots consist of $n-3$ distinct negative roots and one nonreal conjugate pair, with multiplicities accounted for.

`Crossings.unique` proves uniqueness of both ranks. `Crossings.last_step` specializes the root conclusions to $K_2-1$ and $K_2$. The theorem also bounds both normalized ranks. Given those bounds eventually and errors tending to zero, [`rank_limits`](CubeCrossing/Limits.lean) proves convergence to 1 and 2.

## What remains assumed

The main result is an implication. These are its outstanding inputs.

1. **Initial coverage and order.** [`Growth`](CubeCrossing/Hulls.lean) requires an initial binary set of the specified size, initial coverage at exactly dimension $k$, and fresh binary insertions. The probability of coverage in a random permutation remains outside this development.
2. **Single-hull estimates.** [`Structural`](CubeCrossing/Theorem.lean) requires monicity, degree $n-1$, a bound on the normalized quadratic coefficient, bounds on the tails from degrees three and four, strict coefficient comparisons at indices at least two, and $n-3$ disjoint sign-changing brackets to the left of a positive evaluation. Proving these estimates uniformly from coverage is the main remaining deterministic task.
3. **Numerical bounds.** The dimension, scale, endpoints, common error $\varepsilon\le1/20$, and two [binomial sums](CubeCrossing/Meshes.lean) must meet explicit inequalities. The code does not show that these inequalities hold for all sufficiently large dimensions.

The [numerator](CubeCrossing/Numerator.lean) is defined by the binomial convolution of the counting series through degree $n$. Counts use rational meshes in the original hull. The proof includes the first four coefficient identities. A general Ehrhart theorem identifying the full series beyond degree $n$, the probability statements, Gaussian windows and originality are outside the formalization.

## Reproduce

With Elan, Git and Python 3.10+ installed, run these commands from the repository root. A fresh installation needs network access to obtain the pinned toolchain, packages and compiled Mathlib cache.

~~~sh
lake exe cache get
lake build
python3 -I -B verify.py
~~~

The [verifier](verify.py) uses only the Python standard library. It runs the build, checks 22 axiom reports against `propext`, `Classical.choice` and `Quot.sound`, checks that Lean rejects two incorrectly shifted example statements, then runs `lake env leanchecker -v CubeCrossing`. Replay uses Lean's kernel with the imported environment. It does not independently check Mathlib from first principles or validate the translation from the manuscript.

The toolchain and dependency lockfile are committed. Mathlib is pinned to `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`. Local dependency caches, compiled objects and manuscripts are excluded.

## A concrete test

For $P_m(X)=X^3+100X^2+(m-5)X+1$ and $6\le m\le31$, [`demo_crossings`](CubeCrossing/Example.lean) proves the abstract theorem applies with $S=10$ and $\varepsilon=1/100$. The exact ranks are 16 and 25. At 15 the first coefficient comparison is an equality, so strict log-concavity fails. This is a polynomial example. No cube-hull realization is asserted.
