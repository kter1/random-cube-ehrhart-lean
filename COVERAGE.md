# Why face-center coverage controls all but one coefficient

This is a reading companion to [covered_deficits](CubeCrossing/Deficit.lean). The main geometric step constructs two counts from the same finite set of integer points in half-open parallelepipeds. The forward count is exact. An upper bound on the reverse count suffices.

## 1. The region guaranteed by coverage

Let $B\subseteq\{0,1\}^n$, $P=\operatorname{conv} B$, $k\le11n/50$, and $g(t)=2\min(t,1-t)$. Assume that $P$ contains the center of every $k$-dimensional cube face. It then contains every face center of higher dimension by successive averaging. [Containment](CubeCrossing/Containment.lean) proves

$$
\left\{x\in[0,1]^n:\ \sum_i g(x_i)\ge k\right\}\subseteq P.
$$

Indeed, choose the nearer endpoint in each coordinate and work in the corresponding half-cube. In coordinates $y_i=g(x_i)$ the transformation back to $x$ is affine. Every $y\in[0,1]^n$ with $\sum y_i\ge k$ is a convex combination of binary vectors satisfying the same inequality. If two coordinates are fractional, move them in opposite directions to the first endpoint on each side and average with the appropriate weights. This reduces the number of fractional coordinates. If exactly one is fractional, rounding it down still satisfies the integer threshold. Binary vectors map to covered centers. Strict inequalities inside the open cube imply interior membership by continuity.

## 2. Assigning the missing points to independent rays

Write $C$ for the cone over the cube and $K$ for the cone over $P$ in $\mathbb R\times\mathbb R^n$. Their common height coordinate is denoted by $m$. A point of $C$ has a representation

$$
x=L(a)=\sum_v a_v(1,v),\qquad a_v\ge0,
$$

over binary vertices $v$. It belongs to $K$ exactly when such a representation uses only $B$. See [Lift](CubeCrossing/Lift.lean) and [ConeHull](CubeCrossing/ConeHull.lean).

**Canonical representation.** First minimize $\sum_{v\notin B}a_v$. Break ties by minimizing each coordinate in a fixed order. The feasible fiber is compact because the coefficients sum to the height. The resulting representative is unique. Its essential property is hereditary optimality. If $a$ is selected and $b\ge0$ has support contained in that of $a$, then $b$ is the selected representative of $L(b)$. Otherwise, for sufficiently small $\eta>0$, replace $\eta b$ inside $a$ by $\eta$ times a better representative. All earlier objectives are unchanged and the first differing one improves. [Optimal](CubeCrossing/Optimal.lean) proves this by induction over the linear objectives.

It follows that the rays in any selected support are linearly independent. Two distinct coefficient vectors with the same image could be shifted by the same sufficiently positive vector on that support. Both shifted representations would be selected and have the same image. A full support therefore has $n+1$ rays and an invertible coordinate map $T_s$. If a full support contains a vertex outside $B$, every strictly positive combination of its rays lies outside $K$. Its selected representation has positive external mass.

**Boundaries.** Choose $u\in K$ strictly inside the cube cone, outside every proper linear span of a subset of rays. This is possible because the cube center is interior to $P$ and there are only finitely many subsets. In every full basis all coordinates $d=T_s^{-1}u$ are nonzero. [Regular](CubeCrossing/Regular.lean) proves the existence of this direction.

In each selected full support with an external vertex use the following forward cell.

$$
x=T_s a,\qquad a_i\ge0,\qquad a_i=0\ \Longrightarrow\ d_i>0.
$$

Equivalently, $a+\eta d$ is strictly positive for all sufficiently small $\eta>0$. Thus $x+\eta u$ has this selected support. There is no overlap between cells by uniqueness. Also $x\notin K$, since $x\in K$ would imply $x+\eta u\in K$.

Conversely, for $x\in C\setminus K$ take the selected supports of $x+\eta u$ as $\eta$ tends to zero from above. One support occurs arbitrarily close to zero. Its span contains $x$ by closedness and then contains $u$, so it is full. Its limiting coordinates satisfy the forward inequalities. The support must contain an external vertex because $x\notin K$. This proves exact coverage.

Reverse the signs of $d$ in the rule for zero coordinates. Uniqueness still holds using $x-\eta u$. Now $x$ is strictly inside $C$, since it is the sum of $x-\eta u\in C$ and $\eta u$ strictly inside $C$. It cannot be interior to $K$ because $x-\eta u$ lies outside $K$ for arbitrarily small positive $\eta$. These are the two directions of [Divide](CubeCrossing/Divide.lean). The argument needs no assertion that the reverse cells exhaust the missing interior points.

## 3. Why the reversal uses the exponent n−1

Split each forward coordinate uniquely into a nonnegative integer and a remainder in $[0,1)$ if $d_i>0$, or $(0,1]$ if $d_i<0$. The remainder still maps to an integer point because the rays are integral. Call each such point in a fundamental parallelepiped an atom. Complementing the remainders, $r_i\mapsto1-r_i$, gives the opposite half-open convention and a reverse atom of height $n+1-h$ when the forward height is $h$.

Every reverse atom is integral and strictly inside the cube cone. Its height is at least two because a coordinate must be an integer strictly between zero and that height. Hence $h\le n-1$. There are finitely many forward atoms by this height bound and uniqueness. Each admits all nonnegative integer shifts along the $n+1$ independent rays. Complementary atoms and their shifts inject into the open cube cone outside $\operatorname{int}K$. See [Atoms](CubeCrossing/Atoms.lean) and the precise interface in [Codes](CubeCrossing/Codes.lean).

Set $Q(z)=\sum_a z^{h(a)}$, summing over the atoms. Each of the $n+1$ independent shifts contributes a geometric series. For $0<z<1$,

$$
\frac{Q(z)}{(1-z)^{n+1}}
=\sum_{m\ge0}\big((m+1)^n-L_P(m)\big)z^m.
$$

[Identify](CubeCrossing/Identify.lean) subtracts this from the Eulerian cube series and uses uniqueness of the coefficients to show $Q=D=A_n-H$, where $H$ is the finite binomial convolution defined in [Numerator](CubeCrossing/Numerator.lean). This proves nonnegativity of the deficits and the full forward series. In the reversed enumerator $D^\vee$, an atom has exponent $n-1-h$, exactly two less than its reverse height.

## 4. Missing words in the two directions

A forward loss at height $m>0$ gives a word $y\in\{0,\ldots,m\}^n$ with $\sum_i g(y_i/m)<k$. A reverse code of degree $m$ lands at height $m+2$ with coordinates $y_i+1$ for such a word. The sum of the doubled distances to the nearer endpoint increases by $2n$. By the strict version of containment,

$$
2\sum_i\min(y_i,m-y_i)+2n\le k(m+2).
$$

This is impossible for $m=0,1$ and implies $\sum_i g(y_i/m)<k$ for $m\ge2$. In particular, the top coefficient of $D$ is zero. This gives monicity and degree $n-1$ for $H$. See [Missing](CubeCrossing/Missing.lean).

For either direction the number of bad words is bounded by

$$
\left(\sum_{j=0}^m \exp\{t(11/50-g(j/m))\}\right)^n.
$$

Indeed each bad word has weight at least one and the full sum factors. [Digit](CubeCrossing/Digit.lean) and [Tilt](CubeCrossing/Tilt.lean) give two bounds on the average weight.

- For $m\ge2$, use $t=1/2$. The digit mean is at least $1/3$. A chord bound $1.12-0.43g$ gives average weight at most $0.98$.
- For $m\ge500$, use $t=9/2$. The exponential of the negative distance to the nearer endpoint is bounded by the sum of the two endpoint exponentials. Summing the resulting geometric progressions gives average weight at most $0.61$.

## 5. From loss counts to estimates (5)–(7)

Divide the two loss series by the cube series. In the forward series subtract $D_1z/(1-z)^{n+1}$. This cancels the first loss and only decreases later terms. The reverse series already has zero loss at degrees zero and one. The coarse digit bound yields (5) with $0.98^n$.

For (6), the first 500 terms are bounded above by $500\cdot500^n$. If $n\ge10^6$ and $e^{-n/4000}\le z<1$, the single term at $m=2000$ in the cube series is at least $1000^n$, using $e^{1/2}\le2$. This absorbs the early terms into the gap between $0.61^n$ and $0.62^n$. [SeriesBound](CubeCrossing/SeriesBound.lean) also proves $n\le e^{n/4000}$, so this covers the manuscript's full interval. Both polynomial inequalities extend to $z=1$ by continuity in [LossBounds](CubeCrossing/LossBounds.lean).

For (7), write $e_i=[t^i]A_n$ and $d=n-1$. [Peak](CubeCrossing/Peak.lean) proves symmetry and the inequality $n e_{i-1}e_{i+1}\le(n-1)e_i^2$ by induction on the Eulerian recurrence. For $2i\le d$, a positive weight $z\le1$ makes $e_i z^i$ a largest term, so $A_n(z)\le n e_i z^i$. For $i\ge2$ the forward estimate bounds the selected term of the deficit. For $2i>d$, use the reverse estimate at index $d-i$, which may be zero or one. [Extract](CubeCrossing/Extract.lean) concludes

$$
0\le1-\frac{h_i}{e_i}\le n\,(0.98)^n\le e^{-n/100}\qquad(2\le i<n).
$$

## 6. Closing the deterministic argument

[Shape](CubeCrossing/Shape.lean) uses the quantitative Eulerian margin above to prove the strict interior coefficient comparisons at indices $i\ge2$. The lower bound on the linear coefficient comes from the size of the observed prefix. Its upper bound comes from nonnegative deficits. The exact formula for $e_2$ controls the normalized quadratic term within $1/n$ of one.

For the two remainder bounds, [TailEstimates](CubeCrossing/TailEstimates.lean) evaluates the Eulerian polynomial at $w=(4/5)^n$. The quantities $(m+1)(4/5)^m$ are largest at $m=3,4$. Factoring out the maximum to power $n-1$ and summing the remaining geometric derivative bounds $A_n(w)$ by $25\cdot 5^n w^4$. Rescaling from $w$ to $u/S$ then bounds the two tails uniformly for $0<u\le3$.

[covered_single_hull](CubeCrossing/CoveredCrossing.lean) assembles these facts and the grid estimates. The remaining argument concerns consecutive ranks. See the [crossing proof guide](REVIEW.md).
