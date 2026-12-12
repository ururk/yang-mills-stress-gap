# A finite-volume estimate at strong coupling

**Analytical calculation outside the Lean audit.** This note derives the local estimate in [Slices.md](Slices.md) when $q=18|\beta|<1$. The estimate is uniform in all earlier pinned values and in the order of the observations. It gives a check on the criterion in a restricted regime. The continuum question requires control as $\beta$ grows.

The method is the single-site covariance bound of [H. Föllmer, *A Covariance Estimate for Gibbs Measures*, J. Functional Analysis 46 (1982), 387–395](https://doi.org/10.1016/0022-1236%2882%2990053-2). The finite-volume argument below gives the details and the constants for the [rectangular Wilson action](RectBase.lean).

## The estimate

For distinct links $i,j$ define $M_{ij}$ to be $|\beta|$ times the number of plaquettes containing both links, and set $M_{ii}=0$. Count each elementary square once. There are six squares at each link and three other links per square, so each row sums to $q$. For a pair of newly revealed links $e,f$ on opposite sections and any earlier pins, the covariance in [change](SliceChange.lean) satisfies

$$
|\operatorname{Cov}(X,Y)|\le d_{ef},\qquad
d_{ef}=4\sum_{k\ge 2h}(M^k)_{ef}.
$$

The matrix here is on **all** links, so the bound is independent of the sets of earlier pins. In particular

$$
\max_f d_{ef}\le\sum_f d_{ef}\le 4q^{2h}/(1-q).
$$

With $n$ links on a section, [sum_square](SliceLocal.lean) and [row_square](SliceBudget.lean) give

$$
I\le 32n\,q^{4h}/(1-q)^2.
$$

For each fixed $q<1$ this tends to zero in all four boxes since $n\le1536h^3$. At $q=0$ the law is product Haar and the conclusion is immediate.

## Local oscillations

Let $U$ be the free links after the two new pins have been imposed. Integrating dummy coordinates costs a factor of one. Each plaquette observable $1-\operatorname{Re}\operatorname{tr}(P)/(g.n+1)$ lies in $[0,2]$ by unitarity. Every side of the torus has at least four sites, so no square uses a single link twice.

The interpolation of [Slices.md](Slices.md) has energy

$$
(1-v)(1-w')H_{00}+v(1-w')H_{10}+(1-v)w'H_{01}+vw'H_{11}.
$$

This follows from [separated](SliceSeparated.lean). It is a convex combination even at the endpoints. Every interpolated plaquette contribution stays in $[0,2]$ and depends only on its four links.

Let $\delta_i F$ be the supremum of $|F(x)-F(y)|$ over configurations differing only at the free link $i$. A change at a pin $e$ affects just the squares through $e$. On changing $i$ as well, only squares through both can contribute to the mixed difference. Each costs at most $4|\beta|$. Thus the two exponent increments obey $\delta_i X\le4M_{ei}$ and $\delta_i Y\le4M_{fi}$, interchanging the names $e,f$ if necessary.

Write $\pi$ for the interpolated law and $P_i$ for conditional expectation given all free links except $i$. At each exterior assignment use the kernel given by the normalized one-link Gibbs density with respect to Haar probability. Changing an exterior free link $j$ changes the unnormalized conditional log density at $i$ by a function $B$ with oscillation at most $4M_{ij}$. Terms independent of $i$ have no effect. Interpolate the first conditional law to the second by a factor $e^{uB}$ and normalize, $0\le u\le1$. The derivative of the expectation of a bounded function $F$ of the updated link is $\operatorname{Cov}_u(F,B)$. Differentiation is justified by boundedness on a finite product of compact groups. For any two bounded real variables the absolute covariance is at most one quarter of the product of their ranges. This follows from Cauchy–Schwarz and bounding each variance using the midpoint of its range.

Consequently changing $j$ affects the expectation through the conditional law by at most $M_{ij}\delta_i F$. For a general function the direct change of the other arguments costs at most $\delta_j F$. Altogether,

$$
\delta_i(P_i F)=0,\qquad
\delta_j(P_i F)\le\delta_j F+M_{ij}\delta_i F\quad(j\ne i).
$$

## From local updates to long paths

If $U$ is empty the covariance vanishes. Otherwise let $m=|U|$, let $M_U$ be the restriction to free links, and let $P=m^{-1}\sum_{i\in U}P_i$. For the column vector of oscillations,

$$
\delta(PF)\le B_0\delta(F),\qquad B_0=(1-1/m)\,\mathrm{Id}+M_U/m.
$$

The row and column sums of $B_0$ are at most $1-(1-q)/m<1$. The full oscillation of $P^kF$ is at most the sum of its coordinate oscillations by changing one link at a time. This tends to zero. Stationarity of $\pi$ implies uniform convergence to $\pi(F)$.

Telescope $\pi(XP^kY)-\pi(XP^{k+1}Y)$ from $k=0$ to infinity. Each difference is the average over $i$ of the expected conditional covariance of $X$ and $P^kY$ given all other links. Applying the range bound and summing the geometric series gives

$$
|\operatorname{Cov}_\pi(X,Y)|
 \le \frac{1}{4m}\sum_{k\ge0}\delta(X)^{\top} B_0^k\delta(Y)
 = \frac14\delta(X)^{\top}(\mathrm{Id}-M_U)^{-1}\delta(Y).
$$

Insert the increment bounds and expand the inverse. Each term is at most the sum over unrestricted paths from $e$ to $f$ of the same length, times four, since every entry is nonnegative. Two links in a plaquette have base times differing by at most one modulo $4h$. The base times of the two pinned links are $h$ and $3h$, so every connecting path has length at least $2h$. This proves the estimate.

## Limitation at physical scales

At each fixed prescribed period the [running law](SignSlope.lean) gives $\beta/\log D\to b_0>0$ on a realized family. The geometric series above loses its justification once $q\ge1$. Moreover [rate_obstruction](SliceRate.lean) rules out a fixed exponential envelope in lattice units across the short physical window on that family. These are two different limitations. The calculation provides no decay estimate at a fixed positive physical distance in the continuum limit.
