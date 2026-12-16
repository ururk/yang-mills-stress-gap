# Exchanging links between two Wilson configurations

**Finite-lattice theorem.** At fixed lattice spacing, the dependence between two opposite sections decays exponentially for sufficiently small positive $\beta$. The proof uses the Wilson density directly. It works uniformly over the gauge groups in the statement and covers $0\le\beta\le 1/100$.

**Continuum limitation.** On a running family, $\beta$ diverges. For a qualifying group with simple Lie algebra, [the chessboard and contour argument](Chess.md) shows that even the best unrestricted finite signed sum of exchange-invariant terms has relative error tending to one. The estimate is uniform in size and orientation.

## The estimates in one box

Use the four [section boxes](Slices.md) indexed by $i=0,1,2,3$. Each has time length $4h$, with $i$ spatial sides of length $8h$ and the others of length $4h$. Let $A$ be the Hellinger affinity between the joint law of spatial links at times $h,3h$ and the product of its marginals. Write $\mathcal E$ for the least signed error defined below and $p_{\rm conn}$ for the probability of an active connection. At $\beta\ge0$ we have

$$
1-A\ \le\ \mathcal E\ \le\ p_{\rm conn}\
\le\ 6(8h)^4 \big[24(1-e^{-4\beta})\big]^{2h}.
$$

The first two inequalities are [Bond.deficit and Bond.cost_le](BondProjection.lean). The last is [Bond.connection_le](BondConnection.lean). A bound of $1/60001$ on any of the three quantities on the right in all four boxes at the same $h$ gives

$$
16\log Z_\square(4h)-\log Z_\square(8h)\le 1/1000,
$$

where the argument of $Z_\square$ counts lattice sites per side. See [Slice.affinity_test](SlicePressure.lean).

## Why a two-copy estimate suffices

Let $z=(U,V)$ be the two configurations, $\lambda$ the product Haar probability on a single configuration and $Z$ the partition function. Put

$$
D(z)=e^{-\beta H(U)} e^{-\beta H(V)},\qquad
\int D\,d\lambda^2=Z^2.
$$

Write $x_U,y_U$ for the two spatial sections in $U$, ordered far then near. The direct sample $(x_U,y_U)$ has joint density $v^2$ while the crossed sample $(x_V,y_U)$ has density $b^2$ with $b(x,y)=m(x)m(y)$, where $m^2$ is the common marginal density. These assertions for continuous local tests follow from [Bond.physical](BondPhysical.lean).

The function $f=v/(v+b)$ is continuous, depends only on the observed sections and takes values in $[0,1]$. Pointwise, $(v^2-b^2)f=v^2-vb$. Thus

$$
1-A=Z^{-2}\int D(z)\,[f(x_U,y_U)-f(x_V,y_U)]\,d\lambda^2(z).
$$

A **cut** is a fixed set of links containing every link based at time $3h$ and no link based at time $h$. Exchanging the two copies on the cut preserves $\lambda^2$ and changes the direct test into the crossed one. Any continuous function invariant under this exchange integrates to zero against the difference in brackets. Different summands can use different cuts.

For every finite sum $u$ of such functions, [Bond.comparison](BondError.lean) and [Bond.sum_cancels](BondTarget.lean) therefore give

$$
1-A\le Z^{-2}\int |D-u|\,d\lambda^2 .
$$

The probe and the measure-preserving map are checked in [BondProbe](BondProbe.lean) and [BondSwap](BondSwap.lean).

## Counting active plaquettes

For a plaquette $p$ let $w_p$ be one minus its normalized real trace. Then $0\le w_p\le 2$. Each factor of the paired weight splits as

$$
W_p=e^{-\beta(w_p(U)+w_p(V))}=c+(W_p-c),\qquad c=e^{-4\beta}.
$$

Expand the product, calling a face active if its second summand was chosen. For fixed $z$ these are independent choices with active probability $1-c/W_p\le 1-c$. The [finite expansion](BondExpansion.lean) proves the corresponding bound on the weight containing any prescribed active set. It does not require independence after averaging over $z$.

Connect all four links of every active plaquette. If no component meets both time levels, take the union of components meeting the far level. The term is invariant under swapping those links. Every active plaquette either stays unchanged or exchanges its two factors, and inactive factors are constant. This gives an admissible approximant by summing all separated terms. The residual is nonnegative and its relative integral is precisely $p_{\rm conn}$ by [Bond.probability](BondConnection.lean).

A connection contains a chain of at least $2h$ distinct active faces. The distance from the near level changes by at most one within a face, including across the periodic seam. The [chain argument](BondPaths.lean) counts initial sets of $2h$ faces. There are at most $6(8h)^4$ starting faces. Each has four links with at most six incident faces apiece, giving a convenient upper bound of $24$ for each further choice. The [torus geometry](BondGeometry.lean) and [union bound](BondSeparation.lean) give the displayed estimate.

For $0\le\beta\le b$ with $24(1-e^{-4b})<1$, the bound tends to zero uniformly. Write $Z_L(t)$ for spatial sides $L$ and temporal side $t$, all in lattice units. By [Bond.exponential](BondConnection.lean) there is $s\ge2$ such that for every $H\ge s$ and $L=2H$,

$$
4 \log\frac{Z_L(L)Z_L(3L)}{Z_L(2L)^2}
< \exp\left(-\frac{\log 2}{4s}\,L\right).
$$

The proof first passes the pressure test at one size, then uses [Pressure.finite_seed](PressureSeed.lean) for every larger even side. [Bond.example_rate](BondScale.lean) verifies $b=1/100$. The earlier [single-site calculation](SliceMixing.md) uses a different argument and remains outside the Lean audit.

## The exact optimum with signed terms

Identify an exchange with its action on functions by composition. Let $T$ exchange the far level alone. Let $S$ range uniformly over all exchanges supported off both levels, including the identity, and let $R$ denote their average. All these involutions commute. The operator

$$
Q=\tfrac12(I-T)R
$$

is an $L^1$ contraction. It kills each term invariant under any permitted cut $TS_0$, since the change $S\mapsto SS_0$ permutes the average. This proves $\|QD\|_1\le\|D-u\|_1$ for every signed candidate. Conversely,

$$
D-QD=\tfrac12(I+T)D+
  \operatorname{avg}_S\,\tfrac12(I-T)(I-S)D.
$$

The first term is invariant under $T$ and each term inside the average is invariant under $TS$. Hence

$$
\mathcal E=\min_u \frac{\|D-u\|_1}{Z^2}
           =\frac{\|QD\|_1}{Z^2}.
$$

See [Bond.project_zero](BondMasks.lean), [Bond.optimal](BondOptimal.lean), [Bond.attain](BondAttain.lean) and [Bond.minimum](BondProjection.lean). Equivalently, $\mathcal E$ is the total variation distance between the laws with densities $RD/Z^2$ and $TRD/Z^2$. The average randomizes the replica assignments of links outside the two levels. The remaining test measures how well one can distinguish the relative assignment at the two levels.

## A lower bound for nonnegative terms

For a group with simple Lie algebra, there are $a>0$ and $b\ge0$ depending on the group and Haar measure such that, at $\beta\ge1$, any approximation by $m$ **nonnegative** terms of relative error at most $1/2$ must satisfy

$$
\beta\le64m^3(a+b\log\beta).
$$

[Bond.complexity](BondObstruction.lean) allows arbitrary continuous weights, a separate fixed cut per term and arbitrary sizes $h,i$. This gives an explicit necessary condition at finite coupling. [Chess.signed_limit](ChessObstruction.lean) treats all finite signed sums at sufficiently large coupling.

1. For each cut there are consecutive horizontal links on a line in the time direction with the first outside the cut and the second inside. Consider the plaquette joining them. After exchange, one can gauge-transform replica two at a vertex so that the mixed plaquette cost has the form $w(av)$ with $v$ Haar and $a$ fixed during averaging. The Wilson measure is unchanged by this gauge transformation. The [mixed cost](BondMixed.lean) thus has the Haar trace-cost distribution. In the original, unswapped configuration the [mean plaquette cost](BondMean.lean) is at most the mean action per site $\rho$.
2. For any continuous test $0\le F\le1$ on nonnegative costs with $F(t)\ge1-kt$, the original value minus the swapped value gives a witness $f_j$ of zero integral against the corresponding term. The mean of $1-f_j$ under the paired Wilson law is at most $k\rho+\int F(w(v))\,d\mu(v)$, where $\mu$ is Haar probability on the group. The common lower bound $\max(-1,1-\sum_j(1-f_j))$ gives relative error at least $1-m(k\rho+\int F(w)\,d\mu)$ by [Bond.mixture](BondMixture.lean) and [Bond.lower](BondObstruction.lean).
3. For each positive integer $n$, the [packing estimate](BondDifference.lean) and [tent test](BondPack.lean) give a group constant $C>0$ and $F(t)=\max(0,1-Cn^2t)$ with Haar mean at most $1/n$. The [entropy bound](BondPower.lean) gives $C\rho\le(a+b\log\beta)/\beta$. Taking $n=4m$ yields the inequality above.

For a fixed upper bound on $m$, [Bond.running](BondRunning.lean) proves that the error is eventually at least $1-\varepsilon$ for every $\varepsilon>0$, uniformly in the period and all four box shapes and sizes. The zero approximation has error one. Separately, [Bond.eventually_large](BondScale.lean) shows the explicit path bound is eventually at least one at every size. Neither conclusion is a lower bound on $1-A$.

## Why the signed test cannot work on a running family

[Bond.target_of_projection](BondProjection.lean) assumes that every qualifying group has a reference and a [realized Wilson construction](README.md) with the following property. For some $K>0$, for arbitrarily late physical periods $p$, then for arbitrarily fine meshes $N$ at each such $p$, there is a positive integer $h$ with $2h\le K D_N$ and $\mathcal E\le1/60001$ in all four boxes at $\beta(N,p)$. Here $D_N$ is the inverse mesh. The conclusion has the exact type of the [Left To Solve problem](https://lefttosolve.com/p/wpc-yang-mills-existence-and-mass-gap/agent.txt).

[Bond.too_short](BondProjection.lean) excludes arbitrarily small physical sizes on a realized family. [Chess.impossible](ChessObstruction.lean) extends this obstruction to **every size** on running families for groups with simple Lie algebra. The signed approximation cannot prove the required affinity bound. The affinity itself may still approach one.
