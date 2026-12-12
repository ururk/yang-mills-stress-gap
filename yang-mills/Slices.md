# How much information crosses half a Wilson box?

**Conditional result.** Take a periodic Wilson box and observe all spatial links in two opposite sections. Sufficiently small dependence in four such boxes implies the pressure estimate used to prove a mass gap. The test can also be written as a weighted sum of squared changes of pinned free energies. Both implications are proved in Lean. Establishing the test at a bounded physical size along a realized continuum construction is open.

## The precise input

Let $D=D(N)$ denote inverse lattice spacing, $p$ the index of the prescribed physical volume, and $\beta=\beta(N,p)$ the coupling used for **all** the auxiliary boxes at that cutoff. Take a positive integer $h$. Box $i$, for $i=0,1,2,3$, has time length $4h$ in lattice units. Of the spatial sides, $i$ have length $8h$ and the rest have length $4h$. Observe the spatial links at times $h$ and $3h$.

The following are separate sufficient conditions. Each row must hold in all four boxes at the same $h$. The definitions and proofs follow below.

| Input per box | Sufficient bound | Conditional theorem |
| --- | --- | --- |
| Squared Hellinger distance between the joint law and the product of its marginals | $1-A\le 1/60001$ | [target_of_affinity](SliceTarget.lean) |
| Weighted sum of squared mixed free energy differences | $T\le 1/30000$ | [target_of_mean](SliceMeanTarget.lean) |
| Bounds $d_{jk}$ on individual changes under interpolation | $\sum_{j,k}d_{jk}^2\le 1/60000$ | [target_of_budget](SliceBudget.lean) |
| One common bound on those changes, with $n$ spatial links per section | $d_{jk}\le 1/(250n)$ | [target_of_local](SliceLocalTarget.lean) |

Each theorem assumes that for every simple gauge group there are reference data and a Wilson construction satisfying the [realization hypothesis](README.md). For this construction there must be a constant $K>0$ such that for arbitrarily late $p$, and then arbitrarily fine $N$ for each such $p$, some $h$ satisfies $2h\le KD$ and the stated test. The integer $h$ may vary with both indices. A single diagonal sequence does not give these quantifiers. The conclusion has the exact type of the [Left To Solve statement](https://lefttosolve.com/p/wpc-yang-mills-existence-and-mass-gap/agent.txt).

## Why the ordinary two-section law controls pressure

Write $\nu$ for the product Haar probability on one section. The first argument $x$ represents time $3h$ and the second $y$ represents time $h$. Lean uses a full configuration space with extra coordinates that integrate to one. Let $K(x,y)$ be the real part of the positive symmetric transfer kernel of width $2h$. Normalize it by the partition function $Z_2$ of the two-step box,

$$
v(x,y)=K(x,y)/\sqrt{Z_2},\qquad P(x,y)=v(x,y)^2,\qquad
m(x)^2=\int P(x,y)\,d\nu(y).
$$

Take the nonnegative square root for $m$. [physical_joint](SlicePhysical.lean) equates expectations under $P\,d\nu\,d\nu$ with Wilson expectations of every continuous test depending on those spatial links. This uses the original coupling throughout. In particular [info_physical](SliceTerminal.lean) identifies the mutual information in the ordinary Wilson law.

Write $Z_4$ for the partition function after doubling the time side. Define

$$
A=\iint v(x,y)m(x)m(y)\,d\nu(x)d\nu(y),\qquad
G(x,z)=\int v(x,y)v(z,y)\,d\nu(y).
$$

The quantity $A$ is the Hellinger affinity of $P$ and $m^2\otimes m^2$. Gluing four strips gives a second affinity,

$$
q=\frac{Z_4}{Z_2^2}=\iint G(x,z)^2\,d\nu(x)d\nu(z).
$$

Indeed $q$ compares two laws on four variables. It is the affinity of two independent copies of $P$ with the law obtained by exchanging their second coordinates. See [wave_purity](SliceKernel.lean) and [identity](SlicePressure.lean).

For $b(x)=\int v(x,y)m(y)\,d\nu(y)$, Cauchy–Schwarz gives $0\le b\le m$, $0\le G(x,z)\le m(x)m(z)$ and $A^2\le\int b^2$. Symmetry gives $\int b^2=\iint G(x,z)m(x)m(z)$. Thus $(\int b^2)^2\le q\le\int b^2\le A$. The [comparison](SliceAffinity.lean) is

$$
0<A\le1,\qquad A^4\le q\le A.
$$

Let $I=E_P\log(P/(m^2\otimes m^2))$. Applying $\log u\le u-1$ to $u=m(x)m(y)/(A v(x,y))$ gives [$-2\log A\le I$](SliceInfo.lean). The four successive axis doublings telescope with weights $8,4,2,1$. In the [lattice conventions](Scale.md),

$$
\Delta_\beta(2h)=16\log Z_\square(4h)-\log Z_\square(8h)
 =\sum_{i=0}^3 2^{3-i}(-\log q_i).
$$

For every box, $1-A_i\le-\log q_i\le-4\log A_i\le2I_i$. Hence $I_i\le1/30000$ in all four boxes gives $\Delta_\beta(2h)\le1/1000$. The alternative affinity bound uses $-\log A\le(1-A)/A$. See [info_test and affinity_test](SlicePressure.lean) and [score_le_drop](SliceTarget.lean).

## Reveal the links one by one

Choose an order on each side. The orders can differ. Let $s,t$ be the sets already observed after $j,k$ steps, and $a,b$ the sets after adding the next link on each side. With $z=(x,y)$ write $P_{st}(z)$ for the density obtained by keeping the values on $s,t$ and integrating all remaining coordinates against Haar probability.

These densities admit a direct Wilson interpretation. [pin_physical](SliceFrozen.lean) proves pointwise that $P_{st}$ is the partition integral with those links fixed, divided by the unrestricted partition function. Compactness, continuity and full Haar support allow evaluation at every assignment. This avoids choosing versions of conditional probabilities on null sets.

Define the conditional likelihood ratio

$$
r(z)=\frac{P_{ab}(z)P_{st}(z)}{P_{at}(z)P_{sb}(z)}.
$$

For each pair of steps the contribution is $E_P\log r$. Summing telescopes in both indices and gives $I$ by [chain](SliceChain.lean). Since [$E_P(1/r)=1$](SliceOdds.lean), the [scalar inequality](SliceScalar.lean)

$$
0\le\log r-1+1/r\le(1+1/r)(\log r)^2
$$

makes each contribution nonnegative and bounds it by a quadratic expression.

### A test that allows exceptional assignments

Let $\lambda=\nu\otimes\nu$. Given $z,w$ let $u$ keep $z$ on $s,t$ and use $w$ elsewhere. Put $f=P_{ab}$ and

$$
L=f(z)f(u),\qquad R=f(z_1,u_2)f(u_1,z_2),\qquad F=\log(L/R).
$$

The [averaged test](SliceMeanTarget.lean) uses

$$
T=\sum_{j,k}\iint \frac{L+R}{P_{st}(z)} F^2\,d\lambda(w)d\lambda(z).
$$

At fixed $z$, integrating $L$ in $w$ gives $f(z)P_{st}(z)$. The two factors of $R$ integrate independently to give $P_{at}(z)P_{sb}(z)$. Their ratio is $r(z)$. In particular $L/P_{st}$ and $R/P_{st}$ each have integral one over both variables. The first density describes two independent draws of the newly revealed pair conditional on the common earlier observations. Unused coordinates carry Haar probability. The second density exchanges the new values on one side. Thus the sum $T$ has total weight $2n^2$.

The key [comparison](SliceAverageScalar.lean) is $L\log r+(1-r)R\le (L+R)F^2$. It follows by applying $\log x\le x-1$ to $rR/L$ and using the scalar inequality at $L/R$. Integrate in $w$, divide by $P_{st}$, and then integrate in $z$. The two correction terms have opposite signs and equal integrals. As $r$ only depends on the coordinates in $a,b$, the term $\int f\log r\,d\lambda$ equals $E_P\log r$. This gives [the bound $I\le T$](SliceMean.lean). The test requires no uniform upper bound over fixed link values.

### A test in terms of local changes of the action

For a single pair of steps all four assignments fix the same sets $a,b$. They differ at most at the two new links. Write $H_{00}$ for the pinned energy with values from $z$, $H_{11}$ for the one with values from $u$, and $H_{10},H_{01}$ for the two crossed assignments, changing the second and first side respectively.

No plaquette meets both sections. Hence $H_{00}+H_{11}=H_{10}+H_{01}$ [before integration](SliceSeparated.lean). Put $X=\beta(H_{00}-H_{10})$ and $Y=\beta(H_{00}-H_{01})$. With the remaining links distributed according to a density proportional to

$$
\exp(-\beta H_{00}+vX+w'Y),\qquad 0<v,w'<1,
$$

[attained](SliceChange.lean) identifies $F$ with $\operatorname{Cov}_{v,w'}(X,Y)$ at some interior pair of parameters. The proof uses two applications of the mean value theorem to the log partition integral. Each increment concerns the plaquettes incident to just one changed link.

For each pair of steps assume the covariance is bounded in absolute value by $d_{jk}$ for all assignments and interior parameters. [sum_square](SliceLocal.lean) proves $I\le2\sum_{j,k}d_{jk}^2$. One can either use the averaged inequality above or integrate $e^{-d_{jk}}R\le L\le e^{d_{jk}}R$ first and apply the bound for $\log r$. The latter is the direct Lean proof. If the nonnegative bounds are at most $M$ and each row sums to at most $R_0$, [row_square](SliceBudget.lean) gives $\sum d_{jk}^2\le nR_0M$.

## What scale of decay would work?

The [exact number of spatial links](SliceScale.lean) per section is $n=192\cdot 2^i h^3\le1536h^3$. In particular $d_{jk}\le 1/(250n)$ implies $I\le2/250^2<1/30000$.

Here is one concrete open estimate. On a realized construction for each simple group, suppose a constant $C\ge0$ works for arbitrarily large positive integers $r$, then arbitrarily late $p$, then arbitrarily fine $N$. Set $h=rD$ and seek orders with

$$
\left|\operatorname{Cov}_{v,w'}(X,Y)\right|\le \frac{C D}{h^4}.
$$

Choose a single $r\ge384000 C$. The right side is then at most $1/(250n)$ in every box, and $K=2r$ is independent of the cutoff. [target_of_power](SliceTail.lean) proves this implication. The power law is sufficient and no claim of necessity is made.

There is a complementary obstruction. For any realized construction [short_links](SliceLocalTarget.lean) gives $a>0$ such that eventually in $p$ and then in $N$, for every $2h\le aD$, one of the four boxes violates the uniform bound for **every** pair of orders. For any fixed $C\ge0$ and $0<q<1$, [rate_obstruction](SliceRate.lean) excludes the stronger envelope $Cq^{2h-2}$ throughout the same window above a fixed lattice threshold. Its rates are measured in lattice units. This is compatible with decay at a positive physical mass.

[A strong-coupling calculation](SliceMixing.md) gives an example where this distinction matters. It is separate from the Lean verification.
