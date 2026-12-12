# A Wilson pressure test allowing several low-lying states

A constant multiplicative factor in all the partition functions cancels from the three-length ratio used in the [stress argument](Thermal.md). It survives in the original [two-cube pressure test](Pressure.md). For example, the [independent sign factor](DiscreteFactor.md) can contribute a factor of eight even after its bulk free energy is removed.

[Cluster.target](ClusterTarget.lean) allows a fixed positive integer $k$ in place of one. It proves the exact **conditional** Yang–Mills implication from a small upper error at one physical length and a lower bound tested on longer boxes. Both are scalar partition function inequalities. No exact spectral multiplicity, projection onto a chosen sector, or factorization of the group is required. [Cluster.target_of_sections](ClusterSections.lean) gives sufficient conditions in terms of observations on pairs of sections.

**Open input.** For each group with simple Lie algebra, supply a realized Wilson construction satisfying the tests below. Neither a suitable construction nor the required estimates for a general interacting theory are established here. In particular the lower bound is a substantive hypothesis when $k>1$.

## The finite test

Fix the group, probability Haar law, inverse mesh $D$, and bare coupling $\beta$. For $x\in\mathbb N^4$ with all entries at least two, let $f(x)=\log Z(x)$ on the periodic box of lattice side lengths $2D x_i$. Use the same coupling on every box. Write $C_s$ for the constant box of half-side $s$, $x^{(i)}$ for $x$ with axis $i$ doubled, and

$$
A_i(x)=2f(x)-f(x^{(i)}),\qquad
\Delta(s)=16f(C_s)-f(C_{2s}).
$$

For the positive transfer in direction $i$, the purity is $\exp(-A_i(x))$. Exactly $k$ equal nonzero weights would give $A_i(x)=\log k$. The conditions below allow errors of either sign.

Choose integers $k\ge1$ and $s\ge2$. Set $C=2k(k+1)^4$ and $F=16(C+1)$. Choose any $0<q\le1/2$ with

$$
64F s^4 q^s\le 1/2000.
$$

[Cluster.choose](ClusterSeed.lean) proves that such a choice exists. For an even physical period $L=2H$ with $H\ge s$, put $b=3H$ and $\varepsilon=q^{2b}$.

| Test | Required inequality | Boxes |
| --- | --- | --- |
| Short | $F(\Delta(s)-15\log k)\le1/2000$ | Two cubes |
| Long | $A_i(x)\ge\log k-\varepsilon$ | Each axis $i$, $x_i=2b$ and $2\le x_j\le2b$ in all other directions |

The [Lean definition](ClusterBase.lean) includes every shorter length in the long test. [Cluster.gap_mono and Cluster.at_end](ClusterEnd.lean) prove that the displayed endpoint suffices. The transverse lengths still vary. If $Z(T)$ has physical time length $T$ and the three spatial sides have physical length $L$, [Cluster.finite](ClusterSeed.lean) gives

$$
\frac{Z(L)Z(3L)}{Z(2L)^2}-1
< \exp\left(-\frac{\log 2}{4s}L\right).
$$

In the running theory $k,s,q$ are fixed while $D=D(N)$, $\beta=\beta(N,p)$ and $L=L(p)$ vary. Both tests must hold together at arbitrarily late periods $p$ and then arbitrarily fine meshes $N$ at each such $p$. Alternatively, at each selected period one may obtain both tests on arbitrarily fine meshes for every positive tolerance in the long test. [Cluster.of_arbitrary](ClusterTarget.lean) chooses a suitable tolerance separately for each period. The required error may be extremely small. A joint diagonal sequence alone is insufficient.

## Why the upper error improves

[Cluster.moment](ClusterMoment.lean) is the finite-dimensional calculation. Normalize nonnegative weights to $\sum_j u_j=k$, and put $S=\sum_j u_j^2$ and $R=\sum_j u_j^4$. Then

$$
S^2-kR\le 2k(k+1)^4(k-S)^2 .
$$

Only the case $kR<S^2$ needs a proof. Summing $u(u-a)^2(u+2a)\ge0$ at $a=S/k$ gives $R\ge S^3/k^2$, hence $S\le k$ and $R\le S$. At $a=1$ it gives $\sum u(u-1)^2(u+2)=R-3S+2k\le2(k-S)$. The entries at most $k/(k+1)$ have total mass at most $(k+1)^2(k-S)$, so their second moment is at most the square of this bound. There are at most $k$ larger entries. Cauchy–Schwarz bounds their squared second moment by $kR$. This is the step using integrality of $k$.

[Cluster.trace](ClusterTrace.lean) passes the homogeneous inequality to the continuous transfer by a common sequence of finite grids. For $z=Z_n$, $y=Z_{2n}$ and $w=Z_{4n}$ at fixed transverse sizes, this yields

$$
y^2-kw\le C(z^2/k-y)^2 .
$$

For $d_i(x)=A_i(x)-\log k$, [Cluster.axis](ClusterAxis.lean) gives

$$
|d_i(x)|\le a,\quad Fa\le1/10
\quad\Longrightarrow\quad d_i(x^{(i)})\le 8C a^2 .
$$

This is a **one-sided** improvement. The next defect can be negative. A large negative value corresponds to a purity above $1/k$, which can occur if the largest weights separate. The long test controls this possibility over the finite range needed in the proof.

## Allowing errors at a finite cutoff

Let $V(x)=\prod_i x_i$ in half-side units. Define a corrected pressure per cell

$$
P(x)=F\left(\frac{f(x)-\log k}{V(x)}+\sum_i q^{x_i}\right).
$$

[Cluster.slope](ClusterSlope.lean) proves a log-convexity inequality. If only one axis grows from $m$ to $n$, it gives
$(n-m)A_i(y)\le n f(x)-m f(y)$ for the endpoint $y$. With the long test, the geometrically decaying correction makes $P$ nonincreasing [throughout the required range](ClusterMono.lean).

Its one-axis cost $2V(x)(P(x)-P(x^{(i)}))$ equals $F(d_i(x)+a_i(x))$ with

$$
a_i(x)=2V(x)(q^{x_i}-q^{2x_i}).
$$

[Cluster.bump_bounds](ClusterPad.lean) proves $a_i(x)\ge 2\varepsilon$ for $x\le C_{2b}$ and $a_i(x^{(i)})\le a_i(x)^2$. Thus $|d_i|\le d_i+a_i$ and $a_i\le 2(d_i+a_i)$. Together with the moment bound this yields the quadratic pressure law. [Cluster.law](ClusterClip.lean) extends it to all lengths by clipping the **arguments** of $P$ at $b$. No lower bound at arbitrarily large time on a fixed finite lattice is imposed.

The short test and the choice of $q$ give a corrected cube drop at most $1/1000$. The earlier [doubling and interpolation proof](PressureDecay.lean) then applies. A [last slope comparison](ClusterSeed.lean) from $2H$ to $3H$ bounds the uncorrected three-length log ratio. In this final difference both the extensive term and the additive constant cancel.

## Tests using opposite sections

Take $s=2h$. In each box with an even tested length, use the [two-step amplitude](ClusterWave.lean) $v(x,y)>0$ of two opposite spatial sections. In this section $x,y$ denote boundary assignments and $\nu$ denotes their common reference measure. The joint density is $v^2$ with $\int v^2=1$. The purity is the integral of the squared Gram kernel

$$
G(x,z)=\int v(x,y)v(z,y)\,d\nu(y),\qquad Q=\int G(x,z)^2\,d\nu(x)d\nu(z).
$$

[Cluster.gap_eq](ClusterWave.lean) identifies the offset $d_i$ before adding the geometric correction with $-\log Q-\log k$.

### Short boxes

Double the four axes in order starting from $C_s$. In each of the four boxes before its next doubling, seek continuous real functions $u_1,\ldots,u_k$ such that

$$
T(x,y)=\sum_{j=1}^k u_j(x)u_j(y),\qquad
\int T^2\le1,\qquad \int vT\ge1-\frac{1}{240000F}.
$$

All two-variable integrals use $\nu\otimes\nu$. The functions may differ across boxes. [Cluster.rank_norm](ClusterRankNorm.lean) proves $(\int vT)^4\le kQ$ by Cauchy–Schwarz. Indeed $\sum_j\int u_j^2\le\sqrt{k}$ follows from expanding $\int T^2$ and keeping its diagonal terms. [Cluster.short_start](ClusterShort.lean) sums the four axis costs with weights $8,4,2,1$ to give the short test.

### Long boxes

For each endpoint box choose continuous label probabilities $L_1(x),\ldots,L_k(x)$, nonnegative with sum one. Let $m_j$ denote the marginal probability of label $j$. For two independently sampled labels conditional on the two sections, the disagreement probability is

$$
e=\int v(x,y)^2\left(1-\sum_j L_j(x)L_j(y)\right)d\nu(x)d\nu(y).
$$

[Cluster.purity_labels](ClusterLeak.lean) proves $Q\le\sum_j m_j^2+4e$. Inside the Gram integral, the square root of the disagreement for $x,z$ is bounded by the sum of the corresponding square roots for $x,y$ and $z,y$. Apply Cauchy–Schwarz to the [two resulting terms](ClusterLabel.lean). This step uses the integration variable $y$ and requires no assumptions about the law of three sections. Consequently

$$
k\left(\sum_j m_j^2+4e\right)\le1+\varepsilon
$$

suffices for the [long test](ClusterFloor.lean). This demands both near-uniform labels and very small disagreement. At $k=1$ a constant label suffices. Constructing useful labels for $k>1$ and proving the short approximation simultaneously are open tasks.

## Checks against the previous tests

* [Cluster.direct](ClusterExample.lean) turns the original direct condition at $s$ into the new test with $k=1$ at $32s$. Five dyadic improvements absorb the conservative constants.
* [Cluster.sign](ClusterExample.lean) assumes the split law, running and suppression hypotheses in [the sign example](DiscreteFactor.md). If the interacting factor passes the original test at $s$ at the induced coupling, the full group passes the new test with $k=8$ at $32s$, even though it fails the original direct condition at every fixed size. This implication concerns the pressure tests. It does not construct the interacting solution.

The use of purity to study near-degeneracy has precedent in [Grover's extensions of the Haldane gap proof](https://arxiv.org/abs/2611.07400). The code here verifies a moment inequality, a finite-range correction and two-section criteria for the Wilson interface used by this repository. No general spectral splitting estimate for Yang–Mills is asserted.
