# Wilson pressure and high-action plaquettes

Consider the four-dimensional periodic Wilson law with normalized product Haar measure. Write $w(v)=1-\operatorname{Re}\operatorname{tr}(v)/d$ for the cost in the given $d$-dimensional unitary representation, $w_p$ for the cost of the holonomy around plaquette $p$, and $Z_\beta$ for the integral of $\exp(-\beta\sum_p w_p)$. The constants below may depend on the representation. They are independent of the periods and of $\beta$ in the stated ranges.

## What the estimates buy

On cubes of lattice side $2t$, use the [pressure normalization](Balance.md) of sixteen sites per cell,

$$
P_\beta(t)=t^{-4}\log Z_\beta(2t),\qquad
p_\beta=\lim_{u\to\infty}P_\beta(u).
$$

[Frost.pressure_rate](FrostSurface.lean) gives a constant $A>0$ such that for all $\beta\ge1$ and integers $t\ge2$ with $\log\beta\le t$,

$$
0\le P_\beta(t)-p_\beta\le A/t.
$$

The earlier bound had a coefficient growing as $1+\log\beta$. On a family satisfying WilsonData, [Frost.physical_rate](FrostSurface.lean) gives this new bound for every fixed $a>0$, eventually in the mesh index $N$, simultaneously for all volume indices $p$ and all $t\ge2$ with $t\ge aD(N)$. Here $D(N)$ is inverse lattice spacing.

**The total excess can still be as large as the bound $At^3$ allows.** The [sufficient gap criterion](BalanceTarget.lean) asks for total excess at most $1/16000$ at a fixed physical size along suitable refinements of a realized family. The last section below shows exactly what can be removed from the Wilson measure when trying to prove that estimate.

## Compare the same box at two couplings

Let $V$ be the number of sites, $L_3$ the time period, $\rho=V^{-1}\mathbb E_\beta\sum_p w_p$ and $z(b)=\int\exp(-b w(v))\,d\mu(v)$ for Haar probability $\mu$. A direct comparison to the product Haar prior can cost order $V\log\beta$. The following comparisons keep the leading powers of $z$ on both sides.

1. [Embed the group](FrostGeometry.lean) into a finite-dimensional real inner product space with $\|f(v)-f(u)\|^2=(\beta/4)w(u^{-1}v)$. For an arbitrary Gaussian center take a closest point in the compact image. The triangle inequality increases distances by a factor of at most two. Haar translation and a [Gaussian integral comparison](FrostGaussian.lean) give [a uniform ratio](FrostDoubling.lean) $z(\beta/2)\le C z(24\beta)$.
2. [Fix a spanning tree](FrostFloor.lean). This leaves $3V+1$ free links. The plaquette cost is at most four times the sum of the four link costs and each link appears six times, counting multiplicities. Thus $Z_\beta\ge z(24\beta)^{3V+1}$.
3. [Retain only temporal plaquettes](FrostLayers.lean) that do not wrap in time. Integrate the links in [layer order](FrostPeel.lean). Each integration supplies a factor $z(\beta/2)$, giving $Z_{\beta/2}\le z(\beta/2)^n$ with $n=3V(1-1/L_3)$.

More generally, [Frost.budget](FrostMean.lean) proves for $\beta\ge1$, $1\le L\le V$, $\log\beta\le L$ and any integer $0\le n\le3V$ with $(3V-n)L\le3V$,

$$
n\log z(\beta/2)-\log Z_\beta\le K V.
$$

The [one-link logarithm](FrostLog.lean) costs at most a constant times $1+\log\beta$ for each missing factor. Taking $L=L_3$, the [coupling comparison and mean bound](FrostMean.lean) give

$$
\log Z_{\beta/2}-\log Z_\beta\le KV,\qquad (\beta/2)\rho\le K .
$$

## Opposite sections

Use the four [section boxes](SlicePressure.lean) with time period $4h$, where $h\ge1$ is an integer. For $i=0,1,2,3$, exactly $i$ spatial periods are $8h$ and the remaining ones are $4h$. Let $I$ be the mutual information between spatial links at times $h$ and $3h$, and $m$ the relative entropy of one section with respect to its Haar prior. Put $q=2h$, $c=\log z(\beta/2)$ and $b=(\beta/2)\rho$.

[Multiply the joint densities](FrostTrial.lean) of $q$ translates of the pair. These translates use disjoint sets of links. Multiply again by the product of $\exp(-\beta w_p/2)/z(\beta/2)$ over the $u$ faces in directions $(2,3)$ that do not wrap in direction 2. Integrating temporal links leaves the first product unchanged. The analogous test on a single section uses $s$ nonwrapping faces of orientations $(0,2)$ and $(1,2)$ there. The two [relative entropy inequalities](FrostSeparate.lean) are

$$
u(-c-b)+q(I+2m)+2bV\le-\log Z_\beta,\qquad s(-c-b)\le m .
$$

The [face count](FrostSlice.lean) gives $n=u+2qs\le3V$ and $(3V-n)L_2\le3V$. When $\beta\ge1$ and $\log\beta\le4h$, both $L_2$ and $L_3$ meet the length condition. Consequently

$$
qI\le nc-\log Z_\beta+(n-2V)b\le 2KV.
$$

[Frost.information_uniform](FrostInfo.lean) obtains $I\le32K\,2^i(2h)^3$. Combining the four one-axis doubling estimates bounds $16\log Z_\beta(2t)-\log Z_\beta(4t)$ for even $t=2h$. [Summing over dyadic sizes](FrostPressure.lean) and using monotonicity for odd sizes gives the claimed pressure bound.

## Which rare configurations can be discarded?

Assume all periods are even, $\beta\ge1$ and $\log\beta\le L_3$. The [reflection argument](Chess.md) applied at a smaller tilt and the coupling comparison give [the exponential moment](FrostTilt.lean) for every set $S$ of distinct plaquettes,

$$
\mathbb E_\beta\exp\left(\frac\beta8\sum_{p\in S}w_p\right)\le e^{K|S|}.
$$

Hence for $x\ge0$, [Frost.scaled_tail](FrostLocal.lean) bounds the probability that **every** face in $S$ has cost at least $(8K+x)/\beta$ by $\exp(-x|S|/8)$. Faces may share links.

A separate application concerns [thin loops](FrostRibbon.lean). A $1\times k$ rectangle in the $(0,1)$ plane has cost at most $k$ times the sum of the costs of its $k$ faces. For $1\le k\le L_1$ and $k^2\le\beta\delta/(16K)$, [Frost.ribbon_tail](FrostLoops.lean) bounds the probability that all $r$ loops with pairwise disjoint face sets have cost at least $\delta$ by $\exp(-r\beta\delta/(16k))$. This estimate concerns narrow strips. It gives no confinement estimate for macroscopic loops.

Call a face bad if $w_p\ge M/\beta$, with $M\ge8K+8(\log 576+1)$. Two faces touch when they share a link. A connected set of at least $n\ge1$ faces contains a connected subset of size $n$. With $F$ faces in the box, [walks with at most 24 choices per step](FrostAnimals.lean) cover all such subsets in at most $F\,576^n$ possibilities. A union bound gives [discarded Wilson probability](FrostRestricted.lean) at most $F e^{-n}$.

For each cube set $F=6(2t)^4$ and $n=\lceil2\log F\rceil+1$. Let $R_\beta^M(t)$ be the log of the integral **restricted to configurations having no connected set of $n$ or more bad faces**, with the original Haar prior. The [cutoff](FrostCutoff.lean) makes the omitted fraction at most $1/F$. [Frost.restricted_bound](FrostTarget.lean) proves positivity of the restricted integral and

$$
0\le \log Z_\beta(2t)-R_\beta^M(t)\le 2/F
$$

for every sufficiently large $M$, all $\beta\ge1$, $t\ge2$ and $\log\beta\le t$. This is an absolute bound on the log integral, before division by volume.

## The remaining test

[Frost.test_iff](FrostTarget.lean) proves the following equivalence under WilsonData. The [fixed physical size criterion](BalanceWindow.lean) holds if and only if for arbitrarily large $M$ there exists an integer $H\ge2$ such that for arbitrarily large $p$ and then arbitrarily large $N$,

$$
16R_\beta^M(HD)-R_\beta^M(2HD)\le 1/2000,\qquad
\beta=\beta(N,p),\quad D=D(N).
$$

Both integrals use the same coupling. The test is one-sided and $H$ can depend on $M$. The [stability proof](FrostStability.lean) uses the vanishing log error in the forward comparison and the previously proved small-tail consequence of the unrestricted criterion in the reverse comparison. It does not assume reflection positivity for the restricted law.

[Frost.target_of_restricted](FrostTarget.lean) gives the exact Left To Solve target **conditional on** a realizing construction satisfying this test for every qualifying group. Large connected regions of high action can be excluded. Controlling dependence across the remaining configurations at fixed physical separation is still open.
