# How much of the Wilson pressure cancels?

On a periodic four-cube of side $2t$ in lattice units, let $Z_\beta(2t)$ be the partition function with normalized product Haar measure. For integers $t\ge2$, write

$$
P_\beta(t)=\frac{\log Z_\beta(2t)}{t^4},\qquad
p_\beta=\lim_{u\to\infty}P_\beta(u),\qquad
R_\beta(t)=\log Z_\beta(2t)-t^4 p_\beta .
$$

A cell in this normalization contains sixteen sites. The limit uses **fixed** bare coupling. [Balance.thermo](BalanceThermo.lean) proves existence for every real $\beta$, by monotonicity from the transfer representation and a lower bound from compactness. The definition of [total](BalanceDecay.lean) is $R_\beta(t)=t^4(P_\beta(t)-p_\beta)$.

**Proved at weak coupling.** For group-dependent constants $A>0$ and $B\ge0$, simultaneously for all $\beta\ge1$ and $t\ge2$,

$$
0\le P_\beta(t)-p_\beta\le\frac{4(A+B\log\beta)}{t}.
$$

Thus the total excess is bounded by $4(A+B\log\beta)t^3$. This [surface bound](BalanceRate.lean) uses no mass gap or continuum reconstruction. For groups with simple Lie algebra it also controls the finite difference restricted to the [action shell](Orbit.md) at sufficiently large coupling.

[Frost.pressure_rate](FrostSurface.lean) removes the factor growing with $\log\beta$ when $\log\beta\le t$. The [proof guide](Frost.md) gives the sharper estimate and a restriction of the fixed-size test.

**Still needed.** Let $D=D(N)$ be the inverse mesh. One sufficient estimate is

$$
R_{\beta(N,p)}(HD)\le\frac{1}{16000}
$$

for a **fixed** integer $H\ge2$, at arbitrarily late period indices $p$ and, for each such $p$, arbitrarily fine mesh indices $N$. The side in physical units is always $2H$. The choice of $H$ may depend on the group and the realization. The [conditional theorem](BalanceTarget.lean) needs a realized Wilson construction with this property for every simple group. Supplying the constructions and proving the bound remain open here.

## Why the surface bound holds

### Fit all the disjoint pairs into the same box

Consider the four boxes obtained while doubling the axes one at a time. First take even $t=2h$. In box $i=0,1,2,3$, the current axis has length $2t$ and $i$ other axes have already doubled. Its volume is $V_i=16\cdot2^i t^4$ sites. For two opposite spatial sections perpendicular to the current axis write

* $J$ for their joint density under the Wilson law, relative to independent reference measures,
* $I_i$ for their mutual information,
* $M_i$ for the relative entropy of one section against its reference measure.

The [pair identity](BalancePair.lean) is $\mathbb E_{\rm Wilson}\log J=I_i+2M_i$, with $M_i\ge0$. The two marginals agree by the symmetry of the transfer kernel. [Balance.log_mean](BalanceSection.lean) identifies this expectation on the original lattice, including the precise section offsets.

Translate the pair through $t$ consecutive positions and multiply the resulting densities. Each spatial link occurs in only one pair. Under product Haar measure $\nu$, the product $Q$ therefore integrates to one. [Balance.pack](BalancePack.lean) proves this by resampling disjoint coordinate sets. It requires no independence under the Wilson law.

For the full Wilson density $f=e^{-\beta E}/Z_i$ relative to $\nu$, integrate $f\log Q\le f\log f+Q-f$. Translation invariance gives the [entropy inequality](BalanceSurface.lean)

$$
t(I_i+2M_i)+\beta\,\mathbb E_{\rm Wilson} E\le-\log Z_i.
$$

This argument accounts for all $t$ pairs using one copy of the full relative entropy. Dropping the two nonnegative terms at $\beta\ge1$ and applying the [Haar ball estimate](OrbitRate.lean) gives

$$
I_i\le 16\cdot 2^i t^3(a+b\log\beta).
$$

### Sum the four costs

Writing $Z_4=Z_\beta(4t)$, the [transfer comparison](SlicePressure.lean) gives $2\log Z_i-\log Z_{i+1}\le 2I_i$. The four terms enter with weights $8,4,2,1$. The factor $2^i$ in the volumes cancels the decrease in these weights. [Balance.surface](BalanceSurface.lean) gives, for even $t$,

$$
\begin{aligned}
\Delta_\beta(t)&=16\log Z_\beta(2t)-\log Z_\beta(4t)\\
&=16t^4(P_\beta(t)-P_\beta(2t))\\
&\le 1024(a+b\log\beta)t^3 .
\end{aligned}
$$

Take $A=64a$ and $B=64b$. Sum the successive differences of $P$ at $t,2t,4t,\ldots$. The [geometric estimate](BalanceLimit.lean) gives $P_\beta(t)-p_\beta\le2(A+B\log\beta)/t$ for even $t$. Monotonicity and rounding down to the nearest even integer [give the stated bound](BalanceAreaLimit.lean) for every $t\ge2$.

For a group with simple Lie algebra, let $\Delta_{\rm sh}$ use the two shell integrals at the same $\beta$. [Balance.shell_surface](BalanceRate.lean) proves that for each $\varepsilon>0$, eventually in $\beta$, uniformly for all $t\ge2$,

$$
-\varepsilon<\Delta_{\rm sh}(t)<64(A+B\log\beta)t^3+\varepsilon .
$$

Here the proof transfers the ordinary pressure bound using an absolute error estimate on both logarithms. It does not assume reflection positivity of the restricted measure.

## Why a very small excess at one size suffices

[Balance.lower and Balance.upper](BalanceThermo.lean) give the following bounds.

* Always, $0\le\Delta_\beta(t)\le16R_\beta(t)$.
* If $\Delta_\beta(t)\le 1/1000$, then $R_\beta(t)\le\Delta_\beta(t)/15$.

For the second inequality the [squaring estimate](PressureSeed.lean) forces every subsequent dyadic drop to be at most the initial drop. The ratio between consecutive volume factors is sixteen. Summing the geometric series gives the factor $1/15$. Keeping the squaring at each step and interpolating by monotonicity, [Balance.decay](BalanceDecay.lean) proves that if $\Delta_\beta(s)\le1/1000$ then

$$
0\le R_\beta(t)\le\exp\left(-\frac{(\log 2)t}{2s}\right)\qquad(t\ge s).
$$

In particular, for one running family the following tests are equivalent. Each uses the nested frequencies in $p$ and then $N$ above.

1. There exists $K>0$ such that some $2\le s\le KD$ has $\Delta_\beta(s)\le1/1000$. The choice of $s$ may depend on $p,N$.
2. There exists an integer $H\ge2$ with $R_\beta(HD)\le1/16000$.
3. For every $\varepsilon>0$ there exists an integer $H\ge2$ such that $R_\beta(t)<\varepsilon$ simultaneously for all $t\ge HD$.

For $1\Rightarrow3$, choose $H\ge K$ large enough that $\exp(-(\log 2)H/(2K))<\varepsilon$. For $3\Rightarrow2$, take $\varepsilon=1/16000$. For $2\Rightarrow1$, apply $\Delta\le16R$. See [BalanceWindow](BalanceWindow.lean). These are sufficient tests for the reconstructed theory. Their necessity for a positive spectral gap has not been proved.

## What fails under refinement

[Balance.uniform](BalanceRate.lean) proves that at the prescribed running coupling, $P_\beta(t)-p_\beta$ tends to zero uniformly in all periods and all $t\ge cD$ for every fixed $c>0$. The denominator $D$ outgrows the logarithm of the coupling.

[Balance.separation](BalanceTarget.lean) also proves a limitation on **every realized construction**. There exists $a>0$ such that, for each $\varepsilon>0$, eventually in $p$ and then eventually in $N$, some $aD/2\le t\le aD$ has

$$
0\le P_\beta(t)-p_\beta<\varepsilon,\qquad R_\beta(t)>1/16000 .
$$

This uses the earlier [lower bound on the physical size of a passing test](ScaleWindow.lean). Thus small pressure error per cell can coexist with failure of the absolute test at a physical size bounded away from zero. At $t=HD$ the missing upper bound must control a correction of order $t^{-4}$ per cell with a small coefficient. The entropy bound above controls order $(1+\log\beta)/t$. It leaves the dependence of distant sections unresolved.
