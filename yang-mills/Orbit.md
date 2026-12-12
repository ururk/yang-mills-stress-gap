# Which Wilson configurations matter for the pressure difference?

**A finite-volume result in Lean.** On a rectangular torus with $V$ sites write $E$ for total Wilson action before multiplication by the coupling $\beta$. For a [gauge group with simple Lie algebra](OMAStatements/S_wpc_yang_mills_existence_and_mass_gap.lean) and large $\beta$, the interval

$$
\frac{1}{\beta\log\beta}<\frac{E}{V}\le\frac{(\log\beta)^2}{\beta}
$$

carries all but an arbitrarily small exponential fraction of the Wilson weight. More precisely, fix $M>0$. For every sufficiently large $\beta$ the discarded fraction is at most $2e^{-MV}$, **simultaneously for every rectangular box with all sides at least two**. The threshold can depend on the group and on $M$. See [shell_mass](OrbitShell.lean) and [shell_integral](OrbitShell.lean).

The interval is called the action shell below. It restricts the average of the plaquette costs over the box. Individual plaquettes can have large cost. The estimate alone places no upper bound on the correlation length.

## The remaining test

Use normalized product Haar measure and write $Z(k)$ for the partition function on a periodic four-cube of side $k$ in lattice units. Denote by $Z_{\rm sh}(k)$ the same integral restricted to the shell. Use the same bare coupling on both cubes. Set

$$
\Delta(t)=16\log Z(2t)-\log Z(4t),\qquad
\Delta_{\rm sh}(t)=16\log Z_{\rm sh}(2t)-\log Z_{\rm sh}(4t).
$$

[core_error](OrbitShellLog.lean) proves that $|\Delta(t)-\Delta_{\rm sh}(t)|$ goes to zero uniformly in integer $t\ge2$ as $\beta\to\infty$. This is an **absolute** error estimate, despite both logarithms growing with the number of sites. [running_core](OrbitCore.lean) transfers it to the Wilson trajectory uniformly in the prescribed period.

Let $D=D(N)$ be the inverse mesh. The remaining sufficient input for [target_of_shell](OrbitCore.lean) is the following.

1. For every simple group, supply reference data and one [realized Wilson construction](YangMills/Existence.lean).
2. For this construction, find $K>0$ such that for arbitrarily late volume indices $p$, and then arbitrarily fine mesh indices $N$ at each such $p$, there is an integer $2\le t\le KD$ with $\Delta_{\rm sh}(t)\le1/2000$ at $\beta(N,p)$.

The conclusion has the exact type of the [Left To Solve target](https://lefttosolve.com/p/wpc-yang-mills-existence-and-mass-gap/agent.txt). **The test in step 2 remains open.** The realization data are hypotheses in this development.

### Why the cutoff preserves the bounded-size requirement

For one family satisfying the running hypothesis, these four existence conditions are equivalent. The bounding constant $K$ can change. The equivalence concerns the finite tests. A general converse from a positive mass gap to these tests has not been established.

| Condition on the same trajectory | Threshold | Lean proof |
| --- | --- | --- |
| Ordinary two-cube pressure drop | $\Delta(t)\le1/1000$ | [Physical.PassAt](ScaleWindow.lean) |
| Pressure drop with $E/V\le 1/\sqrt\beta$ | $\le1/2000$ | [window_iff](OrbitWindow.lean) |
| Pressure drop restricted to the action shell, for a simple group | $\le1/2000$ | [core_iff](OrbitCore.lean) |
| Bounded loss for the two spatial sections with a continuous action cutoff | $\le1/120002$ in each of four boxes | [low_iff](OrbitEquivalence.lean) |

For the two hard cutoffs, eventually the absolute error is at most $1/50000$ at every size. A successful restricted test gives an ordinary test at the same $t$. Conversely, if $\Delta(t)\le1/1000$, the [doubling inequality](PressureSeed.lean) gives

$$
\Delta(2t)\le480\Delta(t)^2\le 48/100000 .
$$

Adding $1/50000$ still gives at most $1/2000$. Thus the restricted test succeeds with at most twice the original size bound. The proof keeps the two nested frequency conditions. Passing at a fixed lattice spacing, or merely along one diagonal sequence, would be insufficient.

## Where the two tail bounds come from

### The upper tail

Write $w(u)=1-\operatorname{ReTr}(u)/m$ for the normalized cost in the $m$-dimensional unitary representation. The proof first bounds the Haar probability of a small neighborhood of the identity,

$$
\mu\{w<t\}\ge c\,t^d,\qquad 0<t\le1.
$$

[power_ball](OrbitPacking.lean) uses the real dimension of the ambient matrix space for $d$. The exponent can be wasteful. The proof integrates volumes of small matrix balls around unitary matrices in both orders. An ambient ball which meets the group is contained, on the group, in a translate of a small-cost neighborhood. The bound uses the operator norm and continuity of the trace.

If every link has cost below $\delta/96$, [explicit_neighborhood](OrbitBall.lean) bounds the total energy by $\delta V$. The product Haar probability is the single-link probability to power $4V$. Taking $\delta=96/\beta$ gives [rate](OrbitRate.lean),

$$
-\log Z\le (A+B\log\beta)V,\qquad \beta\ge1,
$$

for group-dependent constants $A>0,B\ge0$. The [mean action per site](OrbitMean.lean) is at most $(A+B\log\beta)/\beta$ by nonnegativity of relative entropy. The [running estimate](OrbitRunning.lean) makes the mean small uniformly over all volumes and periods.

Above the shell, the Boltzmann factor is bounded by $e^{-V(\log\beta)^2}$. Dividing by the lower bound for $Z$ gives the relative contribution

$$
\exp\big((A+B\log\beta-(\log\beta)^2)V\big)\le e^{-MV}
$$

for all sufficiently large $\beta$. This is [above_band](OrbitBand.lean). The related [inverse square root estimate](OrbitTail.lean) gives an explicit relative upper bound $e^{-V\sqrt\beta/2}$ at the wider upper cutoff $1/\sqrt\beta$.

### The lower tail

The [single-link displacement argument](MirrorBarrier.lean) gives an extensive log partition difference between $\beta$ and $2\beta$. Write $F=512(1+e)$. For a simple group at sufficiently large $\beta$, [cooling](OrbitCooling.lean) proves

$$
\log Z(\beta)-\log Z(2^n\beta)\ge\frac{nV}{2F}.
$$

Here the argument of $Z$ denotes the coupling at a fixed volume. The construction in [dyadic_cost](OrbitFlat.lean) controls every $n$ at a single threshold. In particular [flat_cost](OrbitFlat.lean) proves the complementary inequality $aV\log\beta\le-\log Z(\beta)$ for some $a>0$.

Choose a fixed $K=2^n$ with $n/(2F)\ge M+1$. On $E/V\le1/(\beta\log\beta)$ compare the weights at $\beta$ and $K\beta$ using

$$
e^{-\beta E}\le e^{(K-1)V/\log\beta}e^{-K\beta E}.
$$

The relative weight below the shell is therefore at most
$\exp(((K-1)/\log\beta-M-1)V)$, which is at most $e^{-MV}$ eventually. See [cold](OrbitCold.lean) and [below_band](OrbitShell.lean). The fixed choice of $K$ precedes the limit in $\beta$.

### From relative weight to a logarithm

Combining both tails gives $0\le Z-Z_{\rm sh}\le2e^{-MV}Z$. For $e^{-M}\le1/4$, the retained integral is positive and at least $Z/2$. Then

$$
0\le\log Z-\log Z_{\rm sh}\le4e^{-MV}.
$$

This is [shell_log](OrbitShellLog.lean). Each separate logarithm can be approximated to arbitrary absolute accuracy by choosing $M$ first. The finite-size difference **inside the shell** may still be large. The extensive bounds above do not resolve that cancellation.

## Gauge fixing and the two-section test

The [two-section law](Slices.md) is another route to the finite-size estimate. The following results hold before taking any large-$\beta$ limit.

A site gauge $\sigma$ sends a link from $x$ to $y$ to $\sigma(x)U_{xy}\sigma(y)^{-1}$. Each plaquette holonomy changes by conjugation. [energy and act_mp](OrbitAction.lean) prove invariance of the action and of product Haar measure. [freeze_move](OrbitLift.lean) shows that independent transformations on the two spatial sections extend to one on the whole lattice, including the shift of the first section by $2h$. Hence [pin_move](OrbitPins.lean) holds for every assignment, even at individual values of Haar probability zero.

A set of links is called [fixable](OrbitBase.lean) if an arbitrary assignment can be transformed to the identity there. To construct a tree, choose one nonzero coordinate at each nonroot site and take the edge coming from one step lower in that coordinate. The sum of coordinate representatives decreases toward the root. This permits solving for the gauge in order of increasing height.

* For a full torus with $V$ sites [spanning](OrbitGlobal.lean) fixes $V-1$ of its $4V$ links. [fix_law](OrbitHardGauge.lean) preserves the full distribution of any measurable invariant observable. [shell_fix](OrbitShell.lean) applies this to both endpoints of the shell without a continuity assumption on the distribution of the action.
* On a spatial section with $V_s$ sites there are $3V_s$ links. [coordinates](OrbitLoops.lean) leaves $2V_s+1$ to observe. [trim_affinity and trim_info](OrbitFold.lean) show that setting the tree links to identity preserves both the affinity and the mutual information. The other coordinates are integrated with the resulting joint density. Independence of the remaining links is never assumed.
* [target_of_loops](OrbitLoopTarget.lean) permits the weighted sum of squares from [Slices.md](Slices.md) to use only these shorter lists. The tree is held at the identity on each side. A bound of $1/30000$ on the resulting sum in each box would suffice.

### The bounded loss

Let $v(x,y)^2$ be the density of the two sections and let $m(x)^2$ be its marginal, as in [Slices.md](Slices.md). Denote their affinity with the product law by $A$. Define

$$
L(x,y)=\max\left(0,1-\frac{m(x)m(y)}{v(x,y)}\right),\qquad R=E_{v^2} L.
$$

[OrbitLoss](OrbitLoss.lean) proves $0\le L\le1$, $1-A\le R$ and $R^2\le2(1-A)$. [physical](OrbitPhysical.lean) identifies $R$ as an expectation under the full Wilson law. Let $R_c$ denote its version with the integrand multiplied by $\max(0,1-\sqrt\beta\,E/V)$. The denominator remains the ordinary partition function, and the observable still uses the original joint and marginal densities. By [low_compare](OrbitWeak.lean),

$$
1-A\le R_c+\sqrt\beta\,E_{\rm Wilson}[E/V],
\qquad R_c^2\le2(1-A).
$$

The additive term tends to zero uniformly by the mean estimate. [low_fix](OrbitWeak.lean) permits the full lattice tree to be fixed in numerator and denominator. A bound $R_c\le1/120002$ in all four boxes implies the pressure test eventually. Conversely, five doublings from a passing pressure box give a drop at most $10^{-11}$. Since $1-A$ is at most this drop, [full_to_low](OrbitEquivalence.lean) yields the required loss bound at the enlarged size.

## Scope

[too_short](OrbitTarget.lean) excludes the sublevel and bounded-loss tests below some positive physical size on any realized run. The equivalences retain any obstruction to the original test, including the [independent sign example](DiscreteFactor.md) under its stated assumptions. They give no reason to infer a gap from concentration of the action alone. The outstanding estimate must control how the retained fields respond to the global change in the size of the torus.
