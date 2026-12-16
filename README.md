# A stress correlation criterion for the Yang–Mills mass gap

**Conditional result in Lean 4.** Given the reconstruction data described below, exponential decay of a single energy-density correlation's second difference implies a positive lower spectral gap in every reconstructed phase. **Proving that decay for the Wilson theory remains open.** This repository does not claim a solution to the Yang–Mills existence and mass gap problem.

## A test using two Wilson partition functions

For spatial side $2H$, put $u=\lfloor c\log H\rfloor$. Let $Z_j$ be the periodic Wilson integral with time length $2j$ in physical units, at the same coupling and spacing in both boxes. The remaining pressure estimate is

$$
\log Z_u-\frac{u}{H}\log Z_H\le\delta\log H
$$

for some $c>0$ and $0\le\delta<1/2$, at arbitrarily large volume indices and then arbitrarily fine meshes for each such volume. The constants and family may depend on the group.

[NativeStress.target_of_matched](yang-mills/native/NativeMatched.lean) proves the exact conditional result. For each qualifying group it suffices to have a November matched run meeting this bound. [The symmetry proof](yang-mills/native/README.md) derives the needed axis exchange from the matching data. [The analytic argument](yang-mills/Count.md) uses the exchange to control the contribution of low-energy transfer states. An [alternative criterion](yang-mills/Count.md#a-test-on-one-normalized-two-section-law) uses only the mutual information between two opposite sections of the shorter box. The matching existence theorem is an explicit hypothesis in `NativeStress.target`. Its full upstream proof and the two-box estimate remain outside this verification.

## A uniform bound on the Wilson pressure

For a periodic four-cube of side $2t$, let $P_\beta(t)=t^{-4}\log Z_\beta(2t)$ and $p_\beta$ be its infinite-volume limit at fixed coupling. [Frost.pressure_rate](yang-mills/FrostSurface.lean) proves $0\le P_\beta(t)-p_\beta\le A/t$ for $\beta\ge1$, $t\ge2$ and $\log\beta\le t$, with $A$ independent of the coupling. The [proof guide](yang-mills/Frost.md) explains how relative entropy cancels a growing factor in the earlier estimate.

The total excess is therefore bounded by $At^3$. A gap would follow from a sufficiently small **absolute** excess on a suitable realized trajectory for each group. [Frost.test_iff](yang-mills/FrostTarget.lean) shows that this sufficient condition can be tested after removing configurations containing large connected sets of high-action plaquettes. The [omitted fraction](yang-mills/FrostRestricted.lean) is at most $1/F$ for the logarithmic cutoff in the guide, where $F$ counts plaquettes. The smallness estimate itself remains open.

## What two independent Wilson configurations can show

[Exchanging links between two copies](yang-mills/Bond.md) gives a [Lean proof of exponential decay](yang-mills/BondConnection.lean) for a finite-lattice log partition ratio when $0\le\beta\le1/100$. At large $\beta$ the best relative error of the [signed approximation](yang-mills/BondProjection.lean) tends to one, even when the number of terms grows with the lattice. [Chess.exponential](yang-mills/ChessObstruction.lean) bounds the error below by $1-2r^{2h}$ for any fixed $0<r<1$ once $\beta$ is large enough, uniformly over the four boxes and every separation $2h$. This rules out the signed exchange criterion on running families. The physical correlation itself remains to be estimated.

The [proof guide](yang-mills/Chess.md) explains why the replicas can be matched even after randomizing the links between the two levels. It also gives a [joint plaquette bound](yang-mills/ChessTail.lean) on every even rectangular torus. For any $\delta>0$ and $q>0$, the probability that all $m$ specified distinct plaquettes have cost at least $\delta$ is at most $q^m$ at sufficiently large $\beta$.

## A pressure test allowing several low-lying states

[The multiplicity test](yang-mills/Cluster.md) allows any fixed integer $k\ge1$. The [conditional proof](yang-mills/ClusterTarget.lean) combines a short-box upper bound with a lower bound at the longest tested time for each transverse box. [Cluster.sign](yang-mills/ClusterExample.lean) shows that the test can cover a suppressed independent sign factor with $k=8$, where the original direct condition fails. [Cluster.target_of_sections](yang-mills/ClusterSections.lean) gives sufficient conditions using an approximation of rank at most $k$ and agreement of nearly uniform labels on opposite sections. Establishing those conditions for the interacting theory remains open.

## How much of the pressure cancels?

[Packing disjoint pairs of opposite sections](yang-mills/Balance.md) gives a bound on the finite-volume error in the log partition function. For a four-cube of side $2t$ and coupling $\beta\ge1$ the original bound grows as $t^3(1+\log\beta)$. [Balance.uniform](yang-mills/BalanceRate.lean) proves convergence per cell at every fixed positive physical size. [Balance.separation](yang-mills/BalanceTarget.lean) shows why the total error can still exceed $1/16000$. Proving a total error at most $1/16000$ at one fixed physical size along a suitable realized trajectory per group would suffice by [Balance.target_of_fixed](yang-mills/BalanceTarget.lean). That estimate remains open.

## A shrinking interval of Wilson actions

For a group with simple Lie algebra, [the action shell](yang-mills/Orbit.md) omits at most a fraction $2e^{-MV}$ of the Wilson weight for any fixed $M>0$ once $\beta$ is sufficiently large, uniformly over rectangular tori with $V$ sites and sides at least two. [Orbit.core_iff](yang-mills/OrbitCore.lean) shows that the existence of a successful bounded-size pressure test is unchanged if both integrals are restricted to this interval. [Orbit.target_of_shell](yang-mills/OrbitCore.lean) gives the exact conditional theorem. The [surface estimate](yang-mills/BalanceRate.lean) also applies to this interval. An absolute bound at the required threshold remains open.

[Gauge fixing](yang-mills/OrbitLoops.lean) also reduces each spatial section from $3V_s$ links to $2V_s+1$ variables without changing its information about the opposite section.

## Dependence between opposite slices

[Two spatial sections of a Wilson box](yang-mills/Slices.md) give a test at the original coupling. The [averaged version](yang-mills/SliceMeanTarget.lean) uses a weighted sum of squared changes in pinned free energies. The [power law version](yang-mills/SliceTail.lean) shows that a bound of $CD/h^4$ on paired link responses would suffice at suitable physical sizes, where $D$ is inverse lattice spacing and $2h$ is the separation in lattice units. [Slice.rate_obstruction](yang-mills/SliceRate.lean) shows why a fixed rate in lattice units cannot hold throughout refinement. Proving the required estimate on a realized family remains open.

A separate [strong-coupling calculation](yang-mills/SliceMixing.md) derives an explicit finite-volume estimate for $18|\beta|<1$. This calculation is outside the Lean audit.

## A reflection test for the interacting Wilson law

[Matched plaquettes](yang-mills/Mirror.md) uses a single weakening parameter. Each plaquette is paired with its reflection across the box. [Mirror.target_of_matched](yang-mills/MirrorTarget.lean) shows that an integral bound suffices on a realized trajectory. [Mirror.short_scale](yang-mills/MirrorTarget.lean) quantifies how often the bound fails at small physical sizes. [Mirror.running_obstruction](yang-mills/MirrorBarrier.lean) proves that a particular upper estimate from homogeneous partition functions is too large at every size on fine meshes. Proving decay of the actual correlation remains open.

## Related finite tests

[Opposite plaquettes](yang-mills/Plaquettes.md) gives a finite-box test involving pairs of elementary plaquettes. The two strips containing them have partially weakened couplings. [Seam.target_of_plaquettes](yang-mills/SeamTarget.lean) gives the precise sufficient estimate and [Seam.short_scale](yang-mills/SeamTarget.lean) proves that it must fail at sufficiently small physical sizes.

[Energy response](yang-mills/Energy.md) describes the first coupling at which the pressure test reaches its threshold. [Flow.energy_witnesses](yang-mills/FlowFrequency.lean) forces positive differences of mean action density on a positive fraction of the dyadic scales, at couplings chosen separately for those scales. [Flow.target_of_energy](yang-mills/FlowRungs.lean) identifies a sufficient upper bound on specific intervals. Establishing either sufficient estimate at the required physical sizes remains open.

## What the test size tells us

[Physical.finite_rate](yang-mills/ScaleFloor.lean) proves that on a realized construction the three-length defect is eventually **at least** $e^{-ML}$ for some finite $M>0$. [Physical.no_early_test](yang-mills/ScaleWindow.lean) therefore rules out successful pressure tests shrinking to zero physical size. A [bounded physical size](yang-mills/Scale.md) would suffice for the gap, even if the lattice side varies with the mesh. Proving that a test succeeds at such a size remains open.

For an [independent sign factor](yang-mills/DiscreteFactor.md), the absolute test can fail at every bounded physical size. [Signs.transfer](yang-mills/SignTransfer.lean) transfers the entire per-group conclusion from the interacting group under explicit projection, cost and Lie-algebra hypotheses. It uses equality of normalized moments at every cutoff and requires no growth estimate on the sign penalty.

## A test at a fixed physical scale

[Pressure.md](yang-mills/Pressure.md) describes a sufficient condition involving only unmarked Wilson partition functions. On a periodic four-cube of physical side $\ell$, call the partition function $Z_\square(\ell)$. At the same mesh and bare coupling, form

$$
\Delta(s)=16\log Z_\square(2s)-\log Z_\square(4s).
$$

[Pressure.measured_double](yang-mills/PressureSeed.lean) proves $\Delta(2s)\le480\Delta(s)^2$ whenever $\Delta(s)\le1/1000$ and $s\ge2$ is an integer. [Pressure.finite_seed](yang-mills/PressureSeed.lean) gives exponential control of the three-length ratio for every larger even physical period. [WilsonStrip.target_of_seed](yang-mills/PressureTarget.lean) gives the exact conditional target. One needs a realized family per simple group and the starting estimate at a fixed $s$ along the required refinements.

## A sufficient test with no field insertions

[WilsonStrip.target_of_defect](yang-mills/ThermalPressure.lean) reduces the exact goal to a realized construction per simple gauge group and an estimate on **three unmarked Wilson partition functions**. At fixed spatial side $L$, mesh and coupling, let $Z(t)$ denote the partition function with time length $t$. The missing estimate is

$$
\frac{Z(L) Z(3L)}{Z(2L)^2}-1 < e^{-mL}
$$

for some fixed $m>0$, at arbitrarily large prescribed periods $L$ and then at arbitrarily fine meshes for each such period. [The proof guide](yang-mills/Thermal.md) gives the precise quantifiers and the finite transfer estimate. [WilsonStrip.rate](yang-mills/ThermalPressure.lean) yields a common gap of at least $m/(24\cosh(10))$ along a successful continuum refinement.

The Lean proof constructs the positive transfer kernel directly from the Wilson law. A four-point function at times $0,2,4,6$ controls the error that vanishes in the volume limit. The quotient before subtracting one is provably at least one. Its required rate of approach to one remains open.

## What the finite Wilson measure gives

[Time reflection positivity](yang-mills/CutPositive.lean) holds for the exact Wilson law on an even torus. For a reflected insertion let $A(t)$ be its real two-point function and $\delta A(t)=A(t)-2A(t+2)+A(t+4)$. The [finite-volume proof](yang-mills/FiniteWilson.md) gives upper bounds at every difference order. It also identifies a specific missing **lower** bound,

$$
(1-q)\delta A(2n)\le\delta^2 A(2n)\quad\text{for a fixed }0<q<1.
$$

At any successful separation, [log-convexity](yang-mills/CutLoss.lean) gives $\delta A(2n)\le q^{n-1}A(2)$ within the allowed window. [CutPredict](yang-mills/CutPredict.lean) expresses this test using only predictions from two spatial slices. [CutObstruction](yang-mills/CutObstruction.lean) proves that a scalar moment sequence passes every binomial upper bound while failing this lower bound. The outstanding step requires more information about the dynamics.

## A test for one gapped phase

A single suitable vacuum per simple gauge group suffices for the [Left To Solve target](https://lefttosolve.com/p/wpc-yang-mills-existence-and-mass-gap/agent.txt). For a specified Wilson limit with the November reconstruction data, [signs_iff_gap](yang-mills/RatioSign.lean#L75) proves that **some phase has a positive gap if and only if a sign criterion holds for finite Wilson expectations**. [The guide](yang-mills/PhaseSelection.md) gives the measurement and its quantifiers. Proving the sign criterion on an actual Yang–Mills trajectory remains open.

* [Reselect.lean](yang-mills/Reselect.lean) verifies that changing the vacuum preserves the required continuum properties, including the centered trace anomaly and a finite positive-energy excitation.
* [SignDegree.lean](yang-mills/SignDegree.lean) shows that restricting how quickly the number of measured pairs can grow forces a common gap in all phases. [RatioCost.lean](yang-mills/RatioCost.lean) quantifies the cost of requiring a fixed positive margin.
* [target_of_one_sign_test](yang-mills/RatioSign.lean#L88) derives the exact goal conditionally on one realization passing the test per simple group. The construction and sign hypotheses are explicit.

## The common-gap theorem

Let $A(n)$ be the unselected Euclidean two-point function of the time-time stress component at physical separation $n$. Define $D(n)=A(n)-2A(n+1)+A(n+2)$. The hypothesis is that, for some $m>0$ and finite $K\geq0$,

$$
D(n)\leq K e^{-mn}
\quad\text{for arbitrarily large positive integers }n.
$$

[WilsonPair.phase_gap](yang-mills/StressGap.lean#L58) proves that every phase has zero spectral projection on the open energy interval

$$
0<E<\frac{m}{6\cosh(10)}.
$$

The gap applies to the full Hilbert space in each phase. [WilsonPair.sparse_iff_common_gap](yang-mills/CommonGap.lean#L66) proves the converse at the level of existence of a positive rate. The converse uses a common gap across all phases. Without assuming the exponential bound, the moment estimates give [$n^2D(n)\to0$](yang-mills/LittleO.lean).

## Assumptions and scope

The input includes [a reconstructed hierarchy](yang-mills/YangMills/CorrelationHierarchy.lean#L117) and [phase reconstruction data](yang-mills/YangMills/VacuumReconstruction.lean#L139). In particular, the proof uses the holomorphic tube with a joint tempered boundary, the full-support phase mixture, locality, positive energy and the Minkowski stress commutator law. The [formalization guide](yang-mills/Formalization.md) maps these steps to the Lean declarations. The [mathematical argument](yang-mills/StressGap.md) includes an optional shear variant outside the checked proof.

[StressTarget.lean](yang-mills/StressTarget.lean) relates the criterion to the [Left To Solve target](https://lefttosolve.com/p/wpc-yang-mills-existence-and-mass-gap/agent.txt). One formulation assumes a realized construction satisfying the decay estimate on one refinement for each simple group. A second takes the [November existence statement](yang-mills/November.lean) as an explicit input. The existence proof itself is outside this build. The earlier [Left To Solve draft reduction](https://github.com/lefttosolve2/open-math-agents/pull/270673) is a separate submission.

## Reproduce the checks

Use a POSIX shell, Git, Python 3.9 or later, `shasum` and Lean via elan. The toolchain and Lake manifest pin Lean 4.33.1 and Mathlib. From the repository root, run

```sh
lake exe cache get
sh yang-mills/check.sh
```

The check script verifies the input hashes, builds in a fresh temporary directory, and audits [1,459 declarations](yang-mills/audit.log). Each uses at most `propext`, `Classical.choice` and `Quot.sound`. The upstream problem statement deliberately contains a placeholder. The reduction uses only its type.

For the additional [kernel replay](yang-mills/verification/replay.log), pass the directory printed on the first line of the check script.

```sh
sh yang-mills/verification/replay.sh /path/to/clean/build
```

The replay checks 5,716 logical constants from 492 local modules. The compiler-generated runtime helper for `prefixMap` is excluded. The logical definition is checked.

## Sources and attribution

This formalization was developed with OpenAI Codex. [Source details](yang-mills/README.md#reproduce-the-checks) and [SHA-256 hashes](yang-mills/sources.sha256) identify the upstream files. The Left To Solve [license](yang-mills/LICENSE) and [notice](yang-mills/NOTICE) and the November interface [license](yang-mills/YangMills/LICENSE) and [notice](yang-mills/YangMills/NOTICE) accompany their respective sources.
