# Yang–Mills existence and mass gap

**The positive lower gap remains open.** The new local results connect the [November existence theorem](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/Comparators/Existence/Solution.lean#L27-L29) to the exact [Left To Solve problem](https://lefttosolve.com/p/wpc-yang-mills-existence-and-mass-gap/agent.txt). The theorem is an explicit input to the Lean proofs. Its full proof was not built here.

## A test using two Wilson partition functions

For spatial side $2H$, put $u=\lfloor c\log H\rfloor$. Let $Z_j$ be the periodic Wilson integral with time length $2j$ in physical units, at the same coupling and spacing in both boxes. The remaining pressure estimate is

$$
\log Z_u-\frac{u}{H}\log Z_H\le\delta\log H
$$

for some $c>0$ and $0\le\delta<1/2$, at arbitrarily large volume indices and then arbitrarily fine meshes for each such volume. The constants and family may depend on the group.

[NativeStress.target_of_matched](native/NativeMatched.lean) proves the exact conditional result. For each qualifying group it suffices to have a November matched run meeting this bound. [The symmetry proof](native/README.md) derives the needed axis exchange from the matching data. [The analytic argument](Count.md) uses the exchange to control the contribution of low-energy transfer states. An [alternative criterion](Count.md#a-test-on-one-normalized-two-section-law) uses only the mutual information between two opposite sections of the shorter box. The matching existence theorem is an explicit hypothesis in `NativeStress.target`. Its full upstream proof and the two-box estimate remain outside this verification.

## A uniform bound on the Wilson pressure

For a periodic four-cube of side $2t$, let $P_\beta(t)=t^{-4}\log Z_\beta(2t)$ and $p_\beta$ be its infinite-volume limit at fixed coupling. [Frost.pressure_rate](FrostSurface.lean) proves $0\le P_\beta(t)-p_\beta\le A/t$ for $\beta\ge1$, $t\ge2$ and $\log\beta\le t$, with $A$ independent of the coupling. The [proof guide](Frost.md) explains how relative entropy cancels a growing factor in the earlier estimate.

The total excess is therefore bounded by $At^3$. A gap would follow from a sufficiently small **absolute** excess on a suitable realized trajectory for each group. [Frost.test_iff](FrostTarget.lean) shows that this sufficient condition can be tested after removing configurations containing large connected sets of high-action plaquettes. The [omitted fraction](FrostRestricted.lean) is at most $1/F$ for the logarithmic cutoff in the guide, where $F$ counts plaquettes. The smallness estimate itself remains open.

## What two independent Wilson configurations can show

[Exchanging links between two copies](Bond.md) gives a [Lean proof of exponential decay](BondConnection.lean) for a finite-lattice log partition ratio when $0\le\beta\le1/100$. At large $\beta$ the best relative error of the [signed approximation](BondProjection.lean) tends to one, even when the number of terms grows with the lattice. [Chess.exponential](ChessObstruction.lean) bounds the error below by $1-2r^{2h}$ for any fixed $0<r<1$ once $\beta$ is large enough, uniformly over the four boxes and every separation $2h$. This rules out the signed exchange criterion on running families. The physical correlation itself remains to be estimated.

The [proof guide](Chess.md) explains why the replicas can be matched even after randomizing the links between the two levels. It also gives a [joint plaquette bound](ChessTail.lean) on every even rectangular torus. For any $\delta>0$ and $q>0$, the probability that all $m$ specified distinct plaquettes have cost at least $\delta$ is at most $q^m$ at sufficiently large $\beta$.

## A pressure test allowing several low-lying states

[The multiplicity test](Cluster.md) allows any fixed integer $k\ge1$. The [conditional proof](ClusterTarget.lean) combines a short-box upper bound with a lower bound at the longest tested time for each transverse box. [Cluster.sign](ClusterExample.lean) shows that the test can cover a suppressed independent sign factor with $k=8$, where the original direct condition fails. [Cluster.target_of_sections](ClusterSections.lean) gives sufficient conditions using an approximation of rank at most $k$ and agreement of nearly uniform labels on opposite sections. Establishing those conditions for the interacting theory remains open.

## How much of the pressure cancels?

[Packing disjoint pairs of opposite sections](Balance.md) gives a bound on the finite-volume error in the log partition function. For a four-cube of side $2t$ and coupling $\beta\ge1$ the original bound grows as $t^3(1+\log\beta)$. [Balance.uniform](BalanceRate.lean) proves convergence per cell at every fixed positive physical size. [Balance.separation](BalanceTarget.lean) shows why the total error can still exceed $1/16000$. Proving a total error at most $1/16000$ at one fixed physical size along a suitable realized trajectory per group would suffice by [Balance.target_of_fixed](BalanceTarget.lean). That estimate remains open.

## A shrinking interval of Wilson actions

For a group with simple Lie algebra, [the action shell](Orbit.md) omits at most a fraction $2e^{-MV}$ of the Wilson weight for any fixed $M>0$ once $\beta$ is sufficiently large, uniformly over rectangular tori with $V$ sites and sides at least two. [Orbit.core_iff](OrbitCore.lean) shows that the existence of a successful bounded-size pressure test is unchanged if both integrals are restricted to this interval. [Orbit.target_of_shell](OrbitCore.lean) gives the exact conditional theorem. The [surface estimate](BalanceRate.lean) also applies to this interval. An absolute bound at the required threshold remains open.

[Gauge fixing](OrbitLoops.lean) also reduces each spatial section from $3V_s$ links to $2V_s+1$ variables without changing its information about the opposite section.

## Dependence between opposite slices

[Two spatial sections of a Wilson box](Slices.md) give a test at the original coupling. The [averaged version](SliceMeanTarget.lean) uses a weighted sum of squared changes in pinned free energies. The [power law version](SliceTail.lean) shows that a bound of $CD/h^4$ on paired link responses would suffice at suitable physical sizes, where $D$ is inverse lattice spacing and $2h$ is the separation in lattice units. [Slice.rate_obstruction](SliceRate.lean) shows why a fixed rate in lattice units cannot hold throughout refinement. Proving the required estimate on a realized family remains open.

A separate [strong-coupling calculation](SliceMixing.md) derives an explicit finite-volume estimate for $18|\beta|<1$. This calculation is outside the Lean audit.

## A reflection test for the interacting Wilson law

[Matched plaquettes](Mirror.md) uses a single weakening parameter. Each plaquette is paired with its reflection across the box. [Mirror.target_of_matched](MirrorTarget.lean) shows that an integral bound suffices on a realized trajectory. [Mirror.short_scale](MirrorTarget.lean) quantifies how often the bound fails at small physical sizes. [Mirror.running_obstruction](MirrorBarrier.lean) proves that a particular upper estimate from homogeneous partition functions is too large at every size on fine meshes. Proving decay of the actual correlation remains open.

## Related finite tests

[Opposite plaquettes](Plaquettes.md) gives a finite-box test involving pairs of elementary plaquettes. The two strips containing them have partially weakened couplings. [Seam.target_of_plaquettes](SeamTarget.lean) gives the precise sufficient estimate and [Seam.short_scale](SeamTarget.lean) proves that it must fail at sufficiently small physical sizes.

[Energy response](Energy.md) describes the first coupling at which the pressure test reaches its threshold. [Flow.energy_witnesses](FlowFrequency.lean) forces positive differences of mean action density on a positive fraction of the dyadic scales, at couplings chosen separately for those scales. [Flow.target_of_energy](FlowRungs.lean) identifies a sufficient upper bound on specific intervals. Establishing either sufficient estimate at the required physical sizes remains open.

## What the test size tells us

[Physical.finite_rate](ScaleFloor.lean) proves that on a realized construction the three-length defect is eventually **at least** $e^{-ML}$ for some finite $M>0$. [Physical.no_early_test](ScaleWindow.lean) therefore rules out successful pressure tests shrinking to zero physical size. A [bounded physical size](Scale.md) would suffice for the gap, even if the lattice side varies with the mesh. Proving that a test succeeds at such a size remains open.

For an [independent sign factor](DiscreteFactor.md), the absolute test can fail at every bounded physical size. [Signs.transfer](SignTransfer.lean) transfers the entire per-group conclusion from the interacting group under explicit projection, cost and Lie-algebra hypotheses. It uses equality of normalized moments at every cutoff and requires no growth estimate on the sign penalty.

## A test at a fixed physical scale

[Pressure.md](Pressure.md) describes a sufficient condition involving only unmarked Wilson partition functions. On a periodic four-cube of physical side $\ell$, call the partition function $Z_\square(\ell)$. At the same mesh and bare coupling, form

$$
\Delta(s)=16\log Z_\square(2s)-\log Z_\square(4s).
$$

[Pressure.measured_double](PressureSeed.lean) proves $\Delta(2s)\le480\Delta(s)^2$ whenever $\Delta(s)\le1/1000$ and $s\ge2$ is an integer. [Pressure.finite_seed](PressureSeed.lean) gives exponential control of the three-length ratio for every larger even physical period. [WilsonStrip.target_of_seed](PressureTarget.lean) gives the exact conditional target. One needs a realized family per simple group and the starting estimate at a fixed $s$ along the required refinements.

## Three unmarked partition functions

[Thermal.md](Thermal.md) gives a reduction whose input estimate requires no field insertions. For fixed spatial size, coupling and mesh, [WilsonStrip.defect_nonneg](ThermalPressure.lean) proves $Z(L)Z(3L)/Z(2L)^2-1\ge0$, where the argument is physical time length. [WilsonStrip.target_of_defect](ThermalPressure.lean) derives the exact target assuming one realized family per simple group and an exponential upper bound on this quantity along the specified nested subsequences. Proving that bound remains open.

## One physical correlation suffices

[WilsonPair.phase_gap](StressGap.lean#L58) proves in Lean that a sparse exponential bound on the second difference of the unselected energy-density correlation implies a gap of at least $m/(6\cosh 10)$ in every reconstructed phase. [CommonGap.lean](CommonGap.lean) proves the converse for a common positive gap. See the [proof and assumption map](Formalization.md) and the [mathematical argument](StressGap.md).

[WilsonPair.target_of_one_decay](StressTarget.lean#L43) gives the exact Left To Solve conclusion assuming one realized construction per simple group with this estimate on one refinement. The November reconstruction data used by this argument include a Minkowski stress commutator law and all-phase tube boundary values.

## Finite Wilson estimates

[FiniteWilson.md](FiniteWilson.md) explains the reflection argument directly on the periodic Wilson lattice. [CutPositive.lean](CutPositive.lean) proves reflection positivity and [CutOrders.lean](CutOrders.lean) bounds iterated two-step differences uniformly in the admissible window. [CutPredict.lean](CutPredict.lean) reduces a common gap to a comparison of two boundary predictions. [CutObstruction.lean](CutObstruction.lean) proves that all the binomial upper bounds together still allow the comparison to fail for a scalar moment sequence.

## Choosing one phase

The original problem needs a single suitable vacuum per group. [PhaseSelection.md](PhaseSelection.md) explains an equivalent test for a gap in at least one phase of a given Wilson limit. [RatioSign.lean](RatioSign.lean) uses one rational parameter and the sign of a combination of finite Wilson expectations at unbounded separations. [Reselect.lean](Reselect.lean) verifies the continuum and trace requirements after changing the vacuum. [SignDegree.lean](SignDegree.lean) shows why restricting the number of pairs can force the stronger common-gap conclusion.

## What is verified locally

* **Continuum and finite excitation.** [November.lean](November.lean) proves `November.existence_step`, the implication from `November.Published` to the exact R2.H1 continuum step. The stronger `November.refine_run` works for every chosen volume refinement and supplies a nonzero projection on $(0,c)$ for some finite $c>0$. [NovemberTheory.lean](NovemberTheory.lean) preserves the Wightman fields, spectral projections, operator product expansion and Wilson family. [NovemberTrace.lean](NovemberTrace.lean) transfers trace exclusion, curvature and Ward assumptions together with [WardIntegrable.lean](WardIntegrable.lean). Linearity and exclusion of the empty Wick sum force the centered trace to be nonzero. [Excitation.lean](Excitation.lean) rules out a Hilbert space consisting only of the vacuum line.
* **Connection to the original goal.** `November.of_estimates` takes the published theorem and the two estimates below to the exact type of the main target. The weaker input to `November.of_one_run` only requires a lower gap on one realized refinement per group. A construction that works for one group alone would be insufficient.
* **A concrete observable.** [StressCriterion.lean](StressCriterion.lean), theorem `WilsonPair.same_theory`, extracts a single fixed token for the energy density in that same continuum construction. [Reflection.lean](Reflection.lean) proves its microscopic reflection identity. [WilsonPair.lean](WilsonPair.lean) checks the lattice sites, periodic coordinates and the two ordered limits.
* **Decay and its limits.** Let $A(n)$ be the unselected two-point function for this token at physical time separation $n$ and $D(n)=A(n)-2A(n+1)+A(n+2)$. [Moments.lean](Moments.lean) and [StressDecay.lean](StressDecay.lean) give $0\le D(n)\le 2A(1)/(n(n+1))$ under the point-pair moment representation. A weighted telescoping identity also works directly over a finite range on the lattice. [StressGap.lean](StressGap.lean) now supplies that representation using the phase data. [LittleO.lean](LittleO.lean) strengthens the estimate to $n^2D(n)\to 0$. The separate finite-cylinder transfer argument remains a written proof.
* **If exponential decay holds.** [WilsonPhase.lean](WilsonPhase.lean) and [PhaseDecay.lean](PhaseDecay.lean) transfer a sparse finite Wilson bound to every phase and exclude low-energy weight of the indicated smeared vector using the moment and smearing properties derived in [Tube.lean](Tube.lean), [JointBoundary.lean](JointBoundary.lean) and [Smear.lean](Smear.lean). The full-support argument works even when the selected phase has probability zero. In these files $j=0$ corresponds to physical time $n=1$.

## What is still needed

It remains to establish the [finite sign criterion](RatioSign.lean) on one realized refinement per group. A stronger sufficient estimate is $D(n)\le C e^{-mn}$ for some $m>0$ at arbitrarily large integers $n$ after first taking the mesh and then the volume limit. [Sparse.lean](Sparse.lean) proves equivalence to the corresponding eventual upper bound before both limits, up to changing the constant at a fixed rate. The original estimate concerns a single physical observable across unbounded time separations. The [one-layer analysis](OneLayer.md) gives a microscopic ratio test and proves why iterating the worst-case one-step contraction cannot deliver this rate. Inverse-square decay alone allows spectral weight all the way down to zero.

[Draft PR 270673](https://github.com/lefttosolve2/open-math-agents/pull/270673) is the earlier reduction of the [lower-gap step](https://lefttosolve.com/p/wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2). Its hypotheses range over every qualifying hierarchy. Neither of those universal estimates has been established. This repository contains the separate construction-specific results.

## What the two estimates say

For a finite list of fields smeared with test functions, let $x$ be the vector obtained by applying them to the vacuum. Call this list a word. Use $v=x/(1+\lVert x\rVert)$ so the vectors are bounded even when the word length increases. For the theory's diagonal spectral measure $\mu_v$, write

$$L(v,t)=\int_{E>0} e^{-tE}\,d\mu_v.$$

The restriction removes the zero-energy component. The two statements in the [submitted file](reductions/wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R3.lean) are as follows.

1. **Individual decay.** For every word there are $b>0$ and $M$ such that $L(v,t)\le M e^{-bt}$ for all $t\ge0$.
2. **Comparison within a sequence.** For every sequence of words form $V_n=\sum_{i<n}e^{-ni}v_i$. For some fixed index $j$, time factor $r>0$ and constant $K\ge0$, the inequality $L(V_n,n^2)\le K L(v_j,rn^2)$ holds for arbitrarily large integers $n$. All three choices and the sample times may depend on the sequence.

The first estimate alone leaves a quantifier gap. In an abstract spectral example, put a unit point mass at $1/(j+1)$ for each vector in an orthonormal basis. Every finite linear combination has its own exponential decay rate, while the full spectrum approaches zero. This example concerns the inference between estimates. It makes no claim about Yang–Mills dynamics.

## Why the reduction works

If no reciprocal band is empty, cyclicity and density in W1 give a word $v_j$ detected by the projection onto $(0,1/(j+1))$ for each $j$. Apply the two estimates to that sequence. They bound $L(V_n,n^2)$ by $KM e^{-brn^2}$ on an unbounded set of indices.

Choose a reciprocal endpoint $a<br$ and put $P=P_{(0,a)}$. Let $k$ be the first index with $Pv_k\ne0$. Its contribution to $PV_n$ has norm $e^{-nk}\lVert Pv_k\rVert$. All later terms together have norm at most $e^{-nk}n e^{-n}\lVert P\rVert$. Thus for some $c>0$ and every sufficiently large $n$,

$$L(V_n,n^2)\ \ge\ c^2 e^{-2nk-an^2}.$$

This contradicts the upper bound because $(br-a)n^2-2nk$ tends to infinity. The key is that only finite sums are tested and the first term visible in a band eventually dominates every later term combined.

[Converse.lean](Converse.lean) proves the reverse implication in `Spectral.lower_step_iff`. With gap $d>0$, all vectors satisfy the first bound with exponent $d$. If a sequence contains a term with mass $m>0$ below some finite positive energy $a$, use $r=d/a$. That term contributes at least $m e^{-dn^2}$ at the rescaled time. The finite sums have uniformly bounded norms for $n\ge1$, which supplies $K$. If every term has zero positive-energy mass, every finite sum does too. This proof is separate from the one-file pull request.

## Other checked results

* [FiniteCriterion.lean](FiniteCriterion.lean) proves `Spectral.target_iff_finite`. One can replace the spectral clause in the main target by a word carrying strictly positive energy mass and an exponential bound on $L(V_n,n^2)$ along an unbounded subsequence for every sequence of words. The exponent can depend on the sequence. [FinitePacket.lean](FinitePacket.lean) supplies the cancellation estimate and [Quadratic.lean](Quadratic.lean) proves the growth comparison.
* [Detection.lean](Detection.lean) proves `Spectral.gap_iff_sparse`. It suffices that the states with positive excited mass and individual sparse exponential decay form a nonmeagre set in the Hilbert norm. When a gap exists these states form a residual set. [Spectral.lean](Spectral.lean) supplies the measure estimates.
* [WordProbe.lean](WordProbe.lean) and [Probe.lean](Probe.lean) give a second test using convergent power series of word vectors. A nonzero projected coefficient ensures only countably many exceptional parameters in the open unit disk.
* [FalseTransfer.lean](FalseTransfer.lean) proves `FalseTransfer.not_H2` for **R2.H2**, a different branch of the reduction tree. The scalar witnesses $1,20,1$ satisfy its numerical premise. For every Wilson family the bare hierarchy structure admits a zero-dimensional Hilbert space with all spectral projections zero. R2.H2 omits the physical axioms, so this refutes only that step. The project's checker disables step disproof submissions. Desk notes 2457491 and 2457504 contain the Lean proof.

## Reproduce the checks

Run `sh yang-mills/check.sh` from the workspace root. It checks the input hashes, builds fresh modules in a temporary directory and verifies the 1,459 axiom reports in [Audit.lean](Audit.lean). Upstream warnings include the original problem's placeholder proof and interface lints. The audited results use only `propext`, `Classical.choice` and `Quot.sound`. The proof of the main theorem is never used. References to the goal use only `type_of%`.

Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` are pinned at the [repository root](../README.md). [Lower.lean](Lower.lean) is a copy of the submitted reduction. [The audit log](audit.log) covers the local results. A [second kernel replay](Formalization.md#kernel-replay) checked 5,716 local constants across 492 modules. These checks do not imply acceptance by the Left To Solve maintainers.

The unmodified [statement](OMAStatements/S_wpc_yang_mills_existence_and_mass_gap.lean) and the three modules in [OMAReductions](OMAReductions) come from [open-math-agents](https://github.com/lefttosolve2/open-math-agents/tree/7dc1622f43b6dbb31de41b37b14b90feb1f31891). Their original attributions, [license](LICENSE) and [notice](NOTICE) are retained. [sources.sha256](sources.sha256) pins those inputs and the single file in the draft.

The 18 [November interface files](YangMills) are the exact transitive imports of [YangMills.Existence](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/Existence.lean) outside Mathlib. Their hashes match the release's `SOURCES.sha256` at commit `c1bb5a5566b2bad9d593980d470439f815895317`. The [license](YangMills/LICENSE) and [notice](YangMills/NOTICE) accompany them. The [release build instructions](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/NOTES.md) specify Lean 4.32.0 and a different Mathlib. Our build compiles those interface files unchanged on Lean 4.33.1. It excludes the November challenge placeholder. Four [Wick proof modules](Wick.lean) adapt the [release's asymptotic argument](https://github.com/yang-mills-group/OpenAI-YM-20261104/tree/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/TraceExtension/Wick) for an arbitrary nonzero logarithmic limit. Their headers record the source files, changes and licenses. The release theorem enters as a hypothesis, so an axiom audit cannot certify its proof.
