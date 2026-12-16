# The stress correlation criterion in Lean

[WilsonPair.phase_gap](StressGap.lean#L58) proves the analytical implication in [StressGap.md](StressGap.md) for the energy density. [WilsonPair.sparse_iff_common_gap](CommonGap.lean#L66) also proves its converse at the level of existence of a positive rate. **The exponential decay estimate (W) remains open.**

[Choosing a single gapped phase](PhaseSelection.md) gives a second route to the target. It tests unselected joint expectations of multiple pairs at widely spaced positions. In this version, only one phase needs a lower gap. The phase may be chosen after passage to the continuum. The required sign estimate is open.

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

## Statement and assumptions

Fix a hierarchy $T$ with [T.Reconstructed](YangMills/CorrelationHierarchy.lean) and a choice $P$ of [Reconstruction.Phases T](YangMills/VacuumReconstruction.lean). These are the phase and field data in the November interface. In particular, each phase has a Wightman theory, a joint tempered boundary for its holomorphic continuation, translation-invariant labels and a stress tensor implementing infinitesimal symmetries. The phase mixture has full support.

Let $A(n)$ be the unselected two-point function of the grade-four time-time stress label at $0$ and $n e_t$. Write $D(n)=A(n)-2A(n+1)+A(n+2)$. The [Sparse](Sparse.lean#L15) premise is

$$
\operatorname{Re} D(n) \le K e^{-mn}
\quad\text{for arbitrarily large positive integers }n .
$$

Lean indexes this by $j=n-1$. The rate $m$ is strictly positive. The [reality proof](Reality.lean) shows that both $A$ and $D$ have zero imaginary part. The constants can depend on the hierarchy. There is no requirement of uniformity in the gauge group.

The conclusion is an **operator equality** in each phase $i$, including characters of zero individual probability,

$$
E_i\!\left(\{p:0<p_t<m/(6\cosh 10)\}\right)=0 .
$$

Here $E_i$ is the phase's actual projection-valued energy-momentum measure. No restriction is placed on the vacuum at $p_t=0$. A separate argument using the trace test supplies a finite positive-energy excitation in the selected theory.

## How to read the proof

| Step | Lean entry points | What the step proves |
| --- | --- | --- |
| Point samples | [JointBoundary](JointBoundary.lean), [TubeBoundary](TubeBoundary.lean), [ApproxIdentity](ApproxIdentity.lean), [Tube](Tube.lean) | The tube identity for shrinking positive tests and the compact moment representation follow from the phase data. |
| Mixture | [density_ratios](StressGap.lean#L27), [PhaseDecay](PhaseDecay.lean) | Moment positivity, monotonicity, log convexity and full support turn the sparse bound on the mixture into a one-step bound in every phase. |
| One vector | [Smear](Smear.lean), [phase_threshold](StressGap.lean#L43) | A normalized compact product test is constructed. Its energy-density vacuum vector has no spectral weight in $(0,m)$. |
| Locality and domains | [CommCausal](CommCausal.lean), [FieldTransfer](FieldTransfer.lean), [SignalBounds](SignalBounds.lean) | The commutator is continuous, polynomially bounded and supported in an enlarged light cone. Fixed words can be moved to the adjoint side of a weak integral. |
| Frequency support | [SpectralAverage](SpectralAverage.lean), [SpectralLift](SpectralLift.lean), [signal_spectrum](CommSpectrum.lean#L68) | The two terms vanish on product tests inside $a-\lVert k\rVert<\omega<m$, where $a=m/(3\cosh 10)$. |
| Gaussian argument | [JointSupport](JointSupport.lean), [Obstruction](Obstruction.lean), [Barrier](Barrier.lean), [Rectangle](Rectangle.lean) | The causal and spectral bounds force any constant spatial integral of this commutator to vanish. |
| Ward identity | [ProductWard](ProductWard.lean), [SpatialAverage](SpatialAverage.lean), [ChargeGap](ChargeGap.lean) | That spatial integral times $i$ equals the derivative of a translated word matrix element for every time slice. |
| Full Hilbert space | [gap_of_threshold](ThresholdGap.lean#L20), [TranslateWord](TranslateWord.lean), [Dynamics](Dynamics.lean) | Constancy of the projected translates on a total family forces the entire projection on $(0,a/2)$ to vanish. |

### Differences from the written derivation

* The moment proof weights the approximating measures by $e^{-E}$ and extracts a limit of finite measures on $[0,1]$. This avoids constructing an unsmeared state. The smearing estimate uses projection norms and a lower bound on open sets.
* The spectral proof keeps the vacuum component. At zero energy the forward cone forces zero spatial momentum, outside the open region tested. [FiniteApprox](FiniteApprox.lean) approximates the moving Hilbert vector with finite-dimensional projections. It needs no separability assumption on the whole space.
* The [Gaussian tail estimate](Obstruction.lean#L19) chooses a cutoff width after the desired exponent error has been fixed. The proof obtains a uniform estimate for all sufficiently large $N$. The [central value](Charge.lean) is exact.
* The derivative argument works with every low-energy vector and every compactly smeared word. It uses the derivative of the translated word, never an unbounded field applied to a spectral projection. The [density argument](LocalWord.lean) and [weak-to-strong derivative argument](WeakOrbit.lean) close this step.

## What remains to prove

[StressTarget.lean](StressTarget.lean) connects this result to the original problem in two ways.

* **target_of_one_decay** needs one realized construction for every simple group, with (W) on one refinement of that construction.
* **target_of_decay** takes the [public existence statement](November.lean) as an explicit input and a decay theorem applicable to any such realization. The local build imports the interface definitions. It does not rebuild the published existence proof.

[decays_iff_finite](StressTarget.lean) relates the premise to bounds on one fixed Wilson token, with the mesh limit taken before the volume limit. [CommonGap](CommonGap.lean) proves that a uniform gap across the phases implies $D(n)\le D(1)e^{-d(n-1)}$. This converse uses a single bound applying to every phase. It gives no inference from a gap in the selected theory alone.

Without (W), [LittleO](LittleO.lean) and [density_moments](StressGap.lean#L22) give $n^2D(n)\to0$. The example $A(n)=1/n$ in the written proof illustrates why these moment estimates alone cannot supply an exponential bound. The optional shear variant in §2.1 and the finite-cylinder transfer argument in [OneLayer.md](OneLayer.md) are outside this formalization.

## Finite Wilson proof

[The finite-volume guide](FiniteWilson.md) gives the cut, the exact conditional predictor, and the assumptions on the measured token and order of limits. [WilsonCut.uniform_orders](CutOrders.lean) follows from the Wilson density, finite lattice hypotheses and the reflection identity. [WilsonCut.target_of_prediction](CutPredict.lean) additionally assumes one realized construction and a successful fractional comparison on one refinement per simple group. [WilsonCut.Obstruction.no_fraction](CutObstruction.lean) isolates the limitation of the upper bounds with the shifted moment example $A(t)=1/(t+1)$.

## An estimate on unmarked partitions

[The three-length comparison](Thermal.md) obtains (W) from an exponentially small relative defect in three partition functions. [WilsonStrip.represents](ThermalWilson.lean) verifies the transfer representation of the physical pair and the separated fourth moment directly on the Wilson lattice. [Thermal.kernel_bound](ThermalKernel.lean) derives the finite bound without requiring a unique leading eigenvalue. [Thermal.continuum](ThermalLimit.lean) handles the ordered limits and [WilsonStrip.target_of_defect](ThermalPressure.lean) gives the exact conditional conclusion.

[The fixed-scale criterion](Pressure.md) starts from a numerical threshold on two cubes. [Rect.pressure_law](RectBridge.lean) proves the needed one-axis estimates for the exact Wilson integrals. [Pressure.finite_seed](PressureSeed.lean) combines doubling and interpolation. [WilsonStrip.target_of_seed](PressureTarget.lean) includes a comparison that cancels additive constant and volume terms in log partition functions. The starting threshold along a realized construction remains open.

## Reproduction

Run `sh yang-mills/check.sh` from the workspace root. The script checks the pinned input hashes, compiles into a new temporary directory, and compares the 1,459 declarations in [Audit.lean](Audit.lean) with their axiom reports. The [saved report](audit.log) lists the results. See the [build notes](README.md) for the toolchain.

The upstream problem contains a placeholder proof. References to the original target in [StressTarget.lean](StressTarget.lean) take only its type via `type_of%`. The audit rejects any dependency outside `propext`, `Classical.choice` and `Quot.sound`. A successful audit checks the conditional theorems, leaving the mathematical hypotheses in their statements.

### Kernel replay

For a second check, set `build_dir` to the temporary directory printed by `check.sh`, then run the following command from the workspace root.

```sh
sh yang-mills/verification/replay.sh "$build_dir"
```

[Replay.lean](verification/Replay.lean) loads Mathlib and the upstream interfaces as the base environment. It sends the local logical declarations through Lean's kernel again and checks that each is present afterward. The [replay log](verification/replay.log) records 5,716 checked constants from 492 local modules. The compiler-generated runtime helper `StressGap.prefixMap._unsafe_rec` is excluded. The logical definition of `StressGap.prefixMap` and the proofs using it were replayed. Both checks use the Lean kernel.
