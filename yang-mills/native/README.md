# From November matching to the pressure test

**The conditional conclusion is the type of the original [Left To Solve statement](../OMAStatements/S_wpc_yang_mills_existence_and_mass_gap.lean).** For each compact matrix gauge group with simple Lie algebra, one matched Wilson run meeting the [two-box estimate](../Count.md#two-predetermined-boxes) suffices. [NativeMatched.lean](NativeMatched.lean) also gives a sufficient condition using [two opposite sections of one box](../Count.md#a-test-on-one-normalized-two-section-law).

## What Lean checks

1. [NativeInsert.lean](NativeInsert.lean) identifies the native pullback of a link with the lattice exchange of spatial axis zero and time. The native family law gives a swapped insertion for every raw token, at every grade.
2. [NativeAdmissible.lean](NativeAdmissible.lean) extracts that family from [AdmissibleLattice](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/PerturbativeMatching/NativeLattice.lean). The [two reflected parts argument](../Count.md#when-the-rotated-insertion-is-not-fixed-by-time-reflection) applies on any selected hierarchy. It avoids a compatibility assumption on the projected stress.
3. [NativeMatched.lean](NativeMatched.lean) uses the fields `admissible` and `realizes` from the upstream [matching interface](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/PerturbativeMatching.lean). The theorem `target_of_matched` requires a matching witness and the bound for the **same run**. In `target`, the proposition `Matching` is the type of [the upstream matching theorem](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/Comparators/Matching/Solution.lean). The bound must hold for the family selected by that hypothesis.
4. A separate route in [NativeSigned.lean](NativeSigned.lean) and [NativeFinal.lean](NativeFinal.lean) constructs two grade-four representatives projecting to the native time-time and space-space stress components. The consequence `paired_of_final` requires explicit agreement of the public time-time projection. The [source guide](../PartnerBridge.md) explains the two constructions.

## What remains open

The upstream theorem enters through a hypothesis. Its proof via `publishedRun` and `matchedRun` is outside this build. Neither the two-box estimate nor the mutual information upper bound has been proved on the required family.

The obstruction has stronger quantifiers than failure at a single cutoff. Assuming matching, [NativeStress.obstruction](NativeMatched.lean) proves that a counterexample to the target would force **one qualifying group** for which **every matched run** exceeds every proposed logarithmic two-box bound eventually in volume, then eventually in mesh. Each mesh threshold may depend on the volume.

The exact [coarse-graining identity](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/History.lean#L233-L242) preserves the partition function on the scheduled cube. We still need a comparison with a shorter time circle at the same coupling. Multiplying a weight by a constant leaves every normalized moment unchanged and shifts its log partition function. A comparison across shapes must control the difference of these constants after the volume term is removed.

A finite example illustrates why control of the cube alone would be insufficient. For integer $H\ge2$, use a diagonal transfer matrix with eigenvalue $1$ once and $e^{-1/\sqrt H}$ repeated $H$ times. Its traces are $Z_j=1+H e^{-j/\sqrt H}$. Then $Z_H\to1$, yet for $u=\lfloor c\log H\rfloor$,

$$
\log Z_u-\frac{u}{H}\log Z_H
=\log H+\log(H^{-1}+e^{-u/\sqrt H})-\frac{u}{H}\log(1+He^{-\sqrt H})
=\log H+o(1).
$$

Rescaling the matrix by $Z_H^{-1/H}$ makes the cube trace exactly one and leaves the excess unchanged. The identity matrix of size one has the same cube trace and zero excess. This calculation is an illustration outside Lean. The matrices are abstract examples and make no claim about the Wilson dynamics.

## Reproduce the checks

Start with the [base build](../../README.md) and retain the directory printed by `sh yang-mills/check.sh`. Use a checkout of [OpenAI-YM-20261104 at c1bb5a5](https://github.com/yang-mills-group/OpenAI-YM-20261104/tree/c1bb5a5566b2bad9d593980d470439f815895317) as the second input.

```sh
sh yang-mills/native/check.sh /path/to/base-build /path/to/OpenAI-YM-20261104/lean
```

The script creates a fresh directory. It verifies [406 SHA-256 pins](original.sha256) against the supplied sources and applies [proof edits in 15 files](port.json) for Lean 4.33.1. The edits preserve the statements and computational definitions. Each edit lists its zero-based start line, exclusive end line, original text and replacement. The script checks the resulting file hashes before compiling. The 18 interface modules in the base already include the shared dependencies. The [upstream license](../YangMills/LICENSE) and [notice](../YangMills/NOTICE) cover the adapted code.

Set `NATIVE_JOBS` to change the number of simultaneous upstream builds. For a previously verified native build, `sh yang-mills/native/check_local.sh BASE_BUILD NATIVE_BUILD` recompiles the five local modules against the supplied upstream binaries. That shortcut trusts those binaries.

## Verification results

* [AuditNative.lean](AuditNative.lean) checks the axiom dependencies of every local constant in these five modules. The [audit](audit.log) covers 41 constants including 37 theorem declarations, counting private and generated proofs. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
* [ReplayNative.lean](ReplayNative.lean) replays all 41 constants over the verified base and the matching interfaces. The [local replay](replay.log) passed.
* [ReplayUpstream.lean](ReplayUpstream.lean) separately replays the 406 added November modules over Mathlib and the base existence interface. The [upstream replay](upstream-replay.log) checked 11,991 distinct logical constants. Fourteen repeated generated theorems were matched by structural equality of type, proof, universe parameters and mutual declaration list. The [43 compiler implementations](compiler-only.txt) ending in `._unsafe_rec` are excluded. Each corresponding logical declaration was replayed.

These counts concern the matching interface and its dependencies. They exclude the separate construction that produces a matched run for every qualifying group.
