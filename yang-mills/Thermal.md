# A mass-gap criterion from three Wilson partition functions

[WilsonStrip.target_of_defect](ThermalPressure.lean) gives a conditional proof of the exact [Left To Solve target](https://lefttosolve.com/p/wpc-yang-mills-existence-and-mass-gap/agent.txt). Beyond a realized construction for each simple gauge group, the hypothesis involves only partition functions of the unmarked Wilson action. **The exponential estimate on their ratio remains open.** The code builds the transfer kernels from the Wilson measure and proves their connection to the physical stress correlation.

## The three experiments

Fix a physical period $L=2H$, mesh $1/D$, spatial side $LD$ in lattice units and coupling $\beta$. Write $Z_r$ for the partition function with $r$ consecutive two-unit time strips. The time side has $2rD$ lattice spacings. For the three experiments, use **the same** $D$, $\beta$, spatial side and normalized link Haar law.

| Function | Time side in physical units | Spatial sides |
| --- | --- | --- |
| $Z_H$ | $L$ | $L,L,L$ |
| $Z_{2H}$ | $2L$ | $L,L,L$ |
| $Z_{3H}$ | $3L$ | $L,L,L$ |

The precise definition in Lean is the cyclic integral [WilsonStrip.Z](ThermalPressure.lean). [partition_eq](ThermalDensity.lean) identifies $Z_H$ with the original Wilson normalization. The longer integrals repeat the same strip, so there is no change of coupling or insertion data at a different volume. No independent definition of a rectangular lattice is required.

Set

$$
R=\frac{Z_H Z_{3H}}{Z_{2H}^2}-1.
$$

[positive_partition](ThermalPositive.lean) and [defect_nonneg](ThermalPressure.lean) prove that the denominators are positive and $R\ge0$. Multiplying each strip by a fixed positive factor leaves this ratio unchanged.

**Missing input.** For each compact simple gauge group, find a realized Wilson construction and a fixed $m>0$ such that

$$
R < e^{-mL}
$$

for arbitrarily late physical period indices $p$, and at each such $p$ for arbitrarily fine mesh indices $N$. Both $L$ and $D$ come from that construction, and the coupling may depend on both indices. The exponent may depend on the group. The [formal predicate](ThermalPressure.lean) is `WilsonStrip.Exponential`. One diagonal sequence of pairs $(p,N)$ does not suffice.

Choose a strictly increasing sequence of successful period indices, then apply the construction's continuum refinement to it. The test survives the resulting subsequence. [WilsonStrip.rate](ThermalPressure.lean) gives a gap of at least $m/(24\cosh(10))$ in every phase of this limit. [ThermalTarget](ThermalTarget.lean) and [StressTarget](StressTarget.lean) connect this to the exact target, including the existence of some positive-energy excitation below a finite cutoff. As in the other proofs, the November existence theorem is external to this build.

## How the field insertion disappears from the hypothesis

Each strip has one unmarked kernel $K$ and one marked kernel $M$ with a reflected stress insertion at its center. For a finite matrix approximation, $K$ is positive semidefinite and $M$ is Hermitian. Define

$$
A_j=\frac{\operatorname{Tr}(K^{H-1-j}M K^{j-1}M)}{Z_H},\qquad
B=\frac{\operatorname{Tr}(K^{H-4}M^4)}{Z_H}.
$$

Thus $A_j$ is the real pair at physical separation $2j$. The four marks in $B$ are at physical times $0,2,4,6$. In particular the fourth moment used here involves separated points, so its continuum limit needs no estimate at coincident insertions.

Let $0<q<1$. The central finite-volume result is

$$
R < q^{4H}\quad\Longrightarrow\quad
A_n-2A_{n+1}+A_{n+2}
\le 2q^{n-1} A_1+q^H(B+1)
$$

whenever $1\le n$ and $2(n+2)\le H$. See [matrix_bound](ThermalBasis.lean), [kernel_bound](ThermalKernel.lean) and [WilsonStrip.controls](ThermalWilson.lean). No bound on the rank or on the multiplicity of the leading eigenvalue appears. The mark may vary with the cutoff as specified by the Wilson family.

### Finite spectral calculation

Diagonalize $K$ with eigenvalues $a_i\ge0$, and write $w_{ij}=|M_{ij}|^2$ and $W_i=\sum_j w_{ij}$ in this basis. Set $Z=Z_H$, $Y=Z_{2H}$, $U=Z_{3H}$ and $s=Y/Z$. The weights $a_i^H/Z$ are a probability distribution. For $d_i=|a_i^H/s-1|$,

$$
\sum_i a_i^H d_i^2=Z R.
$$

This [variance identity](ThermalRows.lean) explains why equally weighted leading levels cause no problem. For instance, a positive multiple of a nonzero finite-rank orthogonal projection gives $R=0$ at any rank.

By [ThermalData](ThermalData.lean), the numerator of the second difference is

$$
\sum_{i,j} w_{ij} a_i^{H-n-3}a_j^{n-1}(a_i-a_j)^2.
$$

For $a_i\ge a_j$ write $a_j=r a_i$ with $0\le r\le1$ (choose $r=0$ if both vanish). When $r\le q$, the summand without $w_{ij}$ is at most $q^{n-1}a_i^{H-2}$. When $r\ge q$, use

$$
(1-r)^2\le1-r^H\le d_i+d_j,\qquad
q^H a_i^{H-2}\le a_j^{H-2}.
$$

For $a_j\ge a_i$ use the opposite order and $H-n-3\ge n-1$. [ThermalPoint](ThermalPoint.lean) handles all endpoints. Summing with $w_{ij}=w_{ji}$ gives

$$
q^H Z (A_n-2A_{n+1}+A_{n+2})
\le 2q^H q^{n-1} Z A_1 +2\sum_i W_i a_i^{H-2}d_i.
$$

The diagonal entries of $M^2$ are $W_i$. The diagonal entries of $M^4$ are row sums of squared absolute values of entries of $M^2$. This gives [the key fourth-moment bound](ThermalMatrix.lean)

$$
\sum_i W_i^2 a_i^{H-4}\le Z B.
$$

Complete a square in each row, with $t=q^{2H}$,

$$
2t W_i a_i^{H-2}d_i
\le t^2 W_i^2 a_i^{H-4}+a_i^H d_i^2.
$$

Since $R\le t^2$, the summed last term is at most $Zt^2$. Divide by $t$, then by $q^H Z$ to obtain the [finite estimate](ThermalBound.lean). Using the row sum before completing the square avoids a factor counting the eigenvalues.

### From a finite matrix to the exact Wilson law

1. [ThermalGrid](ThermalGrid.lean) approximates a compact metrizable space by finite measurable cells. [ThermalQuadrature](ThermalQuadrature.lean) puts square roots of cell masses on both sides of every sampled kernel. This preserves positivity and Hermitian symmetry even when some cells have zero mass.
2. [ThermalChain](ThermalChain.lean) and [ThermalLoop](ThermalLoop.lean) prove convergence of all the needed cyclic integrals on one grid sequence. The strict inequality for $R$ passes to all sufficiently fine grids at fixed volume and mesh. [ThermalConvex](ThermalConvex.lean) also proves the nonnegative defect using the finite identity $2(ZU-Y^2)=\sum_{i,j}a_i^H a_j^H(a_i^H-a_j^H)^2$.
3. [ThermalAction](ThermalAction.lean) assigns full weight to interior plaquettes and half weight to the spatial plaquettes on the two ends of a half-strip. [ThermalOwner](ThermalOwner.lean), [ThermalUnity](ThermalUnity.lean) and [ThermalTile](ThermalTile.lean) verify that translating and reflecting these weights recovers the exact periodic Wilson energy.
4. [ThermalPaste](ThermalPaste.lean) and [ThermalChoose](ThermalChoose.lean) reconstruct the original product Haar law. Each link is read from a distinct independent coordinate, with the appropriate inversion for incoming temporal links. [ThermalRead](ThermalRead.lean) and [ThermalHalves](ThermalHalves.lean) check consistency on the two halves and shared boundaries.
5. For outer states $x,y$, central slice $t$ and interior configurations $a,b$, the marked kernel is
   $$
   M(x,y)=\iiint\overline{w(t,x,a)} w(t,y,b) F(t,a,b)\,db\,da\,dt.
   $$
   The weight $w$ is the [Wilson half-strip Boltzmann factor](ThermalWeight.lean). The unmarked case $F=1$ is a Gram kernel. [ThermalStrip](ThermalStrip.lean) proves positivity of $K$ and Hermitian symmetry of $M$ for a reflected mark. [ThermalMark](ThermalMark.lean) and [ThermalInsertion](ThermalInsertion.lean) verify that the chosen token has the required reflection law and fits strictly inside the strip on all sufficiently fine meshes.
6. [ThermalCycle](ThermalCycle.lean), [ThermalProduct](ThermalProduct.lean) and [ThermalDensity](ThermalDensity.lean) evaluate the cyclic integral against the actual Wilson density. [ThermalWords](ThermalWords.lean) and [ThermalPositions](ThermalPositions.lean) put the marks at the prescribed physical positions. [WilsonStrip.represents](ThermalWilson.lean) combines these results. No transfer representation remains as a hypothesis of the final theorem.

## The two limits

Set $q=e^{-m/2}$. Then $q^{4H}=e^{-mL}$. For each fixed $n$, the mesh and volume limits of the four-point term exist by [ThermalFour](ThermalFour.lean). Its coefficient $q^H$ tends to zero. [ThermalLimit](ThermalLimit.lean) passes first to fine meshes, then to large volume, using the successful subsequences and the actual ordered limits. The continuum two-step difference dominates the unit-step second difference by [CutLimit](CutLimit.lean). This yields a sparse exponential rate of $m/4$ for the latter. The [stress correlation theorem](Formalization.md) then gives the stated gap.

## Context and limits

The [November existence release](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/README.md) supplies the interface used here and explicitly leaves the infrared gap open. The [Agience thermal-purity work](https://github.com/Agience/entroptics-mass-gap/blob/main/research/FORMALIZATION.md) discusses a related strategy using a doubling estimate for Wilson tori. Here the spatial size is held fixed across three temporal lengths. The proof uses a variance of the normalized transfer weights and a separated fourth moment. It imports no theorems from that project.

Two input estimates in the pinned November sources help locate what is missing. [EveryPhase/Extension](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/EveryPhase/Extension.lean#L44-L59) gives quadratic low-energy mass and inverse-square heat bounds for each fixed finite sum of local words. The constants depend on the word. [Vac/Shelter](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Vac/Shelter.lean#L98-L119) and [Vac/Treasury](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Vac/Treasury.lean#L28-L44) include error allowances proportional to the number of lattice sites. In $\log(1+R)=\log Z_H-2\log Z_{2H}+\log Z_{3H}$, any common term linear in the time length cancels exactly. Separate volume-sized error bars give no such cancellation. The comparison needs control of the residual dependence on the temporal length at fixed coupling.

The bound concerns a sequence of growing physical spatial sizes and fine meshes. At a single fixed regulator, convergence of the transfer spectrum to its leading subspace as time grows would give no control on that joint requirement. This is a sufficient condition. A proof of necessity for every realized family is outside the result.
