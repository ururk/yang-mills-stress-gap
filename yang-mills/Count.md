# Counting transfer states at logarithmic time

**Conditional theorem.** [Count.target_of_rotation](DualTarget.lean) takes a realized Wilson construction for each qualifying group, closure of its microscopic insertions under one axis exchange, and the partition function bound below. [NativeStress.target_of_matched](native/NativeMatched.lean) derives the first two inputs from the November matching data. The bound remains open.

## The test

Use a periodic spatial cube of physical side $2H$, where $2H$ is the family period at volume index $p$. Hold the inverse spacing $D$ and bare coupling $\beta$ at their values for $(N,p)$. Let $Z_j$ be the [unmarked Wilson transfer integral](ThermalPressure.lean) with $j$ strips, each of physical duration two. All three spatial periods remain $2HD$ in lattice units. The integration uses normalized Haar measure.

[Count.Window](CountPressure.lean) asks for constants $0\le\alpha<1/2$ and $c>0$ such that at arbitrarily large $p$, and then at arbitrarily large $N$ for that fixed $p$, some integer $t$ satisfies

$$
1\le t\le c\log H,\qquad R(t)=\frac{Z_t^2}{Z_{2t}}<H^\alpha.
$$

The integer may depend on both indices. A single diagonal sequence of pairs $(p,N)$ is insufficient. The test uses **physical time** $2t$, so a time length of order $\log H$ in lattice links would be too short as $D$ grows.

For a finite positive transfer matrix $K$ with eigenvalues $a_i$ and $Z_j=\sum_i a_i^j$, the numbers $p_i=a_i^t/Z_t$ are probabilities. Then $R(t)=1/\sum_i p_i^2$. For example, $k$ equal nonzero eigenvalues with all others zero give $R(t)=k$. The test can accommodate growing $k$ below a fixed power $H^\alpha$. It requires no separation between the leading eigenvalues. At $\alpha=0$ the strict test fails since $R(t)\ge1$.

[Count.rotated_growth](DualTarget.lean) gives the obstruction in the opposite direction. On a refinement with microscopic axis exchange with **no common positive gap** across its phases, for every such $\alpha,c$, eventually in volume and then eventually in mesh,

$$
Z_t^2\ge H^\alpha Z_{2t}\quad\text{for every integer }1\le t\le c\log H .
$$

This includes a gapless phase. The theorem makes no claim that a gapped theory must pass the test.

## Two predetermined boxes

The following concrete formulation is equivalent to the test on any family with even periods. Put $u=\lfloor c\log H\rfloor$. Choose $0\le\delta<1/2$ and $c>0$. For arbitrarily large volume indices and then arbitrarily fine meshes, require

$$
\boxed{\log Z_u-\frac{u}{H}\log Z_H\le\delta\log H.}
$$

The constants in the two formulations may differ. The time length now depends only on the period. [Count.box_eq](CountBox.lean) identifies $Z_j$, $1\le j\le H$, with the [periodic Wilson integral](RectBase.lean) on a lattice of size $(2HD)^3\times(2jD)$. The case $j=1$ has a [separate proof](CountBoxOne.lean). Thus the left side compares a rectangular box and a cube at the **same** coupling. The term proportional to the four-volume cancels exactly.

Write $L(t)=\log Z_t-(t/H)\log Z_H$. [Count.excess_add](CountExcessRatio.lean) shows $L(t+k)\le L(t)$ for $t\ge1$, and $L(H)=0$. Since $\log R(t)=2L(t)-L(2t)$, a successful ratio test gives $L(u)\le L(t)\le\log R(t)$ eventually. Conversely choose $\delta<\alpha<1/2$ and fix $m$ with $2^m(\alpha-\delta)>\alpha$. If the ratio test fails at every doubling from $u$ through $2^{m-1}u$, then

$$
L(2^m u)\le [\alpha-2^m(\alpha-\delta)]\log H<0 .
$$

For large $H$ we have $2^m u\le H$, contradicting nonnegativity. [Count.window_iff_excess](CountExcess.lean) proves the doubling step, [Count.window_iff_fixed](CountFixed.lean) fixes the length and [Count.box_test](CountTwoBoxes.lean) gives the equivalence for Wilson integrals. The resulting conditional theorem is [Count.target_of_boxes](CountTwoBoxes.lean).

## A test on one normalized two-section law

[Count.target_of_info](DualSlices.lean) gives a second sufficient condition. Use the same spatial side $2H$, mesh and coupling. Take one periodic time circle of length $4k$ in physical units. Let $I(k)$ be the mutual information, in nats, between all the spatial links on the sections at times $k$ and $3k$. For some $c>0$ and $0\le\gamma<1/4$, require

$
1\le k\le c\log H,\qquad 4k\le H,\qquad I(k)<\gamma\log H .
$

Use the same nested quantifiers as before. The integer $k$ may vary with both indices. [NativeStress.target_of_matched_info](native/NativeMatched.lean) gives the exact conditional conclusion on matched runs.

To see why this works, let $v$ be the positive transfer kernel of width $2k$, divided by $\sqrt{Z_{2k}}$. The joint density with respect to product Haar probability is $v^2$ by [Slice.physical_joint](SlicePhysical.lean). Let $A$ denote its Hellinger affinity with the product of its marginal densities. The [purity calculation](SliceKernel.lean) and [affinity comparison](SliceAffinity.lean) give $Z_{4k}/Z_{2k}^2\ge A^4$. The [information inequality](SliceInfo.lean) gives $-2\log A\le I(k)$. Combining them, [Count.info_ratio](DualInformation.lean) proves

$
\log\frac{Z_{2k}^2}{Z_{4k}}\le 2I(k).
$

Thus the window test succeeds at $t=2k$ with exponent $2\gamma<1/2$. [Count.info_growth](DualSlices.lean) proves the converse obstruction. If the stress criterion fails on a realized family with microscopic axis exchange, then for every allowed $\gamma,c$, eventually in volume and then eventually in mesh, $I(k)\ge\gamma\log H$ **for every** $k$ in that range. This is a necessary consequence of failure. It does not give an upper bound on $I(k)$ for Yang–Mills.

## Why counting works

Write $\Delta^2 f(j)=f(j)-2f(j+1)+f(j+2)$. Consider $r$ translated Hermitian insertions $M_x$ in a strip. For the moment work with one finite matrix approximation. Define the unnormalized pairs and their Gram matrix by

$$
P_{xy}(j)=\operatorname{Re}\operatorname{Tr}(K^{H-1-j}M_x K^{j-1}M_y),\qquad
G_{xy}=\Delta^2 P_{xy}(1).
$$

In the eigenbasis the weight of an entry $(i,j)$ in this real inner product is $a_i^{H-4}(a_i-a_j)^2$. Taking real and imaginary parts gives two real coordinates per entry.

Let $0<q<1$, $2t\le H$, $R(t)<Q$, $M=\max_i a_i$ and $S=\{i:a_i\ge q^2M\}$. The inequalities $Z_{2t}\le M^t Z_t$ and $M^H\le Z_H$ imply

$$
|S|q^{4t}\le Q,\qquad
\sum_{a_i<qM} a_i^H\le Qq^{H-2t}Z_H .
$$

[Count.split](CountSplit.lean) uses the symmetry of $|(M_x)_{ij}|^2$ to order each pair of eigenvalues. A ratio at most $q$ gives geometric decay with separation. For comparable eigenvalues, either both lie in $S$ or the larger one is below $qM$. The latter rows are controlled by the small thermal weight and a fourth moment. On $S\times S$, [Count.gram](CountGram.lean) bounds the square of the total retained diagonal weight by $2|S|^2\sum_{xy}G_{xy}^2$. This is where the exponent $2\alpha$ enters.

The normalized common two-point and four-point values are $A_j=P_{xx}(j)/Z_H$ and $B=\operatorname{Re}\operatorname{Tr}(K^{H-4}M_x^4)/Z_H$. Under the additional conditions

$$
Qq^{H-2t}\le\varepsilon^2,\qquad
8Q^2\sum_{xy}G_{xy}^2<(\varepsilon r Z_H q^{4t})^2,
$$

[Count.normalized](CountKernel.lean) yields, for $n\ge1$ and $2(n+2)\le H$,

$$
\Delta^2 A_n \le 2q^{n-1} A_1+\varepsilon(B+2).
$$

The finite matrix inequality is summed over the translates before taking a limit. [Common grids](CountKernel.lean) approximate all marked and unmarked cycles at once. Strict inequalities survive approximation, and translation equality is needed only for the limiting kernel. The proof avoids assuming a finite-rank continuum transfer operator.

## Getting the factor of H

Choose a raw representative $v$ of the time-time stress component. Use the spatial difference of two copies of $v$ separated by two physical units on axis zero, translated to the $H$ even positions of that circle. Let $w$ be its axis-exchanged partner for the original insertion $v$. First suppose both satisfy the microscopic time reflection law. [Count.Paired](CountPressure.lean) does not prescribe the physical field of $w$.

Let $g(k)$ be the temporal second difference at $j=1$ of the normalized $v$ pair at spatial offset $2k$ and temporal offset $2j$. By [translation invariance](CountRing.lean),

$$
G_{xy}/Z_H = 2g(y-x)-g(y-x-1)-g(y-x+1).
$$

Write the right side as $L(y-x)$, set $D_0=\Delta^2 A_1$ and let $a(n)$ be the normalized $w$ pair at time $2n$ and zero spatial offset. [Positivity](CountRingBound.lean) bounds all $|L(k)|$ by $D_0$. For $1\le n\le H-3$, [exchanging axes](CountSwapBase.lean) and [bounding mixed pairs](CountAxis.lean) give $|L(n+1)|\le 4\Delta^2 a(n)$. The bound telescopes because $a(H-1)=a(1)$ and $a(H-2)=a(2)$. The three exceptional positions $0,1,H-1$ cost at most $3D_0$ in total. Squaring the row sum and summing over the $H$ rows proves [Count.gram_linear](CountMass.lean),

$$
\sum_{xy}(G_{xy}/Z_H)^2\le H\,[3D_0+8(a(1)-a(2))]^2 .
$$

Every endpoint on the right has a [finite ordered limit](CountUniform.lean). In particular the mean of the $H^2$ squares is eventually at most $H^{-b}$ for any $b<1$. With $2\alpha<b<1$, [Count.powers](CountPowers.lean) takes $\delta=(b-2\alpha)/16$, $q=\exp(-\delta/c)$, $Q=H^\alpha$ and $\varepsilon=H^{-\delta}$. The two additional inequalities now hold eventually. The only four-point input uses [four distinct times](CountSampleFour.lean) $0,2,4,6$. No bound on coincident stress insertions enters.

## When the rotated insertion is not fixed by time reflection

Only $v$ has to be fixed. The hierarchy supplies such a representative for the energy density. Let $w$ be any microscopic image of $v$ under the exchange of axes zero and three. Write $J$ for the antilinear time reflection on the raw fiber. [Count.split_token](DualSplit.lean) constructs two reflected insertions

$$
r=(w+Jw)/2,\qquad s=(w-Jw)/(2i).
$$

For a real two-point function $P$ at swapped displacements, [Count.even_swap](DualEven.lean) gives $P(Jw)=P(w)$ by Wilson reflection, translation and interchange of the two factors. The products are bilinear before taking real parts. Expanding gives $P(w)+P(Jw)=2P(r)-2P(s)$, with the mixed terms canceled. Thus the swapped pair equals $P(r)-P(s)$. To bound the absolute value of its second difference, [Count.both_majorant](DualSlope.lean) uses the **sum** of the positive bounds for $r$ and $s$.

[Count.dual_gram](DualGram.lean) proves the same bound as above with $a(n)$ replaced by $a_r(n)+a_s(n)$. The only additional samples are at times two and four, so [Count.uniform_both](DualSlope.lean) still applies. This removes the need to select a rotated stress field on the continuum quotient.

## Returning to the physical stress tensor

The fourth moment has a finite limit, so its coefficient $\varepsilon$ sends that term to zero. At each fixed $n$, [Count.continuum_step](CountTrackLimit.lean) bounds the unit-step temporal second difference of the spatially differenced continuum pair at index $2n-1$ by $2 q^{n-1}$ times its sample at physical time two. Index $j$ means physical separation $j+1$. This step uses the mesh limit at each fixed volume before the volume limit. It does not exchange the large-time and continuum limits.

[Count.difference_laplace](CountWave.lean) expresses the signed combination of four shifted two-point functions as the limit of diagonal Laplace transforms. The smeared vector is $(U(re_0)-I)v$, with $r=2$, $e_0$ the first **spatial** axis and $v$ an energy-density vector. Independently translating the two [test functions](CountBoundary.lean) keeps their times separated. [Moment positivity and log-convexity](CountRegular.lean), continuity in the phase and full support of the phase measure give a spectral threshold in each phase from the sparse estimate on the mixture. See [Count.response_gap](CountResponse.lean).

A spatial difference could in principle discard a periodic component. Here is why it loses no spectral information in the open energy band $(0,m)$. The spectral projection commutes with translations. If it kills the difference, the projected vector $z$ is fixed by the spatial translation of length $r$, hence by every integer multiple $nr$. Given any time $s$, take a boost $\Lambda_n$ in the corresponding plane with off-diagonal entry $s/(nr)$ and diagonal entry $\sqrt{1+(s/(nr))^2}$. Then $\Lambda_n\to I$ and $\Lambda_n(nr e_0)-nr e_0\to s e_{\rm time}$. Covariance and unitarity bound the norm of the change of $z$ under this displacement by $2\|U(\Lambda_n)z-z\|$. Strong continuity gives time invariance. The projected vector has no zero-energy component, so it vanishes. These are [Count.spatial_static](CountBoost.lean) and [Count.recover_iff](CountStatic.lean).

The [local charge argument](ThresholdGap.lean) applies to the undifferenced vector. For $m=-\log(q)/2$ it supplies a common gap of width $m/(6\cosh 10)$ in all phases. [Count.rotated_decays](DualTarget.lean) extracts a strictly increasing sequence of good volumes **before** the run chooses a refinement. The [common gap criterion](CommonGap.lean) and [existing target theorem](StressTarget.lean) then yield the requested positive **finite** gap under the stated inputs.

## Which inputs are still missing?

1. **A matched construction per qualifying group.** [NativeStress.rotates](native/NativeMatched.lean) derives the microscopic swap from the actual November interface. The [verification guide](native/README.md) separates that check from the full proof of existence of a matched run. The latter is an explicit input. The weaker [admissible version](native/NativeAdmissible.lean) only needs realization and admissibility on the same family.
2. **The two-box estimate for that family.** The [surface bound](Frost.md) allows an error proportional to the number of spatial cells. Even at fixed physical $H$, this number grows as the mesh is refined. [NativeStress.pressure_obstruction](native/NativeAdmissible.lean) shows that failure of the stress criterion forces the strict opposite inequality eventually in volume and then eventually in mesh for every allowed $c,\delta$.

For families lacking the partner identities, [Count.target](CountTarget.lean) provides a separate conditional route using the short trace estimate together with a [measurable bound](CountMeasured.lean) on the spatial Gram matrix. The original [stress test](Formalization.md) also remains available independently of the pressure criteria.
