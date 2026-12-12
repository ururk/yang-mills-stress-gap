# Detecting one gapped phase using finite Wilson measurements

**Conditional theorem.** On a fixed Wilson limit satisfying the [November interface](YangMills/Existence.lean), [signs_iff_gap](RatioSign.lean#L75) characterizes the existence of a gapped phase by signs of finite combinations of Wilson expectations. We have not established these signs for the Yang–Mills trajectory. Each measurement is finite. The criterion involves infinitely many scales.

The distinction between **some phase** and **all phases with a common gap** matters because the [Left To Solve statement](OMAStatements/S_wpc_yang_mills_existence_and_mass_gap.lean) asks for one theory per simple gauge group. [Reselect.lean](Reselect.lean) proves that any of the reconstructed phases can be used while preserving the required continuum properties.

## 1. The measurement

Fix the Wilson family $C$, the increasing sequence $o$ of volume indices and one token $v$ projecting to the physical energy density $T_{tt}$. For one rational $0<q<1$, use the four weights

$$
(c_0,c_1,c_2,c_3)=(-q,1+2q,-2-q,1).
$$

Fix a separation index $j\ge0$, an odd positive integer $k$, a cluster spacing $n$, a volume index $o(l)$ and a mesh index $N$. In each of $h$ clusters pick $d_a\in\{0,1,2,3\}$, with $0\le a<h$. The two insertions in cluster $a$ are at zero spatial position and times

$$
an,\qquad an+j+1+d_a .
$$

Write $W(d)$ for the joint finite Wilson expectation of all $2h$ insertions of $v$ on this one lattice. With the empty train included, form

$$
M_h=\operatorname{Re}\sum_{d\in\{0,1,2,3\}^h}
  \left(\prod_{a<h}c_{d_a}\right) W(d),\qquad
S_k=\sum_{h=0}^k(-1)^h\binom{k}{h}M_h .
$$

[RatioFinite.lean](RatioFinite.lean) implements $S_k$ as `finiteShift`. It uses the original finite Wilson integral and rational coefficients. Its definition contains no spectral data or phase selection. [TrainSites.lean](TrainSites.lean) shows why the integer sites are exact lattice nodes on large enough periods. [RatioMoment.lean](RatioMoment.lean) checks separation once $n>j+4$.

The [sign criterion](RatioSign.lean#L15) requires a single such $q$ with the following property.

* At arbitrarily large $j$, there is an odd $k$ for which $S_k-1\ge0$ at arbitrarily large $n$, then arbitrarily large $l$ for each such $n$, then arbitrarily large $N$ for each such $l$.

The quantifiers are nested. The limits are taken in the reverse order, starting with $N$ for fixed volume and spacing. Neither a diagonal sequence of lattices nor a single successful measurement establishes the criterion.

## 2. What the sign detects

Let $A_i(j)$ be the phase-$i$ two-point function at time separation **$j+1$** and write

$$
D_i(j)=A_i(j)-2A_i(j+1)+A_i(j+2),\qquad
f_i(j)=D_i(j+1)-qD_i(j).
$$

The [train law](YangMills/Phases.lean) for separated clusters and [finite_shift_limit](RatioFinite.lean#L57) identify the ordered limit of $S_k$ as

$$
\int (1-f_i(j))^k\,d\nu(i),
$$

where $\nu$ is the full-support phase probability measure. Thus the finite sign condition at $j$ forces this integral to be at least one. If $f_i(j)>0$ everywhere, compactness gives a strictly positive minimum. Odd powers preserve order on the whole real line, so the integral would be strictly below one. Therefore some phase satisfies $D_i(j+1)\le qD_i(j)$.

The phase can vary with $j$. [select_ratio](PhaseMinimum.lean#L16) extracts a convergent subsequence of witnesses. Any strict violation of the ratio in the limit phase at a fixed earlier index persists on a neighborhood. Positivity and log convexity propagate it to all later indices, contradicting the witnesses. This produces a single phase obeying the ratio at every index. [one_gap](PhaseMinimum.lean) and the [stress commutator argument](Formalization.md) then give the full operator gap

$$
0<E<\frac{-\log q}{6\cosh(10)}.
$$

For the converse, let a phase have gap $d>0$. Its ratios are at most $e^{-d}$ by [selected_ratios](RatioTarget.lean#L29). Choose a rational $e^{-d}<q<1$. Strict positivity of $D_i(j)$ in that phase makes $f_i(j)<0$. By continuity, the inequality persists with a strict margin on a nonempty open set of positive measure. The measure of that set need not have a uniform lower bound in $j$.

[RatioAmplify.lean](RatioAmplify.lean) proves uniform convergence of $D_i(j)$ to zero across the compact phase space, by monotonicity and Dini's theorem. For sufficiently large $j$ every $1-f_i(j)$ is nonnegative. On the witness set it exceeds one by a fixed amount at that $j$. A sufficiently large odd power makes the integral exceed two. Thus the stronger finite threshold $S_k\ge2$ is also equivalent to a gap in some phase, by [criterion_iff_gap](RatioTarget.lean#L70).

An alternative [absolute test](TrainTarget.lean#L28) uses three weights $(1,-2,1)$ and a variable shift. It detects a phase with $D_i(j)<K e^{-mj}$ at arbitrarily large indices. [OddMinimum.lean](OddMinimum.lean) supplies the full-support moment lemma for this version.

## 3. Why changing the vacuum is legitimate

[PhaseTrace.lean](PhaseTrace.lean) derives the one-point subtraction for the new vacuum from the tube boundary. The phase comparison at short distance and the bounded subtraction terms leave the logarithmic trace coefficient unchanged. [Wick.lean](Wick.lean) excludes finite Wick profiles from this nonzero limit. It adapts the [November Wick arguments](https://github.com/yang-mills-group/OpenAI-YM-20261104/tree/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/TraceExtension/Wick) to the public interface. The six original source files match the pinned release’s [SHA-256 manifest](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/SOURCES.sha256). Source and license notices are in the four adapted Wick modules.

[continuum](Reselect.lean#L59) uses the phase's Hilbert space, Wightman fields and tube. It retains the same Wilson family, volume sequence, mixture, operator product expansion, curvature data and Ward identities. The centered trace implies a finite positive-energy excitation in each new vacuum. [PhasePositive.lean](PhasePositive.lean) uses this to exclude $D_i(j)=0$, since a zero would imply every possible lower gap in that phase. It also obtains a single finite upper excitation cutoff valid in all phases.

To obtain the exact problem conclusion, [target_of_one_sign_test](RatioSign.lean#L88) still needs a realized Wilson construction satisfying the test on one refinement for each simple group. [target_of_sign_test](RatioSign.lean#L98) instead takes `November.Published` and a sign theorem for supplied realizations. The November existence proof is outside this build.

## 4. How large must the measurement be?

The following two results apply to this particular choice of powers and shift.

* **Threshold two.** [degree_cost_strong](RatioCost.lean#L108) gives a constant $M>0$ for the fixed hierarchy such that every successful odd degree satisfies $(j+1)\log 2\le k M q^{j+1}$. When the last ratio $r=D_i(j+1)/D_i(j)$ is below $q$, log convexity gives $D_i(j)\le M r^j$. The elementary bound $(j+1)(q-r)r^j\le q^{j+1}$ controls how far the integrand's base can exceed one.
* **Threshold one.** [limited_iff_common](SignDegree.lean#L131) proves that if, for some fixed $q<s<1$, witnesses with $kq^j\le s^j$ work at arbitrarily large $j$, **all phases have a common positive gap**. Conversely, a common gap permits degree one at every separation, for a suitable rational $q$. In the absence of a common gap, for each fixed $q<s<1$, every successful degree at sufficiently large $j$ must exceed $(s/q)^j$.

For the second result, $f_i(j)\ge-Mq^j$ by [RatioCost.lean](RatioCost.lean). A successful sign and $kMq^j\le1$ give $\int f_i(j)\,d\nu\le e k M q^j$ by [sign_loss](SignLoss.lean). Applying the same lower bound at $s$ gives $f_i(j)\ge(s-q)D_i(j)-Ls^j$. Combining yields exponential decay of the mixture along those indices and hence the [common gap](CommonGap.lean). This explains why a fixed degree need not detect an exceptional gapped vacuum.

The proof gives no estimate ensuring either threshold for Yang–Mills. [RadialDecay.lean](RadialDecay.lean) separately proves an eighth-power upper bound assuming a positive radial spectral formula and integrability. The derivation of that formula is outside the Lean verification. Polynomial decay cannot by itself establish either sign criterion.
