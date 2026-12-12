# A reflection test for the Wilson mass gap

[Mirror.target_of_matched](MirrorTarget.lean) is a **conditional proof** of the Left To Solve statement. It reduces the finite estimate to four ordinary Wilson boxes, one common change of coupling and one reflected partner per plaquette. The estimate can be averaged over that change of coupling.

There are two other conclusions. [Mirror.short_scale](MirrorTarget.lean) gives a lower bound on the width of the parameter set where correlations must be large at short physical scales. [Mirror.running_obstruction](MirrorBarrier.lean) shows precisely why a bound from two homogeneous partition functions loses too much information. Neither proves the needed decay at a larger scale.

## The quantity to bound

Use the [four periodic boxes](Plaquettes.md#the-four-experiments) with $h\ge2$. Each has time period $4h$, site count $V$, and two opposite strips centered at times $2h-2$ and $4h-2$. With $F_p$ the normalized Wilson cost of plaquette $p$, write

$$
E=\sum_p F_p,\qquad E_k=\sum_p u_p F_p,\qquad
M=\sum_p u_p=\frac{3V}{h}.
$$

Here $u_p$ is the first strip's share of plaquette $p$. The second strip is indexed by $j$. Let $\theta$ reflect the links about the two slices at $h-2$ and $3h-2$. It reverses temporal links, including their orientation. The base time of a reflected temporal link is $2(h-2)-t-1$ modulo $4h$. [Mirror.bill_reflect](MirrorGeometry.lean) proves $E_j=E_k\circ\theta$.

Set $A=\beta E_k$, $A^\theta=A\circ\theta$. Let $Z(s,t)$ be the integral of $\exp(-\beta E+sA+tA^\theta)$ against product probability Haar measure. All covariances below use its normalized law with **equal** parameters $s=t$. Write

$$
\begin{aligned}
C(s)&=\operatorname{Cov}_{s,s}(A,A^\theta),\\
Q(s)&=\beta^2 M\sum_p u_p\operatorname{Cov}_{s,s}(F_p,F_p\circ\theta),\\
D&=\left(\int_0^1\sqrt{Q(s)}\,ds\right)^2 .
\end{aligned}
$$

These are [Seam.connected](SeamPhysical.lean), [Mirror.budget and Mirror.cost](MirrorWilson.lean). Each supported plaquette contributes a nonnegative covariance. The code evaluates the reflected observable directly on the reflected links.

**Sufficient test.** Require $D\le1/30001$ on all four boxes. This follows already from $\int_0^1 Q(s)\,ds\le1/30001$ by [Mirror.cost_le](MirrorPressure.lean). The square-root test allows a peak of height $H$ on an interval of width $w$ to contribute at most $w\sqrt H$ to the integral before squaring.

[Mirror.test](MirrorPressure.lean) gives $\Delta_\beta(2h)\le1/1000$, with $\Delta$ defined in [Scale.md](Scale.md). To apply the conditional theorem one needs, for each simple group, a realized construction and one $K>0$ such that for arbitrarily late periods and then arbitrarily fine meshes, some $h\ge2$ with $2h\le K$ times the inverse mesh passes. The absolute pressure test can be obstructed by [independent discrete factors](DiscreteFactor.md).

## Why equal parameters suffice

[Mirror.rect_rp](MirrorPositive.lean) and [Mirror.shift_rp](MirrorShift.lean) prove positivity and symmetry of the real form

$$
B(f,g)=\int e^{-\beta E(U)} f(U)g(\theta U)\,d\mu(U)
$$

for continuous functions on one closed half of the box. The proof resamples the interior links while keeping the spatial links on both boundary planes fixed. The two half actions include half of each shared boundary plaquette. The two inner integrals coincide for reflected copies, so the form is a Gram form. [Mirror.local_observable and Mirror.local_bill](MirrorGeometry.lean) check that the first strip and its supported plaquettes are local to that half.

Define $v_s=e^{sA}/\sqrt{Z(s,s)}$. It satisfies $B(v_s,v_s)=1$. For every fixed continuous $f$, [Mirror.unitVec_deriv](MirrorDeriv.lean) gives

$$
\frac{d}{ds} B(v_s,f)=B(w_s,f),\qquad
w_s=(A-\mathbb E_{s,s}A)v_s,\qquad B(w_s,w_s)=C(s).
$$

Center each plaquette in the same manner. The inequality $2B(f,g)\le B(f,f)+B(g,g)$ and the nonnegative weights give $0\le C(s)\le Q(s)$ by [Mirror.weighted](MirrorAverage.lean) and [Mirror.speed](MirrorWilson.lean). This calculation retains the sign of every term in the covariance expansion.

Take $d=v_1-v_0$. Cauchy–Schwarz bounds the derivative of $B(v_s,d)$ by $\sqrt{Q(s)}\sqrt{B(d,d)}$. Its endpoint difference is $B(d,d)$. [Mirror.path_bound](MirrorChord.lean) proves $B(d,d)\le D$ using a scalar mean value theorem and the fundamental theorem of calculus. It works even when the form has a null space.

By [Seam.log_corners](SeamPhysical.lean) and [Mirror.log_path](MirrorOverlap.lean), the interaction between the two cuts is

$$
I=\log\frac{Z(1,1)Z(0,0)}{Z(1,0)Z(0,1)}
 =-2\log B(v_1,v_0)\le\frac{2D}{2-D}\qquad(D<2).
$$

Indeed $2-2B(v_1,v_0)=B(d,d)$ and $\log x\le x-1$ applies to the inverse overlap. At the chosen threshold $I\le 2/60001<1/30000$. The [four-axis comparison](SeamWilson.lean) gives the pressure bound.

## How broad must an obstruction be?

Write $W(d)=|\{s\in(0,1):Q(s)>d^2\}|$ for Lebesgue measure. The [unitary trace range](MirrorFace.lean) and [bounded covariance inequality](MirrorRange.lean) give $\sqrt{Q(s)}\le|\beta M|$. Splitting the integral on this set and its complement gives

$$
D\le (d+W(d)|\beta M|)^2\quad(d\ge0).
$$

If $\Delta_\beta(2h)>1/1000$, then [Mirror.wide](MirrorWidth.lean) forces at least one box to satisfy

$$
W(1/350)\,|\beta M|>1/350.
$$

Otherwise all four costs would be at most $(2/350)^2<1/30001$. At each parameter in that exceptional set, some supported $p$ has $(\beta M)^2\operatorname{Cov}_{s,s}(F_p,F_p\circ\theta)>(1/350)^2$ by [Mirror.high_pair](MirrorWidth.lean). The plaquette may depend on $s$. A separate [witness theorem](MirrorWidth.lean) gives one interior $s$ and one pair with scaled covariance strictly above $1/30001$.

On a realized trajectory this width conclusion holds eventually in the period and then eventually in the mesh, for **every** $h\ge2$ with $2h$ at most a fixed positive multiple of the inverse mesh. It concerns the partially weakened Wilson laws. It supplies no lower bound on one fixed continuum correlation.

## An estimate from the unmodified theory

Let $Z_\gamma$ denote the ordinary partition function on the same rectangle, with coupling $\gamma$ on every plaquette. [Mirror.integrated](MirrorInterior.lean) proves for $\beta\ge0$ and $0\le b<c$

$$
\int_0^b C(s)\,ds \le
R(b,c)=\frac{\log Z_{(1-c)\beta}-\log Z_\beta}{4h(c-b)}.
$$

This controls the **whole-strip** covariance $C$, which can itself be used in the path bound. It does not upper-bound the larger quantity $Q$.

To see the estimate, put $F(s)=\log Z(s,s)$. Its derivative is the mean of $A+A^\theta$ and is nonnegative. Its second derivative is the variance of that sum. Subtracting $4C(s)$ leaves the variance of $A-A^\theta$. [Mirror.integral_mixed](MirrorSlope.lean) therefore bounds the integral by $(F(c)-F(0))/(4(c-b))$.

On a common finite grid, write $K$ for an ordinary transfer and $J$ for a transfer at coupling $(1-c)\beta$. [Mirror.trace_bound](MirrorTrace.lean) proves

$$
h r^2\operatorname{tr}((K^{h-1}J)^2)
 \le r^{2h}\operatorname{tr}(J^{2h})+(h-1)\operatorname{tr}(K^{2h}).
$$

Symmetrizing in the eigenbasis of $K$ first bounds the trace by $\operatorname{tr}(K^{2h-2}J^2)$. Scalar Young inequalities in the spectral measures of $J$ then give the display. [Mirror.tilt_bound](MirrorLoop.lean) passes to the exact integrals. Taking $r^{2h}=Z_\beta/Z_{(1-c)\beta}$ gives $F(c)-F(0)\le(\log Z_{(1-c)\beta}-\log Z_\beta)/h$.

## Why optimizing this bound cannot close the proof

For every simple group in the formal statement, [Mirror.bulk](MirrorBarrier.lean) proves that for all sufficiently large $\beta$, **uniformly in all rectangles with sides at least two and all $c\ge0$**,

$$
\log Z_{(1-c)\beta}-\log Z_\beta \ge \frac{cV}{512(1+e)}.
$$

Here is the local reason. Write $w(v)=1-\operatorname{ReTr}(v)/n$ in representation dimension $n$. A nonconstant one-parameter subgroup and continuity yield an element $v$ with $\beta w(v)=1/64$ at each sufficiently large $\beta$ by [Mirror.natural_scale](MirrorBarrier.lean).

Left-multiply the temporal link at one site by $v$. Call the map $T$, and let $S$ be the sum of the costs of its incident plaquettes. Product Haar measure is invariant, and the entire change of $E$ is $S(TU)-S(U)$. The [trace inequalities](MirrorUnitary.lean) and [link incidence calculation](MirrorChange.lean) give

$$
w(v)\le2S(U)+2S(TU),\qquad S(TU)\le 2S(U)+24w(v).
$$

The second estimate uses a deliberately loose count of at most twelve affected plaquettes. When $\beta S(U)<1/256$ these inequalities imply $1/256\le\beta S(TU)\le1$. On that event $e^{-\beta E(U)}\le e\,e^{-\beta E(TU)}$. On the complementary event $256\beta S(U)\ge1$. Integrating the resulting two bounds and changing variables gives $\mathbb E_\beta[\beta S]\ge1/(256(1+e))$ by [Mirror.perturbed](MirrorEntropy.lean).

Sum over one temporal link per site. Each plaquette is counted at most twice, giving $\mathbb E_\beta[\beta E]\ge V/(512(1+e))$. [Mirror.entropy](MirrorEntropy.lean) bounds the log partition difference below by $c\mathbb E_\beta[\beta E]$.

Consequently, for every $0\le b<c$,

$$
R(b,c)\ge\frac{V}{2048(1+e)h}.
$$

This grows like $h^3$ in the four boxes. [Mirror.running_obstruction](MirrorBarrier.lean) proves that at each fixed period, on all sufficiently fine meshes, the explicit upper bound exceeds $1/30001$ for every $h\ge2$, every box and every choice of endpoints. **This is a lower bound on the upper estimate only.** The actual opposite-strip covariance can be much smaller. Establishing smallness requires information about the interaction across the separation that the homogeneous partition difference discards.
