# Why a worst-case one-layer bound loses the physical rate

Consider the [Wilson law in the Lean statement](OMAStatements/S_wpc_yang_mills_existence_and_mass_gap.lean#L375-L401). For every nontrivial gauge image, the optimal one-layer contraction factor in Hilbert's projective distance, raised to the number of layers in one physical time unit, tends to **one**. The same holds when the inputs are continuous, strictly positive and gauge invariant. This rules out deriving a positive continuum rate just by iterating that worst-case bound. It places no upper bound on the physical mass gap.

## The transfer kernel

Write $G$ for the fixed compact unitary image in dimension $m=1+g.n$. Use the time axis 3 and a periodic spatial slice of side $L\ge 2$ with $N=L^3$ sites. Let $X,Y$ be consecutive spatial link configurations and $W_x$ the temporal link at $x$ between them. All product Haar measures below are normalized. Put

$$
d(A,B)=1-\operatorname{Re}\operatorname{tr}(AB^*)/m
       =\|A-B\|_F^2/(2m).
$$

Thus $\sqrt d$ is a bi-invariant distance. Let $S(X)$ be the sum of $d(P,I)$ over the spatial plaquettes of $X$ and put $s(X)=\exp(-\beta S(X)/2)$. For $\beta\ge0$ define

$$
\begin{aligned}
H(X,Y,W)&=\sum_x\sum_{i=0}^2
   d(W_x,X_i(x)W_{x+e_i}Y_i(x)^*),\\
A(X,Y)&=\int e^{-\beta H(X,Y,W)}\,dW,\\
K(X,Y)&=s(X)A(X,Y)s(Y).
\end{aligned}
$$

Here the sum runs over every spatial site and the three positive link directions. The temporal plaquette is $X_i(x)W_{x+e_i}Y_i(x)^*W_x^*$. Multiplying $K$ around the periodic time cycle counts each spatial plaquette once, and the temporal Haar integrals are independent conditional on the slices. This gives the exact spatial marginal up to the common partition function. The kernel is continuous and strictly positive. Substitution $W_x\mapsto W_x^{-1}$ shows $A(X,Y)=A(Y,X)$. Independent gauge transformations on the two slices are absorbed by left and right multiplication of the temporal links.

## A pair of incompatible slices

Choose any $z\in G$ different from $I$ and set $\rho=d(I,z)>0$. Use coordinate representatives $0,\ldots,L-1$ and define

$$
U_i(x)=I,\qquad V_i(x)=z^{\sum_{j<i}x_j}.
$$

For each $i<j$ the $ij$ plaquette of $V$ equals $z$ whenever $x_i<L-1$. There are $3(L-1)L^2$ such plaquettes. No condition on the order or centrality of $z$ is needed.

For $H(U,V,W)$ each link costs $d(W_x,W_{x+e_i}V_i(x)^*)$. Transport around one of the indicated plaquettes by right multiplication, using the inverse transport on reverse edges. The transported starting value differs from the original by multiplication by $z$ or $z^{-1}$. The triangle inequality for $\sqrt d$ gives a sum of four edge distances at least $\sqrt\rho$. Hence their four costs sum to at least $\rho/4$. Each link belongs to at most four indicated plaquettes, so

$$
H(U,V,W)\ge \frac{3\rho(L-1)L^2}{16}\ge \frac{3\rho N}{32}.
$$

For a self-pair $X=Y$ restrict every $W_x$ to $d(I,W_x)<\rho/256$. This open ball has Haar probability $\delta>0$. Conjugation by $X_i(x)$ preserves distance to $I$, so each edge costs at most $4\rho/256$. The $3N$ edges cost at most $3\rho N/64$. Consequently

$$
\eta=\frac{K(U,V)}{\sqrt{K(U,U)K(V,V)}}
=\frac{A(U,V)}{\sqrt{A(U,U)A(V,V)}}
\le \left(\delta^{-1}e^{-3\beta\rho/64}\right)^N.
$$

## The cost of iteration

For strictly positive continuous gauge-invariant functions let
$d_H(f,g)=\sup\log(f/g)-\inf\log(f/g)$. Write $\kappa$ for the supremum of $d_H(Kf,Kg)/d_H(f,g)$ over nonproportional pairs, with $K$ acting by spatial Haar integration. Positivity gives $\kappa\le1$ because each output ratio is a weighted average of input ratios.

Set $u=1/\sqrt{K(U,U)}$ and $v=1/\sqrt{K(V,V)}$. First consider endpoint measures
$F=2u\delta_U+v\delta_V$ and $J=u\delta_U+2v\delta_V$. The ratio $KF/KJ$ at $U$ is $(2+\eta)/(1+2\eta)$ and at $V$ its reciprocal. To realize the bound with functions, replace the atoms with nonnegative normalized continuous Haar densities supported on shrinking balls about the two endpoints. Full support provides such densities. Average each density over the compact slice gauge group, which leaves its image under $K$ unchanged. Add the same positive constant tending to zero to both combinations. Their ratios lie in $[1/2,2]$, and continuity of $K$ gives the stated two limiting output ratios. For $\eta<1$ the approximants are eventually nonproportional. It follows that

$$
\kappa\ge \frac{\log((2+\eta)/(1+2\eta))}{\log 2}
\ge 1-\frac{2\eta}{\log 2}.
$$

The last inequality uses $\log(1+2\eta)\le 2\eta$. For mesh $1/D$ and integer physical period $\ell\ge1$, $L=\ell D$. Wilson regularity gives $\beta/\log D\to b>0$ uniformly in the period. Thus for all sufficiently large $D$ the base in the bound for $\eta$ is at most $1/2$, and

$$
1\ge\kappa^D\ge1-2D\,2^{-D^3}/\log 2\longrightarrow 1.
$$

The hypotheses give a nontrivial image for every simple group in the statement. Otherwise all one-parameter exponentials would equal $I$, so their derivatives at zero would vanish, contrary to the nonzero commutator requirement.

This calculation concerns the product of the **single-step bounds**. The contraction of the full $D$-step kernel can be much better. The worst-case endpoint weights can concentrate on extremely unlikely slices, so estimates averaged in the Wilson law or restricted to a particular stress insertion remain viable. This argument is mathematical prose and has not been checked by Lean.

## A sufficient test on a single stress insertion

**Conditional argument.** This section gives a way to obtain [(W) in the stress argument](StressGap.md#1-one-estimate-on-the-wilson-trajectory) from a comparison of two finite-cylinder quantities. It also gives an equivalent microscopic test on the original cube. Both estimates remain open. The one-layer obstruction above concerns unrestricted endpoints, while the following test uses a fixed observable.

Use the same trajectory, pointwise ordered limits and stress label as in that argument. Denote the mesh denominator by $D$, the lattice period by $L=\ell D$, and the time second difference called $D(n)$ there by $d(n)$ here. Use the November data for this part. Choose a fixed microscopic energy-density representative $F_j$ supported on layers $[j-r,j+r]$, for an integer $r\ge1$ independent of mesh and volume. It is a time translate of $F_0$. Reflection through its central slice, reversing the orientation of temporal links, takes it to its complex conjugate for all sufficiently fine meshes.

Here is why this choice is available for $T_{tt}$. [WilsonData](YangMills/LatticeFields.lean) gives translation covariance, a grade-wise linear presentation of insertions and an involution $v\mapsto v^*$ on tokens implementing reflection. A token projecting to the time-time component has a raw presentation $u$ in grade four by the quotient law. Its adjoint has presentation $\operatorname{os}(u)$ in the same grade. The Wick factor is $+1$ and this component is self-adjoint, so the adjoint has the same projected label. Injectivity within grade four makes the projected fields equal. The raw average $(u+\operatorname{os}(u))/2$ still projects to that field. Its insertion has the claimed reflection identity by the reflection laws for both tokens and involutivity on tokens. The fixed stencil follows from Wilson regularity. [Reflection.lean](Reflection.lean) verifies the projection and reflection assertion. Neither a real-valued representative nor involutivity on the raw vector space is needed. The same construction applies to a shear component since its Wick factor is real.

Write $K$ also for the operator on the spatial slice $L^2$ space. It is positive semidefinite for $\beta\ge0$. Indeed, before gauge averaging, $\exp(-\beta\sum_e d(X_e,Y_e))$ is a positive definite kernel. Up to a constant it is the exponential of a positive multiple of a real Euclidean inner product, so its power series consists of positive definite tensor powers. Averaging independently over gauge transforms of both arguments preserves positive definiteness and gives $A$ by invariance of Haar measure. The endpoint factors $s$ also preserve it. Thus fractional powers are available, with no parity restriction on the lattice. The continuous kernel on a compact probability space is Hilbert–Schmidt and $Z_L=\operatorname{Tr}(K^L)>0$ for $L\ge2$.

Let $S_F$ be the integral kernel of a strip of $2r$ steps with the insertion in its center. Multiply the same one-step weights as for $K^{2r}$ by $F$ **before** integrating the interior spatial and temporal links. This kernel is Hilbert–Schmidt at each fixed mesh by boundedness of the continuous insertion. Reflection gives $S_F^*=S_F$. Set

$$
B=S_F K^D-K^D S_F,\qquad
N(x,y)=\frac{\|K^x B K^y\|_{\mathrm{HS}}^2}{Z_L}.
$$

Fix $n\ge1$ and take the period and denominator large enough that

$$
a=nD/2-r>0,\qquad b=(\ell-n-2)D/2-r,\qquad t=\lfloor b/2\rfloor>D.
$$

The periodic product gives the exact identity

$$
\begin{aligned}
d_L(n)&:=\mathbb E[(F_0-F_{-D})(F_{nD}-F_{(n+1)D})]\\
&=Z_L^{-1}\operatorname{Tr}(B^*K^{2a}B K^{2b})=N(a,b).
\end{aligned}
$$

Indeed $B^*$ inserts the later field minus the earlier field in the left strip, and $B$ takes the opposite difference on the right. Each strip has length $D+2r$. The two unmarked intervals have lengths $2a$ and $2b$. By translation invariance this is the temporal second difference, so the ordered limit of $d_L(n)$ is $d(n)$. Increasing $n$ by two gives $d_L(n+2)=N(a+D,b-D)$. This keeps the opposite seam in the calculation.

In an eigenbasis of $K$, the numerator of $N(x,y)$ is the sum of $|B_{ij}|^2\lambda_i^{2x}\lambda_j^{2y}$ for eigenvalues $\lambda_i\ge0$. For $x,y>0$ either all these norms vanish or all are positive. In the first case the desired finite inequality holds trivially. In the second case Hölder's inequality gives joint log convexity.

### Decay before taking either limit

Write $A_L(n)=\mathbb E[F_0 F_{nD}]$. For all sufficiently fine meshes with $D>2r$, and separations in the nonoverlapping range, the strip construction gives
$$
A_L(n)=\frac{\|K^{nD/2-r} S_F K^{(\ell-n)D/2-r}\|_{\rm HS}^2}{Z_L}.
$$
It is nonnegative and symmetric under $n\mapsto\ell-n$ because $S_F^*=S_F$. In the eigenbasis each summand is a nonnegative multiple of an exponential in $n$. Terms with a zero eigenvalue vanish in the interior of the range. Thus the sequence is convex, hence nonincreasing up to the midpoint by symmetry. The same argument for $d_L$ uses $B^*=-B$ and the symmetry $n\mapsto \ell-2-n$. In particular $d_L$ is nonnegative and nonincreasing up to $(\ell-2)/2$.

For $n\ge1$ with $n+2\le\ell/2$, telescoping gives
$$
\frac{n(n+1)}2 d_L(n)\le \sum_{j=1}^{n}j d_L(j)
 =A_L(1)-A_L(n+1)-n[A_L(n+1)-A_L(n+2)]\le A_L(1).
$$
The finite algebraic step is [WilsonPair.finite_window](Moments.lean), applied with index $n-1$ and array $j\mapsto A_L(j+1)$. The transfer representation is a written argument. Taking the mesh limit followed by the volume limit gives $0\le d(n)\le 2A(1)/(n(n+1))$. In particular the numerator is controlled by a fixed physical separation, so the estimate requires no bound on the coincident variance of a bare field. This proof supplies no positive exponential rate.

### An equivalent test on the original cube

For fixed $n\ge2$ set $W=K^{a-1} B K^b$ and, when the norms are nonzero, define the one-layer ratio

$$
Q=\frac{\|KW\|_{\mathrm{HS}}^2}{\|WK\|_{\mathrm{HS}}^2}.
$$

Both squares are marked traces on the original cube. Joint log convexity restricted to $u\mapsto N(a+u,b-u)$ compares the slope of its logarithm on $[-1,0]$ with the slopes on $[-D/2,0]$ and $[0,D/2]$. Thus for $D\ge2$,

$$
\frac{d_L(n)}{d_L(n-1)}\le Q^{D/2}
\le \frac{d_L(n+1)}{d_L(n)}.
$$

Suppose $d(n)>0$ for every $n$ so the finite denominators are positive eventually in the ordered limits. If a limiting value vanishes, monotonicity gives (W) directly. In the positive case (W) is **equivalent** to the existence of $c>0$ with

$$
\tag{B} Q\le 1-c/D
$$

at arbitrarily large fixed integers $n$, at all sufficiently large chosen periods for each such $n$, and then all sufficiently fine meshes. Indeed (B) gives $d(n)/d(n-1)\le e^{-c/2}$ for these $n$, which bounds every earlier successive ratio by log convexity. Conversely, (W) forces every successive ratio to be at most $e^{-m}$, since any larger ratio would propagate forward and contradict (W). At fixed $n$ the rightmost finite ratio is then eventually at most $e^{-m/2}$. Hence $Q\le e^{-m/D}\le1-m/(2D)$ eventually. This argument uses no convergence rate for a microscopic difference.

There is also a quantitative version. For positive $d$ put $m_*=-\lim_{n\to\infty}\log(d(n+1)/d(n))$. This limit exists by monotonicity of the ratios and is the largest nonnegative exponential rate allowed for $d$, since its successive ratios increase to $e^{-m_*}$. The finite secant bounds give

$$
m_*=\lim_{n\to\infty}\limsup_{\ell\to\infty}\limsup_{D\to\infty}
\frac D2(1-Q).
$$

Either inner upper limit can be replaced by a lower limit. Indeed the two secants first trap $-(D/2)\log Q$ between quantities with the required ordered limits. At each fixed $n$ they also force $\log Q=O(1/D)$ on the corresponding tails, so replacing $-\log Q$ by $1-Q$ contributes a vanishing error. This measures the exponential threshold of the given stress difference, without identifying it with the lowest energy in the full theory.

For even $L$ and $nD$, (B) has a direct conditional expectation interpretation. Put $h=L/2-1$ and denote the integral kernel of $K^h$ by $J$. Define

$$
U(x,z)=W(x,z)/J(x,z).
$$

The denominator is strictly positive. Since the strip for $W$ has length $(a-1)+(2r+D)+b=h$, $U$ is the conditional mean of the difference of the two stress insertions given its endpoint slices. The first insertion is $a-1+r$ layers from the left endpoint. Take slices $X,Y,Z$ at times $0,2,2+h$ in the original periodic Wilson law. Their joint density is $K^2(x,y)J(y,z)J(z,x)/Z_L$, where $K^2(x,y)$ denotes the kernel of the operator square. Then

$$
\begin{aligned}
\frac{\|WK\|_{\mathrm{HS}}^2-\|KW\|_{\mathrm{HS}}^2}{Z_L}
=\tfrac12\mathbb E\big[
 &|U(X,Z)-U(Y,Z)|^2\\
-&|U(Z,X)-U(Z,Y)|^2\big].
\end{aligned}
$$

To verify it, expand both squares. Each diagonal contribution integrates $|W(x,z)|^2 K^{h+2}(x,z)/J(x,z)$ against product Haar measure divided by $Z_L$, using symmetry of the kernels. These contributions cancel. The two cross terms give the two squared norms. Thus (B) asks for the displayed signed difference to be at least $(c/D)\|WK\|_{\mathrm{HS}}^2/Z_L$. This tests a specific conditional stress prediction. A lower bound on the first variation alone leaves the second variation uncontrolled.

The parity assumption is needed here for the stated conditional-mean interpretation. The operator comparison works without it. A version using endpoints a fixed physical distance apart and separate near and far variance bounds was discussed in [the project brief](https://lefttosolve.com/p/wpc-yang-mills-existence-and-mass-gap/agent.txt) by @jangsa. The single-layer ratio above uses both endpoints together and its equivalence follows from the finite secant bounds.

### A sufficient comparison with another cylinder

Put

$$
P=N(a,b),\qquad R=N(a+D,b-t),\qquad
q=\frac{N(a+D,b)}{N(a+D-1,b)} .
$$

Here $q$ measures one more microscopic step on the near side. The numerator of $R$ is the same marked trace on a shorter temporal cylinder of length $L-2(t-D)$, with the original spatial size, coupling, insertion and normalization $Z_L$. The following single estimate would suffice for some fixed $c>0$:

$$
\tag{C}
q\left(\frac RP\right)^{1/(t-D)}\le 1-\frac cD .
$$

Require it for an unbounded set of integers $n$, for each such $n$ at all sufficiently large periods in the chosen volume sequence and then all sufficiently fine meshes at that period. Ignore the zero-norm case. An overall rescaling $K\mapsto uK$ rescales $S_F$ by $u^{2r}$, $q$ by $u^2$, and $R/P$ by $u^{-2(t-D)}$, so (C) is independent of the transfer normalization. Equivalently one compares the one-step ratio $q$ with the geometric mean of the cost per added pair of layers between the shorter trace and the original one.

To prove sufficiency, monotonicity of the successive ratios in the first variable gives $N(a+D,b)\le q^D P$. In the second variable interpolate between $b$ and $b-t$ with $\theta=D/t$. This gives

$$
\frac{d_L(n+2)}P
\le (q^D)^{1-\theta}(R/P)^\theta
=\left[q(R/P)^{1/(t-D)}\right]^{D(1-\theta)}
\le e^{-c(1-\theta)}.
$$

At fixed $n$ the ordered limit of $\theta$ is zero. Thus $d(n+2)\le e^{-c}d(n)$ for the indicated unbounded set. As in [Section 2 of the stress argument](StressGap.md#2-from-the-unselected-point-pair-to-a-single-smeared-vector), $d$ is nonnegative, nonincreasing and log convex. If it ever vanishes its tail vanishes. Otherwise successive ratios are nondecreasing, and each is bounded above by the square root of any later two-step ratio. Hence $d(n)\le d(1)e^{-c(n-1)/2}$, proving (W) with rate $c/2$.

### A separate sufficient bound on the opposite seam

Alternatively normalize $K$ to operator norm one and use the corresponding $S_F$. It suffices to have $q\le 1-c/D$ as above and, for each indicated $n$,

$$
\limsup_{\ell\to\infty}\limsup_{D\to\infty}
\frac{\log(1+N(a,b-t))}{\ell}=0
$$

along the specified orders. Indeed $R\le N(a,b-t)$ by contractivity, and the interpolation bound before division by $P$ is $d_L(n+2)\le (e^{-c}P)^{1-\theta}R^\theta$. Since $\theta=O(1/\ell)$ after refinement, the upper limit of $R^\theta$ is at most one, and the same conclusion follows even if the limiting $P$ vanishes.

The shorter cylinder uses different temporal and spatial lengths. Convergence on cubic tori does not by itself supply this growth estimate. Neither (B) nor (C) has been proved for the Wilson trajectory. A bound on a bare local insertion would also miss the factor $K^{a+D-1}$ in the propagated insertion used by $q$.
