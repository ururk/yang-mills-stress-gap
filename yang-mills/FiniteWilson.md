# Finite Wilson correlations and the mass gap

The [finite-volume proof](CutPositive.lean) starts with the Wilson plaquette action and product Haar probability. It proves time reflection positivity for every even side length and real coupling. It gives [bounds at all difference orders](CutOrders.lean) for a reflected insertion. The remaining question is whether the actual stress insertion loses a fixed positive fraction of its squared reflection norm under a second differencing operation at arbitrarily large separations.

## The quantities in the test

Write $A(t)$ for the [real part of the finite two-point function](CutPair.lean) of a fixed reflected token, at positions $0$ and $t$ on the time axis. The period is $2H$ in physical units. One physical unit spans a whole lattice denominator. Define

$$
\delta A(t)=A(t)-2A(t+2)+A(t+4),\qquad B_n=\delta A(2n),\qquad C_n=\delta^2 A(2n).
$$

Here $\delta^2$ means applying $\delta$ twice. The results below keep the lattice mesh, period and token fixed within each inequality. The eventual mesh threshold in the finite bounds is uniform in every other displayed index.

## Reflection across the two spatial slices

Let $R$ reflect time and invert each reflected temporal link. The fixed links lie on the spatial slices at time zero and half the period. For a continuous observable $F$ supported in the closed positive half, define

$$
[F,G]=\mathbb E_W\!\left[\overline{F(RU)}G(U)\right].
$$

1. [CutGeometry](CutGeometry.lean) and [CutAction](CutAction.lean) split the exact Wilson energy as $S(U)=S_+(U)+S_+(RU)$. Spatial plaquettes on either boundary carry half weight. Temporal links starting at zero point into the positive half.
2. [CutCompact](CutCompact.lean) proves compactness and strictly positive normalization. [CutSwap](CutSwap.lean), [CutHaar](CutHaar.lean) and [CutAverage](CutAverage.lean) justify integrating the positive interior independently and reflecting the other half.
3. Put $w=e^{-\beta S_+}$, write $M$ for interior Haar averaging, and let $Z$ be the Wilson partition function. [WilsonCut.wilson_gram](CutPositive.lean) proves
   $$
   [F,G]=Z^{-1}\int\overline{M(wF)}M(wG)\,d\mu_{\rm Haar}.
   $$
   In particular $[F,F]\ge0$. [CutForm](CutForm.lean) supplies Cauchy–Schwarz for its real part.

The [boundary predictor](CutProjection.lean) is $P F=M(wF)/M(w)$. Its denominator is strictly positive. Lean verifies orthogonality of $F-PF$ to every continuous two-slice observable and $[F,F]=\mathbb E_W|PF|^2$. For the score

$$
s(F,X)=2\operatorname{Re}\mathbb E_W[\overline X F]-\mathbb E_W|X|^2,
$$

[CutVariational](CutVariational.lean) proves the exact identity $[F,F]-s(F,X)=\mathbb E_W|PF-X|^2$ for each such $X$. The maximum is attained at $X=PF$.

## What follows on a finite torus

Let $F_n$ denote the token inserted at time $n$. [CutLocal](CutLocal.lean) establishes half support at $1\le n<H$ on sufficiently fine meshes. [CutTranslate](CutTranslate.lean) and [CutPair](CutPair.lean) identify $\operatorname{Re}[F_a,F_b]=A(a+b)$ and prove time symmetry. Replacing $F_n$ by $F_n-F_{n+2}$ produces the same matrix with $A$ replaced by $\delta A$ and with $H$ reduced by two. This is [States.difference](CutHankel.lean).

* [torus_bound](CutHankel.lean) gives $0\le B_n$ and $n(n+1)B_n/2\le A(2)$ for $n\ge1$ and $2(n+2)\le H$.
* [uniform_orders](CutOrders.lean) gives, for $n\ge1$ and $2(n+2)+2r\le H$,
  $$
  0\le\binom{n-1+2r}{2r}\delta^r A(2n)\le A(2).
  $$
  [CutWindow](CutWindow.lean) uses convexity and time symmetry to prove monotonicity in the available window. [CutBinomial](CutBinomial.lean) sums these inequalities backwards twice per order. For $r\ge2$ and $6r+6\le H$, the resulting bound is $16^r\delta^r A(4r+2)\le 2r A(2)$. Both the order and the separation grow here.

## The missing lower bound

[finite_contraction](CutLoss.lean) proves that whenever $1\le n$ and $2(n+3)\le H$,

$$
0\le C_n\le B_n-B_{n+1}.
$$

Fix $0<q<1$. The additional estimate needed in this approach is

$$
\boxed{(1-q)B_n\le C_n.}
$$

At any successful separation it gives $B_{n+1}\le qB_n$. Cauchy–Schwarz gives $B_j^2\le B_{j-1}B_{j+1}$, so the same contraction propagates **backwards** to earlier separations on that torus. The proof treats zeros without dividing by $B_j$. In particular $B_n\le q^{n-1}A(2)$.

There is a direct formulation in terms of the fixed slices. Write $U_n=F_n-F_{n+2}$ and $V_n=U_n-U_{n+2}$. The missing lower bound says that for every continuous boundary predictor $Y$ for $U_n$ there is a continuous boundary predictor $X$ for $V_n$ with

$$
s(V_n,X)\ge(1-q)s(U_n,Y).
$$

[compare_delta](CutPredict.lean) proves equivalence by identifying both maxima. The predictors may depend on the mesh, period and separation.

### From successful finite tests to the target

For a chosen refinement, use one fixed reflected token representing the time-time stress component and one fixed $q$. [Reflection](Reflection.lean) establishes the availability of such a token from the reconstruction hypotheses. [Fraction](CutGap.lean) requires the boxed inequality for arbitrarily large $n$, then arbitrarily large period indices at each such $n$, then arbitrarily fine meshes at each such period index. A single diagonal sequence of triples does not establish these quantifiers.

[CutLimit](CutLimit.lean) passes to the mesh limit first and the volume limit second. The continuum two-step difference is the sum of three consecutive unit-step second differences with coefficients $1,2,1$. All three are nonnegative. [CutGap](CutGap.lean) thus yields the [one-correlation hypothesis](Formalization.md) with $m=-\log(q)/2$ and a common spectral gap of at least

$$
\frac{-\log q}{12\cosh(10)}.
$$

[target_of_prediction](CutPredict.lean) derives the exact Left To Solve target **assuming** one realized construction passing this test on one refinement for every simple gauge group. The finite positivity and difference bounds alone supply neither that construction nor the boxed inequality. The [one-phase test](PhaseSelection.md) is a separate route that only needs one gapped vacuum.

## Why the upper estimates are insufficient

[CutObstruction](CutObstruction.lean) proves that the scalar moment sequence

$$
A(t)=\int_0^1 x^t\,dx=\frac1{t+1}
$$

satisfies the binomial inequalities at every order. At each fixed order the ratio between consecutive even samples tends to one. In particular,

$$
\frac{\delta^2 A(t)}{\delta A(t)}=\frac{48}{(t+7)(t+9)}\longrightarrow0.
$$

Every fixed $q<1$ eventually fails the boxed test for this sequence. It is a counterexample to an inference from the upper estimates. It makes no claim about the Yang–Mills spectrum or about which sequences the Wilson action realizes.
