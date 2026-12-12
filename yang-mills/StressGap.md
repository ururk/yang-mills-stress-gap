# From one energy-density correlation to a spectral gap

**Conditional result checked in Lean for the energy density.** The estimate (W) remains open. [WilsonPair.phase_gap](StressGap.lean#L58) proves the lower gap for every phase from (W) and the phase and stress data of the [November Wilson construction](https://github.com/yang-mills-group/OpenAI-YM-20261104/tree/c1bb5a5566b2bad9d593980d470439f815895317). [StressTarget.lean](StressTarget.lean) connects this implication to the [Left To Solve statement](OMAStatements/S_wpc_yang_mills_existence_and_mass_gap.lean). The [formalization guide](Formalization.md) records the precise hypotheses and differences in proof strategy. The optional shear extension in §2.1 remains a written argument.

The main observation is that a local energy density which generates time translations cannot have a positive vacuum threshold while the rest of the theory has arbitrarily low positive energies. The proof uses the causal support of a commutator, the frequency restrictions on its two terms, and the maximum modulus principle. It needs no assumption that stress insertions generate a dense subspace.

The analysis of causal commutator support goes back to Jost, Lehmann and [Dyson](https://doi.org/10.1103/PhysRev.110.1460). [Borchers, §2](https://doi.org/10.1007/s00023-002-8609-6) uses related spectral geometry in a different problem about gaps in the spectrum of a representation without a vacuum. Here Section 5 proves the particular estimate needed directly, including the fixed enlargement of the causal cone due to smearing.

## 1. One estimate on the Wilson trajectory

Fix a gauge group, a construction and one of its volume subsequences as in [Wilson.ContinuumLimit and Construction.Realizes](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/Existence.lean#L18-L46). Write $t$ for the time axis, which is the last coordinate in Lean. Choose **one fixed token** projecting to the grade-four stress component $T_{tt}$. This is possible by [Reconstructed.represents](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/CorrelationHierarchy.lean#L117-L134). Both insertions use that token. No centering at finite mesh is needed.

For an integer $n\ge1$, let $A(n)$ be the limit of the Wilson expectation of the product of those insertions at the origin and $n e_t$. First refine the mesh at each sufficiently large fixed physical period, then take the chosen sequence of periods to infinity. At denominator $D$ the sites are $0$ and $nD e_t$ modulo the lattice size. The period need only exceed $2(n+2)$ to evaluate all three pairs below inside the patch. [FixedPointReturns.fixedPeriod](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/FiniteVolume.lean#L33-L42) followed by `ContinuumLimit.pointwise` identifies $A(n)$ with the unselected Euclidean correlation. Every limit here precedes the large-$n$ estimate.

The missing bound is

$$
\tag{W}
D(n):=A(n)-2A(n+1)+A(n+2)\ \le C e^{-mn}
\quad\text{for arbitrarily large integers }n,
$$

for some $m>0$ and finite $C\ge0$. The constants may depend on the group and the chosen construction. Below we show that $D(n)$ is real and nonnegative. Equivalently, one can put the real part on the left of (W). The same statement with $D(n)$ written as the ordered limit of a single linear combination of the three finite Wilson expectations requires no extra interchange of limits.

**Conclusion.** Assuming (W), every reconstructed phase has zero spectral projection on

$$
0<E<\frac{m}{6\cosh 10}.
$$

The selected phase also has a nonzero projection on some bounded positive-energy interval. The numerical factor is chosen for a short proof.

For a given phase, Sections 3–5 only need a positive threshold for *one* compactly smeared energy density in that phase. Section 2 shows why (W) suffices even when the selected character has zero probability.

**Alternative input.** One may instead use just the shear component $T_{12}$ for two distinct spatial axes. The same bound on its second difference suffices. A bound $A_{12}(n)\le Ce^{-mn}$ on the shear pair itself along an unbounded integer sequence also suffices. Section 2.1 connects the shear to the energy density.

## 2. From the unselected point pair to a single smeared vector

Use the [phase reconstruction data](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/VacuumReconstruction.lean#L89-L149). We need the Wightman axioms, invariance of labels under translations, the adjoint relation for stress, the continuous holomorphic two-point tube with its joint tempered boundary and Euclidean values, and the identification of the selected theory. We also use [continuity in the character, the full-support probability measure, and the mixture identity](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/CorrelationHierarchy.lean#L117-L134). The Wick factor for two time indices is $-(-i)^2=1$, so the label for the Minkowski energy density is exactly the one used in $A$.

Fix a phase $\chi$ and denote its energy density by $\Theta$, its vacuum by $\Omega$, its unitary translations by $U$, and its nonnegative time generator by $H$. Use $U(s e_t)=e^{isH}$ and an inner product linear in the second entry. The joint spectral variables $(E,\mathbf p)$ obey $E\ge|\mathbf p|$. These operator formulas follow from the diagonal characteristic functions in W0 by polarization and the projection-valued spectral calculus.

Let $A_\chi(n)$ be the phase point pair from Section 1. For a real compactly supported smooth spacetime function $b$, put $v_b=\Theta(b)\Omega$. Write $W_\chi$ for the continued two-point function of the stress labels. For $\operatorname{Im}z>0$, set

$$
F_b(z)=\int b(X)b(Y)\,
 W_\chi\big((X_t,Y_t+z),(\mathbf X,\mathbf Y)\big)\,dX\,dY .
$$

We claim $F_b(z)=\langle v_b,e^{izH}v_b\rangle$. Holomorphy of the integral follows by continuity on compact subsets and Morera's theorem. For $z=u+is$, substitute $Y_t'=Y_t+u$. The boundary test becomes $b\otimes \tau_{u e_t} b$, with $\tau_x b(y)=b(y-x)$. The slice functionals for heights $(0,s)$ converge on every joint Schwartz test as $s\downarrow0$. They are continuous by the slice growth bound. They are pointwise bounded for $0<s\le1$ by convergence at zero and that bound away from zero. Uniform boundedness on the Fréchet space of Schwartz tests gives equicontinuity, hence uniform convergence on compact sets of tests. In particular the boundary limit is locally uniform in $u$. It is $\langle v_b,U(u e_t)v_b\rangle$ by the tensor boundary identity, stress adjoint and covariance. The spectral formula on the right of the claim is holomorphic in the upper half-plane and continuous to its boundary. Their difference has continuous zero boundary. Schwarz reflection and the identity theorem prove the claim.

Take real nonnegative compact smooth approximate identities $b_\epsilon$ supported in balls shrinking to zero and of integral one. By joint tube continuity at imaginary times $(0,in)$ and the Euclidean identity,

$$
A_\chi(n)=\lim_{\epsilon\downarrow0}
\langle v_{b_\epsilon}, e^{-nH} v_{b_\epsilon}\rangle.
$$

Writing $D_\chi(n)$ for the second difference and $R_n=e^{-nH/2}(1-e^{-H})$ gives

$$
D_\chi(n)=\lim_{\epsilon\downarrow0}\|R_n v_{b_\epsilon}\|^2.
$$

Each term is an integral of $e^{-nE}(1-e^{-E})^2$ against a finite positive measure. Thus $D_\chi$ is nonnegative, nonincreasing and log-convex. The last assertion is the Cauchy–Schwarz inequality $D_\chi(n+1)^2\le D_\chi(n)D_\chi(n+2)$ passed to the limit.

There is an exact finite measure for the whole sequence. Apply the same two-test argument with $b_\epsilon$ in the first slot and $b_\delta$ in the second. As both radii tend to zero, the inner product of $e^{-H/2}v_{b_\epsilon}$ and $e^{-H/2}v_{b_\delta}$ tends to $A_\chi(1)$ by joint continuity. These vectors are Cauchy. For their limit $w_\chi$, the spectral measure of $e^{-H}$ in $w_\chi$ is a finite positive measure $\sigma_\chi$ on $[0,1]$ satisfying

$$
A_\chi(j+1)=\langle w_\chi,e^{-jH}w_\chi\rangle
=\int_0^1 x^j\,d\sigma_\chi(x),\qquad
D_\chi(j+1)=\int_0^1 x^j(1-x)^2\,d\sigma_\chi(x).
$$

[JointBoundary.lean](JointBoundary.lean) and [Tube.lean](Tube.lean) prove this representation by taking a compact limit of weighted measures. [Reality.lean](Reality.lean) checks the imaginary parts and the full complex moment identity. [Moments.lean](Moments.lean) checks that the representation implies positivity, monotonicity and log convexity of the second differences. [WilsonPhase.lean](WilsonPhase.lean) uses these properties, and starts its index at $j=0$ for physical separation one.

**Decay available without (W).** The phase and mixture sequences obey
$$
\sum_{n=1}^{M} nD(n)
=A(1)-A(M+1)-M[A(M+1)-A(M+2)]\le A(1).
$$
Since $D$ is nonnegative and nonincreasing, $D(n)\le 2A(1)/(n(n+1))$. In fact $n^2D(n)\to0$ by applying summability to the tail from $\lceil n/2\rceil$ to $n$. [StressDecay.lean](StressDecay.lean) checks the telescoping identity and the inverse-square bound. [LittleO.lean](LittleO.lean) checks the stronger limit for both the phases and their mixture. [OneLayer.md](OneLayer.md#decay-before-taking-either-limit) obtains the bound on the finite cylinders as well.

The polynomial bound cannot settle (W). For example take the uniform measure on $[0,1]$ in the displayed moment formula. It gives $A(n)=1/n$ and $D(n)=2/(n(n+1)(n+2))$. This sequence satisfies all the positivity, summability and log-convexity tests above and fails every positive exponential rate, even on a subsequence. This is an example about moment sequences only.

By the mixture identity, $D(n)=\int D_\chi(n)\,d\nu(\chi)$. In fact (W) forces

$$
D_\chi(n+1)\le e^{-m}D_\chi(n)\qquad(n\ge1)
$$

for every character. Otherwise at some $n$ the denominator is positive by monotonicity, and on an open neighborhood $V$ we have $D_\chi(n)\ge c>0$ and $D_\chi(n+1)>qD_\chi(n)$ for a fixed $q>e^{-m}$. Log-convexity propagates $D_\chi(n+j)\ge c q^j$ there. As $\nu(V)>0$, this contradicts (W) along its unbounded sequence.

Now fix a real nonnegative smooth product bump $f=h\otimes g$ with compact support and $\int h=\int g=1$, in time and space respectively. Translation covariance gives

$$
v_{f*b_\epsilon}=\int f(x)\,U(x)v_{b_\epsilon}\,dx.
$$

This follows by integrating translates in the Schwartz topology and applying the continuous vacuum field map. Since $R_n$ commutes with $U$, taking norms and passing to the limit yields

$$
\|R_n v_f\|^2 \le D_\chi(n) \le D_\chi(1)e^{-m(n-1)}.
$$

Any spectral mass of $v_f$ in $(0,m)$ would give positive mass on some $[\delta,b]\subset(0,m)$ and hence a lower bound proportional to $e^{-bn}$. This is impossible. Subtract the vacuum scalar to form the operator

$$
S=\Theta(f)-\langle\Omega,\Theta(f)\Omega\rangle\,1.
$$

The spectrum of $S\Omega$ is contained in $E\ge m$, allowing the zero vector. Indeed $E=0$ forces $\mathbf p=0$ by the cone condition, and the invariant subspace is the vacuum line by W0.

### 2.1. Optional replacement by one shear pair

This variant also uses the [tensor transformation and conservation laws](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/VacuumReconstruction.lean#L35-L64). Denote the Minkowski components by $M_{ij}$. The Wick factor for two spatial indices is $-1$, so the pair of Euclidean shear insertions gives the same sign as the pair of Minkowski shear insertions. The arguments above give $0\le D_{12,\chi}(n)\le A_{12,\chi}(n)$, because $0\le(1-e^{-E})^2\le1$. Both proposed shear bounds therefore give, for each phase,

$$
P_m M_{12}(b)\Omega=0,\qquad P_m=\mathbf1_{(0,m)}(H),
$$

for every compactly supported smooth spacetime test $b$. Indeed the convolution argument works unchanged for **every** nonnegative normalized smooth compact test. Their complex linear span is all such tests without the sign or normalization restriction. For a real test, add a sufficiently large multiple of a nonnegative bump equal to one on its support, then subtract that multiple. Apply this separately to the real and imaginary parts.

Spatial rotations preserve energy and send this pair of axes to any ordered orthogonal spatial pair. Thus the assertion holds for every $M_{ij}$ with distinct spatial $i,j$. Fix $0<b_0<m$ and boost along $i$ by a nonzero rapidity $\theta$ small enough that $b_0<me^{-|\theta|}$. The joint spectral measure transforms contragrediently under Lorentz transformations. Indeed conjugating translations by the symmetry of a linear Lorentz transformation $\Lambda$ gives $U(\Lambda x)$ by the coordinate law, and uniqueness of Fourier transforms after polarization determines the transformed projections. Both the boost and its inverse change the energy of a cone vector by factors between $e^{-|\theta|}$ and $e^{|\theta|}$, since $|p_i|\le E$. They fix zero. Consequently the transformed vacuum field vector has no spectral mass in $(0,b_0)$.

By field covariance, vacuum invariance and the tensor law, this transformed vector is

$$
\cosh\theta\,M_{ij}(b')\Omega+\sinh\theta\,M_{tj}(b')\Omega ,
$$

choosing the sign of the boost accordingly. The pulled-back test $b'$ ranges over all smooth compact tests. The first summand has no mass in $(0,b_0)$, so neither does the second. Letting $b_0$ increase to $m$ gives $P_m M_{tj}(b)\Omega=0$ for every spatial $j$. Symmetry gives the same for $M_{jt}$.

Apply the conservation law with second index $t$ to $\Omega$ and project by $P_m$. Every spatial derivative term vanishes, leaving $P_m M_{tt}(\partial_t b)\Omega=0$. By translation covariance and test continuity the function

$$
s\longmapsto P_m M_{tt}(\tau_{s e_t}b)\Omega
=e^{isH}P_m M_{tt}(b)\Omega
$$

has zero derivative everywhere. Its value lies in strictly positive energies, so constancy forces it to vanish. This proves exactly the threshold needed for $S\Omega$ in Section 3. No step transfers a gap from a general tensor operator lacking these transformation and conservation laws.

## 3. A commutator with constant spatial integral

[ThresholdGap.lean](ThresholdGap.lean) proves the implication of Sections 3–5 for any phase using the derivative of the translated word at zero. The proof below illustrates the same mechanism with the generator $H$.

For the remainder of the lower-bound proof fix one phase. Use the [Minkowski stress implementation law](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/VacuumReconstruction.lean#L35-L87) for time translations. Write $S_x=U(x)S U(-x)$ and $x=(s,\mathbf x)$. Use the parameters

$$
\mu=m/3,\qquad a=\mu/\cosh 10,\qquad d=a/2.
$$

Suppose $P=\mathbf1_{(0,d)}(H)\ne0$. Choose a finite word $B$ in compactly smeared fields with $\psi=P B\Omega\ne0$.

Here are the domain facts used in making this choice. Products of smeared fields on the common dense domain are closable, since the reversed product of adjoints acts there. For fixed labels and a fixed vector in that domain the word vector is separately continuous in the Schwartz tests. Indeed, after the varying field the fixed product to its left is closable. The vector before that product depends continuously on the varying test by W1. The composite is everywhere defined on the Schwartz space and has closed graph by closability, hence is continuous. Separate continuity of multilinear maps on a finite product of Fréchet spaces implies joint continuity. This proves the assertion about compact tests by cutoff approximation, W1 cyclicity and density. In particular simultaneous translation of the tests gives a differentiable word vector. No domain assumption on the projected vector $\psi$ is needed.

Define

$$
F(s,\mathbf x)=\langle\psi,[S_x,B]\Omega\rangle.
$$

By locality it vanishes for $|\mathbf x|>|s|+R$ for some $R$ fixed by the supports of the tests in $B$ and $f$. It is continuous and bounded by a polynomial in $(s,\mathbf x)$, since translated Schwartz seminorms grow polynomially and the relevant field maps are continuous.

For every $s$ the spatial integral is the **same nonzero constant**

$$
\int_{\mathbb R^3} F(s,\mathbf x)\,d\mathbf x
=\langle\psi,H B\Omega\rangle
=\int_{(0,d)} E\,d\mu_{B\Omega}(E)>0 .
\tag{1}
$$

Here $\mu_v$ denotes the energy spectral measure of $v$. To see (1), integrate over a ball of radius $L>|s|+R$, increasing $L$ as needed. The stress test becomes $h(\cdot-s)c_L$ with $c_L=\mathbf1_{\mathrm{ball}(L)}*g$ smooth, compactly supported and one on a ball whose radius tends to infinity. At fixed $s$ choose that inner ball so the rest of the time slab is spacelike to all test supports of $B$. The scalar subtraction disappears in the commutator. Integrating on this finite ball commutes with applying the field to the relevant vectors by the continuity just proved.

In `ContinuedStress.implements` take the constant identity Lorentz curve, zero velocity matrix and unit time translation. The Lorentz curve paired with zero translation corresponds to the identity by coordinate injectivity. Its action on labels is constant, so grade injectivity makes the grade derivative zero. The identity gives $i[Q,\Phi(b)]=\Phi(-\partial_t b)$ for the resulting localized charge $Q$ and each letter, using coverage of the labels. Apply the product rule. Since translations fix labels and leave the vacuum invariant, $i[Q,B]\Omega$ equals the derivative of $U(r e_t)B\Omega$ at zero, namely $iH B\Omega$. This proves (1).

## 4. Two separated frequency regions

Use the Fourier kernel $e^{-i(\omega s+\mathbf p\cdot\mathbf x)}$. We show the joint Fourier support of $F$ lies in

$$
\{\omega\le a-|\mathbf p|\}\ \cup\ \{\omega\ge m\}.
\tag{2}
$$

For the first term, write

$$
\langle\psi,S_x B\Omega\rangle
=\langle U(-x)\psi,Y(x)\rangle,\qquad
Y(x)=U(-x) S_x B\Omega=S U(-x)B\Omega .
$$

The norm of $Y$ grows at most polynomially. Testing against a common-domain vector moves $S$ to its adjoint, proving that $Y$ has Fourier support in the negative cone. Density extends this assertion to all test vectors by the polynomial norm bound. The spectrum of $\psi$ is in the compact cone segment $0\le E\le d$. Approximate $U(-x)\psi$ by finite spectral sums using partitions of that segment with mesh tending to zero. They converge pointwise, with norms bounded by $\|\psi\|$ by orthogonality. Each term in the scalar pairing has Fourier support in a translate of the negative cone by a point $(E,\mathbf q)$ with $|\mathbf q|\le E\le d$. Such a translate has

$$
\omega\le E-|\mathbf p-\mathbf q|\le 2d-|\mathbf p|.
$$

Dominated convergence on Schwartz tests preserves this closed support restriction. For the other term $B S_x\Omega=B U(x)S\Omega$, test first against domain vectors to move $B$ to its adjoint. The threshold from Section 2 gives support in $\omega\ge m$. The polynomial norm bound on $B S_x\Omega$ from Section 3 again permits arbitrary test vectors. This proves (2).

## 5. The analytic obstruction

We now use only continuity, polynomial boundedness, the support $|\mathbf x|\le |s|+R$, (1) and (2). For positive integers $N$ define the entire function

$$
G_N(p)=\int_{\mathbb R^4} F(s,\mathbf x)
\exp\!\left(-\frac{s^2}{2N}-i\mu s-ip x_1\right)
\,ds\,d\mathbf x,\qquad p\in\mathbb C .
$$

The spatial support gives absolute convergence and holomorphy by domination on compact $p$ sets. On every such set, uniformly,

$$
|G_N(p)|\le \exp\!\left(N\left[\tfrac12(\operatorname{Im}p)^2+o(1)\right]\right).
\tag{3}
$$

Indeed the absolute integrand after spatial integration is bounded by a polynomial in $1+|s|$ times $\exp(-s^2/(2N)+|\operatorname{Im}p|(|s|+R))$. Completing the square costs only a polynomial in $N$ besides the displayed exponential.

For real $|p|\le\mu$ we have the sharper uniform estimate

$$
|G_N(p)|\le \exp\!\left(N\left[-\tfrac12(\mu-a+|p|)^2+o(1)\right]\right).
\tag{4}
$$

To verify the restriction to a spatial frequency, put $F_{\mathbf k}(s)=\int F(s,\mathbf x)e^{-i\mathbf k\cdot\mathbf x}\,d\mathbf x$. These functions grow at most polynomially in $s$ uniformly in real $\mathbf k$, and define a smooth family in the space of temporal tempered distributions, since differentiation introduces powers of $\mathbf x$ bounded on the support by powers of $|s|+R$. If a compact temporal frequency test lies in the open gap in (2) at $\mathbf k$, it does so on a neighborhood of $\mathbf k$. Testing there in both variables and using continuity shows its pairing with $\widehat F_{\mathbf k}$ vanishes. Thus for $\mathbf k=p e_1$ the support is in $(-\infty,a-|p|]\cup[m,\infty)$.

Up to the Fourier normalization we pair this distribution with $\sqrt N\exp(-N(\omega-\mu)^2/2)$. Multiply that Gaussian by smooth cutoffs equal to one near the two support intervals and vanishing more than $1/N$ away from them, with derivatives of order $j$ bounded by $C_j N^j$. This leaves the pairing unchanged. On the cutoff support,

$$
|\omega-\mu|\ge\min(\mu-a+|p|,m-\mu)-1/N
=\mu-a+|p|-1/N .
$$

A fixed finite set of Schwartz seminorms controls all these pairings by the uniform polynomial bound. Derivatives and polynomial weights cost at most powers of $N$ after taking the supremum of the Gaussian tails, since $\mu-a>0$ and $|p|\le\mu$. This proves (4).

To compare (3) and (4), set $z=x+iy$ on $|x|\le\pi/2$, $|y|\le10$ and $p=a\sin z$. Define

$$
\begin{aligned}
h(z)&=\operatorname{Re}\left(\frac{2}{\pi}z\sin z+6\cos z\right),\\
k(z)&=\operatorname{Re}\left(\frac{2\cos z}{\cosh 10}
                    -\frac{\cos(2z)}{\cosh 20}\right),\\
u(z)&=-\mu^2/2+\mu a(1-h(z))+2\mu^2 k(z).
\end{aligned}
$$

On the vertical sides $p=\pm a\cosh y$ is real with $|p|\le\mu$, $h=\cosh y$, and $k=\cosh(2y)/\cosh 20\ge0$. Thus

$$
-\tfrac12(\mu-a+|p|)^2\le-\mu^2/2+\mu a(1-\cosh y)\le u(z).
$$

On the horizontal sides $|\operatorname{Im}p|\le a\sinh 10\le\mu$ and

$$
\begin{aligned}
h(z)&=\cosh 10\left(\frac{2x\sin x}{\pi}
+\left(6-\frac{20\tanh 10}{\pi}\right)\cos x\right)\le\cosh 10,\\
k(z)&=2\cos x-\cos(2x)=1+2\cos x(1-\cos x)\ge1 .
\end{aligned}
$$

Here $20\tanh(10)/\pi>6$. Hence $u(z)\ge\mu^2/2+\mu a$ there. The two bounds give $|G_N(a\sin z)|\le\exp(N[u(z)+o(1)])$ on the entire boundary, with a uniform error. Write $u=\operatorname{Re}U_*$ using the explicit entire expressions above. Apply the maximum modulus principle to $G_N(a\sin z)\exp(-N U_*(z))$. At the center, $h(0)=6$ and $k(0)\le2/\cosh 10=2a/\mu$, so

$$
\limsup_{N\to\infty}N^{-1}\log|G_N(0)|
\le u(0)\le-\mu^2/2-\mu a.
$$

But (1) gives $G_N(0)=\langle\psi,H B\Omega\rangle\sqrt{2\pi N}\,e^{-N\mu^2/2}$. The limits disagree. Therefore $P=0$.

## 6. Finite positive energy in the selected theory

The [trace test](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/CorrelationHierarchy.lean#L177-L197) has a nonzero short-distance limit and linear insertion on separated configurations. Thus the centered trace cannot be the zero grade-four field. By injectivity and faithfulness it has some nonzero smeared operator on the common domain.

If every projection onto $(0,b)$ vanished for finite $b>0$, countable additivity would leave only zero energy. The forward cone and unique vacuum would then make the Hilbert space one-dimensional. The zero vacuum expectation of every centered trace smearing would make every such operator zero on that line. This contradiction proves existence of a finite positive-energy cutoff with nonzero projection.

## Scope of the conclusion

* A gap for a single compact energy-density smearing suffices for Sections 3–5. In the other direction, a full lower gap immediately bounds the positive-energy part of that smearing. A selected-phase gap alone need not give (W) for the mixture.
* More precisely, [CommonGap.lean](CommonGap.lean) proves that (W) for some positive exponent is equivalent, in this setting, to a **common** positive lower gap over all reconstructed phases. For the converse, a common lower bound $d>0$ implies $\|R_n v_{b_\epsilon}\|^2\le e^{-d(n-1)}\|R_1 v_{b_\epsilon}\|^2$. Pass to the point limit in each phase and integrate to obtain $D(n)\le D(1)e^{-d(n-1)}$. The same proof works for the shear second difference.
* The November data used here include pointwise Wilson limits, all-phase tube reconstruction, labels fixed by translations, and a Minkowski commutator law. The Euclidean Ward identity in the Left To Solve statement by itself has not been shown here to imply those properties. Thus this does not prove estimates universally quantified over every hierarchy satisfying just that statement.
* No argument above provides (W). An estimate at a fixed lattice spacing, one at bounded inverse coupling, or an ultraviolet asymptotic does not supply the required decay after the two ordered limits.
