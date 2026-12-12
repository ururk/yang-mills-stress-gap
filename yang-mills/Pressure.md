# A fixed-scale test for the Yang–Mills mass gap

[WilsonStrip.target_of_seed](PressureTarget.lean) proves a conditional implication with the **exact Left To Solve conclusion**. The [November construction](README.md) and a sufficiently small difference of log partition functions at one fixed physical scale are the inputs. The proof also allows a comparison that removes certain discrete factors. Establishing the inputs together for every required gauge group is open.

## The direct test

At a fixed lattice denominator $D$ and bare coupling $\beta$, write $Z_\square(\ell)$ for the Wilson partition function of the periodic four-cube of physical side $\ell$. The measure on each link is probability Haar. Define

$$
\Delta(s)=16\log Z_\square(2s)-\log Z_\square(4s).
$$

The side lengths in lattice units are $2sD$ and $4sD$. The two experiments use the same $\beta$, $D$, group and trace normalization. In particular, neither experiment calls for tuning the coupling at another volume.

The following results are unconditional statements about the finite Wilson integrals. They hold for every compact matrix group in the interface and every real coupling.

* [Rect.pressure_law](RectBridge.lean) and [Pressure.delta_pos](PressureDecay.lean) give $\Delta(s)\ge0$ for integers $s\ge2$.
* [Pressure.measured_double](PressureSeed.lean) proves that if $\Delta(s)\le 1/1000$ then $\Delta(2s)\le480\Delta(s)^2$.
* [Pressure.finite_seed](PressureSeed.lean) applies that hypothesis to **every** integer $H\ge s$. For spatial sides $L=2H$ write $Z(t)$ for the partition function with physical time length $t$. Then
  $$
  4\log\frac{Z(L) Z(3L)}{Z(2L)^2}
  <\exp\left(-\frac{\log 2}{4s}L\right).
  $$

For a Wilson construction $C$, use $D=C.\mathrm{denominator}(N)$ and $\beta=C.\mathrm{beta}(N,p)$. [WilsonStrip.Direct](PressureTarget.lean) asks for **one integer $s\ge2$** at which $\Delta(s)\le1/1000$ for arbitrarily late period indices $p$, then arbitrarily fine meshes $N$ at each such $p$. The seed size $s$ is fixed before either index. Even though $\Delta$ compares two fixed physical cubes, the number of links grows without bound as the mesh is refined. A calculation at one lattice spacing cannot establish this hypothesis.

[Direct.compared](PressureTarget.lean), [estimate](PressureTarget.lean) and [WilsonStrip.rate](ThermalPressure.lean) give a common gap of at least

$$
\frac{\log 2}{96s\cosh(10)}
$$

on a successful refinement. The underlying [stress argument](Thermal.md) includes the passage to the ordered limits and the finite excitation requirement.

## When an extra factor cancels

The absolute test can count discrete degrees of freedom invisible to the three-length ratio. [A split-group calculation](DiscreteFactor.md) shows this explicitly for an allowed representation of $SU(2)\times\mathbb Z_2$. Its sign factor contributes $45\log 2+o(1)$ to the absolute test at any fixed physical scale, whereas the logarithm of its three-length ratio tends to zero. The group calculation is written out separately and has not been checked in Lean.

The formal comparison works as follows. Let $x=(x_1,x_2,x_3,x_4)$ give the numbers of two-unit strips along each axis. The physical sides are $2x_i$. Put $v(x)=\prod_i x_i$ and let $f(x)$ be its log partition function. Suppose another Wilson law with fixed group and Haar measure has log partition function $u$ and passes the direct numerical test at $s$. At fixed physical period $L=2H$, [Pressure.Fits](PressureCompare.lean) permits real $a,b$ with

$$
|f(x)-u(x)-a v(x)-b|\le\varepsilon
\qquad (2\le x_i\le3H).
$$

[WilsonStrip.Compared](PressureTarget.lean) asks that for arbitrarily late $p$, for every $\varepsilon>0$ there are arbitrarily fine meshes with this comparison and the test on $u$ simultaneously. The comparison group's coupling and denominator, as well as $a,b$, may vary. Choosing $u=f$ and $a=b=0$ recovers the direct test.

The three volumes are proportional to $1,2,3$. Both the constant and volume terms cancel in the linear combination with coefficients $1,-2,1$. The errors cost at most $4\varepsilon$. At fixed $H$ set $E=\exp(-L\log(2)/(4s))$ and take $\varepsilon=E/16$. The log ratio for the original model is strictly less than $E/2$. Since $0<E\le1$, [exp_bound](PressureCompare.lean) gives a relative defect strictly less than $E$. This choice of tolerance **does not assume a mesh convergence rate uniform in the volume**. The mesh is chosen after the physical period.

## Why the iteration works

### 1. The same transfer kernel in every extension of a side

[RectBase](RectBase.lean) defines the full periodic link model with four possibly different moduli. [RectPerm](RectPerm.lean) proves invariance under axis permutations. Reversing an oriented plaquette inverts its transport and leaves the real trace unchanged.

[RectAction](RectAction.lean), [RectHalves](RectHalves.lean) and [RectDensity](RectDensity.lean) tile the Wilson action with two-unit time strips. The spatial plaquettes at shared endpoints get two half weights. Independent Haar coordinates are assigned to the links, including inversion on incoming time links. Each strip is a positive Gram kernel.

The auxiliary configurations describing a half-strip initially live on a time circle that depends on the box. [RectBuffer](RectBuffer.lean) embeds the shorter circle's coordinates in the longer one by their least nonnegative representatives. All faces carrying nonzero weight stay within the half-strip. Restricting the larger random configuration to the shorter one preserves the product measure. [Thermal.partition_map](RectMatch.lean) then identifies the cyclic integrals. This step allows [Rect.represent](RectBridge.lean) to compare different time lengths by powers of a single kernel. [WilsonStrip.box_ratio](PressureLink.lean) identifies the resulting expression with the original stress proof's three-length defect.

### 2. A one-dimensional inequality

On a finite grid let $\lambda_i\ge0$ be the eigenvalues of the transfer kernel and $Z_n=\sum_i\lambda_i^n$. Monotonicity of finite sequence norms gives $Z_m^n\le Z_n^m$ for $m\ge n>0$. When the sums are positive, $\log Z_n/n$ is nonincreasing.

For $x_i=\lambda_i^n$ the off-diagonal sum $S=\sum_{i\ne j}x_i x_j$ equals $Z_n^2-Z_{2n}$. Each off-diagonal entry occurs with its transpose, so $2x_i x_j\le S$ for $i\ne j$. Multiplying by $x_i x_j$ and summing gives

$$
2(Z_{2n}^2-Z_{4n})\le (Z_n^2-Z_{2n})^2 .
$$

Set $d=2\log Z_n-\log Z_{2n}$ and $e=2\log Z_{2n}-\log Z_{4n}$. Then $2(1-\exp(-e))\le(\exp(d)-1)^2$. For $0\le d\le1/10$, the elementary logarithm estimates in [PressureTrace](PressureTrace.lean) imply $e\le d^2$. Finite grid convergence gives both inequalities for the exact Wilson integrals. No infinite-volume spectral gap is assumed.

### 3. Four successive doublings

Write $p(x)=f(x)/v(x)$ and denote by $C_t$ the cube with all four coordinates equal to $t$. [Pressure.of_axes](PressureFaces.lean) shows that $p$ decreases in the coordinatewise order. Let $R_j$ have its first $j$ coordinates equal to $4t$ and the rest equal to $2t$. Define

$$
B_j=16t^4(p(C_t)-p(R_j)),\qquad B_0=\Delta(t)=\delta .
$$

To go from $R_j$ to $R_{j+1}$ first consider the box obtained from $R_j$ by **halving** the next side to $t$. This box still contains $C_t$. Monotonicity bounds its one-axis drop $d$ by $2^j B_j$. The drop $e$ taking $R_j$ to $R_{j+1}$ is controlled by the preceding one, and

$$
B_{j+1}=B_j+\frac{e}{2^{j+1}}.
$$

[Pressure.double](PressureDouble.lean) uses the weaker $e\le2d^2$ and proves $B_j\le\delta+2(2^j-1)\delta^2$. For $j\le3$ and $\delta\le1/1000$, this ensures $d\le1/10$ before applying the next step. Thus $\Delta(2t)=16(B_4-B_0)\le480\delta^2$.

### 4. Arbitrary periods

Along $t=s,2s,4s,\ldots$, induction gives $500\Delta(t)\le \exp(-t\log(2)/s)$. For each $H\ge s$, choose $t\le H<2t$ on this sequence. The one-axis drop at $C_H$ is bounded by $2H^4(p(C_t)-p(C_{4t}))$, hence by $2\Delta(t)+\Delta(2t)/8\le3\Delta(t)$. [Pressure.seed_bound](PressureDecay.lean) formalizes the interpolation. Monotonicity of $\log Z_n/n$ between $2H$ and $3H$ bounds the log ratio by half the one-axis drop at $H$. This proves the stated estimate without a divisibility condition on the periods.

## Provenance and the missing estimate

The thermal purity method has precedents in [OpenAI’s spin-one Haldane gap proof](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-periodic-spin-one-Haldane-gap-September-24-2026/paper.pdf) and [Grover's extensions](https://arxiv.org/abs/2611.07400). The [Agience Wilson-torus formalization](https://github.com/Agience/entroptics-mass-gap/blob/e1f389cc82e136d1551c79c40ebf44ea33ba706d/research/FORMALIZATION.md) motivated the doubling step and reports a sharper dyadic constant of $250$. Grover’s paper includes the higher-dimensional purity test and interpolation between scales. See also the [rStation note on total purity and Wilson transfer](https://rstation.ai/problems/yang_mills/papers/4) for related finite-lattice refinements. Here the aim is to connect the test to the full gauge image, normalization, periods and stress reconstruction of the pinned November interface, including the passage to the continuum under explicit hypotheses. The Lean proofs here do not import any results from these purity projects.

[The November estimates](Thermal.md#context-and-limits) leave separate extensive errors in different boxes. Even a common bound on pressure per site does not control the required finite difference of the log partition functions at the precision $1/1000$. The remaining task on this route is to prove the starting test along an actual continuum construction for each simple gauge group, using the comparison when necessary. No such result is claimed here.
