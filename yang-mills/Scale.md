# How large must a successful Wilson pressure test be?

**A necessary lower bound and a sufficient upper bound.** Assume a Wilson construction realizing the [November data](README.md). The three-length defect cannot decay faster than every exponential on this construction. Consequently a cube passing the small pressure test cannot shrink to zero in physical units. A passing cube of bounded physical size along suitable refinements would suffice for the mass-gap argument. Its existence remains open.

## Two directions of the estimate

Let $L=L(p)=2H$ be the physical period, $D=D(N)$ the inverse mesh, and $\beta=\beta(N,p)$ the bare coupling. All comparisons at $(N,p)$ use this one coupling. Write $Z_L(u)$ for the partition function with three spatial sides $L$ and time length $u$ in physical units. Define the [three-length defect](Thermal.md)

$$
R(N,p)=\frac{Z_L(L)Z_L(3L)}{Z_L(2L)^2}-1.
$$

| Direction | Quantifiers on a single realized family | Status |
| --- | --- | --- |
| $R(N,p)\ge e^{-ML}$ | Some $M>0$, all sufficiently late $p$, then all sufficiently fine $N$ at each such $p$ | [Physical.finite_rate](ScaleFloor.lean) |
| $R(N,p)< e^{-mL}$ | Some $m>0$, arbitrarily late $p$, then arbitrarily fine $N$ at each such $p$ | [Sufficient](ThermalPressure.lean) and still open |

The thresholds for $N$ may depend on $p$. Even a defect bounded away from zero satisfies the first inequality at large $L$. The first inequality therefore supplies no positive lower bound on the spectral gap.

### Why an excitation forces a floor

Negate the first inequality. For each integer $n$ there are arbitrarily late $p$ with arbitrarily fine meshes beating the exponential of rate $n+1$. Choose a strictly increasing sequence $p_n$ of such periods. Apply the realization hypothesis to this **one sequence**. It gives a continuum hierarchy on a further subsequence, whose indices still tend to infinity.

The selected phase has a nonzero energy projection on $0<E<b$ for some finite $b>0$. Now choose $m=24b\cosh(10)$. All sufficiently late indices of the refinement have $n+1\ge m$, so the rate-$m$ test holds there on arbitrarily fine meshes. [WilsonStrip.rate](ThermalPressure.lean) makes the projection on $0<E<m/(24\cosh(10))$ zero in every phase. This contradicts the selected excitation. Choosing the cutoff after refinement avoids any assumption of a uniform bound on excitation energies across different hierarchy limits.

## Test sizes measured in lattice units

Write $Z_\square^{\mathrm{lat}}(k)$ for the four-cube with **$k$ sites per side**. For integer $t\ge2$, the physical side of the smaller cube is $2t/D$. Set

$$
\Delta_\beta(t)=16\log Z_\square^{\mathrm{lat}}(2t)-\log Z_\square^{\mathrm{lat}}(4t).
$$

A test passes when $\Delta_\beta(t)\le 1/1000$. The [fixed physical test](Pressure.md) at integer half-side $s$ corresponds to $t=sD$. Here $t$ may vary with the two indices, with no divisibility condition.

For any real $K>0$, suppose $t\le KD$, $K\le H$ and $H\ge2$. On passing the test, [Physical.bounded_test](ScaleUnits.lean) gives

$$
4\log(1+R)<\exp\!\left(-\frac{\log 2}{4K}L\right).
$$

Indeed, apply the [finite doubling estimate](PressureSeed.lean) at denominator one to a box of half-side $HD$. Rescaling the lattice labels leaves both partition functions and the three-length residual unchanged. The resulting exponent uses $D/t\ge1/K$.

* **Lower bound.** [Physical.no_early_test](ScaleWindow.lean) gives an $a>0$ such that eventually in $p$, then eventually in $N$, every passing test has $t>aD$. One can take $a=\log(2)/(4M)$ for the $M$ in the first row of the table. A passing test at or below this scale would force $R<e^{-ML}$.
* **Sufficient upper bound.** [Physical.target_of_window](ScaleWindow.lean) derives the exact Left To Solve conclusion if each simple group has a realized construction with some $K>0$ and passing tests at $t\le KD$ for arbitrarily late $p$ and arbitrarily fine $N$ at each such $p$. A single diagonal sequence of pairs would be weaker.

The sufficient condition also accepts a comparison law. [Physical.Tracks](ScaleWindow.lean) fixes its group and Haar measure and allows its coupling and inverse mesh to vary. At every required $p$, for every positive tolerance, the comparison and the passing test must hold simultaneously at arbitrarily fine original meshes. The comparison controls the difference of the two log partition functions on a fixed set of physical rectangles up to a constant, a term proportional to volume and the chosen tolerance. See [the cancellation](Pressure.md) and [the split sign example](DiscreteFactor.md). The test size is bounded using the comparison law's own inverse mesh.

## A restriction on logarithmic estimates

At each fixed $p$ the November running condition gives $\beta(N,p)/\log D(N)\to b_0=2\,\mathrm{wilsonOneLoop}(B)>0$. A proposed bound guaranteeing a pass whenever $\beta\le b'\log t$ with **any** $b'>b_0$ fails on a realized run. [Physical.critical_above](ScaleBarrier.lean) produces violations for every minimum lattice size $T$ and every $\varepsilon>0$, eventually in $p$ and then in $N$.

$$
t\ge\max(2,T),\qquad t<\varepsilon D,\qquad
\beta\le b'\log t,\qquad \Delta_\beta(t)>1/1000.
$$

The reason is that [the slack in the slope](ScaleSlope.lean) allows the first three inequalities with $\varepsilon$ replaced by $\min(\varepsilon,a)$. The lower bound on successful sizes supplies the fourth. This argument does not decide the borderline $b'=b_0$. A proof based solely on leading logarithmic running would still need to locate a successful test at a bounded physical scale, or to establish the three-length estimate another way.
