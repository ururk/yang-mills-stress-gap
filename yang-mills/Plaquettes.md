# Opposite plaquettes and the pressure test

[Seam.target_of_plaquettes](SeamTarget.lean) is a conditional proof of the exact Left To Solve statement. Its new input involves ordinary normalized plaquette energies in finite boxes with two partially weakened strips. [Seam.short_scale](SeamTarget.lean) also gives a lower bound under realization alone. The upper bound at some bounded physical scale remains open. The last section describes a further mathematical argument that still needs formalization.

## The four experiments

Use inverse mesh $D$, coupling $\beta$ and an integer $h\ge1$. The smaller cube has $4h$ lattice sites on a side. Double its four sides, one at a time. Before doubling side $i$, the box $X_i$ has $i$ sides of length $8h$ and the remaining $4-i$ sides of length $4h$, with $i=0,1,2,3$. Regard the side about to be doubled as time. All other sides are spatial. These are [Seam.step](SeamCube.lean) and [Seam.box](SeamWilson.lean) with the axes permuted. Write $V_i=2^i(4h)^4$ for the site count.

For each plaquette $p$, $F_p=1-\operatorname{ReTr}(U_p)/d_{\rm rep}$ is its [normalized Wilson cost](RectAction.lean). The full action $E$ sums these costs once per plaquette. Partition $E$ into $2h$ strip sums $E_k$ centered two lattice spacings apart. For a center at time $c$ the strip takes the temporal plaquettes based at $c-1,c$, the spatial plaquettes at $c$ and half of each spatial plaquette at $c-1,c+1$. All indices are periodic. The [strip weights](SeamCount.lean) $u_{kp}$ are nonnegative, sum to one over $k$ at each $p$, and satisfy

$$
E_k=\sum_p u_{kp} F_p,\qquad
M_i=\sum_p u_{kp}=\frac{6V_i}{2h}=768\cdot 2^i h^3 .
$$

Take opposite strips $k=h-1$ and $l=2h-1$, indexed from zero. For $0<s,t<1$ use the probability law proportional to

$$
\exp(-\beta E+s\beta E_k+t\beta E_l)\,d\mu_{\rm Haar}.
$$

Thus their couplings are reduced to $\beta(1-s)$ and $\beta(1-t)$ on their respective shares. Other shares keep their original coupling. The opposite centers are separated by $2h$ lattice spacings. At $h=1$ the strips can share spatial plaquettes.

### Sufficient estimate

[Seam.Small](SeamFaces.lean) asks that for each of the four boxes, all interior $s,t$ and all $p,q$ of positive weight in the first and second strips respectively,

$$
(\beta M_i)^2\operatorname{Cov}_{s,t}(F_p,F_q)\le \frac{1}{30000}.
\tag{P}
$$

This is a **one-sided** bound on a signed covariance. The averaging proof below allows the condition to be tested directly on strip sums if available. The law in (P) includes the weakened couplings. A bound only for $s=t=0$ would not justify this step. Even decay for each fixed pair $s,t$ as the mesh tends to zero could miss violations at parameters moving with the mesh.

[Seam.small_test](SeamFaces.lean) gives $\Delta_\beta(2h)\le1/1000$ for the [pressure test in lattice units](Scale.md). To deduce the target by this route one needs, for each simple group, one realized construction and one $K>0$ such that for arbitrarily late period indices $p$, and arbitrarily fine mesh indices $N$ at each such $p$, some $h$ with $2h\le KD(N)$ satisfies (P) at the actual $\beta(N,p)$. No claim is made that this sufficient estimate holds on every gauge image. The [sign obstruction](DiscreteFactor.md) applies to the underlying direct test.

### Necessary lower bound at small physical sizes

Assume only a realized construction. [Seam.short_scale](SeamTarget.lean) proves that there is an $a>0$ such that, eventually in the period and then eventually in the mesh index, **every** $h\ge1$ with $2h\le aD$ has a witness violating (P). One rectangle, two interior parameters and two plaquettes suffice. This follows from [the physical size floor](ScaleWindow.lean) and the contrapositive of the finite estimate. In particular a uniform estimate forcing the left side of (P) to zero whenever $2h/D$ approaches any positive constant, including arbitrarily small constants, would contradict realization. The lower bound concerns the modified measure. It gives no lower bound on a fixed unmodified continuum correlation.

## Why the estimate suffices

### 1. From four axial comparisons to one cube

Let $f_i=\log Z(X_i)$ and $f_4$ be the log partition function after the fourth doubling. The exact telescope is

$$
16f_0-f_4=\sum_{i=0}^3 2^{3-i}(2f_i-f_{i+1}).
$$

The coefficients sum to $15$. [Seam.telescope](SeamCube.lean) propagates an upper bound of $1/15000$ on the four terms in parentheses to the required threshold.

### 2. Measure each comparison on its smaller box

At one step, let $K$ be the positive [Wilson strip transfer kernel](RectBridge.lean). Use $Z$ for the periodic integral with $2h$ transfers and $Y$ for the one with $4h$. Let $O$ be the first integral with one transfer replaced by the constant kernel $J=1$, and $P$ the one with both opposed transfers replaced by $J$. Then

$$
O^4\le P^2 Y.
$$

On a finite quadrature grid diagonalize $K$. Its eigenvalues $\lambda_r$ and the diagonal weights $w_r$ of $J$ in that basis are nonnegative. The once-open integral is $\sum_r w_r\lambda_r^{2h-1}$. This is at most $\max_r\lambda_r^h$ times $\sum_r w_r\lambda_r^{h-1}$. The latter sum squared is $P$ because $J$ has rank at most one. Also $\max_r\lambda_r^{4h}\le Y$. [Seam.matrix](SeamMatrix.lean), [Seam.square](SeamPair.lean) and [Seam.overlap](SeamBound.lean) give the finite inequality and its exact integral limit. [Strict positivity](SeamPositive.lean) permits logarithms. Therefore

$$
2\log Z-\log Y\le 2I,\qquad I=\log P-2\log O+\log Z .
$$

The same $I$ can be measured on the original transfer loop. A reciprocal kernel insertion cuts an edge. [Seam.covariance](SeamCovariance.lean) identifies $e^I-1$ with the normalized covariance of two such insertions. [Seam.effective](SeamEffective.lean) gives a different representation using the negative logs of the kernels after integration of the interiors.

### 3. Recover the original plaquettes

Let $Z(s,t)$ normalize the modified Wilson law above, including the endpoints. [Seam.varying_partition](SeamLayers.lean) allows a separate coupling on each strip and reconstructs the integral over the original periodic links. At zero strip coupling that transfer is exactly $J$. The four values at $(0,0),(1,0),(0,1),(1,1)$ are consequently $Z,O,O,P$, as in [SeamDelete](SeamDelete.lean) and [SeamPhysical](SeamPhysical.lean).

The mixed derivative of $\log Z(s,t)$ is $\operatorname{Cov}_{s,t}(\beta E_k,\beta E_l)$. Two applications of the ordinary mean value theorem give, at some interior pair of parameters which may depend on the box,

$$
I=\operatorname{Cov}_{s,t}(\beta E_k,\beta E_l)
  =\beta^2\sum_{p,q}u_{kp}u_{lq}\operatorname{Cov}_{s,t}(F_p,F_q).
$$

[Seam.rectangle](SeamTilt.lean) proves the calculus statement on a compact probability space. [Seam.physical](SeamPhysical.lean) specializes it to the Wilson integrals and [Seam.expand](SeamFaces.lean) proves the weighted identity. The weights on pairs sum to $M_i^2$. Thus (P) implies $I\le1/30000$ and hence the axial bound from step 1.

## A further reduction with equal couplings

**Mathematical argument, outside the current Lean verification.** For $h\ge2$, it suffices to use equal weakenings and matched reflected pairs, averaged over the common weakening. This reduces the number of distinct measurements. Proving the resulting estimate remains open.

Fix one box. Reflect through the two time slices halfway between the centers, at $c\pm h$ modulo $4h$. Spatial plaquettes based at time $r$ move to time $2(c+h)-r$, and temporal ones move to $2(c+h)-r-1$. Inverting temporal links preserves Haar measure and real plaquette traces under this reflection. Write $\theta p$ for the reflected face. The supports of the marked strips lie in opposite halves and avoid the separating planes.

Hold fixed the spatial links $B$ on the two separating slices. Each remaining link belongs to just one half. Give the common spatial boundary plaquettes half weight in each half action. The two half integrals are related by reflection, which fixes the spatial boundary data. If $f_s(B)$ is the first half integral with weakening $s$, then in real $L^2$ of the boundary Haar law

$$
Z(s,t)=\langle f_s,f_t\rangle,\qquad v_s=f_s/\|f_s\|_2,\qquad
I=-2\log\langle v_0,v_1\rangle .
$$

At equal weakenings the distribution of $B$ has density $v_s^2$. Conditioned on $B$, the two halves are independent reflected copies. Compactness and the strictly positive integrands justify differentiation. Differentiating the normalized vector gives

$$
v_s'=v_s\big(\mathbb E_s[\beta E_k\mid B]-\mathbb E_s[\beta E_k]\big).
$$

For $g_p(B)=\mathbb E_s[F_p\mid B]-\mathbb E_s[F_p]$, conditional independence gives $\mathbb E_s[g_p^2]=\operatorname{Cov}_{s,s}(F_p,F_{\theta p})$. Weighted Cauchy–Schwarz therefore gives

$$
\|v_s'\|_2^2\le\beta^2 M_i\sum_p u_{kp}
               \operatorname{Cov}_{s,s}(F_p,F_{\theta p}).
$$

If the integral of the right side from zero to one is at most $1/30001$ in each box, then $\|v_1-v_0\|_2^2\le1/30001$. Hence $\langle v_0,v_1\rangle\ge1-1/60002$. The elementary inequality $-\log(1-x)\le x/(1-x)$ yields $I\le2/60001<1/30000$. This suffices for the same test. Conversely, failure of the pressure test at such an $h$ forces some box, an interior common weakening and a matched pair with scaled covariance above $1/30001$.
