# How the pressure test changes with coupling

Fix a Wilson gauge group and use its probability Haar law on every link. For integer $t\ge 2$, let $Z_\beta(2t)$ be the partition function of the periodic four-cube with **$2t$ sites per side**. Use the same bare parameter $\beta$ on both cubes in

$$
\Delta_\beta(t)=16\log Z_\beta(2t)-\log Z_\beta(4t).
$$

A [successful test](Scale.md) means $\Delta_\beta(t)\le\delta=1/1000$. This page gives a sufficient response estimate and a restriction on any attempt to prove it. **We have not established the required response estimate for weakly coupled Wilson theory.**

## The observable

Let $E$ be the sum of the normalized [Wilson plaquette costs](RectBase.lean) and $e_\beta(t)=\langle E\rangle_{2t,\beta}/(2t)^4$ the mean action **per site**, including six orientations. [Flow.derivative](FlowEnergy.lean) gives

$$
v_t(\beta)=\partial_\beta\Delta_\beta(t)
   =16(2t)^4\left(e_\beta(2t)-e_\beta(t)\right).
$$

The compact configuration space and continuous energy give a locally uniform integrable bound for the differentiated integrand. The logarithmic derivative of each partition function is minus its expected energy. The factors of volume agree because $(4t)^4=16(2t)^4$. At zero coupling both partition functions equal one. The proof uses no monotonicity of $\Delta$ in the coupling.

## A finite sequence of sufficient inequalities

Set $\rho=480\delta^2=0.00048$ and $d=\delta-\rho=13/25000$. Suppose the test passes at $t$ for every $\beta$ from zero through $a\ge0$. [Doubling](PressureSeed.lean) at fixed coupling puts $\Delta_\beta(2t)\le\rho$ throughout this interval. To extend coverage through $b>a$, it suffices that

$$
(b-a)v_{2t}(\beta)\le d
\quad\text{whenever}\quad
a<\beta<b,\quad \rho<\Delta_\beta(2t)<\delta .
$$

This is [Flow.advance](FlowStep.lean). If the test exceeded $\delta$ somewhere up to $b$, it would first hit $\delta$ at $y<b$. Take the last point of $[a,y]$ at which it was at most $\rho$. The mean value theorem from there to $y$ gives a derivative inside the stated band strictly larger than $d/(b-a)$. [Flow.spike](FlowHit.lean) handles the last-point argument even when the curve oscillates.

Take $t_j=2^{j+1}$ and start with $a_0=0$. At each step apply the displayed bound at size $t_{j+1}$ with endpoints $a_j,a_{j+1}$. If a step decreases the endpoint, doubling alone suffices. [Flow.climb](FlowRungs.lean) proves coverage up to $a_n$ at $t_n$.

[Flow.target_of_energy](FlowRungs.lean) derives the exact conditional Left To Solve target. For each simple group, assume a [realized construction](YangMills/Existence.lean) with some $K>0$. At arbitrarily late period indices $p$ and then arbitrarily fine mesh indices $N$, one needs a finite sequence as above reaching

$$
0\le\beta(N,p)\le a_n,\qquad t_n\le K D(N).
$$

The sequence can depend on $N,p$. Only the response along these intervals matters. The assumption still asks for control in the interacting theory, and a split sign factor can obstruct the direct test as discussed [here](DiscreteFactor.md).

## A necessary lower bound on the response

Now assume **only realization**, with no mass gap or pressure upper bound. Put $\sigma=2\,\mathrm{wilsonOneLoop}(B)>0$. This is the coefficient of $\log D$ in the running of the bare parameter.

[Flow.profile](FlowBoundary.lean) and [Flow.Boundary.unique](FlowBoundary.lean) give a well-defined first positive hitting coupling $b(t)$ for every $t\ge2$. Then

$$
\Delta_{b(t)}(t)=\delta,\qquad b(t)<b(2t),\qquad
\limsup_{t\to\infty}\frac{b(t)}{\log t}\le\sigma .
$$

The [physical size floor](ScaleWindow.lean) supplies a constant $a>0$. Fix one sufficiently late period. On every sufficiently fine mesh, all tests with $t\le aD$ fail at the running coupling. This forces a first hit by continuity. The strict increase along doublings follows because all couplings up through $b(t)$ give a drop at most $\rho<\delta$ on the larger cube.

For the upper envelope, pick the first mesh with $D\ge t/a$. The [cutoff calendar](YangMills/CutoffTrajectory.lean) gives divisibility and $\log(D_{N+1}/D_N)/\log D_N\to0$. Consequently the next coupling divided by the preceding log denominator also tends to $\sigma$. [Flow.calendar](FlowCalendar.lean) obtains, for each $c>\sigma$, a mesh at which $0<\beta<c\log t$ and $t\le aD$, for **every** sufficiently large integer $t$. The first hit must precede this coupling.

For $b_j=b(t_j)$, [Flow.Boundary.surge](FlowBoundary.lean) gives a $\beta_j$ strictly between $b_j$ and $b_{j+1}$, inside the pressure band on the larger box, satisfying

$$
(b_{j+1}-b_j)v_{t_{j+1}}(\beta_j)\ge d.
$$

[Flow.energy_witnesses](FlowFrequency.lean) turns this into a frequency bound. For any $\sigma\log2<c<A$, for every sufficiently large $n$, **more than $(1-c/A)n$** indices $0\le j<n$ have such a point with $v_{t_{j+1}}(\beta_j)>d/A$. Indeed $b_n<cn$ eventually, so fewer than $cn/A$ of the positive increments can be at least $A$.

For example, taking $A=2\sigma\log 2$ and $c=3\sigma\log 2/2$ gives a fraction exceeding one quarter. The parameter is chosen separately on each relevant scale. It need not be a coupling of the realized family. The result gives neither a lower asymptotic slope for $b(t)$ nor a claim that the first-hit couplings diverge. A global bound on the response that is strictly below $d/(\sigma\log2)$ throughout the band at every sufficiently large size would contradict the frequency bound. A bound restricted to the intervals needed by [Flow.Reaches](FlowRungs.lean) can avoid that obstruction.
