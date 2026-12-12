# A discrete factor obstructs the absolute pressure test

**Two results are verified in Lean.** A sufficiently suppressed independent sign factor obstructs every direct test of bounded physical size. It can be removed in the three-length comparison. Separately, an exact projection argument transfers the full per-group conclusion from an interacting group to a compatible sign extension, with no suppression hypothesis. The concrete matrix example below illustrates the assumptions. Its embedding, Lie algebra calculation and numerical running coefficient remain informal.

## What the formal proofs assume

Let $h$ denote the interacting group and $g$ the extended group. [Signs.Split](SignSplitLaw.lean) requires a measurable surjective homomorphism $\phi:h\times\mathbb Z/2\to g$ of their matrix images. With normalized Wilson cost $w(u)=1-\operatorname{ReTr}(u)/\dim(\text{representation})$, assume

$$
w_g(\phi(u,a))=c\,w_h(u)+q\,\mathbf{1}_{a\ne 0}.
$$

The code calls the penalty $q$ by the name `r`. In the example below $r$ denotes the **block multiplicity**, so $c=2/102$ and $q=200/102$.

### Pressure comparison

[Signs.factor](SignSplit.lean) proves exact partition factorization with coupling $c\beta$ on $h$ and negative plaquette weight $z=e^{-q\beta}$ on the sign factor. [Signs.flat_count](SignFlat.lean) proves the count on a finite torus by decomposing a flat field into a gradient and four seam values. [Signs.cost](SignWeight.lean) bounds the contribution of all nonflat configurations. On every box with $V$ sites these results give

$$
0\le\log Z_g-\log Z_h-(3-3V)\log 2\le 6Ve^{-q\beta}.
$$

[Signs.floor_bound](SignBarrier.lean) consequently bounds the [lattice cube test](Scale.md) below by $45\log 2-96(2t)^4 e^{-q\beta}$. Here $2t$ is the smaller side length in lattice units. For $q>0$ and $q\,b_0>4$, where $b_0$ is the limiting slope of $\beta/\log D$, [Signs.suppression](SignSlope.lean) gives $D^4 e^{-q\beta}\to0$. At each fixed period and for every fixed $K$, the lower bound tends to $45\log2$ uniformly for $2\le t\le KD$. In particular, [Signs.no_bounded_test](SignBarrier.lean) excludes a direct pass there on all sufficiently fine meshes.

The same bound on nonflat configurations gives the [affine comparison](SignCompare.lean) on the required rectangles. The constant and volume terms cancel in the three-length log ratio. [Signs.transfer_test](SignBarrier.lean) shows that a passing test for $h$ at the induced couplings on the required meshes supplies [Physical.Tracks](ScaleWindow.lean) for $g$. The threshold $q\,b_0>4$ is sufficient for this estimate. A [separate mathematical argument](SignPressure.md) removes that restriction by subtracting a further bulk term. This strengthening has not been verified in Lean.

### Exact transfer of the continuum witnesses

[Signs.transfer](SignTransfer.lean) proves $\mathrm{Solves}(h)\Rightarrow\mathrm{Solves}(g)$ for the [full existential statement for one group](SignHierarchy.lean). It assumes the split law, $c>0$, a continuous homomorphism $\pi:g\to h$ with $\pi(\phi(u,a))=u$, and a [normalized equivariant real linear identification](SignGeometry.lean) of the Lie algebras. In the block example the identification is $X\mapsto\operatorname{diag}(\sqrt{d/2}\,X,0)$, with normalization fixed by the trace form. The proof does not derive these data for general disconnected groups.

Start with the solution on $h$. [Signs.pull](SignFamily.lean) preserves the periods, mesh and insertion stencils, projects each link by $\pi$ and uses $\beta_g=\beta_h/c$. [Signs.moment](SignMoment.lean) cancels the entire sign partition function between numerator and denominator of each projected expectation at finite cutoff. Thus every finite moment and smeared limit agrees. [Signs.transport](SignHierarchy.lean) preserves the field hierarchy, stress tensor, spectral projections and both gap witnesses. The identification of Lie algebras preserves the trace amplitude and invariant curvature sectors. This argument constructs one family on $g$ from a solution on $h$. It gives no gap for a prescribed unrelated family on $g$ and still requires the solution on $h$.

## The group and the coupling

Take $r=100$, $d=r+2$ and the faithful representation
$$
G=SU(2)\times\{1,-1\}\longrightarrow U(d),\qquad
(u,\epsilon)\longmapsto\operatorname{diag}(u,\epsilon I_r).
$$
The image is compact. Every continuous one-parameter subgroup has constant sign, so the Lie algebra consists of $\operatorname{diag}(X,0)$ for $X\in\mathfrak{su}(2)$. This meets [GaugeGroup.IsSimple](YangMills/Geometry.lean#L27-L47), which tests the real Lie algebra. In Pauli coordinates the bracket is a nonzero multiple of the cross product. Any ideal containing a nonzero vector contains its full perpendicular plane and hence the entire algebra. The November construction uses the [full image](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Gauge/MatrixGroup.lean#L8-L13).

Use the conventions of the November release at commit `c1bb5a5566b2bad9d593980d470439f815895317`. Write $D$ for the inverse mesh. For each pair of cutoff and period indices $(N,p)$ use the same $\beta=\beta(N,p)$ on every box in a comparison. Probability Haar is a product. The [Wilson energy](YangMills/WilsonLattice.lean#L20-L46) splits plaquette by plaquette as
$$
1-\frac{\operatorname{ReTr} u+r\epsilon}{d}
=\frac{2}{d}\left(1-\frac{\operatorname{ReTr}u}{2}\right)
 +\frac{r}{d}(1-\epsilon).
$$
Thus $Z_G=Z_{SU(2)}Z_{\pm}$ exactly. The $SU(2)$ factor uses $\beta_2=2\beta/d$. Each negative sign plaquette contributes $z=\exp(-2r\beta/d)$.

The [trace form](YangMills/FreeFields.lean#L30-L35) is $-\operatorname{ReTr}(XY)/d$. An orthonormal basis is $E_i=\operatorname{diag}(i_{\mathbb C}\sqrt{d/2}\,\sigma_i,0)$ for the three Pauli matrices, with $i_{\mathbb C}^2=-1$. For unequal indices $[E_i,E_j]=\pm\sqrt{2d}\,E_k$ with $k$ the remaining index. Thus the sum of squared bracket norms divided by the color dimension is $6(2d)/3=4d$, independent of the orthonormal frame because the sum is the squared norm of the bracket tensor. The [one-loop definition](YangMills/LatticeFields.lean#L11-L19) and [WilsonData.running](YangMills/LatticeFields.lean#L49-L54) give, uniformly in $p$,
$$
\frac{\beta}{\log D}\longrightarrow
2\frac{11(4d)}{48\pi^2}=\frac{11d}{6\pi^2},
\qquad
z=D^{-11r/(3\pi^2)+o(1)}=o(D^{-4}).
$$
This last estimate uses the explicit slope from the November lattice data.

## Counting the sign configurations

On a periodic four-dimensional box with $V$ sites there are $4V$ positively oriented links and $6V$ plaquettes. Exactly $2^{V+3}$ sign configurations are flat, meaning that every plaquette has sign $+1$.

To count them, lift a flat configuration to the infinite lattice. Fix the potential at the origin to $+1$ and define the potential elsewhere by multiplying link signs along a path. Any two paths with common endpoints are related by commuting neighboring coordinate steps and canceling inverse steps. Flatness and inversion preserve their products. Translation by one period in direction $j$ multiplies the potential by a constant sign $h_j$, since all link ratios are periodic and the lattice is connected. Conversely the $V-1$ remaining potential values on one fundamental cell and the four signs $h_j$ can be prescribed freely. Extend by those translation rules and take link ratios. This recovers each flat configuration exactly once.

The map taking link signs to plaquette signs is a group homomorphism with this flat kernel. Every attainable pattern has the same number of preimages. Including the Haar factor $2^{-4V}$ gives
$$
Z_{\pm}=2^{3-3V}S,\qquad
S=\sum_{P\ \mathrm{attainable}} z^{\#\{\text{negative faces of }P\}},
\qquad 1\le S\le(1+z)^{6V}.
$$
For each fixed physical box, $V=O(D^4)$, so $0\le\log S\le6Vz=o(1)$.

## Consequences for the two tests

For a box $x$ with physical sides $2x_i$, let $f(x)=\log Z(x)$ and use [Pressure.normalized](PressureFaces.lean). At fixed integer $t\ge2$ the [cube identity](PressureFaces.lean#L97-L103) gives
$$
\delta_{\pm}(t)=16f_{\pm}(\mathrm{cube}(t))-f_{\pm}(\mathrm{cube}(2t))
=45\log 2+o(1).
$$
Indeed the second box has sixteen times the number of sites. The volume terms cancel and the four independent holonomies contribute $4\log 2$, while fixing the potential at the origin subtracts $\log 2$.

The $SU(2)$ contribution is nonnegative. For either factor, slice along one axis, put half the spatial action on each boundary of a one-step slab, and integrate its connecting links. This gives a bounded real symmetric kernel $T$ on the spatial link space with probability Haar. Interchanging the two slices and inverting the connecting links preserves each plaquette's real trace by cyclicity and inversion. The operator is Hilbert-Schmidt. Cutting the cycle into equal halves gives $Z(n)=\|T^{n/2}\|_{\mathrm{HS}}^2=\operatorname{Tr}(T^n)$ for even lattice length $n\ge2$. Since $T^n$ is positive trace class, $Z(2n)\le Z(n)^2$. Doubling all four even sides successively gives $Z(2x)\le Z(x)^{16}$. Hence $\liminf_{D\to\infty}\delta_G(t)\ge45\log 2$ for every fixed $t$.

Now fix the physical period $L=2H$ and the spatial sides $L,L,L$. For either factor let $1+R=Z_H Z_{3H}/Z_{2H}^2$ as in [WilsonStrip.defect](ThermalPressure.lean). These are the same periodic integrals obtained by chaining the two-unit strips, with shared boundary weights adding to one and unused Haar variables integrating to one. The three sign volumes are $V,2V,3V$. Both the constant and volume terms cancel **exactly** at every mesh, leaving
$$
1+R_{\pm}=\frac{S_H S_{3H}}{S_{2H}^2}\longrightarrow 1,\qquad
1+R_G=(1+R_{SU(2)})(1+R_{\pm}).
$$
Each $R$ is nonnegative. For the nonnegative eigenvalues $\lambda_i$ of $T^{LD}$, Cauchy-Schwarz gives $(\sum_i\lambda_i^2)^2\le(\sum_i\lambda_i)(\sum_i\lambda_i^3)$.

In particular, suppose the $SU(2)$ factor at the induced couplings $\beta_2$ satisfies $R_{SU(2)}<e^{-mL}$ for some $m>0$ at arbitrarily late $p$ and then arbitrarily fine $N$. For any $0<m'<m$, fix such a $p$ and take $N$ sufficiently large that
$$
1+R_{\pm}<\frac{1+e^{-m'L}}{1+e^{-mL}}.
$$
Arbitrarily fine successful meshes remain, giving $R_G<e^{-m'L}$. Conversely $R_{SU(2)}\le R_G$. This comparison needs no uniform convergence in $L$. On every fixed finite collection of these rectangles, the log difference equals $-3(2D)^4(\log 2)v(x)+3\log 2$ up to a uniformly vanishing error. This gives exactly the affine part of [Pressure.Fits](PressureCompare.lean). Proving the starting bound for the $SU(2)$ factor at the induced couplings remains open.
