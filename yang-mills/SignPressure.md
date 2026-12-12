# Removing the slope restriction for a binary factor

**Mathematical argument, pending formalization.** This note strengthens the estimate of [Signs.fits](SignCompare.lean) for an independent sign factor. It concerns the binary part alone. It does not establish the small pressure test for the interacting matrix group.

## Claim

Let $V$ be the number of sites of a periodic four-dimensional rectangular lattice with shortest side $L\ge4$ in lattice units. Give each negative plaquette weight $z\ge0$ and use probability Haar on the links. Write $Z_{\pm}$ for its partition function. Set $\rho=2^{-32}$ and $m=\lceil L/8\rceil$. There are real coefficients $b_j$ independent of the four lengths such that for $0\le z\le\rho/2$,

$$
\left|\log Z_{\pm}-(3-3V)\log 2 - V\sum_{j=1}^{m-1} b_j z^j\right|
\le 24 V(z/\rho)^m .
$$

The estimate holds with any smaller positive integer in place of $m$. Only the error needs to be small. In particular the bulk correction itself need not tend to zero.

The proof uses a connected expansion for Ising gauge theory and locality of Taylor coefficients on a torus. For background see [Forsström and Viklund](https://arxiv.org/abs/2304.08286) and [Helmuth, Perkins and Regts](https://arxiv.org/abs/1806.11548). The counting, convergence and topology arguments needed for the estimate are given below.

## 1. Closed patterns and attainable patterns

Work over $\mathbb F_2$. A sign configuration on links gives an exact two-cochain on faces by summing around each plaquette. By [the flat count](SignFlat.lean), $Z_{\pm}=2^{3-3V}S$, where $S$ sums $z^{|F|}$ over the attainable face sets $F$, each counted once. Every such pattern is closed, meaning even incidence on the boundary of every elementary three-cube.

Join distinct faces when they belong to the same three-cube. Each face lies on four three-cubes with five other faces each, so the graph has degree at most $20$. Each connected component of a closed pattern is itself closed, since faces of that pattern on any one three-cube lie in the same component. Call a nonempty connected closed pattern a polymer. A closed pattern is a collection of polymers with disjoint, nonadjacent supports.

In fact any closed pattern with fewer than $L$ faces is exact. Here is a direct periodic summation proof. Let $F_{ij}(x)=F_{ji}(x)$ indicate a plaquette based at $x$. Write $\partial_i$ for the forward difference over $\mathbb F_2$. Closedness is $\partial_i F_{jk}+\partial_j F_{ik}+\partial_k F_{ij}=0$ for distinct axes. For each axis choose a cut $c_i$ avoided by all occupied base vertices in coordinate $i$. This is possible by the size bound.

Fix an axis $i$. Make a link field $A_i=0$ and for $j\ne i$ set

$$
A_j(x)=\sum_{s=0}^{u-1} F_{ij}(x[i\gets c_i+s]),
\qquad u=(x_i-c_i)\bmod L_i\in\{0,\ldots,L_i-1\},
$$

where $L_i$ is the side length on this axis. Replace $F$ by $F+dA$. For $j,k\ne i$ its new $jk$ component is $F_{jk}(x[i\gets c_i])=0$, by closedness and telescoping. The new $ij$ component is zero except at $x_i=c_i-1$, where it equals the sum of $F_{ij}$ on that whole coordinate line. These formulae preserve vanishing on each unused cut and preserve every identically zero component. The new field is closed since $d^2=0$. Apply this operation on three distinct axes. Every pair of axes is transverse to at least one of those three directions, so the resulting pattern is zero. The sum of the link fields witnesses exactness. In particular all polymers of size less than $m$ are attainable.

Let $P$ sum all closed patterns and let $P_{<m}$ restrict every component to size less than $m$. For real $z\ge0$,

$$
P_{<m}\le S\le P\le P_{<m}\prod_{|\gamma|\ge m}(1+z^{|\gamma|}).
$$

The upper bound drops all compatibility requirements involving large polymers. At most $400^{k-1}$ connected supports of size $k$ contain a fixed face, because a spanning tree has a closed traversal of length $2(k-1)$ starting there, and the walk determines its support. There are $6V$ faces. Hence for $z\le\rho/2$,

$$
0\le \log P-\log S\le 6V\sum_{k\ge m}400^{k-1}z^k\le 12V(400z)^m.
$$

## 2. A uniform analytic disk

For a subset $A$ of faces, write $P(A)$ for the closed-pattern sum with support in $A$. Closedness is still checked against all three-cubes. For any $f\in A$, split off the component containing $f$,

$$
P(A)=P(A\setminus\{f\})+
\sum_{\gamma\subseteq A,\ f\in\gamma} z^{|\gamma|} P(A\setminus N[\gamma]),
$$

where the sum runs over polymers and $N[\gamma]$ includes the polymer and every adjacent face. For complex $|z|\le\rho$, all these polynomials are nonzero and each deletion ratio $P(A)/P(A\setminus\{f\})$ differs from one by at most $1/2$. Induct on $|A|$ from $P(\varnothing)=1$. To pass from $A\setminus\{f\}$ to $A\setminus N[\gamma]$ requires at most $21|\gamma|-1$ deletions. Each costs a factor at most two by induction. The recurrence bounds the deviation by

$$
\sum_{k\ge1}400^{k-1}\rho^k 2^{21k-1}
=\frac{2^{20}\rho}{1-400\cdot 2^{21}\rho}<\frac12.
$$

This proves nonvanishing at the next step as well. Sum the logarithms of these ratios along a deletion order. Each logarithm uses the branch zero at $z=0$ and has modulus at most $\log 2$ by $|\log(1+w)|\le-\log(1-|w|)$ for $|w|\le1/2$. Thus $|\log P|\le6V$ on the disk. The Cauchy coefficient bound gives a tail of at most $12V(z/\rho)^m$ at $0\le z\le\rho/2$ after degree $m-1$.

## 3. Locality of the coefficients

First assign a separate variable to each face, giving a closed set weight equal to the product of its variables. In the formal logarithm any monomial with disconnected support has zero coefficient. Setting all variables outside that support to zero splits the polynomial into a product over graph components, and its logarithm becomes a sum.

For a monomial of total degree $1\le j<m$, its connected support has at most $j$ faces. Its coefficient is determined by which subsets of that support are closed, using the same restriction of variables. Mark a face with multiplicity equal to its exponent. Summing over all choices of the mark counts each monomial $j$ times. For each of the six orientations of a marked face and any fixed base vertex, all such marked supports and all their incident cubes lift uniquely with that marked face fixed. Indeed $8j<L$. Lift along a spanning tree starting at the mark. Adjacent face bases differ by at most one in each coordinate. All lifted bases therefore lie in $[-j+1,j-1]^4$ relative to the root, with vertices of all incident three-cubes in $[-j,j+1]^4$. The latter box projects injectively, so incidences across the other edges agree with this lift. Conversely the same rooted supports in the infinite lattice project without identifications. Closedness of each subset is preserved in both directions. Thus the coefficient sum for this mark depends only on $j$ and orientation. Summing over the $V$ base vertices and six orientations and dividing by $j$ gives $V b_j$ for the univariate coefficient of $\log P$.

Combining the tail bound with the comparison to $S$ proves the claim, since $400\le 1/\rho$.

One can also use a single analytic bulk correction. For each $j$ choose a box with $L>8j$. The same Cauchy estimate gives $|b_j|\le6\rho^{-j}$, so $b(z)=\sum_{j\ge1}b_jz^j$ is analytic for $|z|<\rho$. Replacing the truncated sum in the claim by $b(z)$ increases the error bound to $36V(z/\rho)^m$.

## 4. Consequences for the two tests

For a physical rectangle indexed by $x$ as in [Pressure.md](Pressure.md), $V=16D^4\prod_i x_i$. On $2\le x_i\le 3H$ choose the common truncation $m=\lceil D/2\rceil$. The main term is affine in $\prod_i x_i$. At fixed $H$ the error is $O_H(D^4 2^{-D/2})$ once $z\le\rho/2$. Thus the comparison follows for **every** $z=e^{-q\beta}\to0$, irrespective of its rate. With the analytic correction the volume coefficient is $16D^4(-3\log 2+b(z))$, and the constant is $3\log 2$. This gives [Pressure.Fits](PressureCompare.lean) with a corrected coefficient. The original one-sided bound with the uncorrected coefficient need not vanish.

For cubes of lattice sides $2t$ and $4t$, take the common $m=\lceil t/4\rceil$. Their volumes are in ratio $1:16$, so the bulk terms cancel in the pressure test. The deviation of the sign contribution from $45\log 2$ is bounded by $24\cdot 32\cdot(2t)^4(z/\rho)^{\lceil t/4\rceil}$. This tends to zero uniformly over all integers $t\ge2$, since $(z/\rho)^m\le(z/\rho)2^{1-m}$ and $t^4 2^{1-\lceil t/4\rceil}$ is bounded. The interacting contribution is nonnegative. Consequently a direct pass on the full group is excluded for all these sizes once $z$ is small enough.

The comparison uses the same bulk correction in all boxes. Independently bounding the total nonflat weight on each torus by a term of order $Vz$ loses the cancellation of the extensive contribution.
