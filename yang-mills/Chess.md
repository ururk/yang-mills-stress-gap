# What a swap of Wilson links reveals

Take two independent Wilson configurations in the same box. At each link away from two designated time levels, randomly forget which copy supplied which value. Can the two levels still be matched to the correct copies?

**Yes, with probability approaching one at large $\beta$.** This rules out a proposed way of bounding a physical correlation. The information used to match the levels includes the unordered pairs of links throughout the bulk. The two isolated levels alone need not carry that information.

## The two bounds

[Chess.face_tail](ChessTail.lean) applies to a rectangular periodic lattice with all side lengths even, Haar probability on the gauge group and $\beta\ge 0$. Write $w_p$ for the plaquette cost $1-\operatorname{Re}\operatorname{tr}(U_p)/d$ in the given $d$-dimensional representation, $V$ for the number of sites and $Z$ for the partition function with product Haar prior. For every finite set $S$ of distinct plaquettes,

$$
\Pr_\beta\{w_p\ge\delta\ \text{for every }p\in S\}
\le \left[\exp\left(-\frac{\log Z}{V}-\frac{\beta\delta}{16}\right)\right]^{|S|}.
$$

Plaquettes may share edges or starting sites. For fixed $\delta>0$ the quantity in brackets goes to zero uniformly in all the side lengths by [the pressure estimate](OrbitRate.lean). No independence assumption enters this bound.

[Chess.exponential](ChessObstruction.lean) applies to the four [section boxes](Bond.md) with time length $4h$, $h\ge1$. For each qualifying group with simple Lie algebra, each Haar probability and every $0<r<1$, there is a $\beta_0$ such that for **every** $\beta\ge\beta_0$, every $h$ and all four orientations $i$,

$$
1-2r^{2h}\ \le\ \mathcal E_{\beta,h,i}\ \le\ 1.
$$

Here $\mathcal E$ is the minimum relative $L^1$ error in approximating the paired Wilson density $D$ by a finite sum of continuous real functions. Each summand must be invariant under some fixed exchange of links between copies that swaps all links based at time $3h$ and none based at time $h$. Each summand can have a different exchange. Signs, magnitudes and the number of terms are unrestricted. The upper bound is attained as an error by the zero candidate.

By [the exact projection formula](BondProjection.lean), $\mathcal E$ equals the total variation distance between the randomized laws with and without a further swap at time $3h$. Thus the optimal average classification error with equal priors is $(1-\mathcal E)/2\le r^{2h}$. The Lean result bounds the normalized projection norm directly.

## Why the joint tail holds

1. Give each four-dimensional unit cell $x$ a cost $c_x$. For every orientation sum the costs of its faces over the sixteen bit vectors indexing corners, ignoring both bits in the plane of the face. This repeats each face four times. The [sum over all cells](ChessAction.lean) is exactly sixteen times the Wilson action. The cell at $x$ dominates the sum of all plaquette costs based at $x$.
2. For a set $A$ of marked cells insert $\exp((\beta/16)\sum_{x\in A}c_x)$ into the unnormalized integral, obtaining $Z_A$. The empty pattern gives $Z$ and the full pattern gives $1$. [Reflection positivity](ChessReflect.lean) gives $Z_A^2\le Z_{A_+} Z_{A_-}$, where each new pattern copies one half of the original across the reflection plane. The [cell reflection](ChessMirror.lean) and [coordinate permutation](ChessPerm.lean) arguments give the same estimate in all directions.
3. Maximize $\log Z_A-\log Z+|A|\log Z/V$ over patterns. Both copies of any maximizer remain maximizers, since their marked counts add to $2|A|$. If a maximizer contains a marked cell, [translations and repeated copying](ChessSpread.lean) extend it one direction at a time to a full maximizing pattern. Otherwise the empty pattern maximizes. Both endpoint values are zero. This proves [the chessboard estimate](ChessBoard.lean) on arbitrary even tori.
4. Mark the distinct starting sites of $S$. The event in the first display costs at least $\delta |S|$ in these cells, and the price $-\log Z/V\ge0$ is paid at most $|S|$ times. Exponential Markov bounds give the claimed tail. The argument also bounds [continuous exponential moments](ChessMoment.lean), which we use below.

## Why the signed approximation fails

Set $n=2h$. Place an $n$ by $n$ [square grid](ChessEmbed.lean) of cells between the two time levels. Each vertex labels a link in a third direction by whether the exchange swaps that link. The bottom labels are zero and the top labels are one.

* **A crossing is unavoidable.** A discrete flux argument gives a chain of mixed cells meeting the two vertical sides. [Chess.contours_nine](ChessContour.lean) gives a fixed family of at most $n^2 9^n$ sets of $n$ distinct cells. For every admissible exchange, some member consists entirely of mixed cells.
* **Every mixed cell gives a test.** Choose an edge of the cell whose labels differ. The corresponding plaquette has opposite links drawn from different replicas after the swap. If its cost is at least $1/k$, the post-swap configuration has a large cell cost. Otherwise the pre-swap configuration has a mixed plaquette of unusually small cost. [Three bits](ChessPatch.lean) encode the possible assignments on that plaquette. The tests use the continuous weights $\exp((\beta/16)(c_x-1/k))$ and $\exp(1-kw_{\rm mixed})$, respectively. At least one weight is at least one.
* **Products have small means.** Fix an edge of the square, the two parity bits of the cell coordinates and the test type. This gives $4\cdot4\cdot(1+8)=144$ labels. For a fixed label, [distinct cells have disjoint probe vertices](ChessEmbedDisjoint.lean). For mixed tests, a [separate gauge transformation](ChessGauge.lean) at one vertex per plaquette gives the exact product mean $(\int\exp(1-kw(v))\,d\mu(v))^m$ for $m$ cells. The [Haar integral](BondHaar.lean) tends to zero. Choose $k$ large first, then use the joint moment bound at threshold $1/k$ and take $\beta$ large. For any $q>0$, [each product mean](ChessProduct.lean) is then at most $q^m$.
* **One test covers all exchanges.** Of the $n$ mixed cells, at least $n/(2\cdot144)$ have the same label and the same choice of pre- or post-swap configuration. [Chess.bad](ChessBad.lean) sums candidate products over labels and sufficiently large subsets of the contour sets. There are at most $144\cdot128^n$ candidates. Choosing $q$ small enough gives a continuous nonnegative $F$ with Wilson-pair mean at most $r^n$ and $F(z)+F(Pz)\ge1$ for every admissible exchange $P$ and every pair $z$.
* **The projection keeps almost all the mass.** For any fixed pair, compare all bulk assignments with and without a far-level swap. Every pair from opposite classes differs by an admissible exchange. The minimum values of $F$ in the two classes sum to at least one, so the smaller of their two total densities is bounded by the sum of the densities weighted by $F$. [Chess.decode](ChessDecode.lean) integrates this inequality, yielding $\mathcal E\ge1-2\,\mathbb E F$.

## Consequences for the mass gap

[Chess.impossible](ChessObstruction.lean) rules out both `Bond.Test` and `Bond.Window` for a qualifying group on a family satisfying `WilsonData`. Running forces $\beta$ to infinity uniformly in the period. Even allowing the cut and the sum to depend on the box and mesh cannot make the error at most $1/60001$ there.

The earlier [affinity estimate](Bond.md) reads $1-A\le \mathcal E$. A lower bound close to one on its right side gives no lower bound on $1-A$. The actual dependence of the two sections, the [pressure criterion](Pressure.md) and the [stress correlation criterion](Formalization.md) remain separate questions. Neither a proof nor a disproof of the positive mass gap follows.
