# Reflected partners in the November construction

**Verified for the November matching interface.** [NativeStress.admissible_rotates](native/NativeAdmissible.lean) proves closure under the microscopic axis swap. The [two reflected parts](Count.md#when-the-rotated-insertion-is-not-fixed-by-time-reflection) of a swapped token suffice. This argument works before selecting a hierarchy. [NativeStress.target_of_matched](native/NativeMatched.lean) still needs a matched construction and the two-box estimate for its family, as detailed in the [verification guide](native/README.md).

The direct approach below also identifies what the two tokens project to. [NativeStress.from_final](native/NativeFinal.lean) proves the identities for a native final table. The corollary `paired_of_final` takes compatibility with the public time-time projection as an explicit hypothesis. The additional selection argument at the end is optional and remains a source-level proposal.

## A pair on one refinement

Fix a gauge group $g$, a native family $A$ of type `YM.Family g.core`, an extraction order $o$, a table $S$ on $A.\mathrm{book}$, and $F$ of type `YM.Spec.Final A o S`. Take the reader $Q$ required by [`hierarchy F Q`](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/WilsonProof/Hierarchy.lean#L10-L29). Write $C=\mathrm{wilsonFamily}(A)$ and $T=\mathrm{hierarchy}(F,Q)$. The [fields of $F$](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Spec/Closed.lean#L24-L78) include `F.room.cutoff : A.Makes`. The algebraic argument needs no further estimate or simple-group hypothesis.

With $t=3$, the time axis, we want `Count.Paired C T`. This asks for two fixed tokens $v,w$ with $T.\mathrm{project}(v)=\langle4,T_{tt}\rangle$ and the following identities for all sufficiently large mesh indices $N$, uniformly in the period index $p$, site $x$ and configuration $U$. Write $I_u(x,U)=C.\mathrm{insertion}\ N\ p\ u\ x\ U$, let $\theta$ be time reflection with temporal links reversed, and let $s$ exchange axes $0$ and $t$. Set $(s^*U)(x,i)=U(sx,si)$.

$$
 I_u(\theta x,U)=\overline{I_u(x,\theta^*U)}\quad (u=v,w),
 \qquad I_v(x,s^*U)=I_w(sx,U).
$$

**Raw space.** The [concrete tokens](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/PerturbativeMatching/NativeLattice.lean#L12-L22) are dependent pairs $\langle d,u\rangle$. Average only in the degree-four fiber $V=A.\mathrm{book}.\mathrm{Ref}\ 4$. By [the register](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Euclid/Register.lean#L25-L35), [the family adapter](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Extraction/LatticeFamily.lean#L18-L26) and [`Frame.Coeff`](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Labels/Reference.lean#L15-L20), $V$ is the complex coordinate space $\mathrm{Fin}(\mathrm{extra}+1)\to\mathbb C$. Every vector gives a valid raw token. For a signed permutation $k$ put $R_k=\mathrm{mirrorGroup}\ 4\ k$ and $J_a=\mathrm{adj}\ 4\ a=R_{m_a}\,\mathrm{star}$, where $m_a$ flips axis $a$. The [register identities](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Euclid/Register.lean#L49-L95) give a complex-linear representation commuting with conjugation and conjugate-linear involutions $J_a$. The [signed product](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Space/Index.lean#L18-L66) gives $m_0m_t=m_tm_0$ and $m_t s=s m_0$ for $s=\langle\mathrm{swap}(0,t),\lambda i.\mathrm{false}\rangle$. Thus $J_tJ_0=J_0J_t$ and $J_tR_s=R_sJ_0$.

**Projection.** Let $P=S.\mathrm{project}\ 4$ and $E=F.\mathrm{sector}.\mathrm{energy}$. The [tag projection](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Euclid/Lift.lean#L66-L67) acts by $P$ on $V$. Set $u=S.\mathrm{representative}\ 4\ (E_{tt})$, so [`S.rep`](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Euclid/Null.lean#L74-L91) gives $Pu=E_{tt}$. The projection $P$ [intertwines $R_k$ and $J_a$ with their quotient actions](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Euclid/Null.lean#L138-L168). Use `F.phase.transport` with its fields `conserved.real`, `spots.signed` and `spin` in the [stress laws](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Euclid/Stress.lean#L31-L70). Complex conjugation fixes $E_{tt}$, and a signed permutation sends $E_{tt}$ to $E_{k(t)k(t)}$ because the single nonzero entry in [column $t$](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Space/Orthogonal.lean#L86-L92) occurs twice and squares to one. Hence both quotient adjoints fix $E_{tt}$.

[Count.paired_of_axes](CountAxes.lean) uses the involution and commutation laws above, the identity $J_t R_s=R_s J_0$, preservation of the $E_{tt}$ fiber by $J_0$, and the insertion identity below. Its two successive averages give

$$
 a=\tfrac14(u+J_tu+J_0u+J_tJ_0u),\qquad
 b=R_s a,\qquad v=\langle4,a\rangle,\quad w=\langle4,b\rangle.
$$

The coefficient $1/4$ is real. Both $J_t$ and $J_0$ fix $a$ by permutation of the summands, so $J_t b=b$ as well. Linearity gives $Pa=E_{tt}$ and $Pb=E_{00}$.

**Insertions.** For $N\ge A.\mathrm{ref}\ 4$, apply [`Family.rotated` and `Family.reality`](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Source/Construction.lean#L73-L97) with `F.room.cutoff`. At $m_t$ and zero translation, applying rotation to the conjugate vector and using reality gives the displayed reflection identity for either fixed vector, exactly as in [the native reflection proof](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/WilsonProof/NativeSupport/IssuedRuns/FinalWilsonData.lean#L14-L60). At $s$ and zero translation, `affine s 0 x` is $sx$ since $s=s^{-1}$. All [rotated steps](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Lattice/Path.lean#L27-L34) from positive links remain positive, so [`pull s 0 U`](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Lattice/Path.lean#L143-L146) is $s^*U$. Reading `rotated` from right to left gives the second identity pointwise.

## An alternative proposal for keeping witnesses through selection

For $g.\mathrm{IsSimple}$, repeat [`jointExistence` lines 32–74](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/Comparators/Existence/Solution.lean#L32-L74) with $A=R.\mathrm{family}$. Keep the same lattice data $D$ and point table. Strengthen the local assertion `each request` before its use of choice to

```lean
∃ V : VolumeChoice (wilsonFamily R.family),
  ContinuumLimit D points (request.choose ∘ V.indices) V.hierarchy ∧
  Nonempty (Count.Axes D V.hierarchy)
```

At line 57 the witness uses `hierarchy F Q`. Instantiate the five fields with the identities above, setting `J` to the axis-zero adjoint and `R` to the unsigned swap. The [native coefficient adapter](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/WilsonProof/NativeSupport/IssuedRuns/GradedTokens.lean#L12-L26) identifies the time adjoint with the one in `D.raw`. The resulting assertion, the trajectory and the fixed point table would give `Count.WithAxes`. [Count.select_partners](CountAxes.lean) then retains both conclusions through selection. This chooses a pair **per refinement**, independent of $N,p,x,U$ within it. The original existential hides the native realization and its swap action. Its statement alone gives no such witnesses by projection.
