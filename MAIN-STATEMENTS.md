# Main theorems

[Zygmund endpoint with slice weights](#zygmund-conjecture) · [Strengthened Zygmund conjecture](#separately-monotone-maximal-estimates) · [Rey’s conjecture](#rey-maximal-sparse-overlap) · [Dyadic Zygmund endpoint](#singleton-sign-dyadic-endpoint) · [Signed dyadic estimates](#signed-dyadic-maximal-estimates) · [Counting principle](#maximal-counting-principle) · [Several dependent sides](#dependent-side-estimates) · [Sharp iterated logarithm](#lacunary-iterated-logarithm)

<a id="shared-definitions"></a>

## Setting and notation

Let $`m\geq2`$, let $`d_1,\ldots,d_m\geq1`$, and set $`d=d_1+\cdots+d_m`$.
We work on $`\mathbb R^{d_1}\times\cdots\times\mathbb R^{d_m}=\mathbb R^d`$.

### Rectangles and dyadic grids

A rectangle is a product $`I=I^1\times\cdots\times I^m`$ of axis-parallel
cubes, with $`I^i`$ in $`\mathbb R^{d_i}`$. Write $`\ell(Q)`$ for the side
length of a cube $`Q`$. In continuous families we take the rectangles to be open.

Let $`\mathcal D^i`$ be a dyadic grid of cubes in $`\mathbb R^{d_i}`$ and set
$`\mathcal D=\mathcal D^1\times\cdots\times\mathcal D^m`$.
The cubes in each grid are half-open, and those of side length $`2^k`$
partition the corresponding space for every $`k\in\mathbb Z`$.
Any two intersecting cubes in the same grid are nested.

### Dyadic graph families

For any map $`\Phi:\mathbb Z^{m-1}\to\mathbb Z`$, the dyadic graph family $`\mathcal Z_\Phi`$ consists of all rectangles in the product grid $`\mathcal D`$ with side lengths

```math
(2^{k_1},\ldots,2^{k_{m-1}},2^{\Phi(k_1,\ldots,k_{m-1})}),\qquad k\in\mathbb Z^{m-1}.
```

A **pattern** assigns a sign $`+`$ or $`-`$ to each coordinate in a set $`S\subseteq\{1,\ldots,m\}`$. For an ordered pair of vectors $`(u,v)`$, these signs mean $`u_i<v_i`$ and $`v_i<u_i`$, respectively. For an ordered pair of intersecting dyadic rectangles $`(I,J)`$, they mean $`I^i\subsetneq J^i`$ and $`J^i\subsetneq I^i`$, respectively. The pair **realizes** the pattern if it has the prescribed signs on $`S`$. The coordinates outside $`S`$ are unrestricted. A family **excludes** the pattern if no such pair of its members realizes it.

Suppose now that $`\Phi`$ is separately monotone. Give the nondecreasing free variables the sign $`+`$ and the nonincreasing ones the sign $`-`$, choosing either sign for a constant variable. Increasing the scales with sign $`+`$ and decreasing those with sign $`-`$ cannot decrease $`\Phi`$. Thus $`\mathcal Z_\Phi`$ excludes the pattern obtained by giving the last coordinate the sign $`-`$.

Given any partition $`P_+\sqcup P_-=\{1,\ldots,m\}`$, a family $`\mathcal E\subset\mathcal D`$ is **weakly incomparable with signs** $`(P_+,P_-)`$ if it excludes the pattern with sign $`+`$ on $`P_+`$ and sign $`-`$ on $`P_-`$. The signs are **mixed** when both sets are nonempty. If either is empty, the condition is ordinary weak incomparability.

The dyadic theorems apply to every family with the stated exclusion. Taking $`\mathcal E=\mathcal Z_\Phi`$ gives the corresponding estimates for separately monotone graphs. The exclusion also allows several last scales for the same free scales. For example, the family with the first $`m-1`$ side lengths fixed at one and the last side length arbitrary satisfies the exclusion for every choice of signs, since strict containment in the first coordinate is impossible.

### Conventions

We use $`\subset`$ for inclusion allowing equality. We write $`p'=p/(p-1)`$ for $`1<p<\infty`$.

Unless a slice hypothesis is stated, the upper bounds use $`\mathrm d\mu=\varrho\,\mathrm dx`$ with $`\varrho`$ in rectangular $`A_\infty`$, so $`\varrho\in A_s`$ for some $`s>1`$. The constants $`C_\mu,c_\mu`$ and the notation $`\lesssim_\mu`$ allow dependence on $`m,d,s`$ and the rectangular $`A_s`$ characteristic $`[\varrho]_{A_s}`$, taken over products of cubes. The density may be nonproduct. Taking $`\varrho=1`$ recovers the Lebesgue upper bounds. All sharpness statements below use Lebesgue measure.

### Maximal operators and overlap functions

For a family $`\mathcal E`$ of rectangles and $`f\in L^1_{\mathrm{loc}}(\mu)`$, define the maximal operator

```math
M_{\mathcal E,\mu}f(x)
=\sup_{\substack{I\in\mathcal E\\x\in I}}
  \frac1{\mu(I)}\int_I |f(y)|\,\mathrm d\mu(y).
```

Write $`M_{\mathcal E}`$ when $`\mu`$ is Lebesgue measure. Weak type $`L(\log L)^\alpha`$, or an **endpoint estimate with power** $`\alpha`$, means that for every $`f\in L^1_{\mathrm{loc}}(\mu)`$ and $`\lambda>0`$,

```math
\mu(\{M_{\mathcal E,\mu}f>\lambda\})
\le C\int_{\mathbb R^d}\frac{|f|}{\lambda}
\left[\log\!\left(e+\frac{|f|}{\lambda}\right)\right]^\alpha\,\mathrm d\mu .
```

For $`\mathcal G\subset\mathcal D`$, define the overlap function and shadow by

```math
h_{\mathcal G}=\sum_{I\in\mathcal G}\mathbf1_I,
\qquad \mathrm{sh}(\mathcal G)=\bigcup_{I\in\mathcal G}I.
```

The family has finite shadow if $`\mu(\mathrm{sh}(\mathcal G))<\infty`$. It is **incomparable** if no two distinct members contain one another. It is **weakly incomparable** if there are no $`I,J\in\mathcal G`$ with $`I^i\subsetneq J^i`$ for every $`i=1,\ldots,m`$. Every incomparable family is weakly incomparable. Weak incomparability allows containment when at least one coordinate factor is unchanged. For $`0<\eta\leq1`$, it is **$`\eta`$-sparse** with respect to $`\mu`$ if there are pairwise disjoint measurable sets $`E_I\subset I`$, $`I\in\mathcal G`$, with $`\mu(E_I)\geq\eta\mu(I)`$.

<a id="the-zygmund-conjecture"></a>
<a id="zygmund-conjecture"></a>
<a id="continuous-zygmund-endpoint-estimate"></a>

## Zygmund endpoint with slice weights

Let $`m\ge3`$. For a map $`\phi:(0,\infty)^{m-1}\to(0,\infty)`$, let $`\mathcal R_\phi`$ consist of all rectangles with side-length tuple

```math
(s_1,\ldots,s_{m-1},\phi(s_1,\ldots,s_{m-1})),\qquad s_i>0.
```

Fix a coordinate $`j`$. If $`j=m`$, suppose $`\phi`$ is nondecreasing in every variable. If $`j<m`$, suppose $`\phi`$ is nondecreasing in $`s_j`$ and nonincreasing in every other variable.

Let $`\mathrm d\mu=\varrho\,\mathrm dx`$ with a positive, locally integrable density. Assume that for some $`s>1`$ the density on the complementary slices satisfies

```math
\mathop{\mathrm{ess\,sup}}_{t\in\mathbb R^{d_j}}
[\varrho(\cdot,t)]_{A_s(\mathbb R^{d-d_j})}<\infty,\qquad x_j=t.
```

If $`\mu(2R)\le D\mu(R)`$ for every $`R\in\mathcal R_\phi`$, then $`M_{\mathcal R_\phi,\mu}`$ is of weak type $`L(\log L)^{m-2}`$. In particular, for $`1<p<\infty`$ its strong norm is at most $`C(p')^{m-1}`$. The constants depend only on $`m,d,s,D`$ and the essential supremum of the slice characteristics.

[Lean statement](lean/Zygmund/Specification/ContinuousTransfer.lean#L92) · [Proof](lean/Zygmund/Proofs/Maximal/ContinuousTransfer.lean#L117)

<a id="separately-monotone-maximal-estimates"></a>

<a id="zygmund-conjecture-with-separately-monotone-phi"></a>

## The strengthened Zygmund conjecture for separately monotone maps

Let $`m\ge3`$ and suppose that $`\phi`$ is separately monotone and $`\mathrm d\mu=\varrho\,\mathrm dx`$ with $`\varrho`$ in rectangular $`A_\infty`$.

1. For every $`1<p<\infty`$ we have $`\|M_{\mathcal R_\phi,\mu}f\|_{L^p(\mu)}\le C_\mu(p')^{m-1}\|f\|_{L^p(\mu)}`$. For Lebesgue measure, $`\|M_{\mathcal R_\phi}\|_{L^p\to L^p}\sim_{m,d}(p')^{m-1}`$.
2. **Zygmund endpoint.** If $`\phi`$ is nondecreasing in at least one variable, the weak $`L(\log L)^{m-2}`$ endpoint estimate holds. The power is sharp for Lebesgue measure for every such $`\phi`$.
3. If $`\phi`$ is nonincreasing in every variable, the endpoint estimate holds with power $`m-1`$. That power is sharp in general. It is required for Lebesgue measure by the volume-one rectangles, with $`\phi(s)=(\prod_{i<m}s_i^{d_i})^{-1/d_m}`$.

The bounds are uniform in $`\phi`$.

[Lean statement](lean/Zygmund/Statements/MainStatements.lean#L79) · [Proof](lean/Zygmund/Proofs/NamedTheorems.lean#L39)

When $`\phi`$ is nondecreasing in every variable and $`\mu`$ is Lebesgue measure, both theorems give the [classical Zygmund conjecture](lean/Zygmund/Statements/MainStatements.lean#L32). [Counting proof](lean/Zygmund/Proofs/NamedTheorems.lean#L20) · [Slicing proof](lean/Zygmund/Proofs/NamedTheorems.lean#L28)

<a id="rey-maximal-sparse-overlap"></a>
<a id="incomparable-maximal-estimate"></a>
<a id="maximal-and-overlap-estimates-under-weaker-containment"></a>
<a id="weakly-incomparable-maximal-estimate"></a>
<a id="sparse-incomparable-overlap"></a>
<a id="sparse-incomparable-overlap-estimate"></a>
<a id="sparse-weakly-incomparable-overlap-estimate"></a>
<a id="reys-conjecture-for-weakly-incomparable-families"></a>

## A strengthening of Rey's conjecture

Let $`m\ge2`$ and let $`\mathcal G\subset\mathcal D`$ be weakly incomparable. Then for every $`1<p<\infty`$ and $`f\in L^p(\mu)`$ we have

```math
\|M_{\mathcal G,\mu}f\|_{L^p(\mu)}
\le C_\mu(p')^{m-1}\|f\|_{L^p(\mu)}.
```

If $`\mathcal G`$ is in addition $`\eta`$-sparse with respect to $`\mu`$, then

```math
\|h_{\mathcal G}\|_{L^q(\mu)}
\le C_\mu\eta^{-1}q^{m-1}\mu(\mathrm{sh}(\mathcal G))^{1/q},
\qquad 1\le q<\infty,
```

and

```math
\int_{\mathrm{sh}(\mathcal G)}
\exp\!\left(c_\mu(\eta h_{\mathcal G})^{1/(m-1)}\right)\,\mathrm d\mu
\le C_\mu\,\mu(\mathrm{sh}(\mathcal G)).
```

Rey conjectured the exponential overlap bound for sparse incomparable families and proved it in the plane. The conjectured bound follows on taking Lebesgue measure and $`\eta=1/2`$.

**Proofs.** One proof gives the maximal estimate by martingale projection and change of measure. The other applies the strong estimate in the counting principle. In both, [fixed-family sparse duality](SUPPORTING-STATEMENTS.md#result-fixed-strong-overlap) gives the overlap bounds.

[Lean statement](lean/Zygmund/Statements/MainStatements.lean#L44) · [Martingale proof](lean/Zygmund/Proofs/ReyOverlap.lean#L94) · [Counting proof](lean/Zygmund/Proofs/ReyOverlap.lean#L99)

<a id="dyadic-zygmund-endpoint"></a>
<a id="singleton-sign-dyadic-endpoint"></a>
<a id="dyadic-endpoint-by-slicing"></a>

## Dyadic Zygmund endpoint for a singleton sign

Let $`m\ge3`$ and let $`\mathcal E\subset\mathcal D`$ be weakly incomparable with signs $`(P_+,P_-)`$. If $`P_+=\{j\}`$ or $`P_-=\{j\}`$, then $`M_{\mathcal E,\mu}`$ is of weak type $`L(\log L)^{m-2}`$ under the slice-weight hypothesis off coordinate $`j`$. In particular, for $`1<p<\infty`$, its strong $`L^p(\mu)`$ bound is $`\|M_{\mathcal E,\mu}\|_{L^p(\mu)\to L^p(\mu)}\le C(p')^{m-1}`$. The constants depend only on $`m,d,s`$ and the essential supremum of the slice characteristics.

[Lean statement](lean/Zygmund/Statements/MainStatements.lean#L59) · [Proof](lean/Zygmund/Proofs/NamedTheorems.lean#L34)

<a id="signed-dyadic-maximal-estimates"></a>

<a id="maximal-estimates-under-weak-incomparability-with-signs"></a>

## Dyadic maximal estimates under weak incomparability with signs

Let $`m\ge2`$ and let $`\mathcal E\subset\mathcal D`$ be weakly incomparable with signs $`(P_+,P_-)`$.

1. For $`1<p<\infty`$ we have $`\|M_{\mathcal E,\mu}f\|_{L^p(\mu)}\le C_\mu(p')^{m-1}\|f\|_{L^p(\mu)}`$.
2. If the signs are mixed, $`M_{\mathcal E,\mu}`$ is of weak type $`L(\log L)^{m-2}`$.
3. Under ordinary weak incomparability, endpoint power $`m-1`$ can be necessary for Lebesgue measure, already for the dyadic rectangles of volume one.

[Lean statement](lean/Zygmund/Statements/MainStatements.lean#L64) · [Proof](lean/Zygmund/Proofs/NamedTheorems.lean#L45)

## How the Zygmund estimates are proved

**Dyadic reduction.** Let $`S\subset(0,\infty)^m`$ exclude a pattern $`V`$, and let $`\mathcal R(S)`$ be the family of all rectangles with side-length tuple in $`S`$. Suppose $`\mu`$ is a locally finite Borel measure with $`\mu(2R)\le D\mu(R)`$ for every $`R\in\mathcal R(S)`$. If a strong $`L^p(\mu)`$ estimate ($`1<p<\infty`$) or a weak $`L(\log L)^\alpha(\mu)`$ estimate ($`\alpha\ge0`$) holds uniformly for all dyadic families excluding $`V`$, then the same estimate holds for $`M_{\mathcal R(S),\mu}`$ with the same power. [Preservation of the exclusion](lean/Zygmund/Proofs/Geometry/DyadicGrids.lean#L77) · [Transfer of the estimate](lean/Zygmund/Proofs/Maximal/ContinuousTransfer.lean#L99)

By this reduction, it remains to prove the dyadic estimates.

**Counting.** For rectangular $`A_\infty`$ densities, the counting principle below gives the dyadic endpoint once we bound the number of pairwise incomparable label vectors. A combinatorial estimate gives this bound for every family weakly incomparable with mixed signs. [Counting proof](lean/Zygmund/Proofs/MixedSignEndpoint.lean#L18)

**Slicing.** When one of the two signs occurs in a single coordinate, Rey’s slicing argument gives the dyadic endpoint under the weaker slice-weight hypothesis. On the complementary slices it applies the weighted form of Rey’s overlap conjecture proved above. [Slicing proof](lean/Zygmund/Proofs/SlicingFromRey.lean#L24)

For Lebesgue measure and a singleton sign, either proof gives the endpoint.

<a id="maximal-counting-principle"></a>

## A counting principle for geometric maximal operators

Let $`m\ge2`$ and $`\mathcal E\subset\mathcal D`$. Fix a finite pairwise intersecting $`\mathcal H\subset\mathcal E`$. A $`T`$-labelling assigns integer labels in $`[0,T]`$ to the coordinate cubes in each factor, nondecreasing under inclusion. A rectangle $`I`$ receives the vector $`r(I)=(r_1(I^1),\ldots,r_m(I^m))`$. Maximizing over $`\mathcal H`$ and its labellings, let $`N_{\mathcal E}(T)`$ be the largest number of distinct label vectors and $`W_{\mathcal E}(T)`$ the largest size of an incomparable set of them in the coordinatewise order. Here $`T\ge0`$.

**(1)** For every $`f\in L^1_{\mathrm{loc}}(\mu)`$ and $`\lambda>0`$ we have

```math
\mu(\{M_{\mathcal E,\mu}f>\lambda\})
\lesssim_\mu \int_{\mathbb R^d}\frac{|f|}{\lambda}\,
W_{\mathcal E}\!\left(\log\!\left(e+\frac{|f|}{\lambda}\right)\right)\,\mathrm d\mu .
```

**(2)** For every $`1<p<\infty`$ we have

```math
\|M_{\mathcal E,\mu}\|_{L^p(\mu)\to L^p(\mu)}\lesssim_\mu N_{\mathcal E}(p').
```

If $`\mu`$ is Lebesgue measure and $`\mathcal E=\mathcal D_\Gamma`$ consists of **all** dyadic rectangles with scale tuple in $`\Gamma\subset\mathbb Z^m`$, then $`\|M_{\mathcal E}\|_{L^p\to L^p}\sim N_{\mathcal E}(p')`$ for every $`1<p<\infty`$.

[Lean statement](lean/Zygmund/Statements/MainStatements.lean#L97) · [Proof](lean/Zygmund/Proofs/NamedTheorems.lean#L50)

<a id="dependent-side-estimates"></a>

## Several dependent sides

Let $`\mathcal E`$ consist of all rectangles with the indicated side lengths, and let the free side lengths range over $`(0,\infty)`$. The strong estimates below hold for $`1<p<\infty`$.

1. Suppose the sides are $`(s,t,\phi(s,t),\chi(\phi(s,t),t))`$, with $`\phi,\chi`$ nondecreasing in each variable. Then $`\|M_{\mathcal E,\mu}\|_{L^p(\mu)\to L^p(\mu)}\lesssim_\mu(p')^2`$, and $`M_{\mathcal E,\mu}`$ has endpoint power at most $`3/2`$. For Lebesgue measure $`\|M_{\mathcal E}\|_{L^p\to L^p}\sim(p')^2`$.
2. Adjoining an independent side $`u`$ to any family in part (1) gives endpoint power $`2`$ and strong power $`3`$. Both are sharp for Lebesgue measure for each such family.
3. Suppose $`1\le k<m`$ sides are free and the others are monomials in them with real exponents. Then $`\|M_{\mathcal E,\mu}\|_{L^p(\mu)\to L^p(\mu)}\lesssim_\mu(p')^k`$. For Lebesgue measure $`\|M_{\mathcal E}\|_{L^p\to L^p}\sim(p')^k`$ for each such family.

The upper bounds are uniform in the maps and in the monomial exponents.

For Soria’s family $`(s,t,(st)^{1/2},(st^2)^{1/3})`$ and the related family $`(s,t,st,st^2)`$, part (1) gives a strong $`L^p(\mu)`$ bound of order $`(p')^2`$ and a weak $`L(\log L)^{3/2}(\mu)`$ endpoint estimate. The strong bound is sharp for Lebesgue measure in both families.

[Lean statement](lean/Zygmund/Statements/MainStatements.lean#L115) · [Proof](lean/Zygmund/Proofs/NamedTheorems.lean#L55)

<a id="lacunary-iterated-logarithm"></a>

## A sharp iterated logarithm

Let $`\mathcal E`$ consist of all translates of rectangles in $`\mathbb R^3`$ with sides $`(rs,s/r,s^{-2})`$, where $`s>0`$ and $`r=2^{2^j}`$ for positive integers $`j`$. Put $`\Psi(t)=t\log(e+t)\log\log(e^e+t)`$. For every $`f\in L^1_{\mathrm{loc}}(\mu)`$ and $`\lambda>0`$ we have

```math
\mu(\{M_{\mathcal E,\mu}f>\lambda\})
\lesssim_\mu\int_{\mathbb R^3}\Psi(|f|/\lambda)\,\mathrm d\mu .
```

For every $`1<p<\infty`$ we also have $`\|M_{\mathcal E,\mu}\|_{L^p(\mu)\to L^p(\mu)}\lesssim_\mu(p')^2`$.

Both estimates are sharp for Lebesgue measure. If the endpoint estimate holds for Lebesgue measure with a Young function $`\Theta`$ in place of $`\Psi`$ and with constant $`C`$, then $`\Psi(t)\lesssim C\Theta(t)`$ for all sufficiently large $`t`$. For every $`1<p<\infty`$ the strong norm satisfies $`\|M_{\mathcal E}\|_{L^p\to L^p}\sim(p')^2`$.

[Lean statement](lean/Zygmund/Statements/MainStatements.lean#L130) · [Proof](lean/Zygmund/Proofs/NamedTheorems.lean#L60)

The [supporting and additional results](SUPPORTING-STATEMENTS.md) are arranged by mathematical topic.

## Notes on the formalization

The links under each result give its independent statement and its proof. The [definition guide](lean/Zygmund/Statements/DEFINITIONS.md) explains the mathematical objects and their Lean representations. The [verification guide](VERIFYING.md) describes the checking procedure.
