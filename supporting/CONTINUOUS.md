# Dyadic reduction and continuous rectangle families

Write $`\mathcal R(S)`$ for the open rectangles with side lengths in $`S\subset(0,\infty)^m`$. The reduction transfers estimates for dyadic families with prescribed exclusions to $`\mathcal R(S)`$ when $`\mu(2R)\le D\mu(R)`$ for every $`R\in\mathcal R(S)`$. For sharpness, free coordinates supply Lebesgue lower bounds directly.

[Supporting results](../SUPPORTING-STATEMENTS.md#topic-continuous-models) · [Endpoint and strong estimates](../SUPPORTING-STATEMENTS.md#topic-fixed-family-estimates) · [Slice-weight hypothesis](../SUPPORTING-STATEMENTS.md#covering-selection-and-slicing)

## Coverings and transfer

<a id="result-prescribed-cover"></a>
<a id="prescribed-scale-covering"></a>

<a id="lemma-dyadic-covering-at-a-prescribed-scale"></a>

### Dyadic covering at a prescribed scale

For a side length $`\sigma>0`$, define its rounded scale by

```math
n(\sigma)=\lceil\log_2\sigma\rceil+2,\qquad 4\sigma\leq2^{n(\sigma)}<8\sigma.
```

For each $`i`$, there are $`3^{d_i}`$ dyadic cube grids
$`\mathcal{D}^{i,a}`$, indexed by $`a\in\{0,1/3,2/3\}^{d_i}`$, such that
every axis-parallel cube $`Q\subset\mathbb{R}^{d_i}`$ of side length $`\sigma`$
is contained in a cube $`P`$ from one of these grids with
$`\ell(P)=2^{n(\sigma)}`$.

In each coordinate factor, use the $`3^{d_i}`$ dyadic grids

```math
\mathcal D^{i,a}
 =\{2^k([0,1)^{d_i}+z+(-1)^ka):k\in\mathbb Z,\ z\in\mathbb Z^{d_i}\},
\qquad a\in\{0,1/3,2/3\}^{d_i}.
```

[Lean statement](../lean/Zygmund/Specification/PrescribedCover.lean#L23) · [Proof](../lean/Zygmund/Proofs/Geometry/DyadicGrids.lean#L69)

#### Rounded families and slices

The slice at height $`t`$ consists of the projections of the rectangles whose last factor contains $`t`$.

Take the $`3^d`$ product grids
$`\mathcal{D}_\tau=\mathcal{D}^{1,\tau_1}\times\cdots\times\mathcal{D}^{m,\tau_m}`$
from the lemma, where $`\tau=(\tau_1,\ldots,\tau_m)`$ and
$`\tau_i\in\{0,1/3,2/3\}^{d_i}`$. In each grid define the
*rounded family*

```math
\mathcal E^\tau(S)=\bigl\{I\in\mathcal{D}_\tau \colon \ell(I^i)=2^{n(s_i)},\
1\le i\le m,\text{ for some }(s_1,\ldots,s_m)\in S\bigr\}.
```

<a id="result-rounding-exclusions"></a>

<a id="lemma-rounding-preserves-exclusions"></a>

### Rounding preserves exclusions

Let $`m\ge1`$ and $`S\subset(0,\infty)^m`$. If $`S`$ excludes a pattern on a set of coordinates, then
$`\mathcal E^\tau(S)`$ excludes that pattern for every $`\tau`$.

[Lean statement](../lean/Zygmund/Specification/PrescribedCover.lean#L32) · [Proof](../lean/Zygmund/Proofs/Geometry/DyadicGrids.lean#L77)

<a id="result-continuous-comparison"></a>

<a id="proposition-transfer-of-dyadic-maximal-estimates"></a>

### Transfer of dyadic maximal estimates

Let $`m\ge1`$ and $`S\subset(0,\infty)^m`$. Suppose that $`\mu`$ is a locally finite Borel measure, doubling on $`\mathcal R(S)`$ in the sense that

<a id="eq-doubling"></a>

```math
\mu(2R)\le C_{\mathrm{dbl}}\mu(R),\qquad R\in\mathcal R(S), \qquad\text{(1)}
```

where $`2R`$ is the concentric dilation by two. Then

```math
M_{\mathcal R(S),\mu} f\le K\max_\tau M_{\mathcal E^\tau(S),\mu}f,
\qquad K=K(d,C_{\mathrm{dbl}}).
```

Let $`\Theta\colon[0,\infty)\to[0,\infty)`$ be nondecreasing and doubling,
with $`\Theta(2t)\le D_\Theta\Theta(t)`$ for all $`t>0`$. If every rounded family satisfies

```math
\mu(\{M_{\mathcal E^\tau(S),\mu}f>\lambda\})
\le C_0\int_{\mathbb{R}^d}\Theta(|f|/\lambda)\,\mathrm{d}\mu ,
```

then $`\mathcal R(S)`$ satisfies the same estimate with constant
$`C_0 C(d,C_{\mathrm{dbl}},D_\Theta)`$.
For $`1<p<\infty`$, the operator norms satisfy

```math
\|M_{\mathcal R(S),\mu}\|_{L^p(\mu)\to L^p(\mu)}
\le 3^{d/p}K\max_\tau
\|M_{\mathcal E^\tau(S),\mu}\|_{L^p(\mu)\to L^p(\mu)} .
```

In particular, a uniform dyadic endpoint or $`L^p`$ estimate for families
excluding prescribed patterns applies with the same power to
$`\mathcal R(S)`$ whenever $`S`$ excludes those patterns.

[Lean statement](../lean/Zygmund/Specification/ContinuousTransfer.lean#L45) · [Proof](../lean/Zygmund/Proofs/Maximal/ContinuousTransfer.lean#L99)

## Monotone graphs and dependent sides

<a id="result-continuous-zygmund"></a>
<a id="theorem-maximal-estimates-for-separately-monotone-maps"></a>

For separately monotone graphs see [The strengthened Zygmund conjecture](../MAIN-STATEMENTS.md#separately-monotone-maximal-estimates).

<a id="result-continuous-slicing"></a>
<a id="corollary-the-endpoint-under-the-slice-weight-hypothesis"></a>

For a singleton sign see [Zygmund endpoint with slice weights](../MAIN-STATEMENTS.md#zygmund-endpoint-with-slice-weights).

<a id="result-continuous-projection-strong"></a>

<a id="corollary-lp-bound-from-exclusions-on-every-set-of-k1-coordinates"></a>

### $`L^p`$ bound from exclusions on every set of $`k+1`$ coordinates

Let $`m\ge2`$, $`S\subset(0,\infty)^m`$, and $`1\le k\le m`$. If $`k<m`$, suppose
$`S`$ excludes a pattern on every set of $`k+1`$ coordinates.
Then for $`\,\mathrm{d}\mu=\varrho\,\mathrm{d} x`$ with $`\varrho`$ in rectangular
$`A_\infty`$, the maximal operator satisfies

```math
\|M_{\mathcal R(S),\mu}f\|_{L^p(\mu)}
\le C_\mu(p')^k\|f\|_{L^p(\mu)},\qquad 1 \lt p \lt \infty.
```

[Lean statement](../lean/Zygmund/Specification/DependentSides.lean#L19) · [Proof](../lean/Zygmund/Proofs/DependentSides/ProjectionExclusions.lean#L96)

<a id="result-continuous-two-coordinates"></a>

<a id="corollary-endpoint-with-two-distinguished-side-lengths"></a>

### Endpoint with two distinguished side lengths

Let $`m\ge4`$ and suppose the set $`S\subset(0,\infty)^m`$
satisfies the two exclusions in the [incomparable-vector count](COUNTING.md#result-soria-count) for some
distinct coordinates $`i,j`$. Let $`\,\mathrm{d}\mu=\varrho\,\mathrm{d} x`$
with $`\varrho`$ in rectangular $`A_\infty`$. For every
$`f\in L^1_{\mathrm{loc}}(\mu)`$ and $`\lambda>0`$ the maximal operator satisfies

```math
\mu(\{M_{\mathcal R(S),\mu}f>\lambda\})
\le C_\mu\int_{\mathbb{R}^d}\frac{|f|}{\lambda}
\left[\log\!\left(e+\frac{|f|}{\lambda}\right)\right]^{m-5/2}\,\mathrm{d}\mu .
```

[Lean statement](../lean/Zygmund/Specification/DependentSides.lean#L29) · [Proof](../lean/Zygmund/Proofs/DependentSides/ContinuousTransfer.lean#L57)

<a id="result-continuous-independent-factor"></a>

<a id="corollary-adjoining-an-independent-side"></a>

### Adjoining an independent side

Fix integers $`m\ge3`$ and $`1\le k<m-1`$. Suppose $`S'\subset(0,\infty)^{m-1}`$
excludes a pattern on every set of $`k+1`$ coordinates.
Assume that $`\,\mathrm{d}\mu=\varrho\,\mathrm{d} x`$ satisfies the slice condition
[(5)](../SUPPORTING-STATEMENTS.md#eq-slice-weight) with $`j=m`$ and the
doubling condition [(1)](#eq-doubling) on
$`\mathcal R(S'\times(0,\infty))`$. Then $`M_{\mathcal R(S'\times(0,\infty)),\mu}`$ satisfies
the weak $`L(\log L)^k(\mu)`$ endpoint estimate with a constant depending
only on $`m,d,s,k`$, the essential supremum in [(5)](../SUPPORTING-STATEMENTS.md#eq-slice-weight) and the doubling constant.

[Lean statement](../lean/Zygmund/Specification/DependentSides.lean#L39) · [Proof](../lean/Zygmund/Proofs/DependentSides/ContinuousTransfer.lean#L151)

<a id="result-soria-independent"></a>

<a id="corollary-k-free-sides-and-successive-monotone-dependence"></a>

### $`k`$ free sides and successive monotone dependence

Let $`k\ge2`$ and $`r\ge1`$. Suppose $`\phi\colon(0,\infty)^k\to(0,\infty)`$
and $`\chi_j\colon(0,\infty)^2\to(0,\infty)`$, $`2\le j\le r`$, are nondecreasing
in each variable. For $`s=(s_1,\ldots,s_{k-1})`$ and $`t>0`$, put

```math
c_1=\phi(s,t),\qquad c_j=\chi_j(c_{j-1},t)\quad(2\le j\le r).
```

Let $`S=\{(s_1,\ldots,s_{k-1},t,c_1,\ldots,c_r)\colon (s,t)\in(0,\infty)^k\}`$.
In each estimate let $`\,\mathrm{d}\mu=\varrho\,\mathrm{d} x`$ with
$`\varrho`$ in rectangular $`A_\infty`$ on the corresponding product space.

**(1)** For every $`1<p<\infty`$, the strong norm satisfies

```math
\|M_{\mathcal R(S),\mu}\|_{L^p(\mu)\to L^p(\mu)}
\le C_\mu(p')^k .
```

**(2)** For $`r=2`$, $`M_{\mathcal R(S),\mu}`$ satisfies the endpoint
estimate [(1)](../SUPPORTING-STATEMENTS.md#eq-family-endpoint) with $`\alpha=k-\tfrac12`$.

**(3)** For every $`r\ge1`$, the operator $`M_{\mathcal R(S\times(0,\infty)),\mu}`$
obtained by adjoining an independent side satisfies [(1)](../SUPPORTING-STATEMENTS.md#eq-family-endpoint)
with $`\alpha=k`$ and the strong estimate [(2)](../SUPPORTING-STATEMENTS.md#eq-family-strong) with $`\beta=k+1`$.

The constants are independent of $`\phi`$ and the $`\chi_j`$. Taking $`k=r=2`$ gives the upper bounds in parts (1) and (2) of [Several dependent sides](../MAIN-STATEMENTS.md#dependent-side-estimates).

[Lean statement](../lean/Zygmund/Specification/DependentSides.lean#L83) · [Proof](../lean/Zygmund/Proofs/SuccessiveSides.lean#L391)

<a id="result-monomial-strong"></a>

<a id="corollary-monomial-families-with-k-free-sides"></a>

### Monomial families with $`k`$ free sides

Fix $`1\le k<m`$. For real exponents $`a_{ji}`$, $`1\le i\le k<j\le m`$, put

```math
S=\left\{s\in(0,\infty)^m \colon s_j=\prod_{i=1}^k s_i^{a_{ji}},\ k \lt j\le m\right\}.
```

Let $`\,\mathrm{d}\mu=\varrho\,\mathrm{d} x`$ with $`\varrho`$ in rectangular $`A_\infty`$.
The following bounds are uniform in the exponents.

**(1)** For $`1<p<\infty`$ the strong norm satisfies

```math
\|M_{\mathcal R(S),\mu}\|_{L^p(\mu)\to L^p(\mu)}
\lesssim_\mu(p')^k .
```

**(2)** If $`k\ge2`$, $`m=k+2`$ and all $`a_{ji}\ge0`$, the endpoint
estimate [(1)](../SUPPORTING-STATEMENTS.md#eq-family-endpoint) holds with $`\alpha=k-\tfrac12`$.

**(3)** If $`k\ge2`$ and some $`i\le k`$ satisfies $`a_{ji}=0`$ for every $`j>k`$,
the endpoint estimate holds with $`\alpha=k-1`$.

**(4)** For integer exponents, the estimates in parts (1)–(3)
also hold in each product grid for the family $`\mathcal{D}_\Gamma`$ with

```math
\Gamma=\bigl\{v\in\mathbb{Z}^m\colon v_j=\textstyle\sum_{i=1}^k a_{ji}v_i,\
k \lt j\le m\bigr\}.
```

The strong bound in (1) is the upper bound in part (3) of [Several dependent sides](../MAIN-STATEMENTS.md#dependent-side-estimates).

[Lean statement](../lean/Zygmund/Specification/DependentSides.lean#L113) · [Proof](../lean/Zygmund/Proofs/DependentSides/MonomialBounds.lean#L283)

#### Two five-side families

Consider the endpoint estimates for

```math
(s,t,st,st^2,u)\qquad\text{and}\qquad (s,t,u,X,Y),\quad X=stu,\quad Y=st^2u^3.
```

For Lebesgue measure the first family has sharp endpoint power $`2`$. For the second, the endpoint power is at least $`2`$ and at most $`5/2`$.

[Lean statement](../lean/Zygmund/Specification/DependentSideExamples.lean#L118) · [Proof](../lean/Zygmund/Proofs/DependentSides/EndpointExamples.lean#L131)

<a id="result-free-scale-lower"></a>

<a id="lemma-lower-bound-from-the-free-sides"></a>

### Lower bound from the free sides

Let $`1\le k<m`$ and $`\sigma\colon(2^\mathbb{Z})^k\to(2^\mathbb{Z})^{m-k}`$.
Let $`\mathcal E`$ consist of all rectangles in $`\mathcal{D}`$ with side lengths
$`(s,\sigma(s))`$, $`s\in(2^\mathbb{Z})^k`$. Then for Lebesgue measure

```math
\|M_{\mathcal E}\|_{p\to p}\gtrsim(p')^k,\qquad 1 \lt p \lt \infty.
```

Consequently, if $`M_{\mathcal E}`$ satisfies a weak $`L(\log L)^\alpha`$ endpoint estimate, then $`\alpha\ge k-1`$.

Both lower bounds also hold for the family of all rectangles
with sides $`(s,\sigma(s))`$, $`s\in(2^\mathbb{Z})^k`$, for any
$`\sigma\colon(2^\mathbb{Z})^k\to(0,\infty)^{m-k}`$.

[Dyadic statement](../lean/Zygmund/Statements/SupportingEstimates.lean#L47) · [Continuous statement](../lean/Zygmund/Specification/DependentSides.lean#L154) · [Proof of both statements](../lean/Zygmund/Proofs/DependentSides/FreeSideNormLowerBounds.lean#L68)
