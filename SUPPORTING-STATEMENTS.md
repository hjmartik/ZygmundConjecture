# Supporting results

The lemmas and propositions used in the proofs are grouped by main result. They include both new results proved along the way and well-known results in harmonic analysis, such as the Córdoba–Fefferman selection lemma. We also give fuller statements where the main page presents a special case. For instance, the four-side estimate there is part of a result for any number of successively dependent sides.

We use the [setting and notation of the main theorems](MAIN-STATEMENTS.md#setting-and-notation).

For a rectangular $`A_\infty`$ density $`\varrho\in A_s`$ with $`s>1`$, a subscript $`\mu`$ on a constant allows dependence on $`m,d,s`$ and the rectangular characteristic $`[\varrho]_{A_s}`$. Under a slice hypothesis the weight dependence is through $`s`$ and the essential supremum of the complementary-slice characteristics.

- [Dyadic containment and monotone graphs](#dyadic-containment-and-monotone-graphs)
- [Endpoint, strong and sparse overlap estimates for a fixed family](#topic-fixed-family-estimates)
- [Change of measure for dyadic maximal operators](#change-of-measure-for-dyadic-maximal-operators)
- [Rey’s conjecture by martingale differences](#topic-maximal-estimates-and-slicing)
- [The dyadic Zygmund endpoint by slicing](#covering-selection-and-slicing)
- [A counting principle for geometric maximal operators](#topic-counting-principle)
- [Continuous rectangle families](#topic-continuous-models)
- [Volume-one rectangles with a lacunary ratio](#topic-lacunary-ratios)
- [Sharpness of the sparse overlap estimate](#topic-sparse-overlap-sharpness)
- [Integer powers in the strong $`L^p`$ estimate](#integer-powers)

## Dyadic containment and monotone graphs

<a id="result-signed-graph"></a>

<a id="lemma-one-monotone-relation"></a>

### One monotone relation

For $`m\ge2`$, fix a partition $`A_+\sqcup A_-=\{1,\ldots,m-1\}`$. Suppose that $`\Phi`$ is real-valued
on $`\mathbb{Z}^{m-1}`$ or $`(0,\infty)^{m-1}`$, nondecreasing in the variables of
$`A_+`$ and nonincreasing in those of $`A_-`$. For this choice of signs, set

```math
P_+(\Phi)=A_+,\qquad P_-(\Phi)=A_-\cup\{m\}.
```

Then the tuples $`(a,\Phi(a))`$ exclude the pattern $`(P_+(\Phi),P_-(\Phi))`$.
In particular, for $`\Phi\colon\mathbb{Z}^{m-1}\to\mathbb{Z}`$, the family $`\mathcal Z_\Phi`$
is weakly incomparable with these signs.

[Lean statement](lean/Zygmund/Specification/DyadicContainment.lean#L47) · [Proof](lean/Zygmund/Proofs/Geometry/MonotoneGraphs.lean#L53)

<a id="topic-fixed-family-estimates"></a>

## Endpoint, strong and sparse overlap estimates for a fixed family

Let $`\mu`$ be a locally finite Borel measure on $`\mathbb{R}^d`$ and let $`\mathcal E`$ be a family of rectangles in $`m\ge1`$ parameters. Assume that $`\mathcal E`$ is countable or consists of open rectangles.

The endpoint and strong estimates are

<a id="eq-family-endpoint"></a>

```math
\mu(\{M_{\mathcal E,\mu}f>\lambda\})
\le C\int_{\mathbb{R}^d}\frac{|f|}{\lambda}
\left[\log\!\left(e+\frac{|f|}{\lambda}\right)\right]^\alpha\,\mathrm{d}\mu,
\qquad \lambda>0, \qquad\text{(1)}
```

<a id="eq-family-strong"></a>

```math
\|M_{\mathcal E,\mu} f\|_{L^p(\mu)}
\le C(p')^\beta\|f\|_{L^p(\mu)},\qquad 1 \lt p \lt \infty . \qquad\text{(2)}
```

For every $`1/2`$-sparse $`\mathcal G\subset\mathcal E`$, we ask for the exponential overlap estimate

<a id="eq-family-overlap"></a>

```math
\int_{\mathrm{sh}(\mathcal G)}\exp\!\left(c h_{\mathcal G}^{1/\gamma}\right)
\,\mathrm{d}\mu\le C\mu(\mathrm{sh}(\mathcal G)). \qquad\text{(3)}
```

Here $`\alpha,\beta\ge0`$ and $`\gamma>0`$.
For a class of families the constants are uniform over the class.

The implications from sparse overlap to strong and endpoint estimates use the halo bound

<a id="eq-family-halo"></a>

```math
\mu(\{M_{\mathcal E,\mu}\mathbf{1}_U\ge1/2\})\le K\mu(U)
\qquad\text{for every finite union }U\text{ of members of }\mathcal E. \qquad\text{(4)}
```

<a id="result-fixed-endpoint-strong"></a>

<a id="lemma-from-the-endpoint-to-strong-lp"></a>

### From the endpoint to strong $`L^p`$

Let $`\mu`$ be a locally finite Borel measure on $`\mathbb{R}^d`$.
Suppose $`M_{\mathcal E,\mu}`$ satisfies the endpoint estimate
[(1)](#eq-family-endpoint) with power $`\alpha\ge0`$ and constant $`A`$.
Then

```math
\|M_{\mathcal E,\mu}f\|_{L^p(\mu)}
\le C_\alpha A^{1/p}(p')^{\alpha+1}\|f\|_{L^p(\mu)},\qquad
f\in L^p(\mu),\quad 1 \lt p \lt \infty.
```

[Lean statement](lean/Zygmund/Specification/FixedFamily.lean#L67) · [Proof](lean/Zygmund/Proofs/Maximal/FixedFamily.lean#L83)

<a id="result-moments-exponential"></a>

<a id="lemma-moments-and-exponential-integrability"></a>

### Moments and exponential integrability

Let $`\mu`$ be a locally finite Borel measure on $`\mathbb{R}^d`$ and let
$`\Omega\subset\mathbb{R}^d`$ be measurable with $`\mu(\Omega)<\infty`$.
Let $`H\ge0`$ be measurable on $`\Omega`$ and let $`\gamma>0`$.

**(1)** If $`\|H\|_{L^q(\Omega,\mu)}\le B q^\gamma\mu(\Omega)^{1/q}`$
for some $`B>0`$ and every $`q\ge2`$, then

```math
\int_{\Omega}\exp(cH^{1/\gamma})\,\mathrm{d}\mu\le(e+1)\mu(\Omega),
\qquad c=\tfrac12(eB)^{-1/\gamma}.
```

**(2)** If $`\int_{\Omega}\exp(cH^{1/\gamma})\,\mathrm{d}\mu\le C\mu(\Omega)`$ for some $`c,C>0`$, then

```math
\|H\|_{L^q(\Omega,\mu)}
\le \max(1,C)\left(\frac{\gamma}{ec}\right)^\gamma
q^\gamma\mu(\Omega)^{1/q},\qquad q\ge1.
```

[Lean statement](lean/Zygmund/Specification/FixedFamily.lean#L75) · [Proof](lean/Zygmund/Proofs/Maximal/FixedFamily.lean#L229)

<a id="result-fixed-strong-overlap"></a>

<a id="lemma-from-strong-lp-to-sparse-overlap"></a>

### From strong $`L^p`$ to sparse overlap

Let $`\mu`$ be a locally finite Borel measure on $`\mathbb{R}^d`$.
Suppose $`M_{\mathcal E,\mu}`$ satisfies the strong estimate
[(2)](#eq-family-strong) with power $`\beta\ge0`$ and constant $`B>0`$.
Then for every $`0<\eta\le1`$ and every $`\eta`$-sparse
$`\mathcal G\subset\mathcal E`$ we have

```math
\|\eta h_{\mathcal G}\|_{L^q(\mu)}
\le B q^\beta \mu(\mathrm{sh}(\mathcal G))^{1/q},\qquad 1\le q<\infty.
```

If $`\beta>0`$, then with $`c=\tfrac12(eB)^{-1/\beta}`$ we have

```math
\int_{\mathrm{sh}(\mathcal G)}\exp\!\left(c(\eta h_{\mathcal G})^{1/\beta}\right)\,\mathrm{d}\mu
\le (e+1)\mu(\mathrm{sh}(\mathcal G)).
```

[Lean statement](lean/Zygmund/Specification/FixedFamily.lean#L92) · [Proof](lean/Zygmund/Proofs/Maximal/FixedFamily.lean#L291)

<a id="result-fixed-selection"></a>

<a id="lemma-selection-in-a-prescribed-order"></a>

### Selection in a prescribed order

Let $`\mu`$ be a locally finite Borel measure on $`\mathbb{R}^d`$. Given $`I_1,\ldots,I_N\in\mathcal E`$,
start with $`U_0=\varnothing`$ and choose $`\mathcal G`$ successively by

```math
I_j\in\mathcal G\quad\Longleftrightarrow\quad
\mu(I_j\cap U_{j-1})\le\tfrac12\mu(I_j),
\qquad U_j=\bigcup_{\substack{i\le j\\I_i\in\mathcal G}}I_i .
```

Then $`\mathcal G`$ is $`1/2`$-sparse. For $`1\le n\le N`$ we have

```math
\bigcup_{\substack{j\le n\\\mu(I_j)>0}}I_j
\subset\{M_{\mathcal E,\mu}\mathbf{1}_{U_n}\ge1/2\}.
```

In particular, under [(4)](#eq-family-halo),
$`\mu(\bigcup_{j\le n}I_j)\le K\mu(U_n)`$.

[Lean statement](lean/Zygmund/Specification/FixedFamily.lean#L109) · [Proof](lean/Zygmund/Proofs/Maximal/FixedFamily.lean#L109)

<a id="result-fixed-finite-reduction"></a>

<a id="lemma-reduction-to-finite-families"></a>

### Reduction to finite families

Let $`\mu`$ be a locally finite Borel measure on $`\mathbb{R}^d`$, and let $`f`$ be
$`\mu`$-measurable. If $`\mathcal E`$ is a countable family of rectangles or
a family of open rectangles, there are increasing finite
$`\mathcal F_n\subset\mathcal E`$ such that
$`M_{\mathcal F_n,\mu}f\uparrow M_{\mathcal E,\mu}f`$ pointwise.
In particular, uniform endpoint and strong estimates for the finite
subfamilies pass to $`\mathcal E`$.

[Lean statement](lean/Zygmund/Specification/FixedFamily.lean#L126) · [Proof](lean/Zygmund/Proofs/Maximal/FixedFamily.lean#L95)

<a id="result-fixed-overlap-strong"></a>

<a id="proposition-from-sparse-overlap-to-strong-lp"></a>

### From sparse overlap to strong $`L^p`$

Let $`\mu`$ be a locally finite Borel measure on $`\mathbb{R}^d`$ and assume
[(4)](#eq-family-halo) for $`\mathcal E`$ with constant $`K`$. Fix $`1<p<\infty`$.
Suppose that, for some $`A>0`$, every finite $`1/2`$-sparse $`\mathcal G\subset\mathcal E`$ satisfies

```math
\|h_{\mathcal G}\|_{L^{2p'}(\mu)}\le A\mu(\mathrm{sh}(\mathcal G))^{1/(2p')} .
```

Then

```math
\|M_{\mathcal E,\mu}\|_{L^p(\mu)\to L^p(\mu)}\le 4K^{1/p}A .
```

Taking $`A=B(2p')^\gamma`$ gives the corresponding strong estimate of power $`\gamma`$.

[Lean statement](lean/Zygmund/Specification/FixedFamily.lean#L140) · [Proof](lean/Zygmund/Proofs/Maximal/FixedFamily.lean#L184)

<a id="result-selected-pairing"></a>

<a id="lemma-pairing-on-a-selected-family"></a>

### Pairing on a selected family

Let $`\mu`$ be a locally finite Borel measure on $`\mathbb{R}^d`$, and let $`\mathcal G`$
be a countable family of rectangles with $`\mu(\mathrm{sh}(\mathcal G))<\infty`$.
Suppose $`f\ge0`$, $`\lambda>0`$ and $`\langle f\rangle_I^\mu>\lambda`$
for every $`I\in\mathcal G`$, where $`\langle f\rangle_I^\mu`$ denotes the $`\mu`$-average of $`f`$ over $`I`$.
If for some $`c,C,\gamma>0`$ we have

```math
\int_{\mathrm{sh}(\mathcal G)} e^{c h_{\mathcal G}^{1/\gamma}}\,\mathrm{d}\mu
\le C\mu(\mathrm{sh}(\mathcal G)),
```

then

```math
\mu(\mathrm{sh}(\mathcal G))\lesssim_{c,C,\gamma}
\int_{\mathrm{sh}(\mathcal G)}\frac f\lambda
[\log(e+f/\lambda)]^\gamma\,\mathrm{d}\mu .
```

[Lean statement](lean/Zygmund/Specification/FixedFamily.lean#L151) · [Proof](lean/Zygmund/Proofs/Maximal/FixedFamily.lean#L191)

<a id="result-fixed-overlap-endpoint"></a>

<a id="proposition-from-sparse-overlap-to-the-endpoint"></a>

### From sparse overlap to the endpoint

Let $`\mu`$ be a locally finite Borel measure on $`\mathbb{R}^d`$ and assume
[(4)](#eq-family-halo) for $`\mathcal E`$. Suppose that for some $`\gamma>0`$ every
finite $`1/2`$-sparse $`\mathcal G\subset\mathcal E`$ satisfies [(3)](#eq-family-overlap)
with the same constants $`c,C>0`$. Then $`M_{\mathcal E,\mu}`$ satisfies
[(1)](#eq-family-endpoint) with $`\alpha=\gamma`$ and a constant depending
only on $`\gamma,c,C`$ and $`K`$.

[Lean statement](lean/Zygmund/Specification/FixedFamily.lean#L167) · [Proof](lean/Zygmund/Proofs/Maximal/FixedFamily.lean#L203)

### The optimal powers for a fixed family

Assume the halo bound [(4)](#eq-family-halo). Let $`\alpha,\beta,\gamma`$ be the infima of the admissible powers in the endpoint estimate [(1)](#eq-family-endpoint), the strong estimate [(2)](#eq-family-strong) and the sparse overlap estimate [(3)](#eq-family-overlap), respectively. Whenever these infima are finite,

```math
\alpha\le\beta=\gamma\le\alpha+1.
```

[Lean statement](lean/Zygmund/Specification/FixedFamily.lean#L175) · [Proof](lean/Zygmund/Proofs/Maximal/FixedFamily.lean#L250)

## Change of measure for dyadic maximal operators

<a id="result-weighted-maximal-transfer"></a>

<a id="proposition-change-of-measure"></a>

### Change of measure

Let $`m\ge1`$ and $`\mathcal G\subset\mathcal{D}`$. Suppose that for some $`\beta\geq0`$ and $`C_0<\infty`$ we have

```math
\|M_{\mathcal G}f\|_p\leq C_0(p')^\beta\|f\|_p,
\qquad 1 \lt p\leq2.
```

Then for every $`\,\mathrm{d}\mu=\varrho\,\mathrm{d} x`$ with $`\varrho\in A_\infty`$ we have

```math
\|M_{\mathcal G,\mu}f\|_{L^p(\mu)}
\lesssim_{\mu,C_0,\beta}(p')^\beta\|f\|_{L^p(\mu)},
\qquad 1 \lt p \lt \infty.
```

[Lean statement](lean/Zygmund/Specification/WeaklyIncomparable.lean#L22) · [Proof](lean/Zygmund/Proofs/LabelCounting/FullGridBounds.lean#L116)

<a id="result-weighted-maximal-comparison"></a>

<a id="lemma-comparison-of-weighted-and-lebesgue-maximal-operators"></a>

### Comparison of weighted and Lebesgue maximal operators

Let $`\mathcal G\subset\mathcal{D}`$ in $`m\ge1`$ parameters, and let
$`\,\mathrm{d}\mu=\varrho\,\mathrm{d} x`$ with $`\varrho\in A_\infty`$.
Then

```math
\|M_{\mathcal G,\mu}f\|_{L^p(\mu)}
\lesssim_\mu\|\varrho^{-1}M_{\mathcal G}(\varrho f)\|_{L^p(\mu)},
\qquad 1 \lt p \lt \infty.
```

[Lean statement](lean/Zygmund/Specification/WeightedComparison.lean#L16) · [Proof](lean/Zygmund/Proofs/Maximal/MeasureComparison.lean#L27)

<a id="topic-maximal-estimates-and-slicing"></a>
<a id="maximal-estimates-and-sparse-overlap"></a>
<a id="result-maximal"></a>
<a id="theorem-maximal-estimate"></a>
<a id="result-weighted-maximal"></a>
<a id="corollary-uniform-weighted-bounds-from-the-lebesgue-maximal-estimate"></a>
<a id="result-overlap"></a>
<a id="theorem-sparse-overlap"></a>
<a id="square-function-estimates"></a>
<a id="averages-and-martingale-differences"></a>
<a id="result-square"></a>
<a id="maximalsquare-function-estimate"></a>
<a id="maximal-square-function-estimate"></a>
<a id="lemma-product-maximal-square-function-estimate"></a>
<a id="result-scalar-estimate"></a>
<a id="scalar-estimate"></a>
<a id="lemma-a-scalar-estimate"></a>
<a id="result-weighted-square"></a>
<a id="one-coordinate-weighted-square-function-estimate"></a>
<a id="lemma-a-weighted-square-function-estimate"></a>
<a id="result-product-square"></a>
<a id="product-weighted-square-function-estimate"></a>
<a id="corollary-a-product-square-function-estimate"></a>
<a id="cross-coordinate-averaging-and-the-projection"></a>
<a id="projection-identities-and-estimates"></a>
<a id="finite-dyadic-setting"></a>
<a id="result-projection"></a>
<a id="the-projection"></a>
<a id="definition-the-martingale-projection"></a>
<a id="result-lower-coordinate-averages"></a>
<a id="averages-in-fewer-coordinates"></a>
<a id="lemma-formula-in-fewer-coordinates"></a>
<a id="cross-coordinate-averages"></a>
<a id="result-cross"></a>
<a id="differences-of-the-projected-function"></a>
<a id="lemma-differences-of-the-projected-function"></a>
<a id="result-averaging-rectangles"></a>
<a id="averaging-rectangles"></a>
<a id="definition-averaging-rectangles"></a>
<a id="result-averaging-rectangle-containment"></a>
<a id="lemma-containment-of-averaging-rectangles"></a>
<a id="result-averaging-geometry"></a>
<a id="unchanged-projection-and-weak-incomparability"></a>
<a id="lemma-geometry-of-the-enlarged-family"></a>
<a id="result-representation"></a>
<a id="representation-of-the-averages"></a>
<a id="lemma-formula-in-fewer-coordinates-on-the-enlarged-family"></a>
<a id="estimates-for-the-projected-function"></a>
<a id="square-functions-of-the-projection"></a>
<a id="result-maximal-to-square"></a>
<a id="reduction-to-square-functions"></a>
<a id="lemma-reduction-to-square-functions"></a>
<a id="result-projected-square"></a>
<a id="square-function-estimate-for-the-projected-function"></a>
<a id="lemma-a-square-function-estimate-for-the-projected-function"></a>
<a id="result-projected-maximal"></a>
<a id="lemma-maximal-estimate-for-the-projected-function"></a>
<a id="result-preserved-averages"></a>
<a id="preserved-averages"></a>
<a id="lemma-preserved-averages"></a>
<a id="result-represented-bound"></a>
<a id="corollary-finite-maximal-estimate"></a>

## Rey’s conjecture by martingale differences

The [main theorem](MAIN-STATEMENTS.md#rey-maximal-sparse-overlap) gives the weighted maximal and sparse overlap estimates for weakly incomparable families. The [lemmas for the martingale proof](supporting/MARTINGALE.md) cover square-function estimates and the martingale projection that preserves averages over the rectangles.

<a id="result-rounded-endpoint"></a>
<a id="endpoint-overlap-and-sharpness-results"></a>
<a id="endpoint-estimate-for-the-rounded-dyadic-families"></a>
<a id="rounded-dyadic-endpoint-estimate"></a>
<a id="result-dyadic-zygmund"></a>
<a id="dyadic-zygmund-conjecture"></a>
<a id="theorem-the-weighted-dyadic-zygmund-endpoint"></a>
<a id="corollary-dyadic-zygmund-estimate-by-slicing"></a>
<a id="the-dyadic-zygmund-estimate-by-slicing"></a>

<a id="covering-selection-and-slicing"></a>

## The dyadic Zygmund endpoint by slicing

Write $`t=x_j`$ and let $`x'`$ denote the complementary coordinates. For
$`\,\mathrm{d}\mu=\varrho\,\mathrm{d} x`$ with $`\varrho>0`$ locally integrable, put
$`\,\mathrm{d}\mu_t(x')=\varrho(x',t)\,\mathrm{d} x'`$. For some $`s>1`$, assume that the rectangular $`A_s`$ characteristics of the complementary slices are essentially bounded:

<a id="eq-slice-weight"></a>

```math
A=\mathop{\mathrm{ess\,sup}}_{t\in\mathbb R^{d_j}}
[\varrho(\cdot,t)]_{A_s(\mathbb R^{d-d_j})}<\infty. \qquad\text{(5)}
```

Write $`\mathcal{D}'=\mathcal{D}^1\times\cdots\times\mathcal{D}^{m-1}`$ and, for $`I\in\mathcal{D}`$,
let $`I'=I^1\times\cdots\times I^{m-1}\in\mathcal{D}'`$.
For $`\mathcal F\subset\mathcal{D}`$ and $`t\in\mathbb{R}^{d_m}`$, define

```math
\mathcal F_t=\{I' \colon I\in\mathcal F,\ t\in I^m\}\subset\mathcal{D}'.
```

<a id="result-selection"></a>
<a id="córdoba–fefferman-selection"></a>
<a id="córdobafefferman-selection"></a>
<a id="córdoba-fefferman-selection"></a>
<a id="half-sparsity-of-slices"></a>

<a id="lemma-córdobafefferman-selection"></a>

### Córdoba–Fefferman selection lemma

Let $`m\ge2`$ and let $`\mathcal F\subset\mathcal{D}`$ be finite. There is an incomparable
$`1/2`$-sparse $`\mathcal G\subset\mathcal F`$ such that for each
$`t\in\mathbb{R}^{d_m}`$, $`\mathcal G_t`$ is $`1/2`$-sparse and

```math
\mathrm{sh}(\mathcal F_t)\subset
\{M_{\mathcal{D}'}\mathbf{1}_{\mathrm{sh}(\mathcal G_t)}\ge\tfrac12\}.
```

[Lean statement](lean/Zygmund/Specification/Slicing.lean#L51) · [Proof](lean/Zygmund/Proofs/Maximal/SliceEndpoints.lean#L38)

<a id="result-selected-slice-endpoint"></a>

<a id="lemma-endpoint-from-overlap-on-the-selected-slices"></a>

### Endpoint from overlap on the selected slices

Let $`m\ge2`$, $`\mathcal E\subset\mathcal{D}`$, and suppose that $`\,\mathrm{d}\mu=\varrho\,\mathrm{d} x`$
satisfies [(5)](#eq-slice-weight) with $`j=m`$. For each finite
$`\mathcal F\subset\mathcal E`$, take the selection $`\mathcal G`$ given by
the [ordered selection algorithm](#result-selection). For almost every $`t`$, its slice $`\mathcal G_t`$
is $`\eta`$-sparse for $`\mu_t`$, where $`\eta=2^{-s}A^{-1}`$.

Suppose that for some $`B>0`$ and $`\beta\ge0`$, every such selection satisfies

```math
\|h_{\mathcal G_t}\|_{L^q(\mu_t)}
\le Bq^\beta\mu_t(\mathrm{sh}(\mathcal G_t))^{1/q},
\qquad 2\le q<\infty,
```

for almost every $`t`$. Then $`M_{\mathcal E,\mu}`$ satisfies
[(1)](#eq-family-endpoint) with $`\alpha=\beta`$ and constant depending
only on $`m,d,s,B,\beta`$ and the essential supremum in [(5)](#eq-slice-weight).

[Lean statement](lean/Zygmund/Specification/Slicing.lean#L87) · [Proof](lean/Zygmund/Proofs/Maximal/OrderedSliceSelection.lean#L340)

<a id="result-rounded-slices"></a>

<a id="lemma-weak-incomparability-of-slices"></a>

### Weak incomparability of slices

Let $`m\ge2`$ and suppose $`\mathcal E\subset\mathcal{D}`$ is weakly incomparable with signs
$`(\{1,\ldots,m-1\},\{m\})`$. Let $`\mathcal G\subset\mathcal E`$ be incomparable. For every $`t\in\mathbb{R}^{d_m}`$ the slice $`\mathcal G_t`$
is weakly incomparable.

[Lean statement](lean/Zygmund/Specification/Slicing.lean#L101) · [Proof](lean/Zygmund/Proofs/Maximal/SliceEndpoints.lean#L47)

<a id="result-phi-sparse"></a>
<a id="sparse-overlap-with-a-monotone-zygmund-scale-relation"></a>
<a id="sparse-φ-zygmund-overlap-estimate"></a>

<a id="corollary-sparse-overlap-under-the-slice-condition"></a>

### Sparse overlap under the slice condition

Let $`m\ge3`$ and suppose $`\mathcal E\subset\mathcal D`$ is weakly incomparable with signs $`(P_+,P_-)`$, where $`P_+=\{j\}`$ or $`P_-=\{j\}`$. Assume [(5)](#eq-slice-weight) on the slices $`x_j=t`$ and let $`\mathcal G\subset\mathcal E`$ be
$`\eta`$-sparse with respect to $`\mu`$, $`0<\eta\le1`$. Then

```math
\int_{\mathrm{sh}(\mathcal G)}
\exp\!\left(c(\eta h_{\mathcal G})^{1/(m-1)}\right)\,\mathrm{d}\mu
\leq C\mu(\mathrm{sh}(\mathcal G)),
```

where $`c,C>0`$ depend only on $`m,d,s`$ and the essential supremum in [(5)](#eq-slice-weight).

[Lean statement](lean/Zygmund/Specification/Slicing.lean#L129) · [Proof](lean/Zygmund/Proofs/Maximal/SliceEndpoints.lean#L109)

<a id="result-independent-factor"></a>

### Adjoining an independent side

Let $`m\ge2`$, $`\mathcal E'\subset\mathcal{D}^1\times\cdots\times\mathcal{D}^{m-1}`$ and
$`\beta\ge0`$. Suppose that for some $`B<\infty`$ the Lebesgue maximal operator satisfies

```math
\|M_{\mathcal E'}\|_{L^p\to L^p}\le B(p')^\beta,\qquad 1 \lt p\le2 .
```

Then for every $`\,\mathrm{d}\mu=\varrho\,\mathrm{d} x`$ satisfying [(5)](#eq-slice-weight)
with $`j=m`$, every $`f\in L^1_{\mathrm{loc}}(\mu)`$ and every $`\lambda>0`$ we have

```math
\mu(\{M_{\mathcal E'\times\mathcal{D}^m,\,\mu}f>\lambda\})
\le C\int_{\mathbb{R}^d}\frac{|f|}{\lambda}
\left[\log\!\left(e+\frac{|f|}{\lambda}\right)\right]^\beta\,\mathrm{d}\mu,
```

where $`C`$ depends only on $`m,d,s,B,\beta`$ and the essential supremum in [(5)](#eq-slice-weight).

[Lean statement](lean/Zygmund/Specification/Slicing.lean#L139) · [Proof](lean/Zygmund/Proofs/Maximal/SliceEndpoints.lean#L144)

<a id="topic-counting-principle"></a>
<a id="result-label-counts"></a>
<a id="theorem-a-counting-principle-for-geometric-maximal-operators"></a>
<a id="result-basic-label-counts"></a>
<a id="lemma-comparison-and-projection-of-label-counts"></a>
<a id="result-uniform-exclusion-counts"></a>
<a id="lemma-uniform-counts-under-pattern-exclusions"></a>
<a id="result-label-growth"></a>
<a id="corollary-power-and-logarithmic-bounds-for-the-counts"></a>
<a id="result-label-local-width"></a>
<a id="lemma-local-overlap-under-small-mutual-overlap"></a>
<a id="result-label-tail"></a>
<a id="lemma-from-local-overlap-to-lq"></a>
<a id="result-label-local-sparse"></a>
<a id="lemma-local-overlap-for-sparse-families"></a>
<a id="result-density-stops"></a>
<a id="lemma-overlap-of-stopping-cubes"></a>
<a id="result-density-shadow"></a>
<a id="lemma-fibre-densities-on-a-rectangular-shadow"></a>
<a id="power-and-logarithmic-bounds-for-the-counts"></a>
<a id="lemmas-in-the-counting-proof"></a>
<a id="topic-containment-patterns"></a>
<a id="result-dyadic-classes"></a>
<a id="result-weak-label-count"></a>
<a id="lemma-weak-incomparability-with-signs"></a>
<a id="result-signed-count"></a>
<a id="lemma-weak-incomparability-with-mixed-signs"></a>
<a id="result-counting-weak-maximal"></a>
<a id="corollary-maximal-estimate-for-all-signs"></a>
<a id="result-signed-dyadic"></a>
<a id="proposition-dyadic-endpoint-under-weak-incomparability-with-mixed-signs"></a>
<a id="result-dyadic-zygmund-counting"></a>
<a id="corollary-dyadic-zygmund-estimate-by-counting"></a>
<a id="result-signed-all-minus"></a>
<a id="proposition-volume-one-rectangles"></a>
<a id="sharpness-for-a-fixed-choice-of-signs"></a>
<a id="result-signed-overlap"></a>
<a id="corollary-sparse-overlap-for-mixed-signs"></a>
<a id="topic-soria-families"></a>
<a id="result-label-projections"></a>
<a id="lemma-exclusions-on-every-set-of-k1-coordinates"></a>
<a id="result-soria-count"></a>
<a id="lemma-incomparable-vectors-with-two-distinguished-coordinates"></a>
<a id="result-projection-strong"></a>
<a id="corollary-lp-bound-from-exclusions-on-every-set-of-k1-coordinates"></a>
<a id="result-dyadic-soria"></a>
<a id="corollary-endpoint-with-two-distinguished-coordinates"></a>
<a id="result-common-pattern"></a>
<a id="corollary-a-common-excluded-pattern"></a>
<a id="result-coupled-graph"></a>
<a id="lemma-a-common-exclusion-from-successive-monotone-dependence"></a>
<a id="example-the-dyadic-soria-family-with-sides-ststst2"></a>
<a id="result-ordered-coordinate-pair"></a>
<a id="remark-two-coordinates-ordered-together"></a>
<a id="result-monomial-exclusions"></a>
<a id="lemma-exclusions-for-monomial-sides"></a>
<a id="result-soria-count-lower"></a>
<a id="lemma-sharpness-of-the-incomparable-count-for-ststst2"></a>
<a id="counting-under-signed-containment-exclusions"></a>
<a id="dyadic-soria-and-related-families"></a>

## A counting principle for geometric maximal operators

The [counting principle](MAIN-STATEMENTS.md#maximal-counting-principle) gives the endpoint estimate in terms of the number of incomparable labels and the strong estimate in terms of the number of distinct labels. The [counting guide](supporting/COUNTING.md) gives the local overlap lemmas used in the proof and the corollary for power and logarithmic growth. It also gives the label counts for families weakly incomparable with signs, the dyadic Soria family and related families with dependent sides.

<a id="topic-continuous-models"></a>
<a id="result-prescribed-cover"></a>
<a id="prescribed-scale-covering"></a>
<a id="lemma-dyadic-covering-at-a-prescribed-scale"></a>
<a id="rounded-families-and-slices"></a>
<a id="result-rounding-exclusions"></a>
<a id="lemma-rounding-preserves-exclusions"></a>
<a id="result-continuous-comparison"></a>
<a id="proposition-transfer-of-dyadic-maximal-estimates"></a>
<a id="result-continuous-zygmund"></a>
<a id="theorem-maximal-estimates-for-separately-monotone-maps"></a>
<a id="result-continuous-slicing"></a>
<a id="corollary-the-endpoint-under-the-slice-weight-hypothesis"></a>
<a id="result-continuous-projection-strong"></a>
<a id="corollary-lp-bound-from-exclusions-on-every-set-of-k1-coordinates-1"></a>
<a id="result-continuous-two-coordinates"></a>
<a id="corollary-endpoint-with-two-distinguished-side-lengths"></a>
<a id="result-continuous-independent-factor"></a>
<a id="corollary-adjoining-an-independent-side"></a>
<a id="result-soria-independent"></a>
<a id="corollary-k-free-sides-and-successive-monotone-dependence"></a>
<a id="result-monomial-strong"></a>
<a id="corollary-monomial-families-with-k-free-sides"></a>
<a id="two-five-side-families"></a>
<a id="result-free-scale-lower"></a>
<a id="lemma-lower-bound-from-the-free-sides"></a>
<a id="transfer-to-continuous-families-and-lower-bounds-from-free-sides"></a>

## Continuous rectangle families

The [dyadic reduction](supporting/CONTINUOUS.md) transfers endpoint and strong $`L^p`$ estimates to continuous rectangle families when the measure is doubling on those rectangles. The same guide gives the full statements for successive monotone dependence and monomial sides, and the lower bounds from the free sides for Lebesgue measure.

<a id="topic-lacunary-ratios"></a>

## Volume-one rectangles with a lacunary ratio

The logarithms of the side lengths $`(rs,s/r,s^{-2})`$ are
$`(z+\delta,z-\delta,-2z)`$, where $`z=\log_2 s`$ and $`\delta=\log_2 r`$.
For fixed $`\delta`$ these triples trace a line in the plane $`x_1+x_2+x_3=0`$.
We count the cells of an incomparable collection that meet the union of
these lines over $`\delta\in2^\mathbb{Z}`$.

<a id="result-iterated-log-count"></a>

<a id="lemma-incomparable-cells-for-a-lacunary-log-ratio"></a>

### Incomparable cells for a lacunary log-ratio

Let $`T\ge0`$ be an integer. For $`i=1,2,3`$, let

```math
\mathbb{R}=\bigsqcup_{j=0}^{T}I^i_j,\qquad
\sup I^i_j\le\inf I^i_{j+1}\quad(0\le j \lt T)
```

be a partition into intervals. Put

```math
\begin{aligned}
B_u & =I^1_{u_1}\times I^2_{u_2}\times I^3_{u_3},
\qquad u\in\{0,\ldots,T\}^3, \\
\Gamma & =\{(z+\delta,z-\delta,-2z)\colon z\in\mathbb{R},\ \delta\in2^\mathbb{Z}\}.
\end{aligned}
```

Then for every incomparable $`\mathcal A\subset\{0,\ldots,T\}^3`$ we have

```math
\#\{u\in\mathcal A\colon B_u\cap\Gamma\ne\varnothing\}
\lesssim(1+T)\log(e+T).
```

[Lean statement](lean/Zygmund/Specification/Lacunary.lean#L47) · [Proof](lean/Zygmund/Proofs/Lacunary/PaddedCellCounts.lean#L15)

<a id="result-iterated-log"></a>
<a id="theorem-sharp-endpoint-for-a-lacunary-ratio"></a>

The resulting maximal estimate and its sharpness are stated in [A sharp iterated logarithm](MAIN-STATEMENTS.md#lacunary-iterated-logarithm).

<a id="topic-sparse-overlap-sharpness"></a>

## Sharpness of the sparse overlap estimate

For Lebesgue measure, Rey's simplex example shows that the power $`1/(m-1)`$ is sharp for sparse incomparable families. For $`m\ge3`$ it is sharp even for such families contained in $`\mathcal Z_\Phi`$ with $`\Phi(k)=k_1+\cdots+k_{m-1}`$.

<a id="result-phi-sparse-sharpness"></a>
<a id="sharpness-for-sparse-incomparable-zygmund-families"></a>
<a id="sharpness-for-the-classical-dyadic-zygmund-family"></a>

<a id="theorem-sharpness-under-incomparability"></a>

### Sharpness under incomparability

Let $`m\geq3`$, $`0<\eta<1`$, and set

```math
\Phi(k_1,\ldots,k_{m-1})=k_1+\cdots+k_{m-1}.
```

There are finite incomparable $`\eta`$-sparse families
$`\mathcal G_N\subset\mathcal Z_\Phi`$, $`N\geq2`$, with
$`|\mathrm{sh}(\mathcal G_N)|=1`$, such that

```math
\lim_{N\to\infty}
\int_{\mathrm{sh}(\mathcal G_N)}
\exp(c h_{\mathcal G_N}^{\xi})\,\mathrm{d} x
=\infty
\qquad\text{for every }c>0,\quad\xi>\frac1{m-1}.
```

The same sequence works for every such $`c`$ and $`\xi`$.

[Lean statement](lean/Zygmund/Specification/WeaklyIncomparable.lean#L49) · [Proof](lean/Zygmund/Proofs/Maximal/AdditiveGraphSharpness.lean#L13)

<a id="integer-powers"></a>

## Integer powers in the strong $`L^p`$ estimate

**Additional result.** The paper mentions the integer power of the strong norm after the theorem on [several dependent sides](MAIN-STATEMENTS.md#dependent-side-estimates). The general statement and its proof are included here.

For Lebesgue measure and every nonempty translation-invariant family $`\mathcal E`$ of axis-parallel rectangles in $`\mathbb R^m`$, there is an integer $`0\le k\le m`$ for which

```math
\|M_{\mathcal E}\|_{L^p\to L^p}\sim_{\mathcal E}(p')^k,\qquad 1 \lt p \lt \infty.
```

The integer is determined by the side lengths. The constants in the comparison may depend on the family.

[Lean statement](lean/Zygmund/Statements/StrongGrowth.lean#L21) · [Proof](lean/Zygmund/Proofs/IntegerPowers.lean#L41)

Write $`[q]=\{0,\ldots,q-1\}`$. Let $`V\subset\mathbb{Z}^m`$ and fix a nonempty set
$`A\subset\{1,\ldots,m\}`$ of coordinates. For nondecreasing coordinate
labels $`\lambda_i\colon\mathbb{Z}\to[q]`$, $`i\in A`$, write

```math
\lambda_A(V)=\{(\lambda_i(v_i))_{i\in A}\colon v\in V\}.
```

When $`A`$ consists of all $`m`$ coordinates, we write $`\lambda(V)`$.
For infinite $`\Gamma\subset\mathbb{Z}^m`$, let $`k(\Gamma)`$ be the largest $`\#A`$
such that for every $`q\ge2`$ there are nondecreasing coordinate labels with

```math
\lambda_A(\Gamma)=[q]^A.
```

For finite $`\Gamma`$ put $`k(\Gamma)=0`$.


<a id="lemma-counting-points-when-a-label-vector-is-missing"></a>

### Counting points when a label vector is missing

Let $`n\ge1`$, $`q\ge2`$ and $`0\le k<m`$ be integers, and let $`V\subset[n]^m`$.
Suppose that for each set $`A`$ of $`k+1`$ coordinates and every choice of
nondecreasing labels $`\lambda_i\colon\mathbb{Z}\to[q]`$, $`i\in A`$, we have

```math
\lambda_A(V)\ne[q]^A.
```

Then $`\#V\lesssim_{m,q}n^k`$.

[Lean statement](lean/Zygmund/Statements/IntegerPowers.lean#L34) · [Proof](lean/Zygmund/Proofs/IntegerPowers/FiniteBlockBounds.lean#L128)

<a id="theorem-the-strong-power-of-a-family-of-side-lengths"></a>

### The strong power of a family of side lengths

Let $`m\ge1`$, $`T\ge0`$ and $`1<p<\infty`$.
For $`\varnothing\ne\Gamma\subset\mathbb{Z}^m`$, in every product dyadic grid we have

```math
N_{\mathcal{D}_\Gamma}(T)\sim_\Gamma(1+T)^{k(\Gamma)},\qquad
\|M_{\mathcal{D}_\Gamma}\|_{L^p\to L^p}\sim_\Gamma(p')^{k(\Gamma)}.
```

For $`\varnothing\ne S\subset(0,\infty)^m`$ and
$`\Gamma=\{(\lceil\log_2 s_i\rceil)_{i=1}^m\colon s\in S\}`$ we have

```math
\|M_{\mathcal R(S)}\|_{L^p\to L^p}\sim_\Gamma(p')^{k(\Gamma)}.
```

[Lean statement](lean/Zygmund/Statements/IntegerPowers.lean#L45) · [Proof](lean/Zygmund/Proofs/IntegerPowers.lean#L34)
