<a id="the-proof-of-the-counting-principle"></a>

# Label counts and overlap estimates

The endpoint estimate uses the number $`W_{\mathcal E}(T)`$ of incomparable label vectors. The strong estimate uses the number $`N_{\mathcal E}(T)`$ of distinct vectors. The local estimates below relate the two counts to overlap on rectangles where a set has large density.

[Counting principle and applications](../SUPPORTING-STATEMENTS.md#topic-counting-principle) · [Definition of the counts](../MAIN-STATEMENTS.md#maximal-counting-principle)

- [Comparing the counts](#comparing-the-counts)
- [Power and logarithmic bounds for the counts](#power-and-logarithmic-bounds-for-the-counts)
- [Counting under signed containment exclusions](#counting-under-signed-containment-exclusions)
- [Local overlap and stopping cubes](#local-overlap-and-stopping-cubes)
- [The lower bound for Lebesgue measure](#the-lower-bound-for-lebesgue-measure)
- [Sparse overlap for mixed signs](#sparse-overlap-for-mixed-signs)
- [Dyadic label counts for Soria and related families](#dyadic-label-counts-for-soria-and-related-families)

For the lacunary ratio family, see the [count of incomparable cells in logarithmic coordinates](../SUPPORTING-STATEMENTS.md#result-iterated-log-count).

## Comparing the counts

<a id="result-basic-label-counts"></a>

<a id="lemma-comparison-and-projection-of-label-counts"></a>

### Comparison and projection of label counts

Let $`m\ge2`$ and $`\mathcal E\subset\mathcal{D}`$. For every integer $`T\ge0`$ we have

```math
W_{\mathcal E}(T)\le N_{\mathcal E}(T)\le(mT+1)W_{\mathcal E}(T),
\qquad W_{\mathcal E}(T)\le(T+1)^{m-1}.
```

For $`0\le T\le L`$, the two counts satisfy

```math
N_{\mathcal E}(L)\lesssim\left(\frac{1+L}{1+T}\right)^m N_{\mathcal E}(T),
\qquad
W_{\mathcal E}(L)\lesssim\left(\frac{1+L}{1+T}\right)^m W_{\mathcal E}(T).
```

If $`\mathcal E'\subset\mathcal{D}^1\times\cdots\times\mathcal{D}^{m-1}`$, then

```math
W_{\mathcal E'\times\mathcal{D}^m}(T)\le N_{\mathcal E'}(T).
```

[LabelCountComparison](../lean/Zygmund/Specification/Counting.lean#L47) · [Proof](../lean/Zygmund/Proofs/SupportingCounts.lean#L33) · [LabelCountRescaling](../lean/Zygmund/Specification/Counting.lean#L56) · [Proof](../lean/Zygmund/Proofs/LabelCounting/BudgetRescaling.lean#L17) · [IndependentSideWidthCount](../lean/Zygmund/Specification/Counting.lean#L66) · [Proof](../lean/Zygmund/Proofs/LabelCounting/FullGridBounds.lean#L26)

<a id="result-uniform-exclusion-counts"></a>

<a id="lemma-uniform-counts-under-pattern-exclusions"></a>

### Uniform counts under pattern exclusions

Fix a product dyadic grid $`\mathcal{D}`$, an integer $`T\ge0`$ and a list of
excluded patterns. Among all families $`\mathcal E\subset\mathcal{D}`$ satisfying
these exclusions, the maximum of $`N_{\mathcal E}(T)`$ is the largest
size of a set $`V\subset\{0,\ldots,T\}^m`$ satisfying the same exclusions.
The maximum of $`W_{\mathcal E}(T)`$ is the largest size of such an
incomparable set.

[Lean statement](../lean/Zygmund/Statements/Counting.lean#L21) · [Proof](../lean/Zygmund/Proofs/ExclusionCounts.lean#L109)

<a id="result-label-growth"></a>

<a id="corollary-power-and-logarithmic-bounds-for-the-counts"></a>

## Power and logarithmic bounds for the counts

Under the hypotheses of the counting principle in $`m\ge2`$ parameters, let $`B>0`$ and
$`\alpha,\beta,\theta\ge0`$.

**(1)** If $`W_{\mathcal E}(T)\le B(1+T)^\alpha[\log(e+T)]^\theta`$ for all $`T\ge0`$,
then for every $`f\in L^1_{\mathrm{loc}}(\mu)`$ and $`\lambda>0`$ we have

```math
\mu(\{M_{\mathcal E,\mu}f>\lambda\})
\lesssim_{\mu,\alpha,\theta} B\int_{\mathbb{R}^d}
\frac{|f|}{\lambda}
\left[\log\!\left(e+\frac{|f|}{\lambda}\right)\right]^\alpha
\left[\log\log\!\left(e^e+\frac{|f|}{\lambda}\right)\right]^\theta\,\mathrm{d}\mu .
```

**(2)** If $`N_{\mathcal E}(T)\le B(1+T)^\beta`$ for all $`T\ge0`$,
then for $`1<p<\infty`$ we have

```math
\|M_{\mathcal E,\mu}\|_{L^p(\mu)\to L^p(\mu)}
\lesssim_{\mu,\beta} B(p')^\beta .
```

[Lean statement](../lean/Zygmund/Statements/Counting.lean#L37) · [Proof](../lean/Zygmund/Proofs/MainBounds.lean#L136)

## Counting under signed containment exclusions

<a id="result-weak-label-count"></a>

<a id="lemma-weak-incomparability-with-signs"></a>

### Weak incomparability with signs

Let $`m\ge2`$ and suppose $`\mathcal E\subset\mathcal{D}`$ is weakly incomparable
with signs $`(P_+,P_-)`$. Then

```math
N_{\mathcal E}(T)\le (T+1)^m-T^m\qquad(T=0,1,\ldots).
```

[Lean statement](../lean/Zygmund/Specification/SignedDyadic.lean#L20) · [Proof](../lean/Zygmund/Proofs/Geometry/SignedEstimates.lean#L25)

<a id="result-signed-count"></a>

<a id="lemma-weak-incomparability-with-mixed-signs"></a>

### Weak incomparability with mixed signs

Let $`m\ge2`$ and suppose $`\mathcal E\subset\mathcal{D}`$ is weakly incomparable
with mixed signs $`(P_+,P_-)`$. Then $`W_{\mathcal E}(T)\le(2T+1)^{m-2}`$ for every integer $`T\ge0`$.

[Lean statement](../lean/Zygmund/Specification/SignedDyadic.lean#L27) · [Proof](../lean/Zygmund/Proofs/Geometry/SignedEstimates.lean#L49)

<a id="result-counting-weak-maximal"></a>
<a id="result-signed-dyadic"></a>
<a id="result-dyadic-zygmund-counting"></a>
<a id="corollary-maximal-estimate-for-all-signs"></a>
<a id="proposition-dyadic-endpoint-under-weak-incomparability-with-mixed-signs"></a>
<a id="corollary-dyadic-zygmund-estimate-by-counting"></a>

The resulting upper bounds are stated in [Dyadic maximal estimates under weak incomparability with signs](../MAIN-STATEMENTS.md#signed-dyadic-maximal-estimates).

<a id="result-signed-all-minus"></a>

<a id="proposition-volume-one-rectangles"></a>

### Volume-one rectangles

In the standard dyadic grid in $`m\ge2`$ parameters, the family $`\mathcal V=\{I\in\mathcal{D} \colon |I|=1\}`$
is incomparable, realizes every mixed pattern and satisfies $`\mathcal V\subset\mathcal Z_\Phi`$ for

```math
\Phi(k_1,\ldots,k_{m-1})
=\left\lfloor-\frac1{d_m}\sum_{i \lt m}d_i k_i\right\rfloor .
```

If $`M_{\mathcal V}`$ satisfies the Lebesgue
[endpoint estimate (1)](../SUPPORTING-STATEMENTS.md#eq-family-endpoint) with power $`\alpha`$, then $`\alpha\ge m-1`$.
The same lower bound holds for $`\mathcal R_\phi`$ with
$`\phi(s)=(\prod_{i<m}s_i^{d_i})^{-1/d_m}`$.

[Lean statement](../lean/Zygmund/Specification/SignedDyadic.lean#L68) · [Proof](../lean/Zygmund/Proofs/Geometry/SignedEstimates.lean#L126)

### Sharpness for a fixed choice of signs

Let $`m\ge3`$, fix the signs $`(P_+,P_-)`$, and take $`\mu`$ to be Lebesgue measure. A [strong dyadic maximal estimate](../MAIN-STATEMENTS.md#signed-dyadic-maximal-estimates) of order $`(p')^\beta`$ that holds uniformly over all dyadic families weakly incomparable with these signs requires $`\beta\ge m-1`$. If the signs are mixed, a uniform weak $`L(\log L)^\alpha`$ endpoint estimate requires $`\alpha\ge m-2`$.

[Lean statement](../lean/Zygmund/Specification/SignedDyadic.lean#L86) · [Proof](../lean/Zygmund/Proofs/DependentSides/FreeSideLowerBounds.lean#L119)

## Local overlap and stopping cubes

For a measurable set $`E`$ and $`K\ge0`$, keep the rectangles on which $`E`$ has $`\mu`$-density at least $`2^{-K}`$, writing $`\mathcal G_K(E)=\{I\in\mathcal G\colon\mu(E\cap I)\ge2^{-K}\mu(I)\}`$. The small mutual overlap condition is

<a id="eq-small-mutual-overlap"></a>

```math
|I\cap\mathrm{sh}(\mathcal G\setminus\{I\})|\le\rho_\mu|I|
\qquad(I\in\mathcal G). \qquad\text{(1)}
```

<a id="result-label-local-width"></a>

<a id="lemma-local-overlap-under-small-mutual-overlap"></a>

### Local overlap under small mutual overlap

Let $`\,\mathrm{d}\mu=\varrho\,\mathrm{d} x`$ with $`\varrho\in A_\infty`$.
There exists $`0<\rho_\mu<1/2`$ such that if a finite
$`\mathcal G\subset\mathcal E\subset\mathcal{D}`$ satisfies [(1)](#eq-small-mutual-overlap),
then for every measurable $`E`$ of finite $`\mu`$-measure and every $`K\ge0`$ we have

```math
\sum_{I\in\mathcal G_K(E)}\mu(E\cap I)
\lesssim_\mu W_{\mathcal E}(C_m(K+1))\,\mu(E).
```

The constant $`C_m`$ depends only on $`m`$.

[Lean statement](../lean/Zygmund/Specification/CountingOverlap.lean#L66) · [Proof](../lean/Zygmund/Proofs/LabelCounting/LocalOverlap.lean#L26)

<a id="result-label-tail"></a>

<a id="lemma-from-local-overlap-to-lq"></a>

### From local overlap to $`L^q`$

Let $`\mu`$ be a locally finite Borel measure on $`\mathbb{R}^d`$.
Suppose $`\mathcal G\subset\mathcal{D}`$ is $`\eta`$-sparse with respect to $`\mu`$, where $`0<\eta\le1`$. Suppose that
for every $`K\ge0`$ and every measurable $`E`$ of finite $`\mu`$-measure we have

```math
\sum_{I\in\mathcal G_K(E)}\mu(E\cap I)\le A(K)\mu(E),
```

where $`A\ge1`$ is nondecreasing. Then for $`1\le q<\infty`$ we have

```math
\|h_{\mathcal G}\|_{L^q(\mu)}
\lesssim \eta^{-1/q}\mu(\mathrm{sh}(\mathcal G))^{1/q}\sum_{j\ge1}2^{-j}A(jq).
```

[Lean statement](../lean/Zygmund/Specification/CountingOverlap.lean#L83) · [Proof](../lean/Zygmund/Proofs/LabelCounting/DensityLevels.lean#L108)

<a id="result-label-local-sparse"></a>

<a id="lemma-local-overlap-for-sparse-families"></a>

### Local overlap for sparse families

Let $`\,\mathrm{d}\mu=\varrho\,\mathrm{d} x`$ with $`\varrho\in A_\infty`$.
If a finite $`\mathcal G\subset\mathcal E\subset\mathcal{D}`$ is $`1/2`$-sparse
with respect to $`\mu`$, then for every measurable $`E`$ of finite
$`\mu`$-measure and every $`K\ge0`$ we have

```math
\sum_{I\in\mathcal G_K(E)}\mu(E\cap I)
\lesssim_\mu N_{\mathcal E}(C_m(K+1))\,\mu(E).
```

The constant $`C_m`$ depends only on $`m`$.

[Lean statement](../lean/Zygmund/Specification/CountingOverlap.lean#L98) · [Proof](../lean/Zygmund/Proofs/LabelCounting/LocalOverlap.lean#L73)

<a id="result-density-stops"></a>

<a id="lemma-overlap-of-stopping-cubes"></a>

### Overlap of stopping cubes

Let $`\nu`$ be a locally finite Borel measure on $`\mathbb{R}^n`$ and $`F\subset\mathbb{R}^n`$
measurable. Fix a finite subfamily $`\mathcal A`$ of a dyadic grid with
$`\nu(P)>0`$ for each $`P\in\mathcal A`$.
We choose stopping cubes for the averages $`\langle\mathbf{1}_F\rangle_P^\nu`$,
$`P\in\mathcal A`$. Let $`\mathcal S_0`$ consist of the maximal cubes in
$`\mathcal A`$. For $`S\in\mathcal S_j`$ let $`\mathrm{ch}_{\mathcal S}(S)`$ consist of
the maximal cubes $`V\in\mathcal A`$ strictly contained in $`S`$ for which

```math
\langle\mathbf{1}_F\rangle_V^\nu<\tfrac12\langle\mathbf{1}_F\rangle_S^\nu
\quad\text{or}\quad
\langle\mathbf{1}_F\rangle_V^\nu>2\langle\mathbf{1}_F\rangle_S^\nu .
```

Set

```math
\mathcal S_{j+1}=\bigcup_{S\in\mathcal S_j}\mathrm{ch}_{\mathcal S}(S),
\qquad \mathcal S=\bigcup_{j\ge0}\mathcal S_j .
```

Write $`h_P`$ for the overlap of the stopping cubes strictly contained in $`P`$,

```math
h_P=\sum_{\substack{S\in\mathcal S\\S\subsetneq P}}\mathbf{1}_S .
```

Let $`\kappa=2\sqrt2/3<1`$. For every $`P\in\mathcal A`$ and integer $`n\ge1`$ we have

```math
\nu(\{y\in F\cap P\colon h_P(y)\ge n\})
\le \kappa^{n-1}\sqrt{\nu(P)\nu(F\cap P)} .
```

[Lean statement](../lean/Zygmund/Specification/DensityStops.lean#L121) · [Proof](../lean/Zygmund/Proofs/LabelCounting/StoppingLabels.lean#L80)

<a id="result-density-shadow"></a>

<a id="lemma-fibre-densities-on-a-rectangular-shadow"></a>

### Fibre densities on a rectangular shadow

Let $`m\ge1`$ and let $`\,\mathrm{d}\mu=\varrho\,\mathrm{d} x`$ with $`\varrho>0`$ almost everywhere and
locally integrable. Fix $`1\le i\le m`$ and fix the remaining coordinates $`z=(z_j)_{j\ne i}`$.
For a measurable set $`A\subset\mathbb R^d`$ its section and the measure on this fibre are

```math
\begin{aligned}
A^z &= \{y\in\mathbb R^{d_i}\colon (z_1,\ldots,z_{i-1},y,z_{i+1},\ldots,z_m)\in A\},\\
\mathrm{d}\mu^z(y) &= \varrho(z_1,\ldots,z_{i-1},y,z_{i+1},\ldots,z_m)\,\mathrm{d}y.
\end{aligned}
```

Write $`x_{\ne i}=(x_j)_{j\ne i}`$. Suppose that for each $`i`$ and almost every $`z`$ the fibre measure satisfies

```math
\frac{\mu^z(D)}{\mu^z(P)}
\le B_\mu\left(\frac{|D|}{|P|}\right)^\delta
\qquad(P\in\mathcal{D}^i,\ D\subset P\text{ measurable})
```

with the same $`B_\mu\ge1`$ and $`0<\delta\le1`$.
Let $`Q\in\mathcal{D}`$, let $`F\subset Q`$ be measurable and let $`\mathcal J`$ be
a collection of dyadic subrectangles of $`Q`$. On the fibre indexed by $`z`$, the density
of $`F`$ in a cube $`P\in\mathcal D^i`$ is $`\langle\mathbf{1}_{F^z}\rangle_P^{\mu^z}=\mu^z(F^z\cap P)/\mu^z(P)`$.
For $`J\in\mathcal J`$ define

```math
\begin{aligned}
B_Q^i(J) & =\bigl\{x\in F\cap J\colon
\langle\mathbf{1}_{F^{x_{\ne i}}}\rangle_{J^i}^{\mu^{x_{\ne i}}}
\le4\langle\mathbf{1}_{F^{x_{\ne i}}}\rangle_{Q^i}^{\mu^{x_{\ne i}}}\bigr\}
\qquad(1\le i\le m), \\
B_Q(J) & =\bigcap_{i=1}^m B_Q^i(J).
\end{aligned}
```

Then

```math
\mu\Bigl(\bigcup_{J\in\mathcal J} B_Q(J)\Bigr)
\le 4mB_\mu\left(\frac{|\mathrm{sh}(\mathcal J)|}{|Q|}\right)^{\delta/m}\mu(F).
```

[Lean statement](../lean/Zygmund/Specification/DensityFibres.lean#L61) · [Proof](../lean/Zygmund/Proofs/LabelCounting/RectangularShadows.lean#L82)

## The lower bound for Lebesgue measure

### Selecting half of the children in each coordinate

Compress the labels on a finite chain of grid cubes to $`0,\ldots,n`$. There are nested sets $`E_0\subset\cdots\subset E_n`$ with $`0<|E_0|<\infty`$ and $`|E_j|=2^j|E_0|`$. At the scale associated to a positive label, the selected children occupy half of each partition cube. Taking products supplies the test set for the lower bound when the family contains all grid rectangles at every designated scale tuple.

[Lean statement](../lean/Zygmund/Statements/FiniteLabelConstructions.lean#L23) · [Proof](../lean/Zygmund/Proofs/CoordinateHalfRetention.lean#L103)

<a id="corollary-sparse-overlap-for-mixed-signs"></a>
<a id="result-signed-overlap"></a>

## Sparse overlap for mixed signs

Let $`m\ge3`$ and let $`\,\mathrm{d}\mu=\varrho\,\mathrm{d} x`$ with $`\varrho`$ in rectangular $`A_\infty`$.
Suppose $`\mathcal G\subset\mathcal{D}`$ is weakly incomparable with mixed signs
and satisfies the [small mutual overlap condition (1)](#eq-small-mutual-overlap) with $`\rho_\mu`$ from
the [local overlap bound](#result-label-local-width). Then

```math
\int_{\mathrm{sh}(\mathcal G)}\exp(c_\mu h_{\mathcal G}^{1/(m-2)})\,\mathrm{d}\mu
\le C_\mu\mu(\mathrm{sh}(\mathcal G)).
```

For Lebesgue measure one may take $`\rho_\mu=(16m)^{-m}`$.

[LebesgueLocalWidthOverlap](../lean/Zygmund/Specification/CountingOverlap.lean#L75) · [Proof](../lean/Zygmund/Proofs/LabelCounting/LebesgueLocalOverlap.lean#L91) · [MixedSignSmallOverlap](../lean/Zygmund/Specification/CountingOverlap.lean#L112) · [Proof](../lean/Zygmund/Proofs/LabelCounting/MixedSigns.lean#L59)

### Sharpness under small mutual overlap

For ordinary weak incomparability, the sparse overlap power $`1/(m-1)`$ remains sharp for Lebesgue measure under small mutual overlap. Let $`m\ge2`$ and fix $`0<\rho<1/2`$. If

```math
\int_{\mathrm{sh}(\mathcal G)}\exp(c h_{\mathcal G}^{\xi})\,\mathrm{d}x
\le C|\mathrm{sh}(\mathcal G)|
```

holds with uniform constants $`c,C>0`$ for every finite family $`\mathcal G`$ of volume-one standard dyadic rectangles satisfying [(1)](#eq-small-mutual-overlap) with threshold $`\rho`$, then $`\xi\le 1/(m-1)`$.

[Lean statement](../lean/Zygmund/Specification/CountingOverlap.lean#L137) · [Proof](../lean/Zygmund/Proofs/LabelCounting/FullGridBounds.lean#L104)

<a id="topic-soria-families"></a>

## Dyadic label counts for Soria and related families

The family $`\mathcal D_\Gamma`$ consists of all dyadic rectangles whose scale tuple belongs to $`\Gamma`$. The estimates below depend on which patterns of strict coordinate containments they exclude.

<a id="result-label-projections"></a>

<a id="lemma-exclusions-on-every-set-of-k1-coordinates"></a>

### Exclusions on every set of $`k+1`$ coordinates

Fix integers $`m\ge1`$, $`0\le k\le m`$ and $`T\ge0`$. Let $`V\subset\{0,\ldots,T\}^m`$.
For $`k<m`$, suppose that $`V`$ excludes a pattern on every set of $`k+1`$
coordinates. Then

```math
\#V\le\sum_{j=0}^k\binom mj T^j\lesssim(1+T)^k .
```

The same upper bound holds for $`N_{\mathcal E}(T)`$ if
$`\mathcal E\subset\mathcal{D}`$ satisfies the same exclusions.

[Lean statement](../lean/Zygmund/Specification/DyadicSideLengths.lean#L43) · [Proof](../lean/Zygmund/Proofs/DependentSides/ProjectionExclusions.lean#L238)

<a id="result-soria-count"></a>

<a id="lemma-incomparable-vectors-with-two-distinguished-coordinates"></a>

### Incomparable vectors with two distinguished coordinates

Fix integers $`m\ge4`$ and $`T\ge0`$, and let $`V\subset\{0,\ldots,T\}^m`$.
Fix distinct coordinates $`i,j`$ and put $`F=\{1,\ldots,m\}\setminus\{i,j\}`$.
Suppose that $`V`$ has the following exclusions.

**(1)** $`V`$ excludes $`(F,\{i\})`$ on $`F\cup\{i\}`$ and
$`(F,\{j\})`$ on $`F\cup\{j\}`$.

**(2)** For each $`\ell\in F`$, $`V`$ excludes a pattern on
$`\{1,\ldots,m\}\setminus\{\ell\}`$ with $`i`$ and $`j`$ in different parts.

Every incomparable $`\mathcal A\subset V`$ satisfies

```math
\#\mathcal A\lesssim (1+T)^{m-5/2}.
```

The same upper bound holds for $`W_{\mathcal E}(T)`$ if
$`\mathcal E\subset\mathcal{D}`$ satisfies the same exclusions.

[Lean statement](../lean/Zygmund/Specification/DyadicSideLengths.lean#L59) · [Proof](../lean/Zygmund/Proofs/DependentSides/ProjectionExclusions.lean#L166)

<a id="result-projection-strong"></a>

<a id="corollary-lp-bound-from-exclusions-on-every-set-of-k1-coordinates"></a>

### $`L^p`$ bound from exclusions on every set of $`k+1`$ coordinates

Let $`m\ge2`$, $`\mathcal E\subset\mathcal{D}`$, and $`1\le k\le m`$. If $`k<m`$, suppose
$`\mathcal E`$ excludes a pattern on every set of $`k+1`$ coordinates.
Then for every $`\,\mathrm{d}\mu=\varrho\,\mathrm{d} x`$ with $`\varrho`$ in rectangular
$`A_\infty`$, the maximal operator satisfies

```math
\|M_{\mathcal E,\mu}f\|_{L^p(\mu)}
\le C_\mu(p')^k\|f\|_{L^p(\mu)},\qquad 1 \lt p \lt \infty.
```

[Lean statement](../lean/Zygmund/Specification/DyadicSideLengths.lean#L71) · [Proof](../lean/Zygmund/Proofs/DependentSides/ProjectionExclusions.lean#L107)

<a id="result-dyadic-soria"></a>

<a id="corollary-endpoint-with-two-distinguished-coordinates"></a>

### Endpoint with two distinguished coordinates

Let $`m\ge4`$ and suppose $`\mathcal E\subset\mathcal{D}`$ satisfies the two
exclusions in the [incomparable-vector count](#result-soria-count) for some distinct $`i,j`$.
Let $`\,\mathrm{d}\mu=\varrho\,\mathrm{d} x`$ with $`\varrho`$ in rectangular $`A_\infty`$.
For every $`f\in L^1_{\mathrm{loc}}(\mu)`$ and $`\lambda>0`$ the maximal operator satisfies

```math
\mu(\{M_{\mathcal E,\mu}f>\lambda\})
\le C_\mu\int_{\mathbb{R}^d}\frac{|f|}{\lambda}
\bigg[\log\!\bigg(e+\frac{|f|}{\lambda}\bigg)\bigg]^{m-5/2}\,\mathrm{d}\mu .
```

[Lean statement](../lean/Zygmund/Specification/DyadicSideLengths.lean#L80) · [Proof](../lean/Zygmund/Proofs/DependentSides/ProjectionExclusions.lean#L181)

### Reciprocal pairs

The dyadic family in $`\mathbb R^4`$ with sides $`(s,s^{-1},t,t^{-1})`$ excludes $`(+,+,-)`$ on $`(1,2,3)`$ and $`(1,2,4)`$, and $`(-,+,+)`$ on $`(1,3,4)`$ and $`(2,3,4)`$. Its sharp endpoint power for Lebesgue measure is $`2`$. Thus an exclusion on every triple allows the strong power $`2`$ and can still require two logarithms at the endpoint.

[Lean statement](../lean/Zygmund/Specification/DependentSideExamples.lean#L81) · [Proof](../lean/Zygmund/Proofs/DependentSides/ReciprocalPairs.lean#L245)

<a id="result-common-pattern"></a>

<a id="corollary-a-common-excluded-pattern"></a>

### A common excluded pattern

Let $`m\ge4`$, let $`V\subset\mathbb{R}^m`$, and let
$`\epsilon\in\{+,-\}^{m-1}`$ have one sign different from all the others,
at position $`j_0`$. Suppose that, whichever coordinate is omitted,
$`V`$ excludes the pattern with signs $`\epsilon`$ on the remaining coordinates.
Then $`V`$ satisfies the exclusion assumptions of
the [incomparable-vector count](#result-soria-count) with $`i=j_0`$ and $`j=j_0+1`$.

Consequently, if $`V\subset\{0,\ldots,T\}^m`$,
every incomparable $`\mathcal A\subset V`$ satisfies $`\#\mathcal A\lesssim(1+T)^{m-5/2}`$.
The same bound holds for $`W_{\mathcal E}(T)`$ if $`\mathcal E\subset\mathcal{D}`$ has the common exclusion.

[Lean statement](../lean/Zygmund/Specification/DyadicSideLengths.lean#L97) · [Proof](../lean/Zygmund/Proofs/DependentSides/SuccessiveMonotonicity.lean#L77)

<a id="result-coupled-graph"></a>

<a id="lemma-a-common-exclusion-from-successive-monotone-dependence"></a>

### A common exclusion from successive monotone dependence

Let $`k\ge2`$, $`r\ge1`$, and write $`s=(s_1,\ldots,s_{k-1})`$.
Let $`\Gamma`$ consist of tuples $`(s_1,\ldots,s_{k-1},c_1,\ldots,c_r,t)`$
with free sides $`s_1,\ldots,s_{k-1},t`$ and dependent sides given by

```math
c_1=\phi(s,t),\qquad c_j=\chi_j(c_{j-1},t)\quad(2\le j\le r),
```

where all the maps are nondecreasing in each variable.
Whichever $`k+1`$ coordinates are retained, $`\Gamma`$ excludes
the pattern $`(\underbrace{+,\ldots,+}_{k-1},-,+)`$ on those coordinates.
The same holds for $`\mathcal{D}_\Gamma`$ when $`\Gamma\subset\mathbb{Z}^{k+r}`$.

[Lean statement](../lean/Zygmund/Specification/DyadicSideLengths.lean#L116) · [Proof](../lean/Zygmund/Proofs/DependentSides/SuccessiveMonotonicity.lean#L170)

<a id="result-dyadic-soria-family"></a>
<a id="example-the-dyadic-soria-family-with-sides-ststst2"></a>

### Sharp strong estimates for the dyadic Soria family

In the dyadic family with sides $`(s,t,st,st^2)`$, every triple of coordinates in the order $`(s,st,st^2,t)`$ excludes $`(+,-,+)`$. The weighted strong bound is $`O_\mu((p')^2)`$ and the endpoint is weak $`L(\log L)^{3/2}(\mu)`$ for rectangular $`A_\infty`$ densities. For Lebesgue measure the strong norm is $`\sim(p')^2`$.

[Lean statement](../lean/Zygmund/Statements/SupportingEstimates.lean#L31) · [Proof](../lean/Zygmund/Proofs/DependentSides/DyadicSoria.lean#L147)

<a id="remark-two-coordinates-ordered-together"></a>
<a id="result-ordered-coordinate-pair"></a>

### The endpoint for two coordinates ordered together

For the family $`(s,t,st,(st)^2)`$, projection onto the first two coordinates is injective on every incomparable set $`\mathcal A`$ of label vectors in a $`T`$-labelling of the rounded family, and

```math
\#\mathcal A=\#\pi_{\{1,2\}}(\mathcal A)\le 2T+1.
```

The continuous family satisfies weak $`L\log L(\mu)`$ for rectangular $`A_\infty`$ densities.
The two free sides force this power for Lebesgue measure.

[OrderedCoordinatePairBounds](../lean/Zygmund/Specification/DependentSideExamples.lean#L96) · [Proof](../lean/Zygmund/Proofs/DependentSides/OrderedPair.lean#L184) · [RoundedOrderedPairLabelBound](../lean/Zygmund/Specification/ConcreteDependentSideExamples.lean#L88) · [Proof](../lean/Zygmund/Proofs/DependentSides/OrderedPair.lean#L100)

<a id="result-monomial-exclusions"></a>

<a id="lemma-exclusions-for-monomial-sides"></a>

### Exclusions for monomial sides

Let $`1\le k<m`$ and $`a_{ji}\in\mathbb{R}`$ for $`1\le i\le k<j\le m`$. Put

```math
\Gamma=\bigl\{u\in\mathbb{R}^m\colon u_j=\textstyle\sum_{i=1}^k a_{ji}u_i,\quad k \lt j\le m\bigr\}.
```

**(1)** $`\Gamma`$ excludes a pattern on every set of $`k+1`$ coordinates.

**(2)** If $`k\ge2`$, $`m=k+2`$ and all $`a_{ji}\ge0`$, then $`\Gamma`$ satisfies
the two exclusion hypotheses of the [incomparable-vector count](#result-soria-count)
with distinguished coordinates $`k+1,k+2`$.

[Lean statement](../lean/Zygmund/Specification/DyadicSideLengths.lean#L132) · [Proof](../lean/Zygmund/Proofs/DependentSides/MonomialBounds.lean#L142)

<a id="result-soria-count-lower"></a>

<a id="lemma-sharpness-of-the-incomparable-count-for-ststst2"></a>

### Sharpness of the incomparable count for $`(s,t,st,st^2)`$

Let $`\mathcal E`$ consist of the standard dyadic rectangles in $`\mathbb{R}^4`$
with sides $`(s,t,st,st^2)`$. For every integer $`N\ge2`$ we have

```math
W_{\mathcal E}(N^2-1)\ge N^3.
```

Hence a bound $`W_{\mathcal E}(T)\lesssim(1+T)^\alpha`$ for all integers $`T\ge0`$
requires $`\alpha\ge3/2`$.

[Lean statement](../lean/Zygmund/Specification/DyadicSideLengths.lean#L147) · [Proof](../lean/Zygmund/Proofs/DependentSides/DyadicSoria.lean#L164)

Thus the exponent $`3/2`$ in the incomparable count is sharp.
