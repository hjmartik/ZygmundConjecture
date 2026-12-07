<a id="the-martingale-proof-of-the-maximal-and-overlap-estimates"></a>

# Martingale estimates for Rey’s conjecture

<a id="result-weighted-maximal"></a>
<a id="result-overlap"></a>
<a id="corollary-uniform-weighted-bounds-from-the-lebesgue-maximal-estimate"></a>
<a id="theorem-sparse-overlap"></a>
<a id="result-maximal"></a>
<a id="theorem-maximal-estimate"></a>

The weighted maximal and sparse overlap bounds are stated in [A strengthening of Rey’s conjecture](../MAIN-STATEMENTS.md#rey-maximal-sparse-overlap).

[Supporting results](../SUPPORTING-STATEMENTS.md#topic-maximal-estimates-and-slicing) · [Setting and notation](../MAIN-STATEMENTS.md#setting-and-notation)

- [Square-function estimates](#square-function-estimates)
- [Cross-coordinate averaging and the projection](#cross-coordinate-averaging-and-the-projection)
- [Estimates for the projected function](#estimates-for-the-projected-function)

## Square-function estimates

### Averages and martingale differences

For a cube $`Q`$, let $`\mathrm{ch}(Q)`$ be its dyadic children,
obtained by halving each side. Define

```math
\langle u\rangle_Q=\frac1{|Q|}\int_Q u,
\qquad E_Q u=\mathbf1_Q\langle u\rangle_Q,
\qquad \Delta_Q u=\sum_{J\in\mathrm{ch}(Q)}E_Ju-E_Qu.
```

On the product space, the operators act in the indicated coordinate.
For $`I=I^1\times\cdots\times I^m`$, put
$`E_I=\prod_iE_{I^i}`$ and $`\Delta_I=\prod_i\Delta_{I^i}`$,
where products of operators mean composition.

Let $`m\geq1`$. Define

```math
\mathcal M_{\mathcal D}g(x)
 =\sup_{\substack{I\in\mathcal D\\x\in I}}|\langle g\rangle_I|,
\qquad
S_{\mathcal D}g(x)
 =\left(\sum_{I\in\mathcal D}|\Delta_Ig(x)|^2\right)^{1/2}.
```

Here the absolute value in $`\mathcal M_{\mathcal D}`$ is taken after the
average.

<a id="result-square"></a>
<a id="maximalsquare-function-estimate"></a>
<a id="maximal-square-function-estimate"></a>

<a id="lemma-product-maximal-square-function-estimate"></a>

### Product maximal square-function estimate

Let $`m\ge1`$ and $`g\in L^1_{\mathrm{loc}}(\mathbb{R}^d)`$. Suppose that
$`g=\sum_{I\in\mathcal H}\Delta_Ig`$ for a finite $`\mathcal H\subset\mathcal{D}`$. Then

```math
\|\mathcal M_{\mathcal{D}}g\|_p\leq C_d\|S_{\mathcal{D}}g\|_p,
\qquad 1\leq p\leq\tfrac32, \tag{4.11}
```

where $`C_d=2^{6d+10}`$ is independent of $`p`$, $`m`$ and $`\mathcal H`$.

[Lean statement](../lean/Zygmund/Specification/Projection.lean#L41) · [Proof](../lean/Zygmund/MaximalEstimates/ProductMaximalSquareFunctions.lean#L71)

<a id="result-scalar-estimate"></a>
<a id="scalar-estimate"></a>

<a id="lemma-a-scalar-estimate"></a>

### A scalar estimate

For $`a\in\mathbb R`$ and $`b>0`$, set $`\Psi_p(a,b)=a^2/b^{2-p}`$.

Let $`1<p\leq2`$, $`a,h,\eta\in\mathbb{R}`$, and $`b>0`$ with $`b+\eta>0`$.
Then

```math
\begin{aligned}
& \Psi_p(a+h,b+\eta)-\Psi_p(a,b)
-\frac{2ah}{b^{2-p}}+\frac{(2-p)a^2\eta}{b^{3-p}} \\
& \qquad\geq\frac{p-1}{3-p}
\frac{h^2}{\max\{b,b+\eta\}^{2-p}}.
\end{aligned} \tag{4.16}
```

[Lean statement](../lean/Zygmund/Specification/Projection.lean#L53) · [Proof](../lean/Zygmund/Proofs/ScalarAndDistinctLabelEstimates.lean#L18)

<a id="result-weighted-square"></a>
<a id="one-coordinate-weighted-square-function-estimate"></a>

<a id="lemma-a-weighted-square-function-estimate"></a>

### A weighted square-function estimate

Fix $`i`$ and $`I_0^i\in\mathcal{D}^i`$. Let $`u,v\in L^1(I_0^i)`$ with
$`v>0`$ almost everywhere. Then

```math
\sum_{\substack{Q\in\mathcal{D}^i\\Q\subset I_0^i}}\int_Q
\frac{|\Delta_Qu|^2}{\langle v\rangle_Q^{2-p}}
\leq2^{d_i(2-p)}\frac{3-p}{p-1}\int_{I_0^i}\frac{|u|^2}{v^{2-p}},
\qquad1 \lt p\leq2. \tag{4.17}
```

[Lean statement](../lean/Zygmund/Specification/Projection.lean#L64) · [Proof](../lean/Zygmund/MaximalEstimates/ProductMaximalSquareFunctions.lean#L80)

<a id="result-product-square"></a>
<a id="product-weighted-square-function-estimate"></a>

<a id="corollary-a-product-square-function-estimate"></a>

### A product square-function estimate

Let $`m\ge1`$, $`I_0\in\mathcal{D}`$, and $`u,v\in L^1(I_0)`$ with $`v>0`$ almost everywhere.
Then for every nonempty $`A\subset\{1,\ldots,m\}`$ we have

```math
\sum_{\substack{K^A\in\mathcal{D}^A\\K^A\subset I_0^A}}\int_{K^A\times I_0^{A^c}}
\frac{|\Delta_{K^A}u|^2}{(E_{K^A}v)^{2-p}}
\leq2^{(2-p)\sum_{i\in A}d_i}
\left(\frac{3-p}{p-1}\right)^{\#A}
\int_{I_0}\frac{|u|^2}{v^{2-p}},
\qquad1 \lt p\leq2. \tag{4.20}
```

[Lean statement](../lean/Zygmund/Specification/Projection.lean#L76) · [Proof](../lean/Zygmund/MaximalEstimates/ProductMaximalSquareFunctions.lean#L110)


## Cross-coordinate averaging and the projection

<a id="projection-identities-and-estimates"></a>

### Finite dyadic setting

Let $`m\geq2`$. Fix $`I_0\in\mathcal D`$ and $`k\in\mathbb Z`$ with
$`2^{-k}\leq\ell(I_0^i)`$ for every $`i`$. Set

```math
\mathcal D_0^i
 =\{Q\in\mathcal D^i:Q\subset I_0^i,\ \ell(Q)\geq2^{-k}\},
\qquad
(\mathcal D_0^i)^\circ
 =\{Q\in\mathcal D_0^i:\ell(Q)>2^{-k}\}.
```

The smallest cubes have side length $`2^{-k}`$. For a coordinate set $`A`$,
write $`\mathcal D_0^A=\prod_{i\in A}\mathcal D_0^i`$ and
$`(\mathcal D_0^A)^\circ=\prod_{i\in A}(\mathcal D_0^i)^\circ`$,
omitting $`A`$ when it contains all coordinates. Put
$`E_{K^A}=\prod_{i\in A}E_{K^i}`$ and
$`\Delta_{K^A}=\prod_{i\in A}\Delta_{K^i}`$.
These operators leave the other coordinates unchanged. For $`A=\varnothing`$,
both products are the identity operator.

Let $`f`$ be supported
on $`I_0`$, strictly positive there, and constant on every product of smallest
cubes.

<a id="result-projection"></a>
<a id="the-projection"></a>

<a id="definition-the-martingale-projection"></a>

### The finite formula for the martingale projection

Fix a family $`\mathcal G\subset\mathcal{D}_0`$. Its martingale projection is

```math
F_{\mathcal G} :=f-\sum_{\substack{L\in\mathcal{D}\\
L\subset I\text{ for some }I\in\mathcal G}}
\Delta_Lf
=f-\sum_{\substack{L\in\mathcal{D}_0^\circ\\
L\subset I\text{ for some }I\in\mathcal G}}
\Delta_Lf. \tag{4.21}
```

[Lean statement](../lean/Zygmund/Specification/Projection.lean#L107) · [Proof](../lean/Zygmund/Proofs/Maximal/MartingaleProjection.lean#L255)

<a id="result-lower-coordinate-averages"></a>
<a id="averages-in-fewer-coordinates"></a>

<a id="lemma-formula-in-fewer-coordinates"></a>

### Formula in fewer coordinates

Suppose $`R\in\mathcal{D}_0`$ is contained
in some $`I\in\mathcal G`$. Then for every $`x\in R`$ we have

```math
E_RF_{\mathcal G}(x)
=\sum_{B\subsetneq\{1,\ldots,m\}}
(-1)^{m+1+\#B}\Bigl(\prod_{i\in B}E_{R^i}\Bigr)F_{\mathcal G}(x).
```

The formula also holds for every $`R\in\mathcal{D}_0`$ with
$`\ell(R^i)=2^{-k}`$ for some $`i`$.

[Lean statement](../lean/Zygmund/Specification/Projection.lean#L114) · [Proof](../lean/Zygmund/Proofs/Maximal/MartingaleProjection.lean#L363)

### Cross-coordinate averages

For $`j\in\{1,\ldots,m\}`$, put $`A_j=\{1,\ldots,m\}\setminus\{j\}`$.
For $`K^{A_j}\in\mathcal D_0^{A_j}`$, set

```math
\mathcal A_{K^{A_j}}
 =\{I^j:I\in\mathcal G,\ K^{A_j}\subset I^{A_j}\}
   \cup\{Q^j\in\mathcal D_0^j:\ell(Q^j)=2^{-k}\}.
```

Let $`\mathcal P_{K^{A_j}}`$ consist of the maximal cubes of
$`\mathcal A_{K^{A_j}}`$. These cubes partition $`I_0^j`$. Define

```math
X_{K^{A_j}}g=\sum_{P^j\in\mathcal P_{K^{A_j}}}E_{P^j}g,
```

acting in coordinate $`j`$.

<a id="result-cross"></a>

<a id="lemma-differences-of-the-projected-function"></a>

### Differences of the projected function

Fix $`1\le j\le m`$. For every $`K^{A_j}\in\mathcal{D}_0^{A_j}`$ we have

```math
\Delta_{K^{A_j}}F_{\mathcal G}=X_{K^{A_j}}\Delta_{K^{A_j}}f. \tag{4.24}
```

[Lean statement](../lean/Zygmund/Specification/Projection.lean#L122) · [Proof](../lean/Zygmund/Proofs/Maximal/MartingaleProjection.lean#L288)

<a id="result-averaging-rectangles"></a>
<a id="averaging-rectangles"></a>

<a id="definition-averaging-rectangles"></a>

### Two descriptions of the averaging rectangles

Define the family of averaging rectangles by

```math
\begin{aligned}
\mathcal B
& :=\bigcup_{j=1}^m
\{K^{A_j}\times P^j \colon K^{A_j}\in\mathcal{D}_0^{A_j},\ P^j\in\mathcal P_{K^{A_j}}\} \\
& =\{R\in\mathcal{D}_0 \colon R^j\in\mathcal P_{R^{A_j}}
\text{ for some }j\in\{1,\ldots,m\}\}.
\end{aligned}
```

[Lean statement](../lean/Zygmund/Specification/Projection.lean#L131) · [Proof](../lean/Zygmund/Proofs/Maximal/MartingaleProjection.lean#L311)

The rectangles in $`\mathcal B`$ cover $`I_0`$. Put $`\widehat{\mathcal G}=\mathcal G\cup\mathcal B`$.

<a id="result-averaging-rectangle-containment"></a>

<a id="lemma-containment-of-averaging-rectangles"></a>

### Containment of averaging rectangles

Every $`R\in\mathcal B\cap\mathcal{D}_0^\circ`$ is contained in some
$`I\in\mathcal G`$.

[Lean statement](../lean/Zygmund/Specification/Projection.lean#L139) · [Proof](../lean/Zygmund/Proofs/Maximal/MartingaleProjection.lean#L330)

<a id="result-averaging-geometry"></a>
<a id="unchanged-projection-and-weak-incomparability"></a>

<a id="lemma-geometry-of-the-enlarged-family"></a>

### Geometry of the enlarged family

Let $`R\in\mathcal B`$ and $`I\in\mathcal G`$. Then

```math
R\subset I\quad\Longrightarrow\quad R^i=I^i\text{ for some }i. \tag{4.29}
```

[Lean statement](../lean/Zygmund/Specification/Projection.lean#L145) · [Proof](../lean/Zygmund/Proofs/Maximal/MartingaleProjection.lean#L338)

<a id="result-representation"></a>
<a id="representation-of-the-averages"></a>

<a id="lemma-formula-in-fewer-coordinates-on-the-enlarged-family"></a>

### Formula in fewer coordinates on the enlarged family

For every $`R\in\widehat{\mathcal G}`$, the projected average on $`R`$ satisfies

```math
E_RF_{\mathcal G}(x)
=\sum_{B\subsetneq\{1,\ldots,m\}}
(-1)^{m+1+\#B}\Bigl(\prod_{i\in B}E_{R^i}\Bigr)F_{\mathcal G}(x),
\qquad x\in R. \tag{4.30}
```

Moreover, if $`R\in\mathcal{D}_0`$ and no $`I\in\mathcal G`$ satisfies
$`R^i\subsetneq I^i`$ for every $`i`$, then

```math
E_RF_{\mathcal G}=E_Rf . \tag{4.31}
```

This applies to every $`R\in\mathcal B`$.

[Lean statement](../lean/Zygmund/Specification/Projection.lean#L152) · [Proof](../lean/Zygmund/Proofs/Maximal/MartingaleProjection.lean#L345)


## Estimates for the projected function

### Square functions of the projection

Write $`F=F_{\mathcal G}`$. For $`j=1,\ldots,m`$, define

```math
S_{A_j}F
 =\left(\sum_{K^{A_j}\in(\mathcal D_0^{A_j})^\circ}
                   |\Delta_{K^{A_j}}F|^2\right)^{1/2},
\qquad
WF=\left(\sum_{j=1}^m(S_{A_j}F)^2\right)^{1/2}.
```

<a id="result-maximal-to-square"></a>

<a id="lemma-reduction-to-square-functions"></a>

### Reduction to square functions

For $`1<p\leq3/2`$ we have

```math
\|\mathcal M_{\widehat{\mathcal G}}F\|_p
\leq C_{m,d}(p')^{m-2}\|f\|_p+C_{m,d}\|WF\|_p. \tag{4.34}
```

The constant depends only on $`m`$ and $`d`$.

[Lean statement](../lean/Zygmund/Specification/Projection.lean#L177) · [Proof](../lean/Zygmund/Proofs/Maximal/MartingaleProjection.lean#L498)

<a id="result-projected-square"></a>
<a id="square-function-estimate-for-the-projected-function"></a>

<a id="lemma-a-square-function-estimate-for-the-projected-function"></a>

### A square-function estimate for the projected function

For $`1<p\leq2`$, the square function $`WF`$ satisfies

```math
\int_{I_0}\frac{(WF)^2}{(M_{\mathcal B}f)^{2-p}}
\leq C_{m,d}(p')^{m-1}\|f\|_p^p. \tag{4.36}
```

The constant depends only on $`m`$ and $`d`$.

[Lean statement](../lean/Zygmund/Specification/Projection.lean#L189) · [Proof](../lean/Zygmund/Proofs/Maximal/MartingaleProjection.lean#L511)

<a id="result-projected-maximal"></a>

<a id="lemma-maximal-estimate-for-the-projected-function"></a>

### Maximal estimate for the projected function

For $`1<p\leq\tfrac32`$ we have

```math
\|\mathcal M_{\mathcal G}F_{\mathcal G}\|_p
\leq C_{m,d}(p')^{m-1}\|f\|_p.
```

[Lean statement](../lean/Zygmund/Specification/Projection.lean#L200) · [Proof](../lean/Zygmund/Proofs/Maximal/MartingaleProjection.lean#L487)

<a id="result-preserved-averages"></a>

<a id="lemma-preserved-averages"></a>

### Preserved averages

If $`\mathcal G`$ is weakly incomparable, then

```math
E_Rf=E_RF_{\mathcal G},\qquad R\in\mathcal G. \tag{4.41}
```

[Lean statement](../lean/Zygmund/Specification/Projection.lean#L162) · [Proof](../lean/Zygmund/Proofs/Maximal/MartingaleProjection.lean#L480)

<a id="result-represented-bound"></a>

<a id="corollary-finite-maximal-estimate"></a>

### Finite maximal estimate

Let $`m\ge2`$ and take $`I_0`$, $`k`$, and $`\mathcal{D}_0`$ as in the [finite dyadic setting](#finite-dyadic-setting).
Let $`f`$ be supported on $`I_0`$, strictly positive there and constant on
every product of smallest cubes. If
$`\mathcal G\subset\mathcal{D}_0`$ is weakly incomparable, then

```math
\|M_{\mathcal G}f\|_p\leq C_{m,d}(p')^{m-1}\|f\|_p,
\qquad1 \lt p \lt \infty.
```

[Lean statement](../lean/Zygmund/Specification/Projection.lean#L207) · [Proof](../lean/Zygmund/Proofs/Maximal/MartingaleProjection.lean#L615)
