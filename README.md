# The Zygmund conjecture and the geometry of multiparameter maximal operators

This repository contains the Lean 4 formalization of [Henri Martikainen’s paper](https://arxiv.org/abs/2609.23895) on the Zygmund conjecture and related maximal function and overlap estimates. The [GitHub Pages edition](https://hjmartik.github.io/ZygmundConjecture/) presents the same theorem guides and Lean sources.

The [main theorems](MAIN-STATEMENTS.md) and [supporting results](SUPPORTING-STATEMENTS.md) are presented in ordinary mathematical prose, with links to their Lean statements and proofs.

[Reading the Lean definitions](lean/Zygmund/Statements/DEFINITIONS.md) · [Browse the Lean library](lean/Zygmund/) · [Checking the formalization](VERIFYING.md)

## Main results

We work on $`\mathbb R^{d_1}\times\cdots\times\mathbb R^{d_m}=\mathbb R^d`$, where $`d_i\ge1`$ and $`d=d_1+\cdots+d_m`$. A rectangle is a product of axis-parallel cubes, one in each factor. We use open rectangles for continuous families and half-open cubes in each dyadic grid.

Let $`\mathrm d\mu=\varrho\,\mathrm dx`$ with $`\varrho`$ in rectangular $`A_\infty`$, so $`\varrho\in A_s`$ for some $`s>1`$. The constants in the upper estimates depend only on $`m,d,s`$ and the rectangular $`A_s`$ characteristic $`[\varrho]_{A_s}`$. For a family $`\mathcal E`$ of rectangles define

```math
M_{\mathcal E,\mu}f(x)
=\sup_{\substack{I\in\mathcal E\\x\in I}}
  \frac{1}{\mu(I)}\int_I |f|\,\mathrm d\mu.
```

We write $`p'=p/(p-1)`$ for $`1<p<\infty`$.

### Theorem. The strengthened Zygmund conjecture

Let $`m\ge3`$ and let $`\mathcal R_\phi`$ consist of all rectangles with side lengths

```math
(s_1,\ldots,s_{m-1},\phi(s_1,\ldots,s_{m-1})),\qquad s_i>0.
```

Suppose $`\phi:(0,\infty)^{m-1}\to(0,\infty)`$ is separately monotone and nondecreasing in at least one variable. Then for every $`f\in L^1_{\mathrm{loc}}(\mu)`$ and $`\lambda>0`$,

```math
\mu(\{M_{\mathcal R_\phi,\mu}f>\lambda\})
\le C_\mu\int_{\mathbb R^d}\frac{|f|}{\lambda}
\left[\log\!\left(e+\frac{|f|}{\lambda}\right)\right]^{m-2}\,\mathrm d\mu.
```

The constant is independent of $`\phi`$. No continuity or doubling assumption on $`\phi`$ is imposed.

The upper bound follows from the [dyadic endpoint](MAIN-STATEMENTS.md#signed-dyadic-maximal-estimates) by adjacent-grid comparison. The $`m-1`$ free sides give the matching Lebesgue lower bound. When every variable is nondecreasing this yields the classical Zygmund conjecture.

[Lean statement](lean/Zygmund/Statements/MainStatements.lean#L79) · [Proof](lean/Zygmund/Proofs/NamedTheorems.lean#L39)

### Theorem. A strengthening of Rey’s conjecture

Let $`m\ge2`$ and let $`\mathcal G`$ be a weakly incomparable family of dyadic rectangles: there are no $`I,J\in\mathcal G`$ with $`I^i\subsetneq J^i`$ in every coordinate. Then

```math
\|M_{\mathcal G,\mu}f\|_{L^p(\mu)}
\le C_\mu(p')^{m-1}\|f\|_{L^p(\mu)}.
```

Write $`h_{\mathcal G}=\sum_{I\in\mathcal G}\mathbf1_I`$ for the overlap function and $`\mathrm{sh}(\mathcal G)=\bigcup_{I\in\mathcal G}I`$ for the shadow. Suppose $`\mu(\mathrm{sh}(\mathcal G))<\infty`$ and $`\mathcal G`$ is $`\eta`$-sparse: there are pairwise disjoint measurable $`E_I\subset I`$ with $`\mu(E_I)\ge\eta\mu(I)`$, where $`0<\eta\le1`$. Then

```math
\int_{\mathrm{sh}(\mathcal G)} \exp\!\left(c_\mu(\eta h_{\mathcal G})^{1/(m-1)}\right)\,\mathrm d\mu
\le C_\mu\,\mu(\mathrm{sh}(\mathcal G)).
```

For Lebesgue measure this gives the overlap bound conjectured by Rey, who proved the planar case. There are two proofs of the weighted theorem. One obtains the maximal estimate from a martingale projection and change of measure. The other obtains it from the counting principle. In both, the [fixed-family sparse duality lemma](SUPPORTING-STATEMENTS.md#result-fixed-strong-overlap) gives the overlap bound.

[Lean statement](lean/Zygmund/Statements/MainStatements.lean#L44) · [Martingale proof](lean/Zygmund/Proofs/ReyOverlap.lean#L94) · [Counting proof](lean/Zygmund/Proofs/ReyOverlap.lean#L99)

### Theorem. A counting principle for geometric maximal operators

Let $`m\ge2`$ and let $`\mathcal E`$ be a family of dyadic rectangles. On a finite pairwise intersecting subfamily, label the cubes in each coordinate by integers in $`[0,T]`$, nondecreasing under inclusion. Each rectangle then has a vector of $`m`$ labels. Over all such subfamilies and labellings let $`N_{\mathcal E}(T)`$ be the largest number of distinct vectors and $`W_{\mathcal E}(T)`$ the largest number of pairwise incomparable vectors in the coordinatewise order.

For every $`f\in L^1_{\mathrm{loc}}(\mu)`$ and $`\lambda>0`$,

```math
\mu(\{M_{\mathcal E,\mu}f>\lambda\})
\lesssim_\mu \int_{\mathbb R^d}\frac{|f|}{\lambda}\,
W_{\mathcal E}\!\left(\log\!\left(e+\frac{|f|}{\lambda}\right)\right)\,\mathrm d\mu .
```

For every $`1<p<\infty`$,

```math
\|M_{\mathcal E,\mu}\|_{L^p(\mu)\to L^p(\mu)}\lesssim_\mu N_{\mathcal E}(p').
```

For Lebesgue measure, if membership in $`\mathcal E`$ depends only on the side lengths of the dyadic rectangle, the operator norm is comparable to $`N_{\mathcal E}(p')`$.

[Lean statement](lean/Zygmund/Statements/MainStatements.lean#L97) · [Proof](lean/Zygmund/Proofs/NamedTheorems.lean#L50)

### Theorem. Soria’s four-parameter family and its nonlinear extensions

Let $`\mathcal E`$ consist of all rectangles with side lengths

```math
(s,t,u,v),\qquad u=\phi(s,t),\quad v=\chi(u,t),\quad s,t>0,
```

where $`\phi,\chi`$ are positive and nondecreasing in each variable. Soria’s monomial family has $`u=(st)^{1/2}`$ and $`v=(st^2)^{1/3}`$.

Then $`M_{\mathcal E,\mu}`$ is of weak type $`L(\log L)^{3/2}`$, and for every $`1<p<\infty`$,

```math
\|M_{\mathcal E,\mu}\|_{L^p(\mu)\to L^p(\mu)}\le C_\mu(p')^2.
```

The upper bounds are uniform in the two maps. For Lebesgue measure the norm is comparable to $`(p')^2`$ for each such family.

[Lean statement](lean/Zygmund/Statements/MainStatements.lean#L115) · [Proof](lean/Zygmund/Proofs/NamedTheorems.lean#L55)

The supporting results include classical tools such as the Córdoba–Fefferman selection algorithm, as well as lemmas on counting, slicing and sharpness for these rectangle families.

## Independent specification, verification and correspondence with the paper

The main and supporting results have an [independent Lean specification](https://hjmartik.github.io/ZygmundConjecture/api/index.html) whose only library dependency is Mathlib. It includes the definitions needed to state the results and can be read and compiled independently of the proofs.

Independent mathematical reviews checked that the Lean statements and their definitions faithfully express the results of the paper. Separate reviews checked that the formal proofs follow the paper’s mathematical arguments.

We built the specification and proofs separately with Lean 4.36.0 and Mathlib v4.36.0 in a fresh sandboxed Linux VM. All six kernels in Comparator’s paranoid mode accepted the exported proofs. The proofs use only the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`, with no `sorry`. [Verification guide](VERIFYING.md)

## Repository layout

| Where to start | What you will find |
| --- | --- |
| [Main theorems](MAIN-STATEMENTS.md) and [Supporting results](SUPPORTING-STATEMENTS.md) | Mathematical statements in prose and notation. The main guide presents related cases together. The supporting guide groups lemmas and additional results by topic. |
| [Reading the Lean definitions](lean/Zygmund/Statements/DEFINITIONS.md) | Where to find the rectangle families, maximal operators and counting functions used in the theorems |
| [Lean proof library](lean/Zygmund/) | Lean sources for the proofs of the main and supporting results, organized by mathematical subject |
| [Verification guide](VERIFYING.md) | What was checked, how the proofs were compared with the independent specification, and where to find the verification records. |
| [Reproduce the verification on Linux](verification/LINUX-SETUP.md) | We provide `zygmund-verify`, a Rust CLI that runs the release checks for you. [Source](verifier/) · [Download the Linux ARM64 executable](https://github.com/hjmartik/ZygmundConjecture/releases) |

To use the main and supporting theorems in Lean, write [`import Zygmund`](lean/Zygmund.lean). The [illustrative examples](lean/ZygmundExamples.lean) have a separate import, `ZygmundExamples`.

## How this was built

AI tools did much of the coding for this repository. The author guided the work throughout, with a clear idea of how the formalization should be built, which verification protocols to use, what tools to offer readers, and how to present the results to an outside expert.

## Authors and citation

Henri Martikainen, Washington University in St. Louis.

Please use the metadata in [CITATION.cff](CITATION.cff) when citing this development, and cite the paper for the mathematical results.

## Acknowledgements

This material is based upon work supported by the National Science Foundation under Grant No. 2247234. The work was also supported by the Simons Foundation through MP-TSM-00002361 (travel support for mathematicians).

Any opinions, findings, and conclusions or recommendations expressed in this material are those of the author(s) and do not necessarily reflect the views of the National Science Foundation.

## License

The source code, checking scripts and accompanying documentation are available under [Apache-2.0](LICENSE). See [third-party notices](lean/THIRD_PARTY.md) for the Mathlib adaptation and the Carleson proof-pattern acknowledgment. The [website software notices](SITE.md#website-software) cover MathJax, doc-gen4 and Verso. The linked paper is not distributed under this software license.
