# Reading the Lean definitions

The [specification reference](https://hjmartik.github.io/ZygmundConjecture/api/index.html) lists the Lean declarations. Import `Zygmund.Statements` for the definitions and statements, or `Zygmund` for the proofs as well. The [main theorems](../../../MAIN-STATEMENTS.md) and [supporting results](../../../SUPPORTING-STATEMENTS.md) link to the individual Lean statements and proofs.

## Rectangles, maximal functions and weights

Lean represents a rectangle by one Mathlib box per factor. The family determines which products of cubes are allowed. The maximal operator averages over open rectangles in the continuous theorems and half-open rectangles in the dyadic theorems. [`Rectangle`](../Definitions/Geometry.lean#L29) · [`setAverageMaximal`](../Definitions/Maximal.lean#L33)

<a id="boundary-conventions"></a>

The dyadic statements use $`[a,b)`$ in each scalar coordinate. Some proofs use Mathlib’s box convention $`(a,b]`$, and pass between the conventions by reflection, $`x\mapsto -x`$.

For $`\mathrm d\mu=\varrho\,\mathrm dx`$, the averages in the operator use $`\mu`$. The rectangular $`A_s`$ characteristic of $`\varrho`$ uses Lebesgue averages. In the singleton-sign estimates, `SliceApBoundAt` fixes one coordinate block and bounds the characteristic on the remaining blocks uniformly for almost every value of the fixed block. In the sharpness statements, `volume` denotes Lebesgue measure. [`rectangularCharacteristic`](../Definitions/Weights.lean#L30) · [`SliceApBoundAt`](../Definitions/Weights.lean#L58)

## Zygmund and Soria families

A Zygmund family has $`n`$ free sides and one dependent side given by $`\phi`$. Thus Lean’s `n + 1` is the number $`m`$ of factors, and `n - 1` means $`m-2`$. The same side-length file describes successive dependence, as in Soria’s family. The lacunary family is specified by its three side lengths, whose product is one. [`zygmundRectangles`](../Definitions/SideLengths.lean#L37) · [`successiveSideLengths`](../Definitions/SideLengths.lean#L79) · [`lacunarySideLengths`](../Specification/Main/Lacunary.lean#L19)

The strengthened Zygmund theorem chooses `Cstrong` and `Clog` after the number of free sides, the total dimension, the exponent $`s`$ and the characteristic bound $`A`$. The block dimensions, the map $`\phi`$ and the density are quantified afterwards. Thus the same two constants work for every such map and density and every splitting of that total dimension. [`WeightedMonotoneBounds`](../Specification/Monotone.lean#L20)

## Rey’s conjecture and the signed dyadic estimates

Incomparable rectangles cannot contain one another. Weak incomparability rules out strict inclusion in every factor at once, so two distinct members may be nested if they agree in a factor. In the signed version, Lean records the positive coordinates as a set `P`. It excludes an intersecting pair $`I,J`$ with $`I^i\subsetneq J^i`$ on `P` and $`J^i\subsetneq I^i`$ on its complement. In Rey’s overlap estimate, the overlap function counts how many rectangles cover a point, and their shadow is their union. [`SignedWeaklyIncomparable`](../Definitions/Dyadic.lean#L97) · [`setOverlap`](../Definitions/Maximal.lean#L42)

## The counting principle

Label the coordinate cubes of a finite pairwise intersecting subfamily by integers respecting inclusion. Count the distinct label vectors, or find the maximum number of them that are pairwise incomparable in the coordinatewise order. Maximizing over the subfamilies and labellings gives $`N_{\mathcal E}(T)`$ and $`W_{\mathcal E}(T)`$, respectively. For real $`T\ge0`$, the available labels run from $`0`$ to $`\lfloor T\rfloor`$. [`AdmissiblePairwiseLabels`](../Definitions/LabelCounts.lean#L59) · [`widthCount`](../Specification/Main/Counting.lean#L30)
