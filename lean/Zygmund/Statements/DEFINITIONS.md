# Reading the Lean definitions

Import `Zygmund.Statements` for the definitions and statements, or `Zygmund` for the proofs as well. The [main theorems](../../../MAIN-STATEMENTS.md) and [supporting results](../../../SUPPORTING-STATEMENTS.md) link to the individual Lean statements and proofs.

## Rectangles, maximal functions and weights

Lean represents a rectangle by one Mathlib box per factor. The family determines which products of cubes are allowed. The maximal operator averages over open rectangles in the continuous theorems and half-open rectangles in the dyadic theorems. [Rectangle geometry](../Definitions/Geometry.lean#L29) · [Maximal operator](../Definitions/Maximal.lean#L33)

<a id="boundary-conventions"></a>

The dyadic statements use $`[a,b)`$ in each scalar coordinate. Some proofs use Mathlib’s box convention $`(a,b]`$, and pass between the conventions by reflection, $`x\mapsto -x`$.

For $`\mathrm d\mu=\varrho\,\mathrm dx`$, the averages in the operator use $`\mu`$. The rectangular $`A_s`$ characteristic of $`\varrho`$ uses Lebesgue averages. In the singleton-sign estimates, `SliceApBoundAt` fixes one coordinate block and bounds the characteristic on the remaining blocks uniformly for almost every value of the fixed block. In the sharpness statements, `volume` denotes Lebesgue measure. [Weights](../Definitions/Weights.lean#L24) · [Slice condition](../Definitions/Weights.lean#L58)

## Zygmund and Soria families

A Zygmund family has $`n`$ free sides and one dependent side given by $`\phi`$. Thus Lean’s `n + 1` is the number $`m`$ of factors, and `n - 1` means $`m-2`$. The same side-length file describes successive dependence, as in Soria’s family. The lacunary family is specified by its three side lengths, whose product is one. [Graph families](../Definitions/SideLengths.lean#L26) · [Successive sides](../Definitions/SideLengths.lean#L79) · [Lacunary family](../Specification/Main/Lacunary.lean#L19)

## Rey’s conjecture and the signed dyadic estimates

Incomparable rectangles cannot contain one another. Weak incomparability rules out strict inclusion in every factor at once, so two distinct members may be nested if they agree in a factor. In the signed version, Lean records the positive coordinates as a set `P`. It excludes an intersecting pair $`I,J`$ with $`I^i\subsetneq J^i`$ on `P` and $`J^i\subsetneq I^i`$ on its complement. In Rey’s overlap estimate, the overlap function counts how many rectangles cover a point, and their shadow is their union. [Incomparability and its variants](../Definitions/Dyadic.lean#L93) · [Shadow, overlap and sparseness](../Definitions/Maximal.lean#L38)

## The counting principle

Label the coordinate cubes of a finite pairwise intersecting subfamily by integers respecting inclusion. Count the distinct label vectors, or find the maximum number of them that are pairwise incomparable in the coordinatewise order. Maximizing over the subfamilies and labellings gives $`N_{\mathcal E}(T)`$ and $`W_{\mathcal E}(T)`$, respectively. For real $`T\ge0`$, the available labels run from $`0`$ to $`\lfloor T\rfloor`$. [Labellings and counts](../Definitions/LabelCounts.lean#L59) · [Counts at real arguments](../Specification/Main/Counting.lean#L26)
