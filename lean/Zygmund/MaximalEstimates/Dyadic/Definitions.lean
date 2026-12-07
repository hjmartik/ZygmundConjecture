module

public import Zygmund.MartingaleEstimates.Statements
public import Zygmund.Weights.Specification.Statements

/-!
# The maximal and square-function estimates

The statements of the maximal and square-function estimates (maximal estimates and sparse overlap, the square-function estimates, the cross-coordinate averaging and the projection,
the projected square-function estimates) use

* the common geometry of `Zygmund.Rectangles.Definitions`: cube grids, rectangles
  with `(lower, upper]` sides, products of grid cubes, shadows, overlaps, slices,
  (weak) incomparability, Lebesgue sparseness and the Lebesgue maximal function;
* the coordinate operators, finite grids, projection `F_G`, cross-coordinate partitions and
  averaging rectangles `ℬ` of `Zygmund.MartingaleEstimates.Statements`;
* the measures `dμ = ϱ dx`, `μ`-averages, rectangular `A_s` classes and `μ`-sparseness of
  `Zygmund.Weights.Specification.Statements`.

The following table identifies the subcubes of a top rectangle, the signed maximal
operator and the finite setting for the projection argument.

| Lean | Mathematical meaning |
| --- | --- |
| `subcubes D Q₀` | the cubes `Q ∈ 𝒟^i` with `Q ⊂ Q₀`, at every scale, `Q₀` included |
| `partialSubrectangles D I A` | the tuples `K^A ∈ 𝒟^A` with `K^A ⊂ I₀^A`, at every scale |
| `familySignedMaximal H g` | `𝓜_H g(x) = sup_{R ∈ H, x ∈ R} |E_R g(x)|` |
| `FiniteSetting D I k f` | the standing hypotheses of the martingale projection and cross-coordinate averaging on `I₀`, `k` and `f` |

As in the core specification, `E_R = ∏_i E_{R^i}` is the composition of the one-block
averaging operators (`fullAverage`), and points of `∏_i ℝ^{d_i}` are grouped by blocks
(`ProductPoint d`).
-/

open BoxIntegral MeasureTheory
open scoped BigOperators ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.Maximal

open Zygmund.RectangleGeometry Zygmund.Dyadic.Specification

noncomputable section

/-- The cubes of the grid `D` contained in `Q₀`, at every scale. For a grid cube `Q₀`
these are the dyadic subcubes `Q ⊂ Q₀` summed over in the weighted square-function estimate;
`Q₀` itself is included. -/
def subcubes {d : ℕ} (D : CubeGrid d) (Q₀ : Box (Fin d)) : Set (Box (Fin d)) :=
  {Q | (∃ l : ℤ, Q ∈ D.cubes l) ∧ (Q : Set (Fin d → ℝ)) ⊆ Q₀}

/-- The tuples `K^A = (K^i)_{i ∈ A}` with `K^i ∈ 𝒟^i` and `K^i ⊂ I₀^i` for every `i ∈ A`,
at every scale: the index set of the product square-function estimate. -/
def partialSubrectangles {m : ℕ} {d : Fin m → ℕ} (D : ∀ i, CubeGrid (d i))
    (I : Rectangle d) (A : Finset (Fin m)) : Set (PartialRectangle d A) :=
  {K | ∀ i : A, K i ∈ subcubes (D i) (I i)}

/-- The signed maximal function over a family,
`𝓜_H g(x) = sup_{R ∈ H, x ∈ R} |E_R g(x)|`, with values in `[0, ∞]`
(the martingale projection and cross-coordinate averaging, the cross-coordinate averaging and the projection). Here `E_R g = fullAverage R g` is the composition of the
coordinate averages, and the absolute value is taken after averaging. The supremum is zero
when no member of `H` contains `x`. -/
def familySignedMaximal {m : ℕ} {d : Fin m → ℕ} (H : Set (Rectangle d))
    (g : ProductPoint d → ℝ) (x : ProductPoint d) : ℝ≥0∞ :=
  ⨆ R ∈ H, ⨆ (_ : x ∈ productRectangle R), ENNReal.ofReal |fullAverage R g x|

/-- The standing finite setting of the martingale projection and cross-coordinate averaging (the finite setting for the martingale projection): `I₀` is a product
of grid cubes with `2^(-k) ≤ ℓ(I₀^i)` in every block, and `f` is supported on `I₀`,
strictly positive there and constant on every product of smallest cubes (grid cubes of
side `2^(-k)` inside `I₀`). -/
structure FiniteSetting {m : ℕ} {d : Fin m → ℕ} (D : ∀ i, CubeGrid (d i))
    (I : Rectangle d) (k : ℤ) (f : ProductPoint d → ℝ) : Prop where
  /-- Each factor of `I₀` is a grid cube of side `2^l` with `-k ≤ l`. -/
  top : ∀ i, ∃ l : ℤ, I i ∈ (D i).cubes l ∧ -k ≤ l
  /-- `f` vanishes outside `I₀`. -/
  support : ∀ x ∉ productRectangle I, f x = 0
  /-- `f` is strictly positive on `I₀`. -/
  pos : ∀ x ∈ productRectangle I, 0 < f x
  /-- `f` is constant on every product of smallest cubes. -/
  const : ConstantOnBottomRectangles D I k f

end

end Zygmund.DyadicFamilies.Maximal
