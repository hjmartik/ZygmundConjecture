module

public import Zygmund.MaximalEstimates.Dyadic.Statements
public import Mathlib.MeasureTheory.Measure.Dirac.Def

/-!
# Product measures: statements with the interval-factor constant

This module states the product-measure maximal estimate and the cube reverse Hölder inequality.

| Lean | Mathematical meaning |
| --- | --- |
| `blockPoint x` | the point `(x^1, …, x^m)` of `ℝ^{d_1} × ⋯ × ℝ^{d_m} = ℝ^{d_1+⋯+d_m}` |
| `productMeasure μ` | `μ = μ^1 × ⋯ × μ^m` |
| `IntervalFactorBound m C` | `‖M_G f‖_p ≤ C (p')^(m-1) ‖f‖_p` for `m` interval factors (the maximal estimate for weakly incomparable families, `d_i = 1`) |
| `ProductMeasureMaximal` | the product-measure maximal estimate, with the same constant `C` |
| `measureMaximalIco μ G f` | `M_{G,μ} f` for the `[lower, upper)` rectangles of `G` |
| `ProductMeasureMaximalIco` | the product-measure maximal estimate with `[lower, upper)` rectangles, for `CubeGrid`s satisfying `IcoGrid` |
| `cubeCharacteristic s v` | the `A_s` characteristic of `v` over axis-parallel cubes of `ℝ^n` |
| `CubeReverseHolder n` | the reverse Hölder inequality for cube `A_s` weights on `ℝ^n` (Coifman–Fefferman) |

The maximal function `measureMaximal μ G f` uses `μ`-averages, with average zero over a
rectangle of `μ`-measure zero. A measure on `ℝ^n` is a measure on its
Borel `σ`-algebra; "locally finite" is `IsLocallyFiniteMeasure`. As in the earlier
specification, `p / (p - 1)` is `p'` and norms take values in `[0, ∞]`.

The common sets `rectangle R` have `(lower, upper]` sides. The left-closed dyadic cubes are
half-open, and its explicit intervals are left-closed; `rectangleIco R` and `cubeIco Q` are the
`[lower, upper)` sets with the same corners. For measures with atoms the two conventions give
different averages, so both are stated.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.HalfOpen.Measures

open Zygmund.RectangleGeometry Zygmund.Weighted

noncomputable section

variable {m : ℕ} {d : Fin m → ℕ}

/-- The point `(x^1, …, x^m)` of `ℝ^{d_1+⋯+d_m}` with blocks `x^i ∈ ℝ^{d_i}`, using the
block-by-block listing of scalar coordinates of `rectangle` (`finSigmaFinEquiv`). -/
def blockPoint (x : ∀ i, Fin (d i) → ℝ) : Point d :=
  fun j => x (finSigmaFinEquiv.symm j).1 (finSigmaFinEquiv.symm j).2

/-- The product measure `μ = μ^1 × ⋯ × μ^m` on `ℝ^{d_1+⋯+d_m}`: the product of the factors
on `∏_i ℝ^{d_i}`, transported by `blockPoint`. -/
def productMeasure (μ : ∀ i, Measure (Fin (d i) → ℝ)) [∀ i, SigmaFinite (μ i)] :
    Measure (Point d) :=
  (Measure.pi μ).map blockPoint

/-- The maximal estimate for weakly incomparable families for `m` interval factors (`d_i = 1`) with the constant `C`:
`‖M_G f‖_p ≤ C (p')^(m-1) ‖f‖_p` for every weakly incomparable family `G` of products of
grid intervals, every `1 < p < ∞` and every `f ∈ L^p`. -/
def IntervalFactorBound (m : ℕ) (C : ℝ) : Prop :=
  ∀ (grids : ∀ _ : Fin m, CubeGrid 1) (G : Set (Rectangle fun _ : Fin m => 1)),
    G ⊆ gridRectangles grids → WeaklyIncomparable G →
    ∀ (p : ℝ), 1 < p →
      ∀ (f : Point (fun _ : Fin m => 1) → ℝ), MemLp f (ENNReal.ofReal p) volume →
        eLpNorm (maximal G f) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal (C * (p / (p - 1)) ^ (m - 1)) * eLpNorm f (ENNReal.ofReal p) volume

/-- **Product measures** (the product-measure maximal estimate). Let `m ≥ 2` and let `C` be a constant in
the maximal estimate for weakly incomparable families for `m` interval factors. For every product `μ = μ^1 × ⋯ × μ^m` of
locally finite Borel measures `μ^i` on `ℝ^{d_i}` and every weakly incomparable family `G` of
products of grid cubes,
`‖M_{G,μ} f‖_{L^p(μ)} ≤ C (p')^(m-1) ‖f‖_{L^p(μ)}` for `1 < p < ∞`. -/
def ProductMeasureMaximal : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ (C : ℝ), IntervalFactorBound m C →
    ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) →
    ∀ (μ : ∀ i, Measure (Fin (d i) → ℝ)) [∀ i, IsLocallyFiniteMeasure (μ i)],
    ∀ (grids : ∀ i, CubeGrid (d i)) (G : Set (Rectangle d)),
      G ⊆ gridRectangles grids → WeaklyIncomparable G →
      ∀ (p : ℝ), 1 < p →
        ∀ (f : Point d → ℝ), MemLp f (ENNReal.ofReal p) (productMeasure μ) →
          eLpNorm (measureMaximal (productMeasure μ) G f) (ENNReal.ofReal p)
              (productMeasure μ) ≤
            ENNReal.ofReal (C * (p / (p - 1)) ^ (m - 1)) *
              eLpNorm f (ENNReal.ofReal p) (productMeasure μ)

/-- **Product measures, with a constant depending only on `m`.** Combining
`ProductMeasureMaximal` with the maximal estimate for weakly incomparable families for interval factors: for `m ≥ 2` there is
`C_m` such that the estimate of the product-measure maximal estimate holds for every choice of the
block dimensions, the locally finite factors, the grids and the weakly incomparable family. -/
def ProductMeasureMaximalExists : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∃ C : ℝ, 0 < C ∧
    ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) →
    ∀ (μ : ∀ i, Measure (Fin (d i) → ℝ)) [∀ i, IsLocallyFiniteMeasure (μ i)],
    ∀ (grids : ∀ i, CubeGrid (d i)) (G : Set (Rectangle d)),
      G ⊆ gridRectangles grids → WeaklyIncomparable G →
      ∀ (p : ℝ), 1 < p →
        ∀ (f : Point d → ℝ), MemLp f (ENNReal.ofReal p) (productMeasure μ) →
          eLpNorm (measureMaximal (productMeasure μ) G f) (ENNReal.ofReal p)
              (productMeasure μ) ≤
            ENNReal.ofReal (C * (p / (p - 1)) ^ (m - 1)) *
              eLpNorm f (ENNReal.ofReal p) (productMeasure μ)

/-! ## The left-closed convention -/

/-- The `μ`-average `⟨F⟩^μ_R = μ(R)⁻¹ ∫_R F dμ` over the `[lower, upper)` rectangle
`rectangleIco R`, with average zero when `μ(R) = 0`. -/
def measureAverageIco (μ : Measure (Point d)) (R : Rectangle d) (F : Point d → ℝ≥0∞) :
    ℝ≥0∞ :=
  (∫⁻ y in rectangleIco R, F y ∂μ) / μ (rectangleIco R)

/-- The maximal function `M_{G,μ} f(x) = sup_{R ∈ G, x ∈ R} ⟨|f|⟩^μ_R` over the `[lower, upper)`
rectangles of `G`. The supremum is zero when no rectangle contains `x`. -/
def measureMaximalIco (μ : Measure (Point d)) (G : Set (Rectangle d)) (f : Point d → ℝ)
    (x : Point d) : ℝ≥0∞ :=
  ⨆ R ∈ G, ⨆ (_ : x ∈ rectangleIco R), measureAverageIco μ R fun y => ENNReal.ofReal |f y|

/-- Weak incomparability for `[lower, upper)` cubes: strict containment `cubeIco (R i) ⊂
cubeIco (S i)` cannot hold in every factor. -/
def WeaklyIncomparableIco (G : Set (Rectangle d)) : Prop :=
  ∀ R ∈ G, ∀ S ∈ G, ¬ ∀ i, cubeIco (R i) ⊂ cubeIco (S i)

/-- Incomparability for `[lower, upper)` rectangles: no distinct members contain one another. -/
def IncomparableIco (G : Set (Rectangle d)) : Prop :=
  ∀ R ∈ G, ∀ S ∈ G, rectangleIco R ⊆ rectangleIco S → R = S

/-- **Product measures, left-closed cubes** (the product-measure maximal estimate). The statement of
`ProductMeasureMaximal` with `[lower, upper)` rectangles, for grids given as `CubeGrid`s whose
`[lower, upper)` cubes also partition and nest (`IcoGrid`):
`‖M_{G,μ} f‖_{L^p(μ)} ≤ C (p')^(m-1) ‖f‖_{L^p(μ)}` for `1 < p < ∞`, with `C` a constant of
the maximal estimate for weakly incomparable families for `m` interval factors. Formally the grids are required to satisfy
both sets of grid conditions; that every grid of `[lower, upper)` cubes does so is a separate
proved fact (`HalfOpenGrid.toCubeGrid`), used for the corollary for every such grid. -/
def ProductMeasureMaximalIco : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ (C : ℝ), IntervalFactorBound m C →
    ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) →
    ∀ (μ : ∀ i, Measure (Fin (d i) → ℝ)) [∀ i, IsLocallyFiniteMeasure (μ i)],
    ∀ (grids : ∀ i, CubeGrid (d i)), (∀ i, IcoGrid (grids i)) →
    ∀ (G : Set (Rectangle d)), G ⊆ gridRectangles grids → WeaklyIncomparableIco G →
      ∀ (p : ℝ), 1 < p →
        ∀ (f : Point d → ℝ), MemLp f (ENNReal.ofReal p) (productMeasure μ) →
          eLpNorm (measureMaximalIco (productMeasure μ) G f) (ENNReal.ofReal p)
              (productMeasure μ) ≤
            ENNReal.ofReal (C * (p / (p - 1)) ^ (m - 1)) *
              eLpNorm f (ENNReal.ofReal p) (productMeasure μ)

/-! ## Cube `A_s` weights and the reverse Hölder inequality

The change of measure cites the reverse Hölder inequality of Coifman and Fefferman for
`A_s` weights on cubes, and reaches products of cubes by dilating each factor. -/

/-- The axis-parallel cubes of `ℝ^n`: boxes with equal side lengths. -/
def euclideanCubes (n : ℕ) : Set (BoxIntegral.Box (Fin n)) :=
  {Q | ∀ j j', Q.upper j - Q.lower j = Q.upper j' - Q.lower j'}

/-- The Lebesgue average `|Q|⁻¹ ∫_Q F` over a box `Q` of `ℝ^n`. -/
def boxAverage {n : ℕ} (Q : BoxIntegral.Box (Fin n)) (F : (Fin n → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ y in (Q : Set (Fin n → ℝ)), F y) / volume (Q : Set (Fin n → ℝ))

/-- The cube characteristic `[v]_{A_s} = sup_Q ⟨v⟩_Q ⟨v^{-1/(s-1)}⟩_Q^{s-1}`, the supremum
over all axis-parallel cubes `Q` of `ℝ^n`. -/
def cubeCharacteristic {n : ℕ} (s : ℝ) (v : (Fin n → ℝ) → ℝ) : ℝ≥0∞ :=
  ⨆ Q ∈ euclideanCubes n,
    boxAverage Q (fun x => ENNReal.ofReal (v x)) *
      boxAverage Q (fun x => ENNReal.ofReal (v x ^ (-(s - 1)⁻¹))) ^ (s - 1)

/-- **Reverse Hölder inequality for cube `A_s` weights on `ℝ^n`** (Coifman–Fefferman): for
`s > 1` and `A` there are `ε > 0` and `C` such that every positive locally integrable `v` with
cube characteristic `[v]_{A_s} ≤ A` satisfies `⟨v^{1+ε}⟩_Q^{1/(1+ε)} ≤ C ⟨v⟩_Q` for every cube
`Q`. -/
def CubeReverseHolder (n : ℕ) : Prop :=
  ∀ s : ℝ, 1 < s → ∀ A : ℝ, ∃ ε C : ℝ, 0 < ε ∧
    ∀ v : (Fin n → ℝ) → ℝ, (∀ x, 0 < v x) → LocallyIntegrable v volume →
      cubeCharacteristic s v ≤ ENNReal.ofReal A →
      ∀ Q ∈ euclideanCubes n,
        boxAverage Q (fun x => ENNReal.ofReal (v x ^ (1 + ε))) ^ (1 / (1 + ε)) ≤
          ENNReal.ofReal C * boxAverage Q (fun x => ENNReal.ofReal (v x))

end

end Zygmund.DyadicFamilies.HalfOpen.Measures
