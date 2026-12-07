module

public import Zygmund.DyadicFamilies.EstimateImplications
public import Zygmund.FixedFamily.Forward
public import Zygmund.FixedFamily.Selection
public import Zygmund.Counting.FiniteFamilies.Maximal
public import Zygmund.Endpoint.BoundaryConvention
public import Zygmund.Endpoint.ShiftedGrid
public import Zygmund.Weights.Specification.AverageAndSparsityIdentities

/-!
# Strong bounds for families of half-open dyadic rectangles

The table of dyadic classes is stated for the half-open rectangles `rectangleIco R` of
a product of half-open grids (`HalfOpenGrid`), while the iterated one-parameter estimate
is available for the `(lower, upper]` rectangles `rectangle R` of a
product of the foundation's cube grids. This file connects the two settings.

* A half-open grid is a cube grid (`HalfOpenGrid.toCubeGrid`) with the same cubes, so the
  rectangles of a product of half-open grids are the rectangles of the corresponding product
  of cube grids; in particular they form a countable family. Conversely a cube grid whose
  half-open cubes partition and nest is a half-open grid; the shifted grid with zero shift
  gives the standard half-open dyadic grid.
* For a measure `μ ≪ dx`, the boundary of a rectangle is `μ`-null. For a countable family the
  maximal functions over `rectangleIco R` and over `rectangle R` therefore agree `μ`-almost
  everywhere, and the strong bounds for the two boundary conventions are equivalent.
* The maximal function increases with the family, so a strong bound for a countable family of
  measurable sets passes to every subfamily.
* For Lebesgue measure the foundation's maximal function `maximal G f` is the set-average
  maximal function over the sets `rectangle R`, and `MaximalBound` is `StrongBound`.

Together with the product of one-parameter dyadic maximal bounds, `‖M_𝒟 f‖_p ≤ (p')^m ‖f‖_p`, these give `fullGridStrong`:
the strong entry `β = m` of the first row of the table of dyadic classes for
`1 < p ≤ 2`, with constant `1` for every product of half-open grids and every family of its
rectangles.
-/

open MeasureTheory BoxIntegral
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.EstimateImplications

open Zygmund.RectangleGeometry Zygmund.DyadicFamilies.FixedFamily
  Zygmund.Endpoint.Specification

noncomputable section

variable {m : ℕ} {d : Fin m → ℕ}

/-! ## Half-open grids and cube grids -/

/-- The half-open grid with the cubes of a cube grid whose half-open cubes partition and nest
(`IcoGrid`). -/
def halfOpenGridOfIcoGrid {n : ℕ} (D : CubeGrid n) (hD : IcoGrid D) : HalfOpenGrid n :=
  ⟨D.cubes, D.side_length, hD.1, hD.2.1, hD.2.2⟩

theorem halfOpenGridOfIcoGrid_cubes {n : ℕ} (D : CubeGrid n) (hD : IcoGrid D) :
    (halfOpenGridOfIcoGrid D hD).cubes = D.cubes :=
  rfl

/-- Passing from a cube grid to the half-open grid and back returns the cube grid. -/
theorem toCubeGrid_halfOpenGridOfIcoGrid {n : ℕ} (D : CubeGrid n) (hD : IcoGrid D) :
    (halfOpenGridOfIcoGrid D hD).toCubeGrid = D := by
  cases D
  rfl

/-- The standard half-open dyadic grid of `ℝⁿ`: the cubes `2^k ([0,1)ⁿ + z)`, `k ∈ ℤ`,
`z ∈ ℤⁿ` (the shifted grid with zero shift). -/
def standardHalfOpenGrid (n : ℕ) : HalfOpenGrid n :=
  halfOpenGridOfIcoGrid (Endpoint.shiftedGrid (d := n) fun _ => 0)
    (Endpoint.icoGrid_shiftedGrid _)

/-- The rectangles of a product of half-open grids are the rectangles of the product of the
corresponding cube grids. -/
theorem halfOpenGridRectangles_eq_gridRectangles (G : ∀ i, HalfOpenGrid (d i)) :
    halfOpenGridRectangles G = gridRectangles fun i => (G i).toCubeGrid :=
  rfl

/-- A product of half-open grids has countably many rectangles. -/
theorem halfOpenGridRectangles_countable (G : ∀ i, HalfOpenGrid (d i)) :
    (halfOpenGridRectangles G).Countable := by
  rw [halfOpenGridRectangles_eq_gridRectangles]
  exact FixedFamily.gridRectangles_countable _

/-! ## The two boundary conventions -/

/-- For `μ ≪ dx` and a countable family `E`, the maximal functions over the half-open
rectangles `rectangleIco R` and over the rectangles `rectangle R`, `R ∈ E`, agree `μ`-almost
everywhere. Off the countable union of the null sets `rectangleIco R △ rectangle R` a point
lies in the same members for both conventions, and the averages over `rectangleIco R` and
`rectangle R` coincide. -/
theorem setAverageMaximal_rectangleIco_ae_eq {μ : Measure (Point d)} (hμ : μ ≪ volume)
    {E : Set (Rectangle d)} (hE : E.Countable) (f : Point d → ℝ) :
    setAverageMaximal μ rectangleIco E f =ᵐ[μ] setAverageMaximal μ rectangle E f := by
  have hmem : ∀ᵐ x ∂μ, ∀ R ∈ E, (x ∈ rectangleIco R ↔ x ∈ rectangle R) :=
    (ae_ball_iff hE).2 fun R _ =>
      (Endpoint.rectangleIco_ae_eq_rectangle hμ R).mono fun x hx => hx
  filter_upwards [hmem] with x hx
  unfold setAverageMaximal
  refine iSup_congr fun R => iSup_congr fun hR => ?_
  exact iSup_congr_Prop (hx R hR) fun _ => Endpoint.average_rectangleIco hμ R f

/-- For `μ ≪ dx` and a countable family, the strong bounds for the two boundary conventions
are equivalent. -/
theorem strongBound_rectangleIco_iff {μ : Measure (Point d)} (hμ : μ ≪ volume)
    {E : Set (Rectangle d)} (hE : E.Countable) {p B : ℝ} :
    StrongBound μ rectangleIco E p B ↔ StrongBound μ rectangle E p B := by
  refine forall₂_congr fun f _ => ?_
  rw [eLpNorm_congr_ae (setAverageMaximal_rectangleIco_ae_eq hμ hE f)]

/-- For `μ ≪ dx` and a countable family, the strong bounds with power growth in `p'` for the two
boundary conventions are equivalent. -/
theorem strongEstimate_rectangleIco_iff {μ : Measure (Point d)} (hμ : μ ≪ volume)
    {E : Set (Rectangle d)} (hE : E.Countable) {β K : ℝ} :
    StrongEstimate μ rectangleIco E β K ↔ StrongEstimate μ rectangle E β K :=
  forall₃_congr fun _ _ _ => strongBound_rectangleIco_iff hμ hE

/-! ## Subfamilies -/

/-- A strong bound for a family passes to every countable subfamily of measurable sets: the
maximal function of the subfamily is measurable and pointwise at most that of the family. -/
theorem strongBound_mono_family {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)}
    {E F : Set (Rectangle d)} (hEF : E ⊆ F) (hE : E.Countable)
    (hS : ∀ R ∈ E, MeasurableSet (S R)) {p B : ℝ} (h : StrongBound μ S F p B) :
    StrongBound μ S E p B := by
  intro f hf
  refine le_trans ?_ (h f hf)
  refine eLpNorm_mono_eNorm
    (FixedFamily.measurable_setAverageMaximal hE hS f).aestronglyMeasurable fun x => ?_
  simp only [eNorm_eq_self]
  exact FixedFamily.setAverageMaximal_mono hEF f x

/-! ## The foundation's maximal function -/

/-- For Lebesgue measure, the maximal function `maximal G f` of the foundation is the
set-average maximal function over the sets `rectangle R`, `R ∈ G`. -/
theorem maximal_eq_setAverageMaximal (G : Set (Rectangle d)) (f : Point d → ℝ) :
    maximal G f = setAverageMaximal volume rectangle G f :=
  rfl

/-- For Lebesgue measure, `MaximalBound` is the strong bound for the sets `rectangle R`. -/
theorem maximalBound_volume_iff_strongBound (G : Set (Rectangle d)) (p B : ℝ) :
    Weighted.MaximalBound volume G p B ↔ StrongBound volume rectangle G p B :=
  Iff.rfl

/-! ## Families of a product of half-open grids -/

/-- A strong bound for all rectangles of a product of half-open grids, with the boundary
convention `(lower, upper]`, gives the same bound for every family of its half-open
rectangles. -/
theorem strongBound_rectangleIco_of_subset {G : ∀ i, HalfOpenGrid (d i)}
    {E : Set (Rectangle d)} (hE : E ⊆ halfOpenGridRectangles G) {p B : ℝ}
    (h : StrongBound volume rectangle (halfOpenGridRectangles G) p B) :
    StrongBound volume rectangleIco E p B := by
  have hc : E.Countable := (halfOpenGridRectangles_countable G).mono hE
  rw [strongBound_rectangleIco_iff Measure.AbsolutelyContinuous.rfl hc]
  exact strongBound_mono_family hE hc (fun R _ => Weighted.measurableSet_rectangle R) h

/-- A `MaximalBound` for the rectangles of the product of the cube grids underlying a product
of half-open grids gives the same strong bound for every family of its half-open
rectangles. -/
theorem strongBound_rectangleIco_of_maximalBound {G : ∀ i, HalfOpenGrid (d i)}
    {E : Set (Rectangle d)} (hE : E ⊆ halfOpenGridRectangles G) {p B : ℝ}
    (h : Weighted.MaximalBound volume (gridRectangles fun i => (G i).toCubeGrid) p B) :
    StrongBound volume rectangleIco E p B :=
  strongBound_rectangleIco_of_subset hE h

/-! ## The strong entry for all dyadic rectangles -/

/-- **Strong bound for all dyadic rectangles** (the product of one-parameter dyadic maximal bounds): for `m ≥ 2` and
`1 < p ≤ 2`, every family `E` of rectangles of a product of half-open grids satisfies
`‖M_E f‖_p ≤ (p')^m ‖f‖_p`. This is the strong entry `β = m` of the first row of the table
of the estimates for the dyadic classes, with constant `K = 1`. The iterated one-parameter bound holds for
the cube grids underlying the half-open grids with the boundary convention `(lower, upper]`;
it passes to the half-open rectangles and to the subfamily `E`. -/
theorem fullGridStrong : FullGridStrong := by
  intro m d hm hd
  refine ⟨1, fun G E hE _ p hp _ => ?_⟩
  rw [one_mul, Real.rpow_natCast]
  exact strongBound_rectangleIco_of_maximalBound hE
    (LabelCounting.maximalBound_volume_gridRectangles (by omega) hd _ hp)

end

end Zygmund.DyadicFamilies.EstimateImplications
