module

public import Zygmund.DependentSides.MonotoneChains.Definitions
public import Zygmund.Counting.SignedCounts.Intersection
public import Zygmund.DyadicFamilies.EstimateImplications
public import Zygmund.Weights.Specification.Statements

/-!
# Incomparable vectors with two distinguished coordinates: statements

The width count for incomparable vectors with two distinguished coordinates gives
a dyadic endpoint bound in `m ≥ 4` parameters. This module states both estimates.

Coordinates are `Fin m`, so the index set `{1, …, m}` is `Finset.univ` and the
coordinate `i` in one-based indexing is `i - 1` here. A pattern on `S` is a pair
`(Ppos, Pneg)` with `Ppos ⊔ Pneg = S` (`IsPatternOn`). For vectors `u, v` the
sign `+` in coordinate `i` means `u i < v i` and `-` means `v i < u i`; a set of
vectors excludes `(Ppos, Pneg)` when no ordered pair of its members has sign `+`
on `Ppos` and `-` on `Pneg` (`TuplesExclude`). For dyadic rectangles the signs are
strict containments of the coordinate cubes of an intersecting pair
(`FamilyExcludes`), as in the dyadic containment conditions.

A label vector with entries in `{0, …, T}` is a map `Fin m → Fin (T + 1)`, compared
coordinatewise; an incomparable set is an antichain for this order. The width count
`W_ℰ(T)` is `pairwiseWidthCount ℰ T`: the largest incomparable set of label vectors
of a `T`-labelling of a finite pairwise intersecting subfamily of `ℰ`.

| Lean | Mathematical meaning |
| --- | --- |
| `twoCoordinateRest i j` | `F = {1, …, m} ∖ {i, j}` |
| `TuplesTwoCoordinateExclusions V i j` | the two exclusions (1), (2) of the incomparable vectors with two distinguished coordinates for vectors |
| `FamilyTwoCoordinateExclusions ℰ i j` | the same exclusions for a family of dyadic rectangles |
| `SoriaCountStatement` | the incomparable vectors with two distinguished coordinates, bound for incomparable `𝒜 ⊆ V` |
| `SoriaWidthCountStatement` | the incomparable vectors with two distinguished coordinates, bound for `W_ℰ(T)` |
| `DyadicSoriaUniformStatement` | the endpoint with two distinguished coordinates, constants uniform in the weight data |
| `DyadicSoriaStatement` | the endpoint with two distinguished coordinates for a rectangular `A_∞` density |

-/

open MeasureTheory

@[expose] public section

namespace Zygmund.SuccessiveMonotonicity

open Zygmund.RectangleGeometry Zygmund.Weighted Zygmund.DyadicFamilies
open Zygmund.DyadicFamilies.FixedFamily
open Zygmund.DyadicFamilies.HalfOpen.Chains.Definitions
open Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection

noncomputable section

variable {m : ℕ}

/-- The coordinates other than the two distinguished ones,
`F = {1, …, m} ∖ {i, j}`. -/
def twoCoordinateRest (i j : Fin m) : Finset (Fin m) :=
  Finset.univ \ {i, j}

/-- The exclusions of the incomparable vectors with two distinguished coordinates for a set `V` of vectors, with distinguished
coordinates `i, j` and `F = {1, …, m} ∖ {i, j}`:

1. `V` excludes `(F, {i})` on `F ∪ {i}` and `(F, {j})` on `F ∪ {j}`;
2. for each `ℓ ∈ F`, `V` excludes a pattern on `{1, …, m} ∖ {ℓ}` in which `i` and `j`
   lie in different parts. -/
def TuplesTwoCoordinateExclusions {α : Type*} [LinearOrder α] (V : Set (Fin m → α))
    (i j : Fin m) : Prop :=
  TuplesExclude V (twoCoordinateRest i j) {i} ∧
  TuplesExclude V (twoCoordinateRest i j) {j} ∧
  ∀ l ∈ twoCoordinateRest i j, ∃ Ppos Pneg : Finset (Fin m),
    IsPatternOn (Finset.univ.erase l) Ppos Pneg ∧
    ((i ∈ Ppos ∧ j ∈ Pneg) ∨ (j ∈ Ppos ∧ i ∈ Pneg)) ∧
    TuplesExclude V Ppos Pneg

/-- The exclusions of the incomparable vectors with two distinguished coordinates for a family `ℰ` of dyadic rectangles: the same
two conditions as `TuplesTwoCoordinateExclusions`, with signs given by strict
containment of the coordinate cubes of intersecting pairs. -/
def FamilyTwoCoordinateExclusions {d : Fin m → ℕ} (E : Set (Rectangle d))
    (i j : Fin m) : Prop :=
  FamilyExcludes E (twoCoordinateRest i j) {i} ∧
  FamilyExcludes E (twoCoordinateRest i j) {j} ∧
  ∀ l ∈ twoCoordinateRest i j, ∃ Ppos Pneg : Finset (Fin m),
    IsPatternOn (Finset.univ.erase l) Ppos Pneg ∧
    ((i ∈ Ppos ∧ j ∈ Pneg) ∨ (j ∈ Ppos ∧ i ∈ Pneg)) ∧
    FamilyExcludes E Ppos Pneg

/-- **Incomparable vectors with two distinguished coordinates**.
For `m ≥ 4` there is `C`, depending only on `m`, such that for every `T ≥ 0`, distinct
coordinates `i, j` and `V ⊆ {0, …, T}^m` with the two exclusions, every incomparable
`𝒜 ⊆ V` satisfies `|𝒜| ≤ C (1 + T)^{m - 5/2}`. -/
def SoriaCountStatement : Prop :=
  ∀ m : ℕ, 4 ≤ m → ∃ C : ℝ, 0 < C ∧
    ∀ (T : ℕ) (i j : Fin m), i ≠ j →
    ∀ V : Set (Fin m → Fin (T + 1)), TuplesTwoCoordinateExclusions V i j →
    ∀ A : Finset (Fin m → Fin (T + 1)), (A : Set (Fin m → Fin (T + 1))) ⊆ V →
      IsAntichain (· ≤ ·) (A : Set (Fin m → Fin (T + 1))) →
        (A.card : ℝ) ≤ C * (1 + (T : ℝ)) ^ ((m : ℝ) - 5 / 2)

/-- **The width count under the two exclusions** (the incomparable vectors with two distinguished coordinates, last sentence).
For `m ≥ 4` there is `C`, depending only on `m`, such that every family `ℰ` of
rectangles of a product of dyadic grids with the two exclusions for some distinct
`i, j` satisfies `W_ℰ(T) ≤ C (1 + T)^{m - 5/2}` for every `T ≥ 0`. -/
def SoriaWidthCountStatement : Prop :=
  ∀ m : ℕ, 4 ≤ m → ∃ C : ℝ, 0 < C ∧
    ∀ (d : Fin m → ℕ) (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)),
      E ⊆ gridRectangles D →
    ∀ i j : Fin m, i ≠ j → FamilyTwoCoordinateExclusions E i j →
    ∀ T : ℕ, (pairwiseWidthCount E T : ℝ) ≤ C * (1 + (T : ℝ)) ^ ((m : ℝ) - 5 / 2)

/-- **Endpoint with two distinguished coordinates**, with the
constant uniform in the weight data. For `m ≥ 4`, positive block dimensions `d`,
`s > 1` and `A`, there is `C` such that for every weight `w` with rectangular
characteristic `[w]_{A_s} ≤ A`, every product `D` of half-open dyadic grids and every
family `ℰ` of its rectangles with the two exclusions for some distinct `i, j`,
`μ{M_{ℰ,μ} f > λ} ≤ C ∫ (|f|/λ) [log(e + |f|/λ)]^{m - 5/2} dμ` for `dμ = w dx`, every
locally integrable `f` and `λ > 0`. -/
def DyadicSoriaUniformStatement : Prop :=
  ∀ m : ℕ, 4 ≤ m → ∀ d : Fin m → ℕ, (∀ i, 0 < d i) → ∀ s A : ℝ, 1 < s →
    ∃ C : ℝ, 0 < C ∧
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d)), E ⊆ halfOpenGridRectangles D →
    ∀ i j : Fin m, i ≠ j → FamilyTwoCoordinateExclusions E i j →
      EndpointEstimate (weightedMeasure w) rectangleIco E ((m : ℝ) - 5 / 2) C

/-- **Endpoint with two distinguished coordinates**. For `m ≥ 4`,
positive block dimensions `d` and a density `w` in rectangular `A_∞`, there is `C_μ`
such that every family `ℰ` of rectangles of a product of half-open dyadic grids with the
two exclusions for some distinct `i, j` satisfies
`μ{M_{ℰ,μ} f > λ} ≤ C_μ ∫ (|f|/λ) [log(e + |f|/λ)]^{m - 5/2} dμ` for `dμ = w dx`,
every locally integrable `f` and `λ > 0`. -/
def DyadicSoriaStatement : Prop :=
  ∀ m : ℕ, 4 ≤ m → ∀ d : Fin m → ℕ, (∀ i, 0 < d i) →
    ∀ w : Point d → ℝ, RectangularAInfty w → ∃ C : ℝ, 0 < C ∧
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d)), E ⊆ halfOpenGridRectangles D →
    ∀ i j : Fin m, i ≠ j → FamilyTwoCoordinateExclusions E i j →
      EndpointEstimate (weightedMeasure w) rectangleIco E ((m : ℝ) - 5 / 2) C

end

end Zygmund.SuccessiveMonotonicity
