module

public import Zygmund.DyadicFamilies.Estimates.GraphAndSoriaStatements
public import Zygmund.Slicing.Statements

/-! # Endpoint estimates after adjoining a free last side

The base family is rounded independently in each of the first grids. Its
Lebesgue bound has one constant for all shifts and all exponents in (1,2].
All continuous rectangles below are open. -/

open MeasureTheory
open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification
open scoped ENNReal BigOperators

@[expose] public section

namespace Zygmund.DyadicFamilies.HalfOpen.IndependentSide

/-- The uniform Lebesgue strong bound on all rounded base families. -/
def BaseStrong {n : ℕ} (d' : Fin n → ℕ) (S' : Set (Fin n → ℝ)) (β B : ℝ) : Prop :=
  ∀ τ : ∀ i, Fin (d' i) → Fin 3,
    FixedFamily.StrongEstimate volume rectangleIco (_root_.Zygmund.DyadicFamilies.Continuous.roundedFamily τ S') β B

/-- The endpoint on the family of open products whose final side ranges over all positive reals. -/
def FreeSideEndpoint {n : ℕ} {d : Fin (n + 1) → ℕ} (w : Point d → ℝ)
    (S' : Set (Fin n → ℝ)) (β C : ℝ) : Prop :=
  FixedFamily.EndpointEstimate (Weighted.weightedMeasure w) _root_.Zygmund.DyadicFamilies.Continuous.openRectangle
    (_root_.Zygmund.DyadicFamilies.Continuous.scaleRectangles (adjoinFreeSide S')) β C

/-- The endpoint under a uniform slice bound in the first blocks and
doubling on the prescribed family. The constant is uniform at fixed total dimension. -/
def DoublingEndpoint : Prop :=
  ∀ (n N : ℕ), 1 ≤ n → ∀ s A D B β : ℝ, 1 < s → 0 ≤ β →
    ∃ C : ℝ, ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
      ∀ S' : Set (Fin n → ℝ), (∀ t ∈ S', ∀ i, 0 < t i) →
        BaseStrong (fun i : Fin n => d i.castSucc) S' β B →
        ∀ w : Point d → ℝ, Weighted.IsWeight w →
          Slicing.SliceCoordinateWeight (Fin.last n) s A w →
          _root_.Zygmund.DyadicFamilies.Continuous.FamilyDoubling (Weighted.weightedMeasure w) D
            (_root_.Zygmund.DyadicFamilies.Continuous.scaleRectangles (adjoinFreeSide S')) →
          FreeSideEndpoint w S' β C

/-- The rectangular weight conclusion, uniform for a fixed exponent and characteristic bound. -/
def RectangularEndpoint : Prop :=
  ∀ (n N : ℕ), 1 ≤ n → ∀ s A B β : ℝ, 1 < s → 0 ≤ β →
    ∃ C : ℝ, ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
      ∀ S' : Set (Fin n → ℝ), (∀ t ∈ S', ∀ i, 0 < t i) →
        BaseStrong (fun i : Fin n => d i.castSucc) S' β B →
        ∀ w : Point d → ℝ, Weighted.IsWeight w →
          Weighted.rectangularCharacteristic s w ≤ ENNReal.ofReal A →
          FreeSideEndpoint w S' β C

/-- Every rectangular A∞ weight has the same endpoint power as the rounded base strong bound. -/
def AInftyEndpoint : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) →
    ∀ (S' : Set (Fin n → ℝ)), (∀ t ∈ S', ∀ i, 0 < t i) →
      ∀ B β : ℝ, 0 ≤ β → BaseStrong (fun i : Fin n => d i.castSucc) S' β B →
        ∀ w : Point d → ℝ, Weighted.RectangularAInfty w → ∃ C : ℝ, FreeSideEndpoint w S' β C

end Zygmund.DyadicFamilies.HalfOpen.IndependentSide
