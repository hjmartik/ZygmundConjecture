module

public import Zygmund.Continuous.DoublingTransfer
public import Zygmund.DyadicFamilies.EstimateImplications
public import Zygmund.Weights.Specification.Statements
public import Zygmund.FixedFamily.Implications.FullGridStrong
import Zygmund.MaximalEstimates.FullGrid.Doubling

/-! The original family is doubling for a rectangular weight. The rounded families
use the half-open grids of the dyadic estimates. -/

open MeasureTheory
open scoped ENNReal BigOperators
open Zygmund.RectangleGeometry Zygmund.Weighted
open Zygmund.DyadicFamilies (HalfOpenGrid halfOpenGridRectangles)
open Zygmund.DyadicFamilies.Continuous
open Zygmund.DyadicFamilies.HalfOpen.Continuous

namespace Zygmund.WeightedFamilies.Continuous

/-- The half-open grid underlying each choice of rounded cubes. -/
@[expose] public def roundedHalfOpenGrid {d : ℕ} (τ : Fin d → Fin 3) : HalfOpenGrid d :=
  _root_.Zygmund.DyadicFamilies.EstimateImplications.halfOpenGridOfIcoGrid (Endpoint.shiftedGrid τ) (Endpoint.icoGrid_shiftedGrid τ)

/-- The rounded family belongs to that product grid. -/
public theorem roundedFamily_subset_halfOpenGrid {m : ℕ} {d : Fin m → ℕ}
    (τ : ∀ i, Fin (d i) → Fin 3) (S : Set (Fin m → ℝ)) :
    roundedFamily τ S ⊆ halfOpenGridRectangles (fun i => roundedHalfOpenGrid (τ i)) := by
  rintro R ⟨t, _, hR⟩ i
  exact ⟨_root_.Zygmund.RectangleGeometry.rounding (t i), hR i⟩

/-- Rectangular weights are doubling on every positive prescribed family. -/
public theorem familyDoubling_scaleRectangles_of_ap {m : ℕ} {d : Fin m → ℕ}
    {S : Set (Fin m → ℝ)} (hS : ∀ t ∈ S, ∀ i, 0 < t i)
    {s A : ℝ} (hs : 1 < s) {w : Point d → ℝ} (hw : IsWeight w)
    (hA : rectangularCharacteristic s w ≤ ENNReal.ofReal A) :
    FamilyDoubling (weightedMeasure w) ((8 : ℝ) ^ (((∑ i, d i : ℕ) : ℝ) * s) * A)
      (scaleRectangles S) := by
  intro R hR
  obtain ⟨u, hu, hside⟩ := hR
  exact _root_.Zygmund.HalfOpen.FullGrid.familyDoubling_of_rectangularAp hs hw hA R ⟨u, hS u hu, hside⟩

/-- A strong bound uniform over the adjacent dyadic grids gives the same strong power
for the continuous family under family doubling. -/
public theorem strongEstimateAllP_scaleRectangles_of_doubling (N : ℕ) (D C : ℝ)
    (hC : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ (β : ℝ) {m : ℕ} (d : Fin m → ℕ), ∑ i, d i = N →
      ∀ (S : Set (Fin m → ℝ)), (∀ t ∈ S, ∀ i, 0 < t i) →
      ∀ (μ : Measure (Point d)), FamilyDoubling μ D (scaleRectangles S) →
      (∀ τ : ∀ i, Fin (d i) → Fin 3, WeightNorm.StrongEstimateAllP μ rectangleIco
        (roundedFamily τ S) β C) →
      WeightNorm.StrongEstimateAllP μ openRectangle (scaleRectangles S) β B := by
  obtain ⟨K, hK, htransfer⟩ := continuousTransfer_doubling_uniform N D
  refine ⟨(3 : ℝ) ^ N * K * C, by positivity, fun β {_} d hN S hS μ hD hF => ?_⟩
  rw [← hN]
  exact ExactTransfer.strongEstimateAllP_scaleRectangles_of_ae_domination
    (zero_le_one.trans hK) hC.le
    (fun f _ => ae_of_all _ ((htransfer d hN S hS μ hD).1 f)) hF

end Zygmund.WeightedFamilies.Continuous
