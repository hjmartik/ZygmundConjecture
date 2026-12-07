module

public import Zygmund.DependentSides.IndependentSide.Bounds
public import Zygmund.Continuous.Slicing.WeightNorm

/-! # Adjoining an independent side to a continuous family -/

open MeasureTheory
open scoped BigOperators ENNReal
open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification
open Zygmund.DyadicFamilies Zygmund.DyadicFamilies.Continuous Zygmund.DyadicFamilies.HalfOpen
open Zygmund.DyadicFamilies.HalfOpen.Continuous.WeightNorm
open Zygmund.DyadicFamilies.HalfOpen.IndependentSide

namespace Zygmund.WeightedFamilies.Continuous

/-- A uniform operator-norm bound on the rounded base families gives the endpoint
with the same logarithmic power after adjoining a last independent side. -/
public theorem independentSide_endpoint (n N : ℕ) (hn : 1 ≤ n)
    (s A D B β : ℝ) (hs : 1 < s) (hβ : 0 ≤ β) :
    ∃ C : ℝ, ∀ (d : Fin (n + 1) → ℕ), (∀ i, 0 < d i) → ∑ i, d i = N →
      ∀ S' : Set (Fin n → ℝ), (∀ t ∈ S', ∀ i, 0 < t i) →
        (∀ (τ : ∀ i : Fin n, Fin (d i.castSucc) → Fin 3) (p : ℝ), 1 < p → p ≤ 2 →
          maximalOpNorm volume rectangleIco
            (roundedFamily (d := fun i : Fin n => d i.castSucc) τ S') p ≤
              ENNReal.ofReal (B * (p / (p - 1)) ^ β)) →
        ∀ w : Point d → ℝ, Weighted.IsWeight w →
          Slicing.SliceCoordinateWeight (Fin.last n) s A w →
          FamilyDoubling (Weighted.weightedMeasure w) D (scaleRectangles (adjoinFreeSide S')) →
          FreeSideEndpoint w S' β C := by
  obtain ⟨C, hC⟩ := independentSide.1 n N hn s A D (max B 1) β hs hβ
  refine ⟨C, fun d hd hN S' hS' hNorm w hw hslice hD =>
    hC d hd hN S' hS' (fun τ p hp hp₂ => ?_) w hw hslice hD⟩
  have hp' : 0 < p / (p - 1) := div_pos (zero_lt_one.trans hp) (sub_pos.2 hp)
  have hBp : 0 < max B 1 * (p / (p - 1)) ^ β :=
    mul_pos (zero_lt_one.trans_le (le_max_right _ _)) (Real.rpow_pos_of_pos hp' _)
  exact strongBound_of_maximalOpNorm_le (zero_lt_one.trans hp) hBp
    ((hNorm τ p hp hp₂).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hp'.le _))))

end Zygmund.WeightedFamilies.Continuous
