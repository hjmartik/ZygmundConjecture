module

public import Zygmund.Counting.Statement
import Zygmund.Counting.DistinctBounds
import Zygmund.Counting.WidthEndpoint
import Zygmund.Weights.Specification.AverageAndSparsityIdentities

/-! The common public estimate, obtained by taking the maximum of the three
constants from the modular, strong, and sparse bounds. -/

open MeasureTheory
open scoped ENNReal

namespace Zygmund.HalfOpen

open Zygmund.RectangleGeometry Zygmund.Weighted
open Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection

/-- The counting principle for the width and distinct-label counts of the same family. -/
public theorem dyadicLabelCountEstimates {m : ℕ} (d : Fin (m + 1) → ℕ) (hm : 2 ≤ m + 1)
    (hd : ∀ i, 0 < d i) {s A : ℝ} (hs : 1 < s) : DyadicLabelCountEstimates d s A := by
  obtain ⟨C₁, hC₁, hmod⟩ := labelCountModularEndpoint d hm hd (A := A) hs
  obtain ⟨C₂, _, hstrong⟩ := Density.strongDistinctBound d hm hd (A := A) hs
  obtain ⟨C₃, _, hsparse⟩ := Density.sparseDistinctMoments d hm hd (A := A) hs
  let C := max C₁ (max C₂ C₃)
  have h₁ : C₁ ≤ C := le_max_left _ _
  have h₂ : C₂ ≤ C := (le_max_left C₂ C₃).trans (le_max_right _ _)
  have h₃ : C₃ ≤ C := (le_max_right C₂ C₃).trans (le_max_right _ _)
  refine ⟨C, hC₁.trans_le h₁, fun w hloc hpos hchar D 𝓔 h𝓔 => ?_⟩
  let v := positiveRepresentative w
  have hv := isWeight_positiveRepresentative hpos hloc
  have hae := positiveRepresentative_ae_eq hpos
  have hvchar : rectangularCharacteristic s v ≤ ENNReal.ofReal A := by
    rw [rectangularCharacteristic_congr_ae s hae]
    exact hchar
  dsimp only
  rw [← weightedMeasure_congr_ae hae]
  refine ⟨?_, ?_, ?_⟩
  · intro f hf lam hlam
    exact (hmod v hv hvchar D 𝓔 h𝓔 f hf lam hlam).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal h₁) le_rfl)
  · intro p hp f hf
    exact (hstrong v hv hvchar D 𝓔 h𝓔 p hp f hf).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg _))) le_rfl)
  · intro G hG η hη hη1 hsp q hq
    exact (hsparse v hv hvchar D 𝓔 h𝓔 G hG η hη hη1 hsp q hq).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg _))) le_rfl)

end Zygmund.HalfOpen
