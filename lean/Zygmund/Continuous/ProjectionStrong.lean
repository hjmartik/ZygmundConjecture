module

public import Zygmund.Counting.SignedCounts.MaximalAndSparseEstimates
public import Zygmund.Continuous.Slicing.SliceCriteria
public import Zygmund.Weights.Specification.AverageAndSparsityIdentities
public import Zygmund.Continuous.GridTransport
public import Zygmund.Continuous.WeightedTransfer
import Zygmund.DependentSides.Dyadic.ProjectionUpper

/-! # Continuous strong maximal bounds from exclusions on coordinate projections. -/

open BoxIntegral MeasureTheory
open scoped ENNReal BigOperators
open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification Zygmund.Weighted
open Zygmund.DyadicFamilies.Continuous
open Zygmund.DyadicFamilies.HalfOpen.Continuous

namespace Zygmund.WeightedFamilies.Continuous

/-- Continuous strong maximal bounds from exclusions on coordinate projections. -/
public theorem projectionStrong_of_scaleExclusions (m N : ℕ) (hm : 2 ≤ m) (s A : ℝ) (hs : 1 < s) :
  ∃ C : ℝ, 0 < C ∧ ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) → ∑ i, d i = N →
    ∀ k : ℕ, 1 ≤ k → k ≤ m → ∀ S : Set (Fin m → ℝ), (∀ t ∈ S, ∀ i, 0 < t i) →
      (∀ J : Finset (Fin m), J.card = k + 1 →
        ∃ σ : Fin m → Bool, SliceCriteria.ScaleExcludesPattern (J : Set (Fin m)) σ S) →
      ∀ w : Point d → ℝ, (∀ᵐ x ∂volume, 0 < w x) → LocallyIntegrable w volume →
        rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        WeightNorm.StrongEstimateAllP (weightedMeasure w) openRectangle
          (Zygmund.DyadicFamilies.Continuous.scaleRectangles S) (k : ℝ) C := by
  obtain ⟨C, hC⟩ := _root_.Zygmund.WeightedFamilies.Dyadic.projectionStrong_upper_uniform hm N s A hs
  let D : ℝ := (8 : ℝ) ^ ((N : ℝ) * s) * A
  let B : ℝ := max C 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right C 1)
  obtain ⟨C', hC', htransfer⟩ := strongEstimateAllP_scaleRectangles_of_doubling N D B hB
  refine ⟨C', hC', ?_⟩
  intro d hd hN k hk hkm S hS hEx w hw hloc hA
  let v := positiveRepresentative w
  have hae := positiveRepresentative_ae_eq hw
  have hv := isWeight_positiveRepresentative hw hloc
  have hAv : rectangularCharacteristic s v ≤ ENNReal.ofReal A := by
    rwa [rectangularCharacteristic_congr_ae s hae]
  have hD : FamilyDoubling (weightedMeasure v) D (scaleRectangles S) := by
    have h := familyDoubling_scaleRectangles_of_ap hS hs hv hAv
    simpa only [D, hN] using h
  rw [← weightedMeasure_congr_ae hae]
  refine htransfer (k : ℝ) d hN S hS (weightedMeasure v) hD ?_
  intro τ p hp f hf
  have hex : k < m → _root_.Zygmund.DyadicFamilies.ExcludesOnSubsets (roundedFamily (d := d) τ S) k := by
    intro _
    apply excludesOnSubsets_of_excludesOnEverySubset
    intro J hJ
    obtain ⟨σ, hσ⟩ := hEx J hJ
    exact ⟨σ, SliceCriteria.roundedFamily_excludesPattern_of_scaleExcludesPattern hS hσ τ⟩
  have h := hC d hd hN k hk hkm v (ae_of_all _ hv.1) hv.2 hAv
    (fun i => roundedHalfOpenGrid (τ i)) _ (roundedFamily_subset_halfOpenGrid τ S) hex p hp f hf
  exact h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity))) le_rfl)

end Zygmund.WeightedFamilies.Continuous
