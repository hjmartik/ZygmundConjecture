module

public import Zygmund.Counting.SignedCounts.Intersection
public import Zygmund.FixedFamily.Definitions
public import Zygmund.DyadicFamilies.EstimateImplications

/-! The three weighted estimates in the counting principle. For a real budget the
admissible integer labels are exactly those bounded by its natural floor. -/

open MeasureTheory
open scoped ENNReal

namespace Zygmund.HalfOpen

open Zygmund.RectangleGeometry Zygmund.Weighted
open Zygmund.DyadicFamilies (HalfOpenGrid halfOpenGridRectangles)
open Zygmund.DyadicFamilies.FixedFamily
open Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection
open Zygmund.Endpoint.Specification (setAverageMaximal)

/-- The modular, strong, and sparse estimates for the actual width and
distinct-label counts of a dyadic family. -/
@[expose] public def DyadicLabelCountEstimates {m : ℕ} (d : Fin (m + 1) → ℕ)
    (s A : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
  ∀ (w : Point d → ℝ), LocallyIntegrable w volume → (∀ᵐ x ∂volume, 0 < w x) →
    rectangularCharacteristic s w ≤ ENNReal.ofReal A →
  ∀ (D : ∀ i, HalfOpenGrid (d i)) (𝓔 : Set (Rectangle d)), 𝓔 ⊆ halfOpenGridRectangles D →
    let μ := weightedMeasure w
    (∀ (f : Point d → ℝ), LocallyIntegrable f μ → ∀ lam : ℝ, 0 < lam →
      μ {x | ENNReal.ofReal lam < setAverageMaximal μ rectangleIco 𝓔 f x} ≤
        ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (|f x| / lam) *
          (pairwiseWidthCount 𝓔 ⌊Real.logb 2 (Real.exp 1 + |f x| / lam)⌋₊ : ℝ≥0∞) ∂μ) ∧
    (∀ p : ℝ, 1 < p →
      StrongBound μ rectangleIco 𝓔 p (C * (pairwiseDistinctCount 𝓔 ⌊p / (p - 1)⌋₊ : ℝ))) ∧
    (∀ G ⊆ 𝓔, ∀ η : ℝ, 0 < η → η ≤ 1 → SetSparse μ rectangleIco η G →
      ∀ q : ℝ, 1 ≤ q →
        eLpNorm (fun x => ENNReal.ofReal η * setOverlap rectangleIco G x) (ENNReal.ofReal q) μ ≤
          ENNReal.ofReal (C * (pairwiseDistinctCount 𝓔 ⌊q⌋₊ : ℝ)) *
            μ (setShadow rectangleIco G) ^ (1 / q))

end Zygmund.HalfOpen
