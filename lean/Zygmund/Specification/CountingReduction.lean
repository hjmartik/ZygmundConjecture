module

public import Zygmund.Specification.CountingOverlap

/-! # Density levels and integration of retained pieces -/

open MeasureTheory
open scoped BigOperators Classical ENNReal

@[expose] public section

namespace Zygmund.Specification

noncomputable section

variable {m : ℕ} {d : Fin m → ℕ}

/-- The density cutoff in the geometric level decomposition absorbs three quarters
of the original sum of rectangle masses. -/
def CountingLevelDecomposition : Prop :=
  ∀ {m : ℕ} {d : Fin m → ℕ} (μ : Measure (Point d)) [IsLocallyFiniteMeasure μ]
    (G : Finset (Rectangle d)) (f : Point d → ℝ), AEMeasurable f μ →
    (∀ x, 0 ≤ f x) →
    (∀ R ∈ G, 1 < setAverage μ (rectangleIco R) fun x => ENNReal.ofReal (f x)) →
    let F (j : ℕ) := setShadow rectangleIco (G : Set (Rectangle d)) ∩
      {x | (2 : ℝ) ^ ((j : ℤ) - 1) ≤ f x ∧ f x < (2 : ℝ) ^ j}
    (∑ R ∈ G, μ (rectangleIco R)) ≤ 4 * ∑' j : ℕ,
      (2 : ℝ≥0∞) ^ j * densityMassSum μ (G : Set (Rectangle d)) (F j) (2 * j + 3)

/-- Integrating the overlap of retained pieces bounds the sum of intersection masses. -/
def RetainedPiecesIntegral : Prop :=
  ∀ {m : ℕ} {d : Fin m → ℕ} (μ : Measure (Point d)) [IsLocallyFiniteMeasure μ]
    (H : Finset (Rectangle d)) (F : Set (Point d)) (Y : Rectangle d → Set (Point d)) (B : ℝ),
    0 ≤ B → (∀ R ∈ H, NullMeasurableSet (Y R) μ ∧ Y R ⊆ F ∩ rectangleIco R ∧
      (1 / 4 : ℝ≥0∞) * μ (F ∩ rectangleIco R) ≤ μ (Y R)) →
    (∀ᵐ x ∂μ, (∑ R ∈ H, (Y R).indicator (fun _ => (1 : ℝ≥0∞)) x) ≤ ENNReal.ofReal B) →
    (∑ R ∈ H, μ (F ∩ rectangleIco R)) ≤ ENNReal.ofReal (4 * B) * μ F

end

end Zygmund.Specification
