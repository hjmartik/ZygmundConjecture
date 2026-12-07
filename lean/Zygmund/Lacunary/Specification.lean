module

public import Zygmund.Continuous.PrescribedCover

open MeasureTheory
open scoped ENNReal

namespace Zygmund.Lacunary

open Zygmund.RectangleGeometry
open Zygmund.DyadicFamilies.Continuous
open Zygmund.Endpoint.Specification

/-- The three side lengths at scale `s` and ratio `2^(2^j)`. -/
@[expose] public noncomputable def lacunarySideLengths (s : ℝ) (j : ℕ) : Fin 3 → ℝ :=
  let r : ℝ := 2 ^ ((2 : ℕ) ^ j)
  ![r * s, s / r, (s ^ 2)⁻¹]

/-- The side-length tuples of the lacunary volume-one estimate. The ratio index starts at one. -/
@[expose] public def lacunarySides : Set (Fin 3 → ℝ) :=
  {l | ∃ s > (0 : ℝ), ∃ j : ℕ, 1 ≤ j ∧ l = lacunarySideLengths s j}

/-- All translates of the rectangles with these side lengths. -/
@[expose] public def lacunaryFamily : Set (Rectangle (fun _ : Fin 3 => 1)) :=
  scaleRectangles lacunarySides

/-- The weak endpoint estimate for the lacunary family with integrand `Θ` and constant `B`. -/
@[expose] public def LacunaryEndpointBound
    (μ : Measure (Point (fun _ : Fin 3 => 1))) (Θ : ℝ → ℝ) (B : ℝ) : Prop :=
  ∀ f : Point (fun _ : Fin 3 => 1) → ℝ, LocallyIntegrable f μ → ∀ lam : ℝ, 0 < lam →
    μ {x | ENNReal.ofReal lam < setAverageMaximal μ openRectangle lacunaryFamily f x} ≤
      ENNReal.ofReal B * ∫⁻ x, ENNReal.ofReal (Θ (|f x| / lam)) ∂μ

end Zygmund.Lacunary
