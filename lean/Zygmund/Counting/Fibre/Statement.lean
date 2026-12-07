module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Zygmund.Counting.Density.StoppingCubes

/-! The weighted product-section estimate for the retained set and its labels.
-/

open MeasureTheory
open scoped ENNReal Classical

@[expose] public section

namespace Zygmund.HalfOpen.Fibre

noncomputable section

variable {Z Y X : Type*} [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSpace X]

/-- The section in the chosen coordinate, with the remaining coordinates fixed at `z`. -/
def sectionAt (A : Set (Z × Y)) (z : Z) : Set Y :=
  Prod.mk z ⁻¹' A

/-- The product measure with the joint density `ρ`. -/
def weightedProduct (η : Measure Z) (ν : Measure Y) (ρ : Z × Y → ℝ) :
    Measure (Z × Y) :=
  (η.prod ν).withDensity fun p => ENNReal.ofReal (ρ p)

/-- The measure on the chosen coordinate with density `y ↦ ρ(z,y)`. -/
def sectionMeasure (ν : Measure Y) (ρ : Z × Y → ℝ) (z : Z) : Measure Y :=
  ν.withDensity fun y => ENNReal.ofReal (ρ (z, y))

/-- At `(z,y)`, count the stops of the projected family strictly inside `P`
that contain `y`. The density defining the stops depends only on `z`. -/
def coordinateLabel (ν : Measure Y) (ρ : Z × Y → ℝ) (E : Set (Z × Y))
    (A : Finset (Set Y)) (P : Set Y) (p : Z × Y) : ℕ :=
  Density.stoppingOverlap A (Density.setDensity (sectionMeasure ν ρ p.1) (sectionAt E p.1))
    P p.2

/-- The points of `E ∩ (U × P)` where the coordinate label is at least `n`. -/
def coordinateTail (ν : Measure Y) (ρ : Z × Y → ℝ) (E : Set (Z × Y))
    (A : Finset (Set Y)) (U : Set Z) (P : Set Y) (n : ℕ) : Set (Z × Y) :=
  (E ∩ U ×ˢ P) ∩ {p | n ≤ coordinateLabel ν ρ E A P p}

/-- The section of the tail inside the chosen cube. -/
def sectionTail (ν : Measure Y) (ρ : Z × Y → ℝ) (E : Set (Z × Y))
    (A : Finset (Set Y)) (P : Set Y) (n : ℕ) (z : Z) : Set Y :=
  (sectionAt E z ∩ P) ∩
    {y | n ≤ Density.stoppingOverlap A
      (Density.setDensity (sectionMeasure ν ρ z) (sectionAt E z)) P y}

/-- The geometric mean in the extended nonnegative reals. -/
def geometricMean (a b : ℝ≥0∞) : ℝ≥0∞ :=
  (a * b) ^ (1 / 2 : ℝ)

/-- The exact weighted Fubini formula for an arbitrary measurable set. -/
def WeightedFubini (η : Measure Z) (ν : Measure Y) (ρ : Z × Y → ℝ) : Prop :=
  ∀ B : Set (Z × Y), MeasurableSet B →
    weightedProduct η ν ρ B =
      ∫⁻ z, sectionMeasure ν ρ z (sectionAt B z) ∂η

/-- The weighted Fubini formula for the stopping tail, integrated over the
other coordinate cubes. -/
def CoordinateTailFubini (η : Measure Z) (ν : Measure Y) (ρ : Z × Y → ℝ)
    (E : Set (Z × Y)) (A : Finset (Set Y)) (U : Set Z) (P : Set Y) (n : ℕ) : Prop :=
  weightedProduct η ν ρ (coordinateTail ν ρ E A U P n) =
    ∫⁻ z in U, sectionMeasure ν ρ z (sectionTail ν ρ E A P n z) ∂η

/-- The overlap of stopping cubes on almost every fibre over `U`, with its real mass formulation. -/
def SectionTailBound (η : Measure Z) (ν : Measure Y) (ρ : Z × Y → ℝ)
    (E : Set (Z × Y)) (A : Finset (Set Y)) (U : Set Z) (P : Set Y) (n : ℕ) : Prop :=
  ∀ᵐ z ∂(η.restrict U),
    (sectionMeasure ν ρ z).real (sectionTail ν ρ E A P n z) ≤
      Density.κ ^ (n - 1) * Density.geometricMass (sectionMeasure ν ρ z) (sectionAt E z) P

/-- The integrated coordinate tail bound, before using the density threshold. -/
def IntegratedCoordinateTail (η : Measure Z) (ν : Measure Y) (ρ : Z × Y → ℝ)
    (E : Set (Z × Y)) (A : Finset (Set Y)) (U : Set Z) (P : Set Y) (n : ℕ) : Prop :=
  let μ := weightedProduct η ν ρ
  μ (coordinateTail ν ρ E A U P n) ≤ ENNReal.ofReal (Density.κ ^ (n - 1)) *
    geometricMean (μ (U ×ˢ P)) (μ (E ∩ U ×ˢ P))

/-- The dimensional choice of budget, uniform over the real density parameter. -/
def CommonBudget (m : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ K : ℝ, 0 ≤ K → ∃ T : ℕ,
    (T : ℝ) ≤ C * (K + 1) ∧ (m : ℝ) * Density.κ ^ T * (2 : ℝ) ^ (K / 2) ≤ 1 / 2

/-- Points of `B` whose label in at least one coordinate exceeds `T`. -/
def overBudget {m : ℕ} (labels : Fin m → X → ℕ) (B : Set X) (T : ℕ) : Set X :=
  B ∩ {x | ∃ i, T < labels i x}

/-- The common choice of `T` loses at most half the mass, from the coordinate
tail estimates at every positive integer. The order of quantifiers makes
the budget independent of the measures, sets and labels. -/
def CommonBudgetLoss (m : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ K : ℝ, 0 ≤ K → ∃ T : ℕ,
    (T : ℝ) ≤ C * (K + 1) ∧ (m : ℝ) * Density.κ ^ T * (2 : ℝ) ^ (K / 2) ≤ 1 / 2 ∧
    ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (B : Set X)
      (labels : Fin m → X → ℕ),
      (∀ i n, 1 ≤ n →
        μ (B ∩ {x | n ≤ labels i x}) ≤
          ENNReal.ofReal (Density.κ ^ (n - 1) * (2 : ℝ) ^ (K / 2)) * μ B) →
      μ (overBudget labels B T) ≤ ENNReal.ofReal (1 / 2) * μ B

end
end Zygmund.HalfOpen.Fibre
