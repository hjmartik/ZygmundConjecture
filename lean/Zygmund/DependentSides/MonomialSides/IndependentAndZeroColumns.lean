module

public import Zygmund.DyadicFamilies.Estimates.GraphAndSoriaBounds

/-! # Endpoint estimates with a free fifth side or a zero monomial column

The fifth side in the Soria family is independent. In the monomial families
an arbitrary column indexed by a free side may vanish on every dependent
coordinate. In each product grid the integer exponent equations determine
the rectangle family directly. -/

open MeasureTheory
open Zygmund.RectangleGeometry Zygmund.Weighted
open scoped ENNReal BigOperators

@[expose] public section

namespace Zygmund.DyadicFamilies.HalfOpen.MonomialSides

/-- The all-exponent weighted strong estimate in the continuous estimates with an independent side. -/
def IndependentSoriaStrong : Prop :=
  ∀ d : Fin 5 → ℕ, (∀ i, 0 < d i) → ∀ s A : ℝ, 1 < s → ∃ C : ℝ,
    ∀ phi chi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ),
      Monotone phi → Monotone chi →
      ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        ∀ p : ℝ, 1 < p →
          FixedFamily.StrongBound (weightedMeasure w) _root_.Zygmund.DyadicFamilies.Continuous.openRectangle
            (_root_.Zygmund.DyadicFamilies.Continuous.scaleRectangles (adjoinFreeSide (_root_.Zygmund.DyadicFamilies.Continuous.soriaScales phi chi)))
            p (C * (p / (p - 1)) ^ 3)

/-- The family of integer exponent tuples satisfying the equations in the monomial family estimates. -/
def integerMonomialTuples {m : ℕ} (k : ℕ) (a : Fin m → Fin m → ℤ) : Set (Fin m → ℤ) :=
  {u | ∀ j : Fin m, k ≤ (j : ℕ) →
    u j = ∑ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < k), a j i * u i}

/-- The zero-column weighted endpoint for all continuous real monomial families. -/
def RealZeroColumn : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), (∀ i, 0 < d i) → ∀ k : ℕ, 1 ≤ k → k < m →
    ∀ s A : ℝ, 1 < s → ∃ C : ℝ, ∀ a : Fin m → Fin m → ℝ,
      (∃ i : Fin m, (i : ℕ) < k ∧ ∀ j : Fin m, k ≤ (j : ℕ) → a j i = 0) →
      ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        FixedFamily.EndpointEstimate (weightedMeasure w) _root_.Zygmund.DyadicFamilies.Continuous.openRectangle
          (_root_.Zygmund.DyadicFamilies.Continuous.scaleRectangles (_root_.Zygmund.DyadicFamilies.Continuous.monomialScales k a)) ((k : ℝ) - 1) C

/-- In every product grid the two realizations of the monomial exponent equations coincide. -/
def IntegerGridIdentity : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), (∀ i, 0 < d i) → ∀ (k : ℕ) (a : Fin m → Fin m → ℤ)
    (D : ∀ i, CubeGrid (d i)),
      _root_.Zygmund.DyadicFamilies.Continuous.dyadicScaleRectangles D
          (_root_.Zygmund.DyadicFamilies.Continuous.monomialScales k fun j i => (a j i : ℝ)) =
        _root_.Zygmund.DyadicFamilies.scaleRectangles D (integerMonomialTuples k a)

/-- The zero-column weighted endpoint in each product grid. -/
def IntegerZeroColumn : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), (∀ i, 0 < d i) → ∀ k : ℕ, 1 ≤ k → k < m →
    ∀ s A : ℝ, 1 < s → ∃ C : ℝ, ∀ (a : Fin m → Fin m → ℤ) (D : ∀ i, CubeGrid (d i)),
      (∃ i : Fin m, (i : ℕ) < k ∧ ∀ j : Fin m, k ≤ (j : ℕ) → a j i = 0) →
      ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        FixedFamily.EndpointEstimate (weightedMeasure w) rectangle
          (_root_.Zygmund.DyadicFamilies.scaleRectangles D (integerMonomialTuples k a)) ((k : ℝ) - 1) C

/-- All-p weighted strong upper bounds and the Lebesgue endpoint obstruction
on the dyadic family with integer exponents. -/
def IntegerGridBounds : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), (∀ i, 0 < d i) → ∀ k : ℕ, 1 ≤ k → k < m →
    (∀ s A : ℝ, 1 < s → ∃ C : ℝ, ∀ (a : Fin m → Fin m → ℤ) (D : ∀ i, CubeGrid (d i)),
      ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        ∀ p : ℝ, 1 < p → FixedFamily.StrongBound (weightedMeasure w) rectangle
          (_root_.Zygmund.DyadicFamilies.scaleRectangles D (integerMonomialTuples k a)) p (C * (p / (p - 1)) ^ k)) ∧
    ∀ (a : Fin m → Fin m → ℤ) (D : ∀ i, CubeGrid (d i)),
      (∃ i : Fin m, (i : ℕ) < k ∧ ∀ j : Fin m, k ≤ (j : ℕ) → a j i = 0) →
      ∀ α C : ℝ, 0 ≤ α →
        FixedFamily.EndpointEstimate volume rectangle (_root_.Zygmund.DyadicFamilies.scaleRectangles D (integerMonomialTuples k a)) α C →
          (k : ℝ) - 1 ≤ α

end Zygmund.DyadicFamilies.HalfOpen.MonomialSides
