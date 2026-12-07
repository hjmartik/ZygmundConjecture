module

public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# From local overlap to the moment bound

The overlap and shadow are formed from a countable family of measurable sets. A dyadic
subfamily supplies this data by taking the subtype of member rectangles as the index type.
The sums and the norm take values in the extended nonnegative reals.
-/

open MeasureTheory
open scoped ENNReal Classical

@[expose] public section

namespace Zygmund.HalfOpen

noncomputable section

/-- The union of the sets of the family. -/
def familyShadow {ι X : Type*} (I : ι → Set X) : Set X := ⋃ i, I i

/-- The sum of the indicators of the member sets. -/
def familyOverlap {ι X : Type*} (I : ι → Set X) (x : X) : ℝ≥0∞ :=
  ∑' i, (I i).indicator (fun _ => 1) x

/-- Indices whose relative density in `E` is at least `2⁻ᴷ`, written without division. -/
def densityIndices {ι X : Type*} [MeasurableSpace X] (μ : Measure X)
    (I : ι → Set X) (E : Set X) (K : ℝ) : Set ι :=
  {i | ENNReal.ofReal ((2 : ℝ) ^ (-K)) * μ (I i) ≤ μ (E ∩ I i)}

/-- Measurable sparse pieces in the completion of the measure. -/
def SparsePieces {ι X : Type*} [MeasurableSpace X] (μ : Measure X)
    (I : ι → Set X) (η : ℝ) : Prop :=
  ∃ S : ι → Set X, (∀ i, NullMeasurableSet (S i) μ ∧ S i ⊆ I i ∧
    ENNReal.ofReal η * μ (I i) ≤ μ (S i)) ∧ Pairwise (Function.onFun Disjoint S)

/-- The local density bound tested at every nonnegative real density parameter. -/
def LocalOverlapBound {ι X : Type*} [MeasurableSpace X] (μ : Measure X)
    (I : ι → Set X) (A : ℝ → ℝ) : Prop :=
  ∀ (E : Set X), NullMeasurableSet E μ → μ E < ⊤ → ∀ K : ℝ, 0 ≤ K →
    ∑' i : densityIndices μ I E K, μ (E ∩ I i) ≤ ENNReal.ofReal (A K) * μ E

/-- The series over positive density levels written with indices `j + 1`. -/
def momentSeries (A : ℝ → ℝ) (q : ℝ) : ℝ≥0∞ :=
  ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (j + 1) * ENNReal.ofReal (A (((j + 1 : ℕ) : ℝ) * q))

/-- The passage from local overlap to L^q, with absolute constant 4 and arbitrary real `1 ≤ q < ∞`. -/
def LocalOverlapMoment : Prop :=
  ∀ {ι X : Type*} [Countable ι] [MeasurableSpace X]
    (μ : Measure X) (I : ι → Set X), (∀ i, MeasurableSet (I i)) →
    ∀ η : ℝ, 0 < η → η ≤ 1 → SparsePieces μ I η →
    ∀ A : ℝ → ℝ, (∀ K : ℝ, 0 ≤ K → 1 ≤ A K) → MonotoneOn A (Set.Ici 0) →
    LocalOverlapBound μ I A → ∀ q : ℝ, 1 ≤ q →
    eLpNorm (familyOverlap I) (ENNReal.ofReal q) μ ≤
      4 * (ENNReal.ofReal η) ^ (-(1 / q)) * (μ (familyShadow I)) ^ (1 / q) * momentSeries A q

end

end Zygmund.HalfOpen
