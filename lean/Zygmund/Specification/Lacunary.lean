module
public import Zygmund.Specification.Main.Lacunary

public import Zygmund.Definitions.Maximal
public import Zygmund.Definitions.Weights
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Antichain

/-!
# Volume-one rectangles with a lacunary ratio

The ratio parameter `r` starts at `2^2`, so the first side-to-side ratio is `2^4`.
The endpoint upper bound uses rectangular weights,
and the lower bound is for Lebesgue measure.
-/

open Filter MeasureTheory
open scoped Classical ENNReal

@[expose] public section

namespace Zygmund.Specification

noncomputable section

/-- The logarithmic side lengths at centre `a` and half-gap `2^j`. -/
def lacunaryScaleTuple (a : ℝ) (j : ℤ) : Fin 3 → ℝ :=
  let δ := (2 : ℝ) ^ j
  ![a + δ, a - δ, -2 * a]

/-- The auxiliary lines in the incomparable cells for a lacunary log-ratio allow every integer gap exponent.
The original rectangle family only uses positive integral exponents. -/
def lacunaryLogLines : Set (Fin 3 → ℝ) :=
  {v | ∃ a : ℝ, ∃ j : ℤ, v = lacunaryScaleTuple a j}

/-- A partition of the real line by intervals in increasing order. Empty intervals
can pad a shorter partition to the requested number of labels. Such an interval
contributes no cell meeting the lacunary lines. -/
def OrderedIntervalPartition {T : ℕ} (I : Fin (T + 1) → Set ℝ) : Prop :=
  (∀ j, (I j).OrdConnected) ∧ (⋃ j, I j) = Set.univ ∧
    Pairwise (fun j k => Disjoint (I j) (I k)) ∧
    (∀ j k, j < k → ∀ a ∈ I j, ∀ b ∈ I k, a ≤ b)

/-- The incomparable cells that meet the lacunary lines number at most a constant
times `(T + 1) log(e + T)`. Each coordinate is partitioned into ordered intervals. -/
def LacunaryCellCount : Prop :=
  ∃ C > (0 : ℝ), ∀ T : ℕ, ∀ I : Fin 3 → Fin (T + 1) → Set ℝ,
    (∀ i, OrderedIntervalPartition (I i)) →
    ∀ A : Finset (Fin 3 → Fin (T + 1)),
      IsAntichain (· ≤ ·) (A : Set (Fin 3 → Fin (T + 1))) →
      ((A.filter (fun (u : Fin 3 → Fin (T + 1)) => ∃ v ∈ lacunaryLogLines, ∀ i, v i ∈ I i (u i))).card : ℝ) ≤
        C * (T + 1) * Real.log (Real.exp 1 + T)

end

end Zygmund.Specification
