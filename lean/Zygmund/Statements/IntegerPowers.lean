module

public import Zygmund.Statements.StrongGrowth

/-! # Integer powers in the strong norm

The integer scales of a translation-invariant family determine the growth
exponent of its maximal operator. -/

open MeasureTheory
open scoped Classical ENNReal

@[expose] public section

namespace Zygmund.Statements.IntegerPowers
open _root_.Zygmund.Specification
noncomputable section

/-- Nondecreasing labels on the coordinates in `A` realize every vector in
the `q`-label box on those coordinates. -/
def RealizesLabels {m : ℕ} (Γ : Set (Fin m → ℤ)) (A : Finset (Fin m)) (q : ℕ) : Prop :=
  ∃ l : A → (ℤ →o Fin q), ∀ w : A → Fin q, ∃ g ∈ Γ, ∀ i : A, l i (g i) = w i

/-- The integer power of a family of scales. For an infinite family it is
the largest number of coordinates on which all finite label boxes occur. -/
def scalePower {m : ℕ} (Γ : Set (Fin m → ℤ)) : ℕ :=
  if Γ.Finite then 0 else
    (Finset.univ.filter fun A : Finset (Fin m) =>
      A.Nonempty ∧ ∀ q : ℕ, 2 ≤ q → RealizesLabels Γ A q).sup Finset.card

/-- If every choice of `k+1` coordinates misses a vector for every
nondecreasing `q`-labelling, a subset of the `n`-box has at most
`C n^k` points, with `C` depending only on `m` and `q`. -/
def MissingLabelBound : Prop :=
  ∀ m q : ℕ, 2 ≤ q → ∃ C : ℕ, 0 < C ∧ ∀ k < m, ∀ n : ℕ, 0 < n →
    ∀ V : Finset (Fin m → Fin n),
      (∀ A : Finset (Fin m), A.card = k + 1 →
        ¬ RealizesLabels ((fun (v : Fin m → Fin n) i => (v i : ℤ)) '' (V : Set _)) A q) →
      V.card ≤ C * n ^ k

/-- The three comparisons of the separate integer-power proof. At fixed block dimensions the
constants may depend on the integer scale family. They are uniform over
the grid, the label range, the Lebesgue exponent and the continuous families
with the same rounded scales. -/
structure SideLengthPowerTheorem : Prop where
  /-- The number of distinct labels has growth `(1+T)^k`. -/
  dyadicCount : ∀ {m : ℕ}, 0 < m → ∀ d : Fin m → ℕ, (∀ i, 0 < d i) →
    ∀ Γ : Set (Fin m → ℤ), Γ.Nonempty → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (T : ℝ), 0 ≤ T →
      let N : ℝ := distinctCount (dyadicScaleRectangles D Γ) T
      c * (1 + T) ^ scalePower Γ ≤ N ∧ N ≤ C * (1 + T) ^ scalePower Γ
  /-- In every product dyadic grid the strong norm has power `k`. -/
  dyadicStrong : ∀ {m : ℕ}, 0 < m → ∀ d : Fin m → ℕ, (∀ i, 0 < d i) →
    ∀ Γ : Set (Fin m → ℤ), Γ.Nonempty → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ D : ∀ i, HalfOpenGrid (d i),
      let E := dyadicScaleRectangles D Γ
      StrongEstimate volume rectangleIco E (scalePower Γ) C ∧
        StrongGrowthLowerBound volume rectangleIco E (scalePower Γ) c
  /-- The continuous family consists of all translates of the given positive
  side lengths. Its exponent is computed with the ceiling of their base-two
  logarithms. -/
  continuousStrong : ∀ {m : ℕ}, 0 < m → ∀ d : Fin m → ℕ, (∀ i, 0 < d i) →
    ∀ Γ : Set (Fin m → ℤ), Γ.Nonempty → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ S : Set (Fin m → ℝ), S.Nonempty → (∀ s ∈ S, ∀ i, 0 < s i) →
      (fun (s : Fin m → ℝ) i => (⌈Real.logb 2 (s i)⌉ : ℤ)) '' S = Γ →
      let E := scaleRectangles (d := d) S
      StrongEstimate volume openRectangle E (scalePower Γ) C ∧
        StrongGrowthLowerBound volume openRectangle E (scalePower Γ) c

end

end Zygmund.Statements.IntegerPowers
