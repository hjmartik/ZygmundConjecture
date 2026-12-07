module

public import Zygmund.Definitions.Maximal
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Rectangular weights

The rectangular characteristic uses all products of cubes and Lebesgue averages.
The density defines the measure used in the geometric maximal operator.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.Specification

noncomputable section

variable {m : ℕ} {d : Fin m → ℕ}

/-- The measure `dμ = w dx`: Lebesgue measure with density `w`. -/
def weightedMeasure (w : Point d → ℝ) : Measure (Point d) :=
  volume.withDensity fun x => ENNReal.ofReal (w x)

/-- The rectangular characteristic
`[w]_{A_s} = sup_R ⟨w⟩_R ⟨w^{-1/(s-1)}⟩_R^{s-1}`, the supremum over all products of
axis-parallel cubes, with Lebesgue averages. The value lies in `[0, ∞]`. -/
def rectangularCharacteristic (s : ℝ) (w : Point d → ℝ) : ℝ≥0∞ :=
  ⨆ R ∈ cubeRectangles d,
    setAverage volume (openRectangle R) (fun x => ENNReal.ofReal (w x)) *
      setAverage volume (openRectangle R) (fun x => ENNReal.ofReal (w x ^ (-(s - 1)⁻¹))) ^ (s - 1)

/-- A locally integrable density that is positive almost everywhere for Lebesgue measure. -/
def IsWeight (w : Point d → ℝ) : Prop :=
  LocallyIntegrable w volume ∧ ∀ᵐ x ∂volume, 0 < w x

/-- A rectangular `A_s` characteristic bound for the given density. -/
def ApBound (s A : ℝ) (w : Point d → ℝ) : Prop :=
  rectangularCharacteristic s w ≤ ENNReal.ofReal A

/-- `w ∈ A_s` (rectangular), for an exponent `s > 1`. -/
def RectangularAp (s : ℝ) (w : Point d → ℝ) : Prop :=
  1 < s ∧ IsWeight w ∧ rectangularCharacteristic s w < ⊤

/-- `w ∈ A_∞ = ⋃_{s>1} A_s` (rectangular). -/
def RectangularAInfty (w : Point d → ℝ) : Prop :=
  ∃ s, RectangularAp s w

/-- On almost every slice obtained by fixing the last factor, the rectangular
`A_s` characteristic of the remaining density is at most `A`. -/
def SliceApBound {n : ℕ} {d : Fin (n + 1) → ℕ} (s A : ℝ) (w : Point d → ℝ) : Prop :=
  ∀ᵐ t ∂(volume : Measure (Fin (d (Fin.last n)) → ℝ)),
    ApBound s A (fun x' : Point (fun i : Fin n => d i.castSucc) => w (appendLastPoint x' t))

/-- Rectangular `A_s` control with bound `A` off block `j`, on almost every slice. -/
def SliceApBoundAt {n : ℕ} {d : Fin (n + 1) → ℕ} (j : Fin (n + 1)) (s A : ℝ)
    (w : Point d → ℝ) : Prop :=
  ∀ᵐ t ∂(volume : Measure (Fin (d j) → ℝ)),
    ApBound s A (fun x' : Point (fun k : Fin n => d (j.succAbove k)) => w (insertBlock j x' t))

end

end Zygmund.Specification
