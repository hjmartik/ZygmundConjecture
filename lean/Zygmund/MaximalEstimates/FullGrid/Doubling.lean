module

public import Zygmund.MaximalEstimates.FullGrid.Continuous
import Zygmund.DependentSides.IndependentSide.Slices

open BoxIntegral MeasureTheory Set
open scoped ENNReal

namespace Zygmund.HalfOpen.FullGrid

open Zygmund.RectangleGeometry Zygmund.Weighted
open Zygmund.Endpoint.Specification (IsCubeProduct concentricDilate)
open Zygmund.DyadicFamilies.Continuous
open Zygmund.DyadicFamilies.HalfOpen.GraphFamilies (allOpenProducts)

variable {m : ℕ} {d : Fin m → ℕ}

private noncomputable def doubleRectangle (R : Rectangle d) : Rectangle d := fun i =>
  ⟨fun j => (3 * (R i).lower j - (R i).upper j) / 2,
    fun j => (3 * (R i).upper j - (R i).lower j) / 2,
    fun j => by linarith [(R i).lower_lt_upper j]⟩

/-- A rectangular `A_s` weight is doubling on the full family of open products
of cubes. The bound follows from the lower density inequality on the double. -/
public theorem familyDoubling_of_rectangularAp {s A : ℝ} {w : Point d → ℝ}
    (hs : 1 < s) (hw : IsWeight w) (hA : rectangularCharacteristic s w ≤ ENNReal.ofReal A) :
    FamilyDoubling (weightedMeasure w) ((8 : ℝ) ^ (((∑ i, d i : ℕ) : ℝ) * s) * A)
      (allOpenProducts d) := by
  have hAp : RectangularAp s w := ⟨hs, hw, hA.trans_lt ENNReal.ofReal_lt_top⟩
  apply familyDoubling_iff.mpr
  rintro R ⟨l, _, hl⟩
  have hcube : IsCubeProduct (doubleRectangle R) := by
    intro i j k
    dsimp [doubleRectangle]
    linarith [hl i j, hl i k]
  have hside : ∀ i j,
      (((doubleRectangle R i).lower j < (R i).lower j ∧
        (R i).upper j < (doubleRectangle R i).upper j) ∧
      (doubleRectangle R i).upper j - (doubleRectangle R i).lower j <
        8 * ((R i).upper j - (R i).lower j)) := by
    intro i j
    dsimp [doubleRectangle]
    have h := (R i).lower_lt_upper j
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  have hsub : concentricDilate 2 R ⊆ rectangleIco (doubleRectangle R) := by
    intro x hx i j
    have h : |x (finSigmaFinEquiv (n := d) ⟨i, j⟩) -
        ((R i).lower j + (R i).upper j) / 2| <
        2 * (((R i).upper j - (R i).lower j) / 2) := hx i j
    rw [abs_lt] at h
    dsimp [doubleRectangle]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  calc
    _ ≤ weightedMeasure w (rectangleIco (doubleRectangle R)) := measure_mono hsub
    _ ≤ _ := (weightedMeasure_rectangleIco_le hAp hcube hside).trans
      (by rw [ENNReal.ofReal_mul (by positivity)]; gcongr)

/-- The independent-factor proof gives the intrinsic continuous full-grid
`L²` estimate for a full rectangular `A_s` weight. -/
public theorem continuousFullGridL2_of_rectangularAp {n : ℕ} (hn : 1 ≤ n)
    (d : Fin (n + 1) → ℕ) (hd : ∀ i, 0 < d i) {s A : ℝ} (hs : 1 < s) :
    ∃ B : ℝ, 0 < B ∧ ∀ w : Point d → ℝ, IsWeight w →
      rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      _root_.Zygmund.DyadicFamilies.FixedFamily.StrongBound (weightedMeasure w) openRectangle (allOpenProducts d) 2 B := by
  obtain ⟨B, hB, hproof⟩ := continuousFullGridL2ByIndependentFactor hn d hd (A := A) hs
    ((8 : ℝ) ^ (((∑ i, d i : ℕ) : ℝ) * s) * A)
  refine ⟨B, hB, fun w hw hA => ?_⟩
  apply hproof (Fin.last n) w hw
  · exact sliceApBoundAt_iff_sliceCoordinateWeight.mpr
      (_root_.Zygmund.DyadicFamilies.HalfOpen.IndependentSide.rectangularWeight_lastSlice hn hd hs hw hA)
  · exact familyDoubling_of_rectangularAp hs hw hA

end Zygmund.HalfOpen.FullGrid
