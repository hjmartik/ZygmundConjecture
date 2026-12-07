module

public import Zygmund.Definitions.Weights
import Zygmund.Proofs.RectangularCharacteristic
import Zygmund.DependentSides.IndependentSide.Slices
import Zygmund.Slicing.SingletonSignEndpoint
import Zygmund.ChangeOfMeasure.EndpointRepresentatives

/-! # The complementary-slice characteristic of a rectangular weight -/

namespace Zygmund.Proofs

open MeasureTheory Zygmund.Specification
open scoped ENNReal

/-- The rectangular characteristic of almost every slice obtained by fixing the last
block is bounded by the same constant as the characteristic of the full weight. -/
public theorem sliceApBoundAtLast_of_apBound {n : ℕ} {d : Fin (n + 1) → ℕ}
    (hn : 1 ≤ n) (hd : ∀ i, 0 < d i) {s A : ℝ} (hs : 1 < s)
    {w : Point d → ℝ} (hw : IsWeight w) (hA : ApBound s A w) :
    SliceApBoundAt (Fin.last n) s A w := by
  let v := Zygmund.Weighted.positiveRepresentative w
  have hv := Zygmund.Weighted.isWeight_positiveRepresentative hw.2 hw.1
  have he := Zygmund.Weighted.positiveRepresentative_ae_eq hw.2
  have hAv : Zygmund.Weighted.rectangularCharacteristic s v ≤ ENNReal.ofReal A := by
    rw [Zygmund.Weighted.rectangularCharacteristic_congr_ae s he,
      ← rectangularCharacteristic_eq_library]
    exact hA
  have hslice := Zygmund.DyadicFamilies.HalfOpen.IndependentSide.rectangularWeight_lastSlice
    hn hd hs hv hAv
  have hwSlice := (Zygmund.Endpoint.sliceApBound_congr_ae he).mp
    (Zygmund.SingletonSlices.sliceCoordinateWeight_last_iff_sliceApBound.mp hslice)
  have hlib := Zygmund.SingletonSlices.sliceCoordinateWeight_last_iff_sliceApBound.mpr hwSlice
  filter_upwards [hlib] with t ht
  exact (rectangularCharacteristic_eq_library _ _).le.trans ht

end Zygmund.Proofs
