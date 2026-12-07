module

public import Zygmund.ChangeOfMeasure.EndpointWeights
public import Zygmund.Endpoint.SliceIntegration
public import Zygmund.Weights.Specification.AverageAndSparsityIdentities

/-!
# Weight representatives and sparse witnesses for the endpoint estimates

Almost everywhere equal weights have the same rectangular bounds on almost every
free-coordinate slice. A positive representative therefore preserves the slice
hypothesis and the weighted measure. For positive densities, sparse witnesses
measurable in the completed weighted measure are also measurable in the
completion of Lebesgue measure.
-/

open MeasureTheory
open scoped ENNReal

public section

namespace Zygmund.Endpoint

open Zygmund.RectangleGeometry

/-- The free-coordinate slice bound is invariant under almost everywhere equality
of the ambient weights. -/
theorem sliceApBound_congr_ae {n : ℕ} {d : Fin (n + 1) → ℕ} {s A : ℝ}
    {w w' : Point d → ℝ} (h : w =ᵐ[volume] w') :
    Specification.SliceApBound s A w ↔ Specification.SliceApBound s A w' := by
  have hslices := ae_slice_ae_eq h
  constructor
  · intro hw
    filter_upwards [hw, hslices] with t ht he
    apply apBound_iff_characteristic.mpr
    rw [← Weighted.rectangularCharacteristic_congr_ae s he]
    exact apBound_iff_characteristic.mp ht
  · intro hw
    filter_upwards [hw, hslices] with t ht he
    apply apBound_iff_characteristic.mpr
    rw [Weighted.rectangularCharacteristic_congr_ae s he]
    exact apBound_iff_characteristic.mp ht

/-- A locally integrable weight positive almost everywhere has a positive
representative with the same free-coordinate slice bound and weighted measure. -/
theorem positiveRepresentative_slice_data {n : ℕ} {d : Fin (n + 1) → ℕ} {s A : ℝ}
    {w : Point d → ℝ} (hwpos : ∀ᵐ x ∂volume, 0 < w x)
    (hw : LocallyIntegrable w volume) (hslice : Specification.SliceApBound s A w) :
    Weighted.IsWeight (Weighted.positiveRepresentative w) ∧
      Specification.SliceApBound s A (Weighted.positiveRepresentative w) ∧
      Weighted.weightedMeasure (Weighted.positiveRepresentative w) =
        Weighted.weightedMeasure w := by
  have he := Weighted.positiveRepresentative_ae_eq hwpos
  exact ⟨Weighted.isWeight_positiveRepresentative hwpos hw,
    (sliceApBound_congr_ae he).mpr hslice, Weighted.weightedMeasure_congr_ae he⟩

/-- Weighted sparse witnesses are Lebesgue-null-measurable whenever Lebesgue
measure is absolutely continuous with respect to the ambient measure. -/
theorem measureSparse_of_weighted_of_volume_ac {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {eta : ℝ} {G : Set (Rectangle d)}
    (hac : volume ≪ μ) (hsp : Weighted.MeasureSparse μ eta G) :
    Specification.MeasureSparse μ eta G := by
  obtain ⟨E, hE, hdisj⟩ := hsp
  exact ⟨E, fun R hR => ⟨(hE R hR).1.mono_ac hac, (hE R hR).2⟩, hdisj⟩

/-- For an almost everywhere positive locally integrable density, sparse witnesses
measurable in the completed weighted measure are Lebesgue-null-measurable. -/
theorem measureSparse_of_weighted_ae {m : ℕ} {d : Fin m → ℕ}
    {w : Point d → ℝ} {eta : ℝ} {G : Set (Rectangle d)}
    (hwpos : ∀ᵐ x ∂volume, 0 < w x) (hw : LocallyIntegrable w volume)
    (hsp : Weighted.MeasureSparse (Weighted.weightedMeasure w) eta G) :
    Specification.MeasureSparse (Weighted.weightedMeasure w) eta G := by
  have hrep := Weighted.isWeight_positiveRepresentative hwpos hw
  have hac : volume ≪ Weighted.weightedMeasure w := by
    rw [← Weighted.weightedMeasure_congr_ae (Weighted.positiveRepresentative_ae_eq hwpos)]
    exact volume_absolutelyContinuous_withDensity hrep.2.aestronglyMeasurable hrep.1
  exact measureSparse_of_weighted_of_volume_ac hac hsp

end Zygmund.Endpoint
