module

public import Zygmund.Rectangles.Definitions
public import Zygmund.MartingaleEstimates.MaximalFormulas
public import Zygmund.MaximalEstimates.Euclidean
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Real-integral maximal functions

Local integrability identifies the nonnegative averages in the common maximal
function `maximal` with the real absolute means used by the proof library.

-/

open BoxIntegral MeasureTheory
open scoped BigOperators ENNReal Classical

@[expose] public section

namespace Zygmund.Dyadic.Specification

open Zygmund.RectangleGeometry

noncomputable section

/-- Integrability on the selected rectangles identifies the nonnegative
averages with real absolute means before taking their supremum. -/
theorem maximal_eq_euclidean_of_integrableOn {m : ℕ} {d : Fin m → ℕ}
    (G : Set (∀ i, Box (Fin (d i)))) (f : (Fin (∑ i, d i) → ℝ) → ℝ)
    (hf : ∀ R ∈ G, IntegrableOn f
      (Geometry.flatProductBox R : Set (Fin (∑ i, d i) → ℝ)) volume) :
    maximal G f = _root_.Zygmund.Dyadic.euclideanFamilyMaximal G f := by
  rw [maximal_eq_iSup_indicator]
  funext x
  unfold _root_.Zygmund.Dyadic.euclideanFamilyMaximal
  congr 1
  funext R
  rw [Geometry.rectangle_eq_flatProductBox]
  have hv : volume (Geometry.flatProductBox R.1 : Set (Fin (∑ i, d i) → ℝ)) < ∞ := by
    rw [Geometry.volume_flatProductBox]
    exact Geometry.productRectangle_volume_lt_top R.1
  have hvpos : 0 < volume.real
      (Geometry.flatProductBox R.1 : Set (Fin (∑ i, d i) → ℝ)) := by
    rw [Measure.real, Geometry.volume_flatProductBox]
    exact Geometry.productRectangle_volume_pos R.1
  by_cases hx : x ∈ (Geometry.flatProductBox R.1 : Set (Fin (∑ i, d i) → ℝ))
  · simp only [Set.indicator_of_mem hx]
    rw [ENNReal.ofReal_div_of_pos hvpos,
      ofReal_integral_eq_lintegral_ofReal (hf R.1 R.2).abs
        (Filter.Eventually.of_forall (fun y => abs_nonneg (f y))),
      Measure.real, ENNReal.ofReal_toReal hv.ne]
  · simp only [Set.indicator_of_notMem hx, ENNReal.ofReal_zero]

/-- For locally integrable inputs, the maximal function agrees with its
real-integral formulation. -/
theorem maximal_eq_euclidean_of_locallyIntegrable {m : ℕ} {d : Fin m → ℕ}
    (G : Set (∀ i, Box (Fin (d i)))) (f : (Fin (∑ i, d i) → ℝ) → ℝ)
    (hf : LocallyIntegrable f volume) :
    maximal G f = _root_.Zygmund.Dyadic.euclideanFamilyMaximal G f := by
  apply maximal_eq_euclidean_of_integrableOn G f
  intro R _hR
  exact (hf.integrableOn_isCompact (Geometry.flatProductBox R).isCompact_Icc).mono_set
    Box.coe_subset_Icc

/-- An `L^p` function with `p > 1` is integrable on every bounded rectangle. -/
theorem maximal_eq_euclidean_of_memLp {m : ℕ} {d : Fin m → ℕ}
    (G : Set (∀ i, Box (Fin (d i))))
    (f : (Fin (∑ i, d i) → ℝ) → ℝ) (p : ℝ) (hp : 1 < p)
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    maximal G f = _root_.Zygmund.Dyadic.euclideanFamilyMaximal G f := by
  apply maximal_eq_euclidean_of_integrableOn G f
  intro R _hR
  have hv : volume (Geometry.flatProductBox R : Set (Fin (∑ i, d i) → ℝ)) < ∞ := by
    rw [Geometry.volume_flatProductBox]
    exact Geometry.productRectangle_volume_lt_top R
  let : IsFiniteMeasure (volume.restrict
      (Geometry.flatProductBox R : Set (Fin (∑ i, d i) → ℝ))) :=
    isFiniteMeasure_restrict.mpr hv.ne
  exact MemLp.integrable (by simpa using ENNReal.ofReal_le_ofReal hp.le) (hf.restrict _)

end

end Zygmund.Dyadic.Specification
