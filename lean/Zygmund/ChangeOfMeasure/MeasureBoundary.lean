module

public import Zygmund.FixedFamily.Definitions
public import Zygmund.Weights.Specification.Statements
import Zygmund.Endpoint.BoundaryConvention

/-! # Half-open rectangles and absolutely continuous measures

The two boundary conventions give the same sparse witness masses. For a countable
family the shadows and overlap functions also agree almost everywhere.
-/

open MeasureTheory Set
open scoped ENNReal
open Zygmund.RectangleGeometry Zygmund.DyadicFamilies.FixedFamily

namespace Zygmund.DyadicFamilies.HalfOpen.MeasureComparison

variable {m : ℕ} {d : Fin m → ℕ} {μ : Measure (Point d)} {G : Set (Rectangle d)}

private theorem ae_mem_rectangleIco_iff (hμ : μ ≪ volume) (hG : G.Countable) :
    ∀ᵐ x ∂μ, ∀ R ∈ G, x ∈ rectangleIco R ↔ x ∈ rectangle R :=
  (ae_ball_iff hG).2 fun R _ => Endpoint.rectangleIco_ae_eq_rectangle hμ R

/-- Intersect each half-open sparse witness with its rectangle in the other boundary
convention. The intersection preserves the disjointness and measure of the witnesses. -/
public theorem measureSparse_of_setSparse_rectangleIco {η : ℝ} (hμ : μ ≪ volume)
    (h : SetSparse μ rectangleIco η G) : Weighted.MeasureSparse μ η G := by
  obtain ⟨W, hW, hdisj⟩ := h
  refine ⟨fun R => W R ∩ rectangle R, fun R hR => ?_,
    fun R hR S hS hRS => (hdisj hR hS hRS).mono inter_subset_left inter_subset_left⟩
  obtain ⟨hWmeas, hWsub, hWmeasure⟩ := hW R hR
  have hWae : (W R ∩ rectangle R : Set (Point d)) =ᵐ[μ] W R := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [Endpoint.rectangleIco_ae_eq_rectangle hμ R] with x hx
    exact ⟨fun h => h.1, fun h => ⟨h, hx.mp (hWsub h)⟩⟩
  refine ⟨hWmeas.congr hWae.symm, inter_subset_right, ?_⟩
  rw [measure_congr hWae, ← Endpoint.measure_rectangleIco hμ R]
  exact hWmeasure

/-- The shadow of a countable family is independent of the boundary convention almost
everywhere. -/
public theorem setShadow_rectangleIco_ae_eq (hμ : μ ≪ volume) (hG : G.Countable) :
    setShadow rectangleIco G =ᵐ[μ] shadow G := by
  rw [Filter.eventuallyEqSet_iff]
  filter_upwards [ae_mem_rectangleIco_iff hμ hG] with x hx
  simp only [setShadow, shadow, mem_iUnion, Subtype.exists]
  exact exists₂_congr fun R hR => hx R hR

/-- The overlap of a countable family is independent of the boundary convention almost
everywhere. -/
public theorem setOverlap_rectangleIco_ae_eq (hμ : μ ≪ volume) (hG : G.Countable) :
    setOverlap rectangleIco G =ᵐ[μ] overlap G := by
  filter_upwards [ae_mem_rectangleIco_iff hμ hG] with x hx
  unfold setOverlap overlap
  apply tsum_congr
  intro R
  by_cases hR : x ∈ rectangle R.1
  · rw [indicator_of_mem ((hx R.1 R.2).mpr hR), indicator_of_mem hR]
  · rw [indicator_of_notMem (mt (hx R.1 R.2).mp hR), indicator_of_notMem hR]

/-- The overlap integrals over the two shadows are equal. -/
public theorem lintegral_setOverlap_rectangleIco_eq (hμ : μ ≪ volume) (hG : G.Countable)
    (F : ℝ≥0∞ → ℝ≥0∞) :
    (∫⁻ x in setShadow rectangleIco G, F (setOverlap rectangleIco G x) ∂μ) =
      ∫⁻ x in shadow G, F (overlap G x) ∂μ := by
  rw [setLIntegral_congr (setShadow_rectangleIco_ae_eq hμ hG)]
  apply lintegral_congr_ae
  exact ae_restrict_of_ae ((setOverlap_rectangleIco_ae_eq hμ hG).mono fun _ hx => congrArg F hx)

end Zygmund.DyadicFamilies.HalfOpen.MeasureComparison
