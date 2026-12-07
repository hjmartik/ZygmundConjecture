module

public import Zygmund.DyadicFamilies.EstimateImplications
import Zygmund.SparseOverlap.Sharpness.Statements
import Zygmund.ChangeOfMeasure.MeasureBoundary
import Zygmund.Relabelling.HalfOpen.Sparse
import Zygmund.FixedFamily.Implications.LowerWitnesses

/-! # Sharpness of the sparse overlap estimate on half-open rectangles -/

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology
open Zygmund.RectangleGeometry
open Zygmund.DyadicFamilies (HalfOpenGrid)
open Zygmund.DyadicFamilies.FixedFamily

namespace Zygmund.WeightedFamilies

/-- The product-scale sparse families of the sparse-overlap sharpness argument have unit shadow
and their exponential overlap integrals diverge above the critical power. -/
public theorem phiSparseSharpnessIco (n : ℕ) (hn : 2 ≤ n)
    (d : Fin (n + 1) → ℕ) (hd : ∀ i, 0 < d i)
    (D : ∀ i, HalfOpenGrid (d i)) (η : ℝ) (hη : 0 < η) (hη₁ : η < 1) :
    ∃ G : ℕ → Finset (Rectangle d),
      (∀ N : ℕ, 2 ≤ N →
        (G N : Set (Rectangle d)) ⊆
          dyadicZygmundRectangles (fun i => (D i).toCubeGrid) (fun k : Fin n → ℤ => ∑ i, k i) ∧
        (∀ I ∈ G N, ∀ J ∈ G N, rectangleIco I ⊆ rectangleIco J → I = J) ∧
        SetSparse volume rectangleIco η (G N : Set (Rectangle d)) ∧
        volume (setShadow rectangleIco (G N : Set (Rectangle d))) = 1) ∧
      ∀ c ξ : ℝ, 0 < c → 1 / (n : ℝ) < ξ →
        Tendsto (fun N : ℕ =>
          ∫⁻ x in setShadow rectangleIco (G N : Set (Rectangle d)),
            _root_.Zygmund.RectangleGeometry.exp (ENNReal.ofReal c *
              setOverlap rectangleIco (G N : Set (Rectangle d)) x ^ ξ)) atTop (𝓝 ∞) := by
  obtain ⟨G, hG, hlim⟩ :=
    _root_.Zygmund.DyadicFamilies.SparseOverlapSharpness.phiSparseSharpness n hn d hd (fun i => (D i).toCubeGrid) η hη hη₁
  refine ⟨G, ?_, ?_⟩
  · intro N hN
    obtain ⟨hgraph, hinc, hsparse, hshadow⟩ := hG N hN
    refine ⟨hgraph, ?_, _root_.Zygmund.DyadicFamilies.EstimateImplications.setSparse_rectangleIco_of_sparse hsparse, ?_⟩
    · have h := _root_.Zygmund.DyadicFamilies.incomparable_iff_rectangleIco.mp hinc
      exact fun I hI J hJ hIJ => h I hI J hJ hIJ
    · rw [measure_congr (_root_.Zygmund.DyadicFamilies.HalfOpen.MeasureComparison.setShadow_rectangleIco_ae_eq
        Measure.AbsolutelyContinuous.rfl (G N).countable_toSet), hshadow]
  · intro c ξ hc hξ
    have hξpos : 0 < ξ := lt_trans (one_div_pos.mpr (by exact_mod_cast (by omega : 0 < n))) hξ
    refine tendsto_nhds_top_mono' (ENNReal.tendsto_ofReal_atTop.comp (hlim c ξ hc hξ)) ?_
    intro N
    change ENNReal.ofReal (∫ x in shadow (G N : Set (Rectangle d)),
      (Real.exp (c * (∑ R ∈ G N, (rectangle R).indicator (fun _ => (1 : ℝ)) x) ^ ξ) - 1)) ≤
      ∫⁻ x in setShadow rectangleIco (G N : Set (Rectangle d)),
        _root_.Zygmund.RectangleGeometry.exp (ENNReal.ofReal c *
          setOverlap rectangleIco (G N : Set (Rectangle d)) x ^ ξ)
    rw [_root_.Zygmund.DyadicFamilies.HalfOpen.MeasureComparison.lintegral_setOverlap_rectangleIco_eq
      Measure.AbsolutelyContinuous.rfl (G N).countable_toSet
      (fun u => _root_.Zygmund.RectangleGeometry.exp (ENNReal.ofReal c * u ^ ξ)),
      _root_.Zygmund.DyadicFamilies.HalfOpen.Relabelling.Sparse.shiftedExponentialOverlapIntegral_eq (G N) hc hξpos]
    exact le_add_right le_rfl

end Zygmund.WeightedFamilies
