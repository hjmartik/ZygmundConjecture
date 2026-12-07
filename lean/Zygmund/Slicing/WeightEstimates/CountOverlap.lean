module

public import Zygmund.DyadicFamilies.EstimateImplications
import Zygmund.Measures.Reflection
public import Zygmund.Slicing.Endpoint
import Zygmund.Counting.MixedSignsAndOverlap
import Zygmund.Counting.DistinctBounds
import Zygmund.ChangeOfMeasure.MeasureBoundary
import Zygmund.Counting.SignedCounts.Anchor
import Zygmund.Endpoint.BoundaryConvention
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! The slicing proof and the label-count estimates use opposite half-open
conventions. The same boxes give grids for both conventions. -/

open BoxIntegral MeasureTheory Set
open scoped ENNReal Pointwise

namespace Zygmund.HalfOpen.Slicing

open Zygmund.RectangleGeometry Zygmund.DyadicFamilies
open Zygmund.DyadicFamilies.HalfOpen.Measures
open Zygmund.DyadicFamilies.HalfOpen.MeasureComparison
open Zygmund.DyadicFamilies.HalfOpen.Counts.Anchor
open Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection
open Zygmund.DyadicFamilies.FixedFamily Zygmund.Weighted

private theorem cubeIco_reflectBox_eq_neg {n : ℕ} (Q : Box (Fin n)) :
    cubeIco (reflectBox Q) = -(Q : Set (Fin n → ℝ)) := by
  have hQ : reflectBox (reflectBox Q) = Q :=
    box_eq_of_lower_upper (neg_neg Q.lower) (neg_neg Q.upper)
  ext x
  have hx := mem_reflectBox_iff (reflectBox Q) (-x)
  rw [hQ, neg_neg] at hx
  rw [Set.mem_neg]
  exact hx.symm

/-- Negation carries the opposite half-open convention to the one used by the
label counts. -/
private def reflectedHalfOpenGrid {n : ℕ} (D : CubeGrid n) : HalfOpenGrid n where
  cubes k := reflectBox '' D.cubes k
  side_length := by
    rintro k _ ⟨Q, hQ, rfl⟩ j
    have h := D.side_length k Q hQ j
    simp only [reflectBox, Pi.neg_apply]
    linarith
  pairwise_disjoint := by
    intro k
    rintro _ ⟨Q, hQ, rfl⟩ _ ⟨R, hR, rfl⟩ hne
    have h := D.pairwise_disjoint k hQ hR (fun e => hne (congrArg reflectBox e))
    rw [cubeIco_reflectBox_eq_neg, cubeIco_reflectBox_eq_neg]
    exact Set.disjoint_left.2 fun x hxQ hxR => Set.disjoint_left.1 h hxQ hxR
  covers := by
    intro k x
    obtain ⟨Q, hQ, hx⟩ := D.covers k (-x)
    refine ⟨reflectBox Q, ⟨Q, hQ, rfl⟩, ?_⟩
    rw [cubeIco_reflectBox_eq_neg, Set.mem_neg, Box.mem_coe]
    exact hx
  nested := by
    rintro k l _ _ ⟨Q, hQ, rfl⟩ ⟨R, hR, rfl⟩
    rw [cubeIco_reflectBox_eq_neg, cubeIco_reflectBox_eq_neg]
    rcases D.nested k l Q R hQ hR with h | h | h
    · exact Or.inl (Set.disjoint_left.2 fun x hxQ hxR => Set.disjoint_left.1 h hxQ hxR)
    · exact Or.inr (Or.inl (Set.neg_subset_neg.2 h))
    · exact Or.inr (Or.inr (Set.neg_subset_neg.2 h))

/-- The cubes of a right-closed grid form a left-closed grid with the same
corners and levels. To prove covering, first reflect the grid and use the
opposite covering of the reflected cubes, then reflect the membership back. -/
@[expose] public def halfOpenGridOfCubeGrid {n : ℕ} (D : CubeGrid n) : HalfOpenGrid n where
  cubes := D.cubes
  side_length := D.side_length
  pairwise_disjoint := by
    intro k Q hQ R hR hne
    exact disjoint_coe_iff_cubeIco.1 (D.pairwise_disjoint k hQ hR hne)
  covers := by
    intro k x
    obtain ⟨_, ⟨Q, hQ, rfl⟩, hx⟩ := (reflectedHalfOpenGrid D).covers_coe k (-x)
    exact ⟨Q, hQ, by simpa only [neg_neg] using (mem_reflectBox_iff Q (-x)).1 hx⟩
  nested := by
    intro k l Q R hQ hR
    rcases D.nested k l Q R hQ hR with h | h | h
    · exact Or.inl (disjoint_coe_iff_cubeIco.1 h)
    · exact Or.inr (Or.inl (cubeIco_subset_iff.2 (Box.coe_subset_coe.1 h)))
    · exact Or.inr (Or.inr (cubeIco_subset_iff.2 (Box.coe_subset_coe.1 h)))

private theorem setSparse_rectangleIco_of_measureSparse {n : ℕ} {d : Fin n → ℕ}
    {μ : Measure (Point d)} (hμ : μ ≪ volume) {G : Set (Rectangle d)} {η : ℝ}
    (h : MeasureSparse μ η G) : SetSparse μ rectangleIco η G := by
  obtain ⟨P, hP, hdisj⟩ := h
  refine ⟨fun R => P R ∩ rectangleIco R, fun R hR => ?_,
    fun R hR S hS hRS => (hdisj hR hS hRS).mono inter_subset_left inter_subset_left⟩
  obtain ⟨hPm, hPR, hPμ⟩ := hP R hR
  have hPae : (P R ∩ rectangleIco R : Set (Point d)) =ᵐ[μ] P R := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [Endpoint.rectangleIco_ae_eq_rectangle hμ R] with x hx
    exact ⟨fun hmem => hmem.1, fun hmem => ⟨hmem, hx.mpr (hPR hmem)⟩⟩
  refine ⟨hPm.congr hPae.symm, inter_subset_right, ?_⟩
  rw [measure_congr hPae, Endpoint.measure_rectangleIco hμ]
  exact hPμ

/-- The counting principle count proof supplies the sparse-overlap theorem used on the
slices. The two half-open conventions agree for these weighted measures. -/
public theorem sparseOverlapByCounts : Maximal.SparseOverlap := by
  intro n
  cases n with
  | zero =>
    intro d hn
    omega
  | succ m =>
    intro d hn hd s hs A
    obtain ⟨B, hB, hmom⟩ := Density.sparseDistinctMoments d hn hd (A := A) hs
    obtain ⟨c, hc, hexp⟩ := weaklyIncomparableSparseByCounts d hn hd (A := A) hs
    let C := max (B * (4 : ℝ) ^ m) (Real.exp 1 + 1)
    refine ⟨C, c, hc, fun w hw hchar D G hG hweak η hη hη1 hsp => ?_⟩
    let μ := weightedMeasure w
    let D' : ∀ i, HalfOpenGrid (d i) := fun i => halfOpenGridOfCubeGrid (D i)
    have hG' : G ⊆ halfOpenGridRectangles D' := hG
    have hct := (Weighted.gridRectangles_countable D).mono hG
    have hμ : μ ≪ volume := weightedMeasure_absolutelyContinuous w
    have hsp' := setSparse_rectangleIco_of_measureSparse hμ hsp
    have hshadow := measure_congr (setShadow_rectangleIco_ae_eq hμ hct)
    have hoverlap := setOverlap_rectangleIco_ae_eq hμ hct
    have heq : (↑(m + 1) : ℝ) - 1 = m := by push_cast; ring
    constructor
    · intro q hq
      have hq0 : 0 ≤ q := zero_le_one.trans hq
      have hcount := pairwiseDistinctCount_real_le_of_weaklyIncomparable hG hweak ⌊q⌋₊
      rw [Nat.add_sub_cancel, Real.rpow_natCast] at hcount
      have hcount' : B * (pairwiseDistinctCount G ⌊q⌋₊ : ℝ) ≤ C * q ^ m := by
        have hbase : (↑⌊q⌋₊ : ℝ) + 1 ≤ 2 * q := by linarith [Nat.floor_le hq0]
        calc
          _ ≤ B * ((2 : ℝ) ^ m * ((↑⌊q⌋₊ : ℝ) + 1) ^ m) :=
            mul_le_mul_of_nonneg_left hcount (zero_le_one.trans hB)
          _ ≤ B * ((2 : ℝ) ^ m * (2 * q) ^ m) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase _) (by positivity))
              (zero_le_one.trans hB)
          _ = (B * (4 : ℝ) ^ m) * q ^ m := by
            rw [mul_pow, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have h := hmom w hw hchar D' G hG' G subset_rfl η hη hη1 hsp' q hq
      dsimp only at h
      rw [hshadow, eLpNorm_congr_ae (hoverlap.mono fun _ hx => congrArg (ENNReal.ofReal η * ·) hx),
        eLpNorm_const_mul_ennreal (measurable_overlap hct).aestronglyMeasurable] at h
      have hηcancel : ENNReal.ofReal η⁻¹ * ENNReal.ofReal η = 1 := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 hη.le), inv_mul_cancel₀ hη.ne', ENNReal.ofReal_one]
      rw [heq, Real.rpow_natCast]
      calc
        _ = ENNReal.ofReal η⁻¹ * (ENNReal.ofReal η * eLpNorm (overlap G) (ENNReal.ofReal q) μ) := by
          rw [← mul_assoc, hηcancel, one_mul]
        _ ≤ ENNReal.ofReal η⁻¹ * (ENNReal.ofReal (C * q ^ m) * μ (shadow G) ^ (1 / q)) :=
          mul_le_mul' le_rfl (h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hcount') le_rfl))
        _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hη.le)]
          congr 2
          ring
    · rw [heq]
      have h := hexp w hw hchar D' G hG' hweak G subset_rfl η hη hη1 hsp'
      dsimp only at h
      rw [lintegral_setOverlap_rectangleIco_eq hμ hct
          (fun t => exp (ENNReal.ofReal c * (ENNReal.ofReal η * t) ^ (1 / (m : ℝ)))),
        hshadow] at h
      exact h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl)

/-- The singleton-sign endpoint under the slice weight assumption, using
the counting principle count estimate as the overlap input to the slicing proof. -/
public theorem slicingEndpointByCounts : _root_.Zygmund.DyadicFamilies.Slicing.SlicingEndpoint :=
  _root_.Zygmund.DyadicFamilies.Slicing.slicingEndpoint_of_rectangularEstimates Maximal.selection Maximal.rectangularDensity
    Maximal.weightedFullGridMaximal sparseOverlapByCounts

end Zygmund.HalfOpen.Slicing
