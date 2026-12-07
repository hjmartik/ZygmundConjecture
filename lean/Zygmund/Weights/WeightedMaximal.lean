module

public import Zygmund.Weights.SparseMoments
public import Zygmund.Weights.MeasureTransfer

/-!
# The weighted maximal corollary and the weighted overlap theorem

The weighted maximal bound follows from the change of measure
applied with `k = m - 1` and the constant of the unweighted maximal estimate of
the maximal estimate for weakly incomparable families in the range `1 < p ≤ 2`.

The sparse overlap bound follows from the weighted maximal bound by the duality argument of
`Zygmund.Weights.SparseMoments`, applied to `μ = w dx` with `k = m - 1`.
The constants `C_μ, c_μ` depend only on the constant of the corollary and on `m`.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.Weighted

open Zygmund.RectangleGeometry

variable {m : ℕ}

/-- **Change of measure for the Lebesgue maximal estimate.** The unweighted estimate
`‖M_G f‖_p ≤ C_{m,d} (p')^{m-1} ‖f‖_p` for weakly incomparable `G` and `1 < p ≤ 2` is the
hypothesis of the change of measure with `C₀ = C_{m,d}` and `k = m - 1`. -/
theorem weightedWeaklyIncomparableMaximal_of_transfer (d : Fin m → ℕ)
    (htr : WeightedMaximalTransfer d) (hU : LebesgueWeaklyIncomparableMaximalBound d) :
    WeightedWeaklyIncomparableMaximal d := by
  intro hm hd s hs A
  obtain ⟨C₀, hC₀⟩ := hU hm hd
  have hk : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  obtain ⟨C, hC⟩ := htr hd s hs A C₀ ((m : ℝ) - 1) hk
  exact ⟨C, fun w hw hA D G hG hwi p hp =>
    hC D G hG (fun p hp hp2 => hC₀ D G hG hwi p hp hp2) w hw hA p hp⟩

/-- **Sparse overlap from the weighted maximal bound.** With `B = max(C, 1)`, where `C` is the
constant of the corollary at `(s, A)`, and `k = m - 1`, the bounds hold with
`C_μ = max(max(B, 1), 1 + e⁴)` and `c_μ = overlapExpConst B (m - 1)`. -/
theorem weightedSparseOverlap_of_maximal (d : Fin m → ℕ)
    (h : WeightedWeaklyIncomparableMaximal d) : WeightedSparseOverlap d := by
  intro hm hd s hs A
  obtain ⟨C, hC⟩ := h hm hd s hs A
  set B : ℝ := max C 1 with hBdef
  have hB : 0 < B := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hk : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  refine ⟨max (overlapMomentConst B) expBound, overlapExpConst B ((m : ℝ) - 1),
    overlapExpConst_pos B _, ?_⟩
  intro w hw hA D G hG hwi eta heta heta1 hsp
  have hmax : ∀ p : ℝ, 1 < p →
      MaximalBound (weightedMeasure w) G p (B * (p / (p - 1)) ^ ((m : ℝ) - 1)) := by
    intro p hp
    refine (hC w hw hA D G hG hwi p hp).mono_const ?_
    have : (0 : ℝ) ≤ (p / (p - 1)) ^ ((m : ℝ) - 1) :=
      Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) this
  obtain ⟨hmom, hexp⟩ := overlap_bounds_of_maximalBound ((gridRectangles_countable D).mono hG)
    hB hk heta hsp hmax
  refine ⟨fun q hq => (hmom q hq).trans ?_, hexp.trans ?_⟩
  · have hq0 : (0 : ℝ) ≤ q ^ ((m : ℝ) - 1) := Real.rpow_nonneg (by linarith) _
    have he : (0 : ℝ) ≤ eta⁻¹ := inv_nonneg.mpr heta.le
    have hle : overlapMomentConst B * eta⁻¹ * q ^ ((m : ℝ) - 1) ≤
        max (overlapMomentConst B) expBound * eta⁻¹ * q ^ ((m : ℝ) - 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) he) hq0
    gcongr
  · have hle : expBound ≤ max (overlapMomentConst B) expBound := le_max_right _ _
    gcongr

end Zygmund.Weighted
