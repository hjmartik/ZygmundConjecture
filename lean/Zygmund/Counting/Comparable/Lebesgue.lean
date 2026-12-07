module

public import Zygmund.Counting.Comparable.Domination
import Zygmund.FixedFamily.Selection
import Zygmund.FixedFamily.Forward
import Zygmund.Counting.FiniteFamilies.LocalOverlap

/-! The Lebesgue overlap threshold for the sparse overlap for mixed signs. The half-open shadow
estimate bounds the points where all fibre comparisons hold. The competitor
intersections then give the same bound for the points with comparable labels. -/

open MeasureTheory Set
open scoped Classical ENNReal

public section

namespace Zygmund.HalfOpen.Density

open Zygmund.RectangleGeometry Zygmund.Weighted
open Zygmund.DyadicFamilies (HalfOpenGrid halfOpenGridRectangles cubeIco_eq_pi)
open Zygmund.DyadicFamilies.FixedFamily (measurableSet_rectangleIco setShadow setOverlap)
open Zygmund.DyadicFamilies.LabelCounting (fibreMeasure fibreSet)
open Zygmund.HalfOpen.RectangularShadow

variable {m : ℕ} {d : Fin m → ℕ}

/-- The threshold depends only on the number of coordinate blocks and gives
exactly the coefficient (1/4) in the Lebesgue shadow estimate. -/
theorem lebesgueOverlapThreshold_spec (m : ℕ) (hm : 1 ≤ m) :
    let ρ := ((16 * (m : ℝ)) ^ m)⁻¹
    0 < ρ ∧ ρ < 1 / 2 ∧ 4 * (m : ℝ) * ρ ^ (1 / (m : ℝ)) = 1 / 4 := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : m ≠ 0 := by omega
  have hmR0 : (0 : ℝ) < m := by linarith
  have hbase : (0 : ℝ) < 16 * m := by positivity
  dsimp only
  refine ⟨by positivity, ?_, ?_⟩
  · have hpow : (2 : ℝ) < (16 * (m : ℝ)) ^ m := calc
      2 < (16 * (m : ℝ)) ^ (1 : ℕ) := by rw [pow_one]; linarith
      _ ≤ (16 * (m : ℝ)) ^ m := pow_le_pow_right₀ (by linarith) hm
    simpa only [one_div] using one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2) hpow
  · rw [one_div, Real.inv_rpow (pow_nonneg hbase.le m), Real.pow_rpow_inv_natCast hbase.le hm0]
    field_simp
    ring

/-- With shadow fraction at most `(16m)⁻ᵐ`, the half-open rectangles whose
fibre comparisons hold account for at most one quarter of the test-set mass. -/
theorem densityShadow_halfOpen_volume_quarter
    (hm : 1 ≤ m) (hd : ∀ i, 0 < d i)
    (D : ∀ i, HalfOpenGrid (d i)) (Q : Rectangle d) (hQ : Q ∈ halfOpenGridRectangles D)
    (F : Set (Point d)) (hF : NullMeasurableSet F volume) (hFQ : F ⊆ rectangleIco Q)
    (𝒥 : Set (Rectangle d))
    (h𝒥 : ∀ J ∈ 𝒥, J ∈ halfOpenGridRectangles D ∧ ∀ i, J i ≤ Q i)
    (hVol : volume (setShadow rectangleIco 𝒥) ≤
      ENNReal.ofReal (((16 * (m : ℝ)) ^ m)⁻¹) * volume (rectangleIco Q)) :
    volume (densityGoodSetIco (fun _ => 1) Q F 𝒥) ≤ ENNReal.ofReal (1 / 4) * volume F := by
  let ρ := ((16 * (m : ℝ)) ^ m)⁻¹
  have ⟨hρ, _, hquarter⟩ := lebesgueOverlapThreshold_spec m hm
  have hRatio : volume (setShadow rectangleIco 𝒥) / volume (rectangleIco Q) ≤ ENNReal.ofReal ρ :=
    ENNReal.div_le_of_le_mul hVol
  have hExp : 0 ≤ 1 / (m : ℝ) := by positivity
  refine (densityShadow_halfOpen_volume hm hd D Q hQ F hF hFQ 𝒥 h𝒥).trans ?_
  refine mul_le_mul' ?_ le_rfl
  calc
    ENNReal.ofReal (4 * (m : ℝ)) *
        (volume (setShadow rectangleIco 𝒥) / volume (rectangleIco Q)) ^ (1 / (m : ℝ)) ≤
      ENNReal.ofReal (4 * (m : ℝ)) * ENNReal.ofReal ρ ^ (1 / (m : ℝ)) :=
      mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hRatio hExp)
    _ = ENNReal.ofReal (1 / 4) := by
      rw [ENNReal.ofReal_rpow_of_nonneg hρ.le hExp, ← ENNReal.ofReal_mul (by positivity), hquarter]

private theorem volume_cubeIco_pos_finite {k : ℕ} (P : BoxIntegral.Box (Fin k)) :
    0 < volume (cubeIco P) ∧ volume (cubeIco P) ≠ ⊤ := by
  rw [cubeIco_eq_pi, Real.volume_pi_Ico]
  refine ⟨pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ => ?_),
    ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top⟩
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (P.lower_lt_upper j))).ne'

/-- If the overlap superlevel set inside the fixed rectangle occupies at most
`(16m)⁻ᵐ` of it, the points where at least `n` competitors dominate its label
have at most one quarter of the test-set mass in that rectangle. The stopping
forests are supplied on almost every fibre. -/
theorem labelDomination_volume_quarter
    (hm : 1 ≤ m) (hd : ∀ i, 0 < d i)
    (D : ∀ i, HalfOpenGrid (d i)) (G H : Finset (Rectangle d)) (I : Rectangle d)
    (E : Set (Point d)) (n : ℕ) (hn : 1 ≤ n) (hE : NullMeasurableSet E volume)
    (hG : (G : Set (Rectangle d)) ⊆ halfOpenGridRectangles D) (hI : I ∈ G)
    (hH : H ⊆ G.erase I)
    (hTrees : ∀ᵐ x ∂volume, x ∈ rectangleIco I → ∀ i : Fin m,
      StoppingForest ((G.image fun P => P i).image cubeIco) (setDensity volume (fibreSet E i x))) :
    let U := rectangleIco I ∩
      {x | (n : ℝ≥0∞) ≤ setOverlap rectangleIco (H : Set (Rectangle d)) x}
    volume U ≤ ENNReal.ofReal (((16 * (m : ℝ)) ^ m)⁻¹) * volume (rectangleIco I) →
    volume (comparableLabelSet (fun _ => 1) E G H I n) ≤
      ENNReal.ofReal (1 / 4) * volume (E ∩ rectangleIco I) := by
  intro U hVol
  have hID := hG hI
  have hHD : (H : Set (Rectangle d)) ⊆ halfOpenGridRectangles D :=
    fun J hJ => hG (Finset.mem_erase.1 (hH hJ)).2
  have hForest : ∀ᵐ x ∂weightedMeasure (fun _ : Point d => 1),
      x ∈ rectangleIco I → FibreStoppingForests (fun _ => 1) E G x := by
    rw [weightedMeasure_one]
    filter_upwards [hTrees] with x hx hxI i
    have hν : fibreMeasure (fun _ => 1) i x = volume := by simp [fibreMeasure]
    dsimp only
    rw [hν]
    refine ⟨hx hxI i, ?_⟩
    intro P hP
    obtain ⟨Q, _, rfl⟩ := Finset.mem_image.1 hP
    exact volume_cubeIco_pos_finite Q
  have hInclusion := ae_comparableLabelSet_le_goodSet hG hI hH hn hForest
  rw [weightedMeasure_one] at hInclusion
  exact (measure_mono_ae hInclusion).trans
    (densityShadow_halfOpen_volume_quarter hm hd D I hID (E ∩ rectangleIco I)
      (hE.inter (measurableSet_rectangleIco I).nullMeasurableSet) inter_subset_right
      (competitorIntersections I H n) (fun _ hR => competitorIntersection_admissible hID hHD hR)
      (by rwa [competitorIntersections_setShadow hn hID hHD]))

end Zygmund.HalfOpen.Density
