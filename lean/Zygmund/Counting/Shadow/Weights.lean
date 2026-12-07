module

public import Zygmund.Counting.Shadow.Estimate
import Zygmund.Counting.FiniteFamilies.Density

open MeasureTheory
open scoped ENNReal
open Zygmund.RectangleGeometry Zygmund.Weighted Zygmund.DyadicFamilies.LabelCounting

namespace Zygmund.HalfOpen.RectangularShadow

variable {m : ℕ} {d : Fin m → ℕ}

/-- The uniform upper comparison on the top fibres follows from the rectangular
`A_s` characteristic bound, with constants chosen before the density or grids. -/
public theorem exists_topFibreComparison_of_rectangularAp (d : Fin m → ℕ)
    {s A : ℝ} (hs : 1 < s) :
    ∃ B δ : ℝ, 1 ≤ B ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ (w : Point d → ℝ), IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, CubeGrid (d i)) (Q : Rectangle d), Q ∈ gridRectangles D →
        TopFibreComparison w Q B δ := by
  set ε := reverseHolderExponent (∑ i, d i) s A with hεdef
  have hε0 : 0 < ε := reverseHolderExponent_pos _ _
  refine ⟨2, ε / (1 + ε), by norm_num, by positivity, (div_le_one (by linarith)).2 (by linarith),
    ?_⟩
  intro w hw hchar D Q hQ i
  obtain ⟨w', hw'm, hw'0, hw'e⟩ := hw.exists_measurable_pos_ae_eq
  have hchar' : rectangularCharacteristic s w' ≤ ENNReal.ofReal A := by
    rwa [rectangularCharacteristic_congr_ae s hw'e]
  have hgrid := (gridCharacteristic_le_rectangularCharacteristic hw'0 D s).trans hchar'
  have hfib := fibreCharacteristic d D (fun x => ENNReal.ofReal (w' x)) hw'm.ennreal_ofReal
    (fun z => (ENNReal.ofReal_pos.2 (hw'0 z)).ne') (fun _ => ENNReal.ofReal_ne_top) s hs _ hgrid i
  filter_upwards [ae_restrict_of_ae hfib, ae_restrict_of_ae (ae_fibreMeasure_eq hw'e.symm i)]
    with x hx heq
  dsimp only
  rw [heq]
  set v : (Fin (d i) → ℝ) → ℝ := fun y => w' (updateBlock x i y) with hvdef
  have hvm : Measurable v :=
    hw'm.comp ((continuous_updateBlock i).comp (Continuous.prodMk_right x)).measurable
  have hv0 : ∀ y, 0 < v y := fun y => hw'0 _
  have hA' : ∀ k P, P ∈ (D i).cubes k →
      Zygmund.Weighted.cubeAverage volume P (fun y => ENNReal.ofReal (v y)) *
        Zygmund.Weighted.cubeAverage volume P
          (fun y => ENNReal.ofReal (v y ^ (-(s - 1)⁻¹))) ^ (s - 1) ≤ ENNReal.ofReal A := by
    intro k P hP
    have h1 : Zygmund.Weighted.cubeAverage volume P (fun y => ENNReal.ofReal (v y)) *
        Zygmund.Weighted.cubeAverage volume P
          (dualWeight s fun y => ENNReal.ofReal (v y)) ^ (s - 1) ≤ ENNReal.ofReal A := by
      refine le_trans ?_ hx
      unfold cubeCharacteristic
      exact le_iSup_of_le k (le_iSup₂_of_le P hP le_rfl)
    have hdual : (dualWeight s fun y => ENNReal.ofReal (v y)) =
        fun y => ENNReal.ofReal (v y ^ (-(s - 1)⁻¹)) :=
      funext fun y => ENNReal.ofReal_rpow_of_pos (hv0 y)
    rwa [hdual] at h1
  have hεi : ε ≤ reverseHolderExponent (d i) s A :=
    reverseHolderExponent_anti (Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)) s A
  obtain ⟨k, hk⟩ := hQ i
  exact ⟨(withDensity_box_ne_zero hvm hv0 (Q i)).bot_lt,
    withDensity_box_ne_top (D i) hvm hv0 hs hA' hk,
    upperComparison_of_cubeAp (D i) hvm hv0 hs hA' hε0 hεi k (Q i) hk⟩

/-- In the Lebesgue case the top-fibre comparison holds with both constants equal to one. -/
public theorem topFibreComparison_one (Q : Rectangle d) :
    TopFibreComparison (fun _ => 1) Q 1 1 := by
  intro i
  exact Filter.Eventually.of_forall fun x => by
    have hν : fibreMeasure (fun _ => 1) i x = volume := by
      simp [fibreMeasure]
    dsimp only
    rw [hν]
    have hQ0 := volume_box_ne_zero (Q i)
    have hQt := volume_box_ne_top (Q i)
    refine ⟨hQ0.bot_lt, hQt, fun H _ _ => ?_⟩
    rw [ENNReal.ofReal_one, ENNReal.rpow_one, one_mul, ENNReal.div_mul_cancel hQ0 hQt]

/-- The rectangular shadow estimate for a weight with bounded rectangular
`A_s` characteristic. The same constants apply to every grid, top and set. -/
public theorem densityShadow_of_rectangularAp (d : Fin m → ℕ)
    (hm : 1 ≤ m) (hd : ∀ i, 0 < d i) {s A : ℝ} (hs : 1 < s) :
    ∃ B δ : ℝ, 1 ≤ B ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ (w : Point d → ℝ), IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, CubeGrid (d i)) (Q : Rectangle d), Q ∈ gridRectangles D →
      ∀ (F : Set (Point d)), NullMeasurableSet F volume → F ⊆ rectangle Q →
      ∀ 𝒥 : Set (Rectangle d), (∀ J ∈ 𝒥, J ∈ gridRectangles D ∧ rectangle J ⊆ rectangle Q) →
        weightedMeasure w (densityGoodSet w Q F 𝒥) ≤
          ENNReal.ofReal (4 * (m : ℝ) * B) *
            (volume (shadow 𝒥) / volume (rectangle Q)) ^ (δ / m) * weightedMeasure w F := by
  obtain ⟨B, δ, hB, hδ, hδ1, hUC⟩ := exists_topFibreComparison_of_rectangularAp d (A := A) hs
  refine ⟨B, δ, hB, hδ, hδ1, ?_⟩
  intro w hw hchar D Q hQ
  exact densityShadow d hm hd w hw D Q hQ B δ hB hδ hδ1 (hUC w hw hchar D Q hQ)

/-- The Lebesgue rectangular shadow estimate with `B = δ = 1`. -/
public theorem densityShadow_volume
    (hm : 1 ≤ m) (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i)) (Q : Rectangle d) (hQ : Q ∈ gridRectangles D)
    (F : Set (Point d)) (hF : NullMeasurableSet F volume) (hFQ : F ⊆ rectangle Q)
    (𝒥 : Set (Rectangle d)) (h𝒥 : ∀ J ∈ 𝒥, J ∈ gridRectangles D ∧ rectangle J ⊆ rectangle Q) :
    volume (densityGoodSet (fun _ => 1) Q F 𝒥) ≤
      ENNReal.ofReal (4 * (m : ℝ)) *
        (volume (shadow 𝒥) / volume (rectangle Q)) ^ (1 / (m : ℝ)) * volume F := by
  have h := densityShadow d hm hd (fun _ => 1) isWeight_one D Q hQ 1 1
    le_rfl zero_lt_one le_rfl (topFibreComparison_one Q) F hF hFQ 𝒥 h𝒥
  simpa only [weightedMeasure_one, mul_one] using h

end Zygmund.HalfOpen.RectangularShadow
