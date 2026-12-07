module

public import Zygmund.Counting.WeakIncomparability.Signed
import Zygmund.ChangeOfMeasure.UniformSparseBounds
import Zygmund.Weights.ExponentialIntegral

/-! # Uniform bounds for signed weakly incomparable families -/

open MeasureTheory
open scoped ENNReal BigOperators
open Zygmund.RectangleGeometry Zygmund.Weighted Zygmund.DyadicFamilies
open Zygmund.DyadicFamilies.FixedFamily
open Zygmund.DyadicFamilies.HalfOpen.MeasureComparison

namespace Zygmund.WeightedFamilies

private def signedBounds {m : ℕ} (d : Fin m → ℕ) (s A β K c C : ℝ) : Prop :=
  ∀ (w : Point d → ℝ), (∀ᵐ x ∂volume, 0 < w x) → LocallyIntegrable w volume →
    rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d)), E ⊆ halfOpenGridRectangles D →
    ∀ P : Fin m → Bool, ExcludesPattern E Finset.univ (fun i => if P i then 1 else -1) →
    (∀ p : ℝ, 1 < p → StrongBound (weightedMeasure w) rectangleIco E p (K * (p / (p - 1)) ^ β)) ∧
    ∀ G ⊆ E, ∀ η : ℝ, 0 < η → η ≤ 1 → SetSparse (weightedMeasure w) rectangleIco η G →
      (∀ q : ℝ, 1 ≤ q → eLpNorm (setOverlap rectangleIco G) (ENNReal.ofReal q) (weightedMeasure w) ≤
        ENNReal.ofReal (C * η⁻¹ * q ^ β) * weightedMeasure w (setShadow rectangleIco G) ^ (1 / q)) ∧
      (∫⁻ x in setShadow rectangleIco G, exp (ENNReal.ofReal c *
        (ENNReal.ofReal η * setOverlap rectangleIco G x) ^ (1 / β)) ∂weightedMeasure w) ≤
        ENNReal.ofReal C * weightedMeasure w (setShadow rectangleIco G)

private theorem signedBounds_mono {m : ℕ} (d : Fin m → ℕ) {s A β K c C K' c' C' : ℝ}
    (hK : K ≤ K') (hc : c' ≤ c) (hC : C ≤ C') (h : signedBounds d s A β K c C) :
    signedBounds d s A β K' c' C' := by
  intro w hw hl hchar D E hE P hP
  obtain ⟨hstrong, hOverlap⟩ := h w hw hl hchar D E hE P hP
  refine ⟨fun p hp f hf => ?_, fun G hG η hη hη₁ hsp => ?_⟩
  · apply (hstrong p hp f hf).trans
    have hp' : 0 ≤ p / (p - 1) := div_nonneg (zero_lt_one.trans hp).le (sub_pos.2 hp).le
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hp' _))) le_rfl
  · obtain ⟨hMoment, hExp⟩ := hOverlap G hG η hη hη₁ hsp
    refine ⟨fun q hq => (hMoment q hq).trans ?_, ?_⟩
    · exact mul_le_mul' (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (inv_nonneg.2 hη.le))
          (Real.rpow_nonneg (zero_le_one.trans hq) _))) le_rfl
    · exact (lintegral_mono fun _ => exp_monotone_ennreal
        (mul_le_mul' (ENNReal.ofReal_le_ofReal hc) le_rfl)).trans
        (hExp.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hC) le_rfl))

/-- The signed strong and overlap bounds with constants chosen at fixed total dimension. -/
public theorem signedStrongAndOverlap_uniform {m : ℕ} (hm : 2 ≤ m) (N : ℕ) (s A : ℝ) (hs : 1 < s) :
    let β : ℝ := (m - 1 : ℕ)
    ∃ K c C : ℝ, 0 < K ∧ 0 < c ∧ 0 < C ∧
      ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) → ∑ i, d i = N →
      ∀ (w : Point d → ℝ), (∀ᵐ x ∂volume, 0 < w x) → LocallyIntegrable w volume →
      rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d)), E ⊆ halfOpenGridRectangles D →
      ∀ P : Fin m → Bool, ExcludesPattern E Finset.univ (fun i => if P i then 1 else -1) →
      (∀ p : ℝ, 1 < p → StrongBound (weightedMeasure w) rectangleIco E p (K * (p / (p - 1)) ^ β)) ∧
      ∀ G ⊆ E, ∀ η : ℝ, 0 < η → η ≤ 1 → SetSparse (weightedMeasure w) rectangleIco η G →
        (∀ q : ℝ, 1 ≤ q → eLpNorm (setOverlap rectangleIco G) (ENNReal.ofReal q) (weightedMeasure w) ≤
          ENNReal.ofReal (C * η⁻¹ * q ^ β) * weightedMeasure w (setShadow rectangleIco G) ^ (1 / q)) ∧
        (∫⁻ x in setShadow rectangleIco G, exp (ENNReal.ofReal c *
          (ENNReal.ofReal η * setOverlap rectangleIco G x) ^ (1 / β)) ∂weightedMeasure w) ≤
          ENNReal.ofReal C * weightedMeasure w (setShadow rectangleIco G) := by
  intro β
  have hLocal (d : Fin m → ℕ) (hd : ∀ i, 0 < d i) (_ : Unit) :
      ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ signedBounds d s A β B c B := by
    obtain ⟨K, c, C, hK, hc, _, h⟩ := signedStrongAndOverlap hm d hd s A hs
    exact ⟨c, max K C, hc, hK.trans_le (le_max_left _ _),
      signedBounds_mono d (le_max_left K C) le_rfl (le_max_right K C) h⟩
  obtain ⟨c, B, hc, hB, hUniform⟩ :=
    (exists_uniform_positive_pair_iff (fun d (_ : Unit) c B => signedBounds d s A β B c B)
      (by
        intro d _ c B c' B' hc hB
        exact signedBounds_mono d hB hc hB)).mp hLocal N
  exact ⟨B, c, B, hB, hc, hB, fun d hd hN => hUniform d hd hN ()⟩

end Zygmund.WeightedFamilies
