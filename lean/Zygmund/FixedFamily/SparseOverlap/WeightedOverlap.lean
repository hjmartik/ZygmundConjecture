module

public import Zygmund.FixedFamily.SparseOverlap.WeightedEstimates
public import Zygmund.FixedFamily.Exhaustion.FixedFamily
public import Zygmund.Slicing.Endpoint
public import Zygmund.Continuous.Comparison

namespace Zygmund.DyadicFamilies.HalfOpen.Exhaustion.Applications

/-- The sparse overlap from the weighted maximal estimate and the two bounds of the passage from strong L^p to sparse overlap. -/
public theorem weightedOverlapOfWeightedMaximal : Maximal.WeightedMaximal → UniformWeightedSparseOverlap := by
  intro hmax m N hm s hs A
  have hm1 : 1 ≤ m := by omega
  have hβpos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hβcast : (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hm1, Nat.cast_one]
  have hexp_mono : Monotone Zygmund.RectangleGeometry.exp := by
    intro a b hab
    rcases eq_or_ne b ⊤ with rfl | hb
    · simp [Zygmund.DyadicFamilies.FixedFamily.exp_top']
    · have ha : a ≠ ⊤ := ne_top_of_le_ne_top hb hab
      rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb,
        Zygmund.DyadicFamilies.FixedFamily.exp_ofReal' ENNReal.toReal_nonneg,
        Zygmund.DyadicFamilies.FixedFamily.exp_ofReal' ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (ENNReal.toReal_mono hb hab))
  have hmono : ∀ (d : Fin m → ℕ) (T T' : ℝ), T ≤ T' →
      (1 ≤ T ∧ Zygmund.Weighted.WeightedOverlapBound d s A T T⁻¹) →
      (1 ≤ T' ∧ Zygmund.Weighted.WeightedOverlapBound d s A T' T'⁻¹) := by
    rintro d T T' hTT' ⟨hT1, hbound⟩
    have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
    have hT'1 : 1 ≤ T' := hT1.trans hTT'
    have hinv : T'⁻¹ ≤ T⁻¹ := inv_anti₀ hTpos hTT'
    refine ⟨hT'1, fun w hw hchar D G hGD hweak eta heta0 heta1 hsp => ?_⟩
    obtain ⟨hmom, hexp⟩ := hbound w hw hchar D G hGD hweak eta heta0 heta1 hsp
    refine ⟨fun q hq => (hmom q hq).trans ?_, ?_⟩
    · refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      have hqpos : 0 ≤ q ^ ((m : ℝ) - 1) := Real.rpow_nonneg (by linarith) _
      have heta_inv : 0 ≤ eta⁻¹ := inv_nonneg.2 heta0.le
      have : T * eta⁻¹ * q ^ ((m : ℝ) - 1) ≤ T' * eta⁻¹ * q ^ ((m : ℝ) - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTT' heta_inv) hqpos
      simpa [hβcast, Real.rpow_natCast] using this
    · refine le_trans (MeasureTheory.lintegral_mono fun x => ?_)
        (hexp.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hTT') le_rfl))
      exact hexp_mono (mul_le_mul' (ENNReal.ofReal_le_ofReal hinv) le_rfl)
  have hfixed : ∀ d : Fin m → ℕ, (∀ i, 0 < d i) →
      ∃ T : ℝ, 1 ≤ T ∧ Zygmund.Weighted.WeightedOverlapBound d s A T T⁻¹ := by
    intro d hd
    obtain ⟨B₀, hB₀⟩ := hmax m d hm hd s hs A
    set B : ℝ := max B₀ 1
    have hB1 : 1 ≤ B := le_max_right B₀ 1
    have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
    set c₀ : ℝ := 1 / 2 * (Real.exp 1 * B) ^ (-1 / ((m : ℝ) - 1))
    have hc₀pos : 0 < c₀ := by positivity
    set C₀ : ℝ := max B (Real.exp 1 + 1)
    set T : ℝ := max 1 (max C₀ c₀⁻¹)
    have hT1 : 1 ≤ T := le_max_left _ _
    have hBT : B ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    have heT : Real.exp 1 + 1 ≤ T :=
      (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hTc : T⁻¹ ≤ c₀ := by
      have hcT : c₀⁻¹ ≤ T := (le_max_right _ _).trans (le_max_right _ _)
      have := inv_anti₀ (inv_pos.2 hc₀pos) hcT
      rwa [inv_inv] at this
    refine ⟨T, hT1, fun w hw hchar D G hGD hweak eta heta0 heta1 hsp => ?_⟩
    have hstrong : ∀ p : ℝ, 1 < p →
        Zygmund.Weighted.MaximalBound (Zygmund.Weighted.weightedMeasure w) G p
          (B * (p / (p - 1)) ^ ((m : ℝ) - 1)) := by
      intro p hp
      have hbase := hB₀ w hw hchar D G hGD hweak p hp
      intro f hf
      refine (hbase f hf).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
      have hpp : 0 ≤ (p / (p - 1)) ^ ((m : ℝ) - 1) :=
        Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _
      simpa [hβcast, Real.rpow_natCast] using
        mul_le_mul_of_nonneg_right (le_max_left B₀ 1) hpp
    have hGc : G.Countable := (Zygmund.Weighted.gridRectangles_countable D).mono hGD
    have hμG : ∀ R ∈ G,
        Zygmund.Weighted.weightedMeasure w (Zygmund.RectangleGeometry.rectangle R) ≠ ⊤ :=
      fun R _ => Continuous.weightedMeasure_rectangle_ne_top hw.2 R
    obtain ⟨hmom, hexp⟩ := FixedFamily.fixedStrongOverlap_coordinateBoxes
      hβpos hBpos hstrong Set.Subset.rfl hGc hμG hsp
    refine ⟨fun q hq => ?_, ?_⟩
    · have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
      have hpull : Zygmund.RectangleGeometry.overlap G =
          fun x => ENNReal.ofReal eta⁻¹ *
            (ENNReal.ofReal eta * Zygmund.RectangleGeometry.overlap G x) := by
        funext x
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 heta0.le),
          inv_mul_cancel₀ heta0.ne', ENNReal.ofReal_one, one_mul]
      have h1 := Continuous.eLpNorm_const_mul_le_ennreal
        (μ := Zygmund.Weighted.weightedMeasure w)
        (c := ENNReal.ofReal eta⁻¹) ENNReal.ofReal_ne_top
        (fun x => ENNReal.ofReal eta * Zygmund.RectangleGeometry.overlap G x) hqpos
      rw [← hpull] at h1
      have h2 := h1.trans (mul_le_mul' le_rfl (hmom q hq))
      refine h2.trans ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 heta0.le)]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      have hqpow : 0 ≤ q ^ ((m : ℝ) - 1) := Real.rpow_nonneg hqpos.le _
      have : eta⁻¹ * (B * q ^ ((m : ℝ) - 1)) ≤ T * eta⁻¹ * q ^ ((m : ℝ) - 1) := by
        calc eta⁻¹ * (B * q ^ ((m : ℝ) - 1))
            = B * eta⁻¹ * q ^ ((m : ℝ) - 1) := by ring
          _ ≤ T * eta⁻¹ * q ^ ((m : ℝ) - 1) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBT (inv_nonneg.2 heta0.le))
                hqpow
      simpa [hβcast, Real.rpow_natCast] using this
    · refine le_trans (MeasureTheory.lintegral_mono fun x => ?_)
        (hexp.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal heT) le_rfl))
      exact hexp_mono (mul_le_mul' (ENNReal.ofReal_le_ofReal hTc) le_rfl)
  obtain ⟨T₀, hT₀⟩ := Slicing.exists_uniform_of_dims N
    (fun d T => 1 ≤ T ∧ Zygmund.Weighted.WeightedOverlapBound d s A T T⁻¹) hmono hfixed
  set T : ℝ := max T₀ 1
  have hT1 : 1 ≤ T := le_max_right T₀ 1
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  exact ⟨T, T⁻¹, hTpos, inv_pos.2 hTpos, fun d hd hsum =>
    (hmono d T₀ T (le_max_left T₀ 1) (hT₀ d hd hsum)).2⟩

end Zygmund.DyadicFamilies.HalfOpen.Exhaustion.Applications
