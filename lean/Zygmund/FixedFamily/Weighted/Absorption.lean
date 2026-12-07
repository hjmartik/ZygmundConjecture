module

public import Zygmund.FixedFamily.Weighted.LevelSetPairingStatements
public import Zygmund.FixedFamily.HalfOpen.EndpointConverse

namespace Zygmund.HalfOpen.FixedFamily

/-- The exponential estimate and Young’s inequality give the selected-family endpoint pairing. -/
public theorem selectedPairing_of_levelset :
    CountableLevelsetPairing → CountableSelectedPairing := by
  intro hlevel c C γ hc hC hγ
  set ε : ℝ := 1 / (2 * C) with hε_def
  have hε : 0 < ε := by positivity
  obtain ⟨Cε, -, hCε⟩ := Zygmund.DyadicFamilies.FixedFamily.young_log_exp γ c ε hγ hc hε
  set Cε' : ℝ := max Cε 1 with hCε'_def
  have hCε'_pos : 0 < Cε' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hCε_le : Cε ≤ Cε' := le_max_left _ _
  refine ⟨2 * Cε', by positivity, ?_⟩
  intro m d μ S G hG hSm hshfin f hf hf0 lam hlam havg hexp
  set U := Zygmund.DyadicFamilies.FixedFamily.setShadow S G with hU_def
  set h := Zygmund.DyadicFamilies.FixedFamily.setOverlap S G with hh_def
  set Ψ := ∫⁻ x in U,
    ENNReal.ofReal (Zygmund.DyadicFamilies.FixedFamily.logPowerOrlicz γ (f x / lam)) ∂μ with hΨ_def
  -- Level-set pairing on the selected shadow.
  obtain ⟨h1, h2, h3⟩ := hlevel μ S G hG hSm hshfin f hf hf0 lam hlam havg
  have hstep1 : μ U ≤ ∫⁻ x in U, ENNReal.ofReal (f x / lam) * h x ∂μ := by
    calc μ U ≤ ∑' R : G, μ (S R.1) := h1
      _ ≤ ∑' R : G, ∫⁻ x in S R.1, ENNReal.ofReal (f x / lam) ∂μ := h2
      _ = ∫⁻ x in U, ENNReal.ofReal (f x / lam) * h x ∂μ := h3
  -- Pointwise Young inequality, allowing `h x = ⊤` for countable `G`.
  have hpt : ∀ x, ENNReal.ofReal (f x / lam) * h x ≤
      ENNReal.ofReal Cε' *
        ENNReal.ofReal (Zygmund.DyadicFamilies.FixedFamily.logPowerOrlicz γ (f x / lam)) +
      ENNReal.ofReal ε *
        Zygmund.RectangleGeometry.exp (ENNReal.ofReal c * h x ^ (1 / γ)) := by
    intro x
    by_cases hh : h x = ⊤
    · have htop_rpow : h x ^ (1 / γ) = ⊤ := by
        rw [hh]
        exact ENNReal.top_rpow_of_pos (by positivity)
      have htop_mul : ENNReal.ofReal c * h x ^ (1 / γ) = ⊤ := by
        rw [htop_rpow]
        exact ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne'
      have htop_exp : Zygmund.RectangleGeometry.exp (ENNReal.ofReal c * h x ^ (1 / γ)) = ⊤ := by
        rw [htop_mul]
        unfold Zygmund.RectangleGeometry.exp
        simp
      have htop_rhs : ENNReal.ofReal ε *
          Zygmund.RectangleGeometry.exp (ENNReal.ofReal c * h x ^ (1 / γ)) = ⊤ := by
        rw [htop_exp]
        exact ENNReal.mul_top (ENNReal.ofReal_pos.2 hε).ne'
      rw [htop_rhs, add_top]
      exact le_top
    · set u := f x / lam
      set v := (h x).toReal
      have hu : 0 ≤ u := div_nonneg (hf0 x) hlam.le
      have hv : 0 ≤ v := ENNReal.toReal_nonneg
      have hhv : h x = ENNReal.ofReal v := (ENNReal.ofReal_toReal hh).symm
      have hexpv : Zygmund.RectangleGeometry.exp (ENNReal.ofReal c * h x ^ (1 / γ)) =
          ENNReal.ofReal (Real.exp (c * v ^ (1 / γ))) := by
        rw [hhv, ENNReal.ofReal_rpow_of_nonneg hv (by positivity), ← ENNReal.ofReal_mul hc.le]
        exact Zygmund.DyadicFamilies.FixedFamily.exp_ofReal (by positivity)
      rw [hexpv, hhv, ← ENNReal.ofReal_mul hu, ← ENNReal.ofReal_mul hCε'_pos.le,
        ← ENNReal.ofReal_mul hε.le,
        ← ENNReal.ofReal_add
          (mul_nonneg hCε'_pos.le (Zygmund.DyadicFamilies.FixedFamily.logPowerOrlicz_nonneg hu))
          (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hlog0 : 0 ≤ Zygmund.DyadicFamilies.FixedFamily.logPowerOrlicz γ u :=
        Zygmund.DyadicFamilies.FixedFamily.logPowerOrlicz_nonneg hu
      calc u * v
          ≤ Cε * Zygmund.DyadicFamilies.FixedFamily.logPowerOrlicz γ u +
              ε * Real.exp (c * v ^ (1 / γ)) := hCε u v hu hv
        _ ≤ Cε' * Zygmund.DyadicFamilies.FixedFamily.logPowerOrlicz γ u +
              ε * Real.exp (c * v ^ (1 / γ)) := by gcongr
  -- Integrate over `U = sh(G)` and apply the exponential estimate.
  have hΦm : AEMeasurable
      (fun x => ENNReal.ofReal (Zygmund.DyadicFamilies.FixedFamily.logPowerOrlicz γ (f x / lam)))
      μ :=
    ((Zygmund.DyadicFamilies.FixedFamily.measurable_logPowerOrlicz γ).comp_aemeasurable
      (hf.div_const lam)).ennreal_ofReal
  have hstep2 : μ U ≤ ENNReal.ofReal Cε' * Ψ + ENNReal.ofReal ε * (ENNReal.ofReal C * μ U) := by
    refine hstep1.trans ?_
    calc ∫⁻ x in U, ENNReal.ofReal (f x / lam) * h x ∂μ
        ≤ ∫⁻ x in U, (ENNReal.ofReal Cε' *
              ENNReal.ofReal (Zygmund.DyadicFamilies.FixedFamily.logPowerOrlicz γ (f x / lam)) +
            ENNReal.ofReal ε *
              Zygmund.RectangleGeometry.exp (ENNReal.ofReal c * h x ^ (1 / γ))) ∂μ :=
          MeasureTheory.lintegral_mono hpt
      _ = ENNReal.ofReal Cε' * Ψ +
            ENNReal.ofReal ε * ∫⁻ x in U,
              Zygmund.RectangleGeometry.exp (ENNReal.ofReal c * h x ^ (1 / γ)) ∂μ := by
          rw [MeasureTheory.lintegral_add_left' (hΦm.restrict.const_mul _),
            MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal Cε' * Ψ + ENNReal.ofReal ε * (ENNReal.ofReal C * μ U) := by
          gcongr
  -- Simplify `ε C = 1/2`, absorb `μ(U)/2` using `μ(U) < ⊤`, and multiply by `2`.
  have hεC : ENNReal.ofReal ε * (ENNReal.ofReal C * μ U) = 2⁻¹ * μ U := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul hε.le, hε_def,
      show 1 / (2 * C) * C = 2⁻¹ by field_simp, ENNReal.ofReal_inv_of_pos two_pos,
      ENNReal.ofReal_ofNat]
  rw [hεC] at hstep2
  have hhalf : 2⁻¹ * μ U + 2⁻¹ * μ U = μ U := by
    rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  have hUhalf : 2⁻¹ * μ U ≤ ENNReal.ofReal Cε' * Ψ := by
    have hne : 2⁻¹ * μ U ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hshfin.ne
    rw [← ENNReal.add_le_add_iff_right hne, hhalf]
    exact hstep2
  calc μ U = 2 * (2⁻¹ * μ U) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    _ ≤ 2 * (ENNReal.ofReal Cε' * Ψ) := by gcongr
    _ = ENNReal.ofReal (2 * Cε') * Ψ := by
        rw [← mul_assoc, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

end Zygmund.HalfOpen.FixedFamily
