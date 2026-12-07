module

public import Zygmund.FixedFamily.Weighted.LevelSetPairingStatements
public import Zygmund.FixedFamily.HalfOpen.EndpointConverse

namespace Zygmund.HalfOpen.FixedFamily

/-- The countable level-set sum and its integral on the selected shadow. -/
public theorem levelsetPairing :
    CountableLevelsetPairing := by
  intro m d μ S G hG hSm hshfin f hf _hf0 lam hlam havg u
  have : Countable G := hG.to_subtype
  refine ⟨?_, ?_, ?_⟩
  · -- Countable subadditivity on `sh(G) = ⋃_{R ∈ G} S(R)`.
    exact MeasureTheory.measure_iUnion_le fun R : G => S R.1
  · -- Termwise average lower bound `μ(S(R)) ≤ ∫_{S(R)} (f / λ) dμ`.
    refine tsum_le_tsum fun R => ?_
    by_cases h0 : μ (S R.1) = 0
    · rw [h0]
      exact zero_le
    · have hne_top : μ (S R.1) ≠ ⊤ := by
        have hsub : S R.1 ⊆ Zygmund.DyadicFamilies.FixedFamily.setShadow S G :=
          Set.subset_iUnion (fun R' : G => S R'.1) R
        exact ((MeasureTheory.measure_mono hsub).trans_lt hshfin).ne
      have hmul : ENNReal.ofReal lam * μ (S R.1) ≤ ∫⁻ x in S R.1, ENNReal.ofReal (f x) ∂μ :=
        (ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl hne_top)).1 (havg R.1 R.2).le
      have hrew :
          ∫⁻ x in S R.1, ENNReal.ofReal (f x) ∂μ =
            ENNReal.ofReal lam * ∫⁻ x in S R.1, u x ∂μ := by
        calc
          ∫⁻ x in S R.1, ENNReal.ofReal (f x) ∂μ
              = ∫⁻ x in S R.1, ENNReal.ofReal lam * u x ∂μ := by
                refine MeasureTheory.lintegral_congr fun x => ?_
                change ENNReal.ofReal (f x) = ENNReal.ofReal lam * ENNReal.ofReal (f x / lam)
                rw [← ENNReal.ofReal_mul hlam.le, mul_div_cancel₀ _ hlam.ne']
          _ = ENNReal.ofReal lam * ∫⁻ x in S R.1, u x ∂μ :=
                MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      rw [hrew] at hmul
      have hlam0 : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.2 hlam).ne'
      exact (ENNReal.mul_le_mul_iff_right hlam0 ENNReal.ofReal_ne_top).1 hmul
  · -- Tonelli interchange `∑_{R ∈ G} ∫_{S(R)} u = ∫_{sh(G)} u · h_G`.
    have hu : AEMeasurable u μ := (hf.div_const lam).ennreal_ofReal
    have hsupp :
        Function.support (fun x => u x * Zygmund.DyadicFamilies.FixedFamily.setOverlap S G x) ⊆
          Zygmund.DyadicFamilies.FixedFamily.setShadow S G := by
      intro x hx
      by_contra hxU
      refine hx ?_
      have h0 : Zygmund.DyadicFamilies.FixedFamily.setOverlap S G x = 0 := by
        unfold Zygmund.DyadicFamilies.FixedFamily.setOverlap
        refine tsum_eq_zero_iff.2 fun R => ?_
        have hxR : x ∉ S R.1 := fun h => hxU (Set.mem_iUnion.2 ⟨R, h⟩)
        simp [hxR]
      simp [h0]
    calc
      (∑' R : G, ∫⁻ x in S R.1, u x ∂μ)
          = ∑' R : G, ∫⁻ x, (S R.1).indicator u x ∂μ := by
            refine tsum_congr fun R => ?_
            exact (MeasureTheory.lintegral_indicator (hSm R.1 R.2) u).symm
      _ = ∫⁻ x, ∑' R : G, (S R.1).indicator u x ∂μ :=
            (MeasureTheory.lintegral_tsum fun R : G => hu.indicator (hSm R.1 R.2)).symm
      _ = ∫⁻ x, u x * Zygmund.DyadicFamilies.FixedFamily.setOverlap S G x ∂μ := by
            refine MeasureTheory.lintegral_congr fun x => ?_
            unfold Zygmund.DyadicFamilies.FixedFamily.setOverlap
            rw [← ENNReal.tsum_mul_left]
            refine tsum_congr fun R => ?_
            by_cases hx : x ∈ S R.1 <;> simp [hx]
      _ = ∫⁻ x in Zygmund.DyadicFamilies.FixedFamily.setShadow S G,
            u x * Zygmund.DyadicFamilies.FixedFamily.setOverlap S G x ∂μ :=
            (MeasureTheory.setLIntegral_eq_of_support_subset hsupp).symm

end Zygmund.HalfOpen.FixedFamily
