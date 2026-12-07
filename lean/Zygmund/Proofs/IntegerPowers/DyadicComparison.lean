module

public import Zygmund.Proofs.IntegerPowers.ScalePower
import Zygmund.Continuous.Slicing.WeightNorm
import Zygmund.Weights.Specification.AverageAndSparsityIdentities

/-! # Applying the two counting inequalities of the counting principle

At the conjugate exponent the two quantities `1 + p'` and `p'` differ
by a factor of at most two. This comparison works uniformly for all grids.
-/

open MeasureTheory
open scoped ENNReal BigOperators

namespace Zygmund.Statements.IntegerPowers
open _root_.Zygmund.Specification
noncomputable section

variable {m : ℕ}

/-- The two dyadic norm inequalities for fixed block dimensions and scale set. -/
public abbrev DyadicStrongAt (d : Fin m → ℕ) (Γ : Set (Fin m → ℤ)) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ D : ∀ i, HalfOpenGrid (d i),
    let E := dyadicScaleRectangles D Γ
    StrongEstimate volume rectangleIco E (scalePower Γ) C ∧
      StrongGrowthLowerBound volume rectangleIco E (scalePower Γ) c

/-- For two or more coordinate blocks the dyadic operator comparison follows
from the counting principle with constant density and the two-sided count on these scales. -/
public theorem dyadicStrongAt_of_count (hD : _root_.Zygmund.Statements.MaximalCountingPrinciple) (hm : 2 ≤ m)
    (d : Fin m → ℕ) (hd : ∀ i, 0 < d i) (Γ : Set (Fin m → ℤ))
    (hcount : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (D : ∀ i, HalfOpenGrid (d i))
      (T : ℝ), 0 ≤ T → let N : ℝ := distinctCount (dyadicScaleRectangles D Γ) T
      c * (1 + T) ^ scalePower Γ ≤ N ∧ N ≤ C * (1 + T) ^ scalePower Γ) :
    DyadicStrongAt d Γ := by
  obtain ⟨a, b, ha, hb, hab⟩ := hcount
  obtain ⟨U, hU, upper⟩ := hD.upper m (∑ i, d i) hm 2 1 (by norm_num)
  obtain ⟨L, hL, lower⟩ := hD.lower m (∑ i, d i) hm
  let k := scalePower Γ
  refine ⟨L * a, U * b * 2 ^ k, mul_pos hL ha, by positivity, fun D => ?_⟩
  let E := dyadicScaleRectangles D Γ
  have hsub : E ⊆ halfOpenGridRectangles D := by
    rintro R ⟨g, _, hg⟩ i
    exact ⟨g i, hg i⟩
  have hw : IsWeight (fun _ : Point d => (1 : ℝ)) :=
    ⟨locallyIntegrable_const _, Filter.Eventually.of_forall fun _ => zero_lt_one⟩
  have hchar : ApBound 2 1 (fun _ : Point d => (1 : ℝ)) := by
    unfold ApBound rectangularCharacteristic
    rw [ENNReal.ofReal_one]
    refine iSup₂_le fun R _ => ?_
    have h : setAverage volume (openRectangle R) (fun _ : Point d => (1 : ℝ≥0∞)) ≤ 1 := by
      simp only [setAverage, lintegral_const, Measure.restrict_apply_univ, one_mul]
      exact ENNReal.div_self_le_one
    simp only [Real.one_rpow, ENNReal.ofReal_one,
      show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one]
    exact (mul_le_mul' h h).trans_eq (one_mul _)
  have hu := (upper d hd rfl D E hsub _ hw hchar).2
  have hμ : weightedMeasure (fun _ : Point d => (1 : ℝ)) = volume := by simp [weightedMeasure]
  rw [hμ] at hu
  constructor
  · intro p hp
    let q := p / (p - 1)
    have hq : 1 < q := (lt_div_iff₀ (sub_pos.mpr hp)).2 (by linarith)
    have hcnt : (distinctCount E q : ℝ) ≤ b * (2 ^ k * q ^ k) := by
      rw [← mul_pow]
      exact (hab D q (by linarith)).2.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _) hb.le)
    apply Zygmund.DyadicFamilies.HalfOpen.Continuous.WeightNorm.strongBound_of_maximalOpNorm_le
      (zero_lt_one.trans hp) (by positivity)
    refine (hu p hp).trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hU.le, Real.rpow_natCast]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ U * (b * (2 ^ k * q ^ k)) := mul_le_mul_of_nonneg_left hcnt hU.le
      _ = _ := by ring
  · intro p hp
    let q := p / (p - 1)
    have hq : 0 < q := div_pos (zero_lt_one.trans hp) (sub_pos.mpr hp)
    have hcnt : a * q ^ k ≤ (distinctCount E q : ℝ) :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le (by linarith) _) ha.le).trans
        (hab D q hq.le).1
    apply (Zygmund.DyadicFamilies.HalfOpen.Continuous.WeightNorm.ofReal_le_maximalOpNorm_iff_normLowerBound
      (show 0 < L * a * q ^ (k : ℝ) by positivity)).mp
    refine le_trans ?_ (lower d hd rfl D Γ p hp)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hL.le, Real.rpow_natCast, mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hcnt hL.le)

end

end Zygmund.Statements.IntegerPowers
