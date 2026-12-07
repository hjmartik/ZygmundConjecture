module

public import Zygmund.Counting.Moments.Statement
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Instances.NNReal.Lemmas

/-! Using count rescaling to estimate the dyadically weighted series in the
local overlap argument. Its geometric decay absorbs the dimensional power. -/

open scoped ENNReal NNReal

@[expose] public section

namespace Zygmund.HalfOpen

private noncomputable def layerWeight (m j : ℕ) : ℝ≥0 :=
  (2⁻¹ : ℝ≥0) ^ (j + 1) * ((j + 1 : ℕ) : ℝ≥0) ^ m

private theorem summable_layerWeight (m : ℕ) : Summable (layerWeight m) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one m
    (r := (2⁻¹ : ℝ)) (by norm_num)
  rw [← NNReal.summable_coe]
  have h' := (summable_nat_add_iff 1).2 h
  simpa [layerWeight, mul_comm] using h'

/-- A nonnegative count satisfying the rescaling inequality bounds the series
in the local `L^q` estimate by a constant times its value at `q`. The bounding constant is chosen
before the count, and the density budget `c(K + 1)` uses a fixed `c`. -/
theorem momentSeries_le_of_count_rescaling (m : ℕ) {c R : ℝ} (hc : 1 ≤ c) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℝ → ℝ),
      (∀ t, 0 ≤ t → 0 ≤ N t) →
      (∀ t u, 0 ≤ t → t ≤ u → N u ≤ R * ((1 + u) / (1 + t)) ^ m * N t) →
      ∀ B : ℝ, 0 ≤ B → ∀ q : ℝ, 1 ≤ q →
        momentSeries (fun K => B * N (c * (K + 1))) q ≤ ENNReal.ofReal (C * B * N q) := by
  let S : ℝ≥0 := ∑' j : ℕ, layerWeight m j
  let D : ℝ := R * (1 + c) ^ m
  have hd : 0 ≤ D := mul_nonneg hR (pow_nonneg (by linarith) _)
  refine ⟨D * S, mul_nonneg hd S.coe_nonneg, ?_⟩
  intro N hN hscale B hB q hq
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hNq := hN q hq0
  have hBND : 0 ≤ D * B * N q := mul_nonneg (mul_nonneg hd hB) hNq
  have hsingle : ∀ j : ℕ, B * N (c * ((((j + 1 : ℕ) : ℝ)) * q + 1)) ≤
      (D * B * N q) * (((j + 1 : ℕ) : ℝ)) ^ m := by
    intro j
    let J := ((j + 1 : ℕ) : ℝ)
    have hJ : 1 ≤ J := by
      dsimp [J]
      exact_mod_cast (Nat.succ_le_succ (Nat.zero_le j))
    have hJq : q ≤ J * q := le_mul_of_one_le_left hq0 hJ
    have hlow : q ≤ c * (J * q + 1) := by
      calc q ≤ J * q + 1 := hJq.trans (le_add_of_nonneg_right zero_le_one)
        _ ≤ c * (J * q + 1) := le_mul_of_one_le_left (by positivity) hc
    have hquot : (1 + c * (J * q + 1)) / (1 + q) ≤ (1 + c) * J := by
      apply (div_le_iff₀ (by positivity)).2
      have hprod : 1 + c ≤ (1 + c) * J := le_mul_of_one_le_right (by positivity) hJ
      have hcross : 0 ≤ J * q := by positivity
      nlinarith only [hprod, hcross]
    calc
      B * N (c * (J * q + 1)) ≤ B * (R * ((1 + c * (J * q + 1)) / (1 + q)) ^ m * N q) :=
        mul_le_mul_of_nonneg_left (hscale q _ hq0 hlow) hB
      _ ≤ B * (R * ((1 + c) * J) ^ m * N q) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hquot _) hR) hNq) hB
      _ = (D * B * N q) * J ^ m := by rw [mul_pow]; dsimp [D]; ring
  calc
    momentSeries (fun K => B * N (c * (K + 1))) q ≤
        ∑' j : ℕ, ENNReal.ofReal (D * B * N q) * (layerWeight m j : ℝ≥0∞) := by
      unfold momentSeries
      apply tsum_le_tsum
      intro j
      calc
        (2⁻¹ : ℝ≥0∞) ^ (j + 1) * ENNReal.ofReal (B * N (c * (↑(j + 1) * q + 1))) ≤
            (2⁻¹ : ℝ≥0∞) ^ (j + 1) *
              ENNReal.ofReal ((D * B * N q) * (↑(j + 1) : ℝ) ^ m) :=
          mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hsingle j))
        _ = ENNReal.ofReal (D * B * N q) * (layerWeight m j : ℝ≥0∞) := by
          rw [ENNReal.ofReal_mul hBND, ENNReal.ofReal_pow (by positivity)]
          simp only [layerWeight, ENNReal.coe_mul, ENNReal.coe_pow,
            ENNReal.coe_natCast, ENNReal.ofReal_natCast]
          rw [ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0)]
          norm_num only [ENNReal.coe_ofNat]
          ac_rfl
    _ = ENNReal.ofReal ((D * S) * B * N q) := by
      rw [ENNReal.tsum_mul_left, ← ENNReal.coe_tsum (summable_layerWeight m)]
      change ENNReal.ofReal (D * B * N q) * (S : ℝ≥0∞) = _
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hBND]
      congr 1
      ring

end Zygmund.HalfOpen
