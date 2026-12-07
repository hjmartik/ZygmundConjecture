module

public import ZygmundExamples.DiagonalWeight.Marginals

@[expose] public section

/-! The strong rectangular A₂ estimate for the diagonal power on two scalar coordinates. -/

open Set MeasureTheory
open scoped ENNReal

namespace Zygmund.Examples.DiagonalWeight

noncomputable section

def pairAverage (R : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) : ℝ≥0∞ :=
  (∫⁻ p in R, ENNReal.ofReal (f p)) / volume R

private theorem pairAverage_le_const {R : Set (ℝ × ℝ)} (hm : MeasurableSet R)
    {f : ℝ × ℝ → ℝ} {B : ℝ} (hB : ∀ p ∈ R, f p ≤ B) :
    pairAverage R f ≤ ENNReal.ofReal B := by
  apply ENNReal.div_le_of_le_mul
  calc
    _ ≤ ∫⁻ _ in R, ENNReal.ofReal B :=
      lintegral_mono_ae ((ae_restrict_mem hm).mono fun p hp => ENNReal.ofReal_le_ofReal (hB p hp))
    _ = _ := by rw [setLIntegral_const]

private theorem pairAverage_rawDiagonalWeight_le {δ r a b c e : ℝ} (hδ : δ < 1) (hr : 0 < r)
    (hab : a < b) (hce : c < e)
    (hR : ∀ p ∈ Ioc a b ×ˢ Ioc c e, |p.1 - p.2| ≤ r) :
    pairAverage (Ioc a b ×ˢ Ioc c e) (rawDiagonalWeight δ) ≤
      ENNReal.ofReal ((2 * r ^ (1 - δ) / (1 - δ)) / max (b - a) (e - c)) := by
  let U := Ioc a b
  let V := Ioc c e
  let L := max (b - a) (e - c)
  let l := min (b - a) (e - c)
  let B := 2 * r ^ (1 - δ) / (1 - δ)
  have hL : 0 < L := (sub_pos.2 hab).trans_le (le_max_left _ _)
  have hl : 0 ≤ l := le_min (sub_nonneg.2 hab.le) (sub_nonneg.2 hce.le)
  have hB : 0 ≤ B := by dsimp [B]; exact div_nonneg (by positivity) (sub_nonneg.2 hδ.le)
  have hvol : volume (U ×ˢ V) = ENNReal.ofReal (L * l) := by
    change ((volume : Measure ℝ).prod volume) (Ioc a b ×ˢ Ioc c e) = _
    rw [Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc,
      ← ENNReal.ofReal_mul (sub_nonneg.2 hab.le)]
    congr 1
    dsimp [L, l]
    rcases le_total (b - a) (e - c) with h | h
    · rw [max_eq_right h, min_eq_left h, mul_comm]
    · rw [max_eq_left h, min_eq_right h]
  have hmass : (∫⁻ p in U ×ˢ V, ENNReal.ofReal (rawDiagonalWeight δ p)) ≤
      ENNReal.ofReal B * ENNReal.ofReal l := by
    change (∫⁻ p in U ×ˢ V, ENNReal.ofReal (rawDiagonalWeight δ p) ∂(volume : Measure ℝ).prod volume) ≤ _
    rcases le_total (b - a) (e - c) with h | h
    · rw [setLIntegral_prod _ (measurable_rawDiagonalWeight δ).ennreal_ofReal.aemeasurable]
      have hu : volume U = ENNReal.ofReal l := by rw [Real.volume_Ioc]; simp only [l, min_eq_left h]
      calc
        _ ≤ ∫⁻ _ in U, ENNReal.ofReal B := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := a) (b := b))] with x hx
          have hh := shiftedAbsPowerLIntegral_le δ r x hδ hr V
            (fun y hy => (abs_sub_comm y x).le.trans (hR (x, y) ⟨hx, hy⟩))
          simpa only [rawDiagonalWeight, abs_sub_comm x] using hh
        _ = _ := by rw [setLIntegral_const, hu]
    · rw [setLIntegral_prod_symm _ (measurable_rawDiagonalWeight δ).ennreal_ofReal.aemeasurable]
      have hv : volume V = ENNReal.ofReal l := by rw [Real.volume_Ioc]; simp only [l, min_eq_right h]
      calc
        _ ≤ ∫⁻ _ in V, ENNReal.ofReal B := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := c) (b := e))] with y hy
          exact shiftedAbsPowerLIntegral_le δ r y hδ hr U (fun x hx => hR (x, y) ⟨hx, hy⟩)
        _ = _ := by rw [setLIntegral_const, hv]
  apply ENNReal.div_le_of_le_mul
  refine hmass.trans_eq ?_
  rw [hvol, ← ENNReal.ofReal_mul hB,
    ← ENNReal.ofReal_mul (div_nonneg hB hL.le)]
  congr 1
  field_simp

/-- Interval products satisfy the strong A₂ average bound for the diagonal power. -/
theorem pairRectangle_diagonalA2 {δ a b c e : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hab : a < b) (hce : c < e) :
    let R := Ioc a b ×ˢ Ioc c e
    pairAverage R (rawDiagonalWeight δ) * pairAverage R (fun p => |p.1 - p.2| ^ δ) ≤
      ENNReal.ofReal (6 / (1 - δ)) := by
  intro R
  let L := max (b - a) (e - c)
  let u := |a - c|
  have hL : 0 < L := (sub_pos.2 hab).trans_le (le_max_left _ _)
  have hI : b - a ≤ L := le_max_left _ _
  have hJ : e - c ≤ L := le_max_right _ _
  have hMeas : MeasurableSet R := measurableSet_Ioc.prod measurableSet_Ioc
  have hgeom (p : ℝ × ℝ) (hp : p ∈ R) : u - L ≤ |p.1 - p.2| ∧ |p.1 - p.2| ≤ u + L := by
    have hx : a < p.1 ∧ p.1 ≤ b := hp.1
    have hy : c < p.2 ∧ p.2 ≤ e := hp.2
    have hdiff : |(p.1 - p.2) - (a - c)| ≤ L :=
      abs_le.2 ⟨by linarith [hy.2, hx.1, hJ], by linarith [hx.2, hy.1, hI]⟩
    have hn := (abs_sub_abs_le_abs_sub (p.1 - p.2) (a - c)).trans hdiff
    have hm := (abs_sub_abs_le_abs_sub (a - c) (p.1 - p.2)).trans
      ((abs_sub_comm _ _).le.trans hdiff)
    dsimp only [u]
    constructor <;> linarith
  rcases le_or_gt (2 * L) u with hfar | hnear
  · have hu : 0 < u / 2 := by linarith
    have hwin := pairAverage_le_const hMeas (f := rawDiagonalWeight δ)
      (fun p hp => Real.rpow_le_rpow_of_nonpos hu
        (show u / 2 ≤ |p.1 - p.2| by linarith [(hgeom p hp).1]) (neg_nonpos.2 hδ.le))
    have hinv := pairAverage_le_const hMeas (f := fun p => |p.1 - p.2| ^ δ)
      (fun p hp => Real.rpow_le_rpow (abs_nonneg _)
        (show |p.1 - p.2| ≤ 3 * (u / 2) by linarith [(hgeom p hp).2]) hδ.le)
    refine (mul_le_mul' hwin hinv).trans ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _)]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hu.le, Real.rpow_neg hu.le]
    have hne := (Real.rpow_pos_of_pos hu δ).ne'
    rw [mul_left_comm, inv_mul_cancel₀ hne, mul_one]
    have h3 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hδ1.le
    rw [Real.rpow_one] at h3
    exact h3.trans ((le_div_iff₀ (sub_pos.2 hδ1)).2 (by linarith))
  · have hℓ : 0 < 3 * L := by positivity
    have hor : ∀ p ∈ R, |p.1 - p.2| ≤ 3 * L := fun p hp => by linarith [(hgeom p hp).2]
    have hw := pairAverage_rawDiagonalWeight_le hδ1 hℓ hab hce hor
    have hinv := pairAverage_le_const hMeas (f := fun p => |p.1 - p.2| ^ δ)
      (fun p hp => Real.rpow_le_rpow (abs_nonneg _) (hor p hp) hδ.le)
    refine (mul_le_mul' hw hinv).trans ?_
    change ENNReal.ofReal ((2 * (3 * L) ^ (1 - δ) / (1 - δ)) / L) * ENNReal.ofReal ((3 * L) ^ δ) ≤ _
    rw [← ENNReal.ofReal_mul (div_nonneg (div_nonneg (by positivity) (sub_nonneg.2 hδ1.le)) hL.le)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = 2 / ((1 - δ) * L) * ((3 * L) ^ (1 - δ) * (3 * L) ^ δ) := by
        rw [div_mul_eq_div_div]
        ring
      _ = 6 / (1 - δ) := by
        rw [← Real.rpow_add hℓ, sub_add_cancel, Real.rpow_one]
        field_simp
        norm_num
      _ ≤ _ := le_rfl

/-- The positive representative has the same rectangular A₂ bound. -/
theorem pairRectangle_positiveDiagonalA2 {δ a b c e : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hab : a < b) (hce : c < e) :
    let R := Ioc a b ×ˢ Ioc c e
    pairAverage R (diagonalWeight δ) * pairAverage R (fun p => (diagonalWeight δ p)⁻¹) ≤
      ENNReal.ofReal (6 / (1 - δ)) := by
  intro R
  have h := ae_restrict_of_ae (diagonalWeight_ae_eq_raw δ) (s := R)
  have hw : pairAverage R (diagonalWeight δ) = pairAverage R (rawDiagonalWeight δ) := by
    unfold pairAverage
    rw [lintegral_congr_ae (h.mono fun _ hh => congrArg ENNReal.ofReal hh)]
  have hi : pairAverage R (fun p => (diagonalWeight δ p)⁻¹) =
      pairAverage R (fun p => |p.1 - p.2| ^ δ) := by
    unfold pairAverage
    congr 1
    apply lintegral_congr_ae
    filter_upwards [h] with p hp
    simp only [hp, rawDiagonalWeight, Real.rpow_neg (abs_nonneg _), inv_inv]
  rw [hw, hi]
  exact pairRectangle_diagonalA2 hδ hδ1 hab hce

end
end Zygmund.Examples.DiagonalWeight
