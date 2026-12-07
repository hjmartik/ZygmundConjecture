module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Duality and Hölder's inequality on a set

The two general steps in the proof of the moment bound for sparse overlap
(the sparse overlap) for `1 < q < ∞`, on an arbitrary measure space:

* Hölder's inequality on a set `S`:
  `∫_S F dμ ≤ μ(S)^{1/q} (∫ F^{q'} dμ)^{1/q'}`, with `q' = q / (q - 1)`;
* duality: if `∫ h g dμ ≤ B ‖g‖_{L^{q'}(μ)}` for all `g ≥ 0`, then `‖h‖_{L^q(μ)} ≤ B`.
  Testing against `g = h^{q-1}` gives `‖h‖_q^q ≤ B ‖h‖_q^{q-1}`; to divide, the test is
  applied to the truncations `min(h, N)`, whose integrals are finite when `h` vanishes
  outside a set of finite measure.

Functions take values in `[0, ∞]`.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.Weighted

variable {X : Type*} [MeasurableSpace X]

/-- **Hölder's inequality on a set.** For `1 < q`,
`∫_S F dμ ≤ μ(S)^{1/q} (∫ F^{q/(q-1)} dμ)^{(q-1)/q}`. -/
theorem setLIntegral_le_measure_rpow_mul {μ : Measure X} {S : Set X} {F : X → ℝ≥0∞}
    (hF : AEMeasurable F μ) {q : ℝ} (hq : 1 < q) :
    ∫⁻ x in S, F x ∂μ ≤
      μ S ^ (1 / q) * (∫⁻ x, F x ^ (q / (q - 1)) ∂μ) ^ ((q - 1) / q) := by
  have hconj : q.HolderConjugate (q / (q - 1)) := Real.HolderConjugate.conjExponent hq
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict S) hconj (f := fun _ => 1) (g := F)
    aemeasurable_const hF.restrict
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_one,
    Measure.restrict_apply_univ, one_div_div] at h
  have hnn : 0 ≤ (q - 1) / q := div_nonneg (by linarith) (by linarith)
  calc ∫⁻ x in S, F x ∂μ
      ≤ μ S ^ (1 / q) * (∫⁻ x in S, F x ^ (q / (q - 1)) ∂μ) ^ ((q - 1) / q) := h
    _ ≤ μ S ^ (1 / q) * (∫⁻ x, F x ^ (q / (q - 1)) ∂μ) ^ ((q - 1) / q) :=
        mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) hnn)

/-- Division in `I ≤ B I^{(q-1)/q}`: if `I < ∞`, then `I^{1/q} ≤ B`. -/
theorem rpow_one_div_le_of_le_mul_rpow {I B : ℝ≥0∞} {q : ℝ} (hq : 1 < q) (hI : I ≠ ⊤)
    (h : I ≤ B * I ^ ((q - 1) / q)) : I ^ (1 / q) ≤ B := by
  have hq0 : 0 < q := by linarith
  have he : 0 < (q - 1) / q := div_pos (by linarith) hq0
  rcases eq_or_ne I 0 with h0 | h0
  · rw [h0, ENNReal.zero_rpow_of_pos (one_div_pos.2 hq0)]
    exact zero_le
  have hJ0 : I ^ ((q - 1) / q) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 h0) hI).ne'
  have hJt : I ^ ((q - 1) / q) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg he.le hI
  have hsplit : I ^ (1 / q) * I ^ ((q - 1) / q) = I := by
    rw [← ENNReal.rpow_add _ _ h0 hI]
    have : 1 / q + (q - 1) / q = 1 := by
      field_simp
      ring
    rw [this, ENNReal.rpow_one]
  have h' : I ^ ((q - 1) / q) * I ^ (1 / q) ≤ I ^ ((q - 1) / q) * B := by
    rw [mul_comm, hsplit, mul_comm]
    exact h
  exact (ENNReal.mul_le_mul_iff_right hJ0 hJt).1 h'

/-- Testing against `h^{q-1}`: if `‖h‖_q < ∞` and
`∫ h h^{q-1} dμ ≤ B ‖h^{q-1}‖_{q/(q-1)}`, then `‖h‖_q ≤ B`. -/
theorem lintegral_rpow_le_of_test {μ : Measure X} {h : X → ℝ≥0∞} {q : ℝ} (hq : 1 < q)
    (hfin : ∫⁻ x, h x ^ q ∂μ ≠ ⊤) {B : ℝ≥0∞}
    (htest : ∫⁻ x, h x * h x ^ (q - 1) ∂μ ≤
      B * (∫⁻ x, (h x ^ (q - 1)) ^ (q / (q - 1)) ∂μ) ^ ((q - 1) / q)) :
    (∫⁻ x, h x ^ q ∂μ) ^ (1 / q) ≤ B := by
  have hq1 : 0 < q - 1 := by linarith
  have e1 : ∀ x, h x * h x ^ (q - 1) = h x ^ q := fun x => by
    calc h x * h x ^ (q - 1) = h x ^ (1 : ℝ) * h x ^ (q - 1) := by rw [ENNReal.rpow_one]
      _ = h x ^ (1 + (q - 1)) := (ENNReal.rpow_add_of_nonneg _ _ zero_le_one hq1.le).symm
      _ = h x ^ q := by
          congr 1
          ring
  have e2 : ∀ x, (h x ^ (q - 1)) ^ (q / (q - 1)) = h x ^ q := fun x => by
    rw [← ENNReal.rpow_mul]
    congr 1
    field_simp
  simp only [e1, e2] at htest
  exact rpow_one_div_le_of_le_mul_rpow hq hfin htest

/-- **Duality for `L^q(μ)`, finite case.** If `∫ h^q dμ < ∞` and
`∫ h g dμ ≤ B (∫ g^{q'} dμ)^{1/q'}` for every `g ≥ 0`, then `(∫ h^q dμ)^{1/q} ≤ B`. -/
theorem lintegral_rpow_le_of_forall_test {μ : Measure X} {h : X → ℝ≥0∞}
    (hh : AEMeasurable h μ) {q : ℝ} (hq : 1 < q) (hfin : ∫⁻ x, h x ^ q ∂μ ≠ ⊤)
    {B : ℝ≥0∞}
    (hdual : ∀ g : X → ℝ≥0∞, AEMeasurable g μ →
      ∫⁻ x, h x * g x ∂μ ≤ B * (∫⁻ x, g x ^ (q / (q - 1)) ∂μ) ^ ((q - 1) / q)) :
    (∫⁻ x, h x ^ q ∂μ) ^ (1 / q) ≤ B :=
  lintegral_rpow_le_of_test hq hfin (hdual _ (hh.pow_const _))

/-- The truncations `min(a, N)` exhaust `a^q`: `a^q = sup_N min(a, N)^q` for `q ≥ 1`. -/
theorem rpow_eq_iSup_min_natCast_rpow {q : ℝ} (hq : 1 ≤ q) (a : ℝ≥0∞) :
    a ^ q = ⨆ N : ℕ, min a (N : ℝ≥0∞) ^ q := by
  have hq0 : 0 < q := by linarith
  refine le_antisymm ?_ (iSup_le fun N => ENNReal.rpow_le_rpow (min_le_left _ _) hq0.le)
  rcases eq_or_ne a ⊤ with ha | ha
  · subst ha
    have hN : ∀ N : ℕ, (N : ℝ≥0∞) ≤ min ⊤ (N : ℝ≥0∞) ^ q := by
      intro N
      rw [min_eq_right le_top]
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · simp [h0]
      · calc (N : ℝ≥0∞) = (N : ℝ≥0∞) ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
          _ ≤ (N : ℝ≥0∞) ^ q :=
              ENNReal.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 h0) hq
    calc ⊤ ^ q = (⊤ : ℝ≥0∞) := ENNReal.top_rpow_of_pos hq0
      _ = ⨆ N : ℕ, (N : ℝ≥0∞) := ENNReal.iSup_natCast.symm
      _ ≤ _ := iSup_mono hN
  · obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt ha
    exact le_iSup_of_le N (by rw [min_eq_left hN.le])

/-- **Duality for `L^q(μ)`.** Let `1 < q` and let `h ≥ 0` vanish outside a set of finite
measure. If `∫ h g dμ ≤ B (∫ g^{q'} dμ)^{1/q'}` for every `g ≥ 0`, with `q' = q / (q - 1)`,
then `(∫ h^q dμ)^{1/q} ≤ B`. The test functions are `min(h, N)^{q-1}`, and the
truncated bounds pass to `h` by monotone convergence. -/
theorem lintegral_rpow_le_of_forall_test_of_support {μ : Measure X} {h : X → ℝ≥0∞}
    (hh : AEMeasurable h μ) {q : ℝ} (hq : 1 < q) (hsupp : μ {x | h x ≠ 0} ≠ ⊤)
    {B : ℝ≥0∞}
    (hdual : ∀ g : X → ℝ≥0∞, AEMeasurable g μ →
      ∫⁻ x, h x * g x ∂μ ≤ B * (∫⁻ x, g x ^ (q / (q - 1)) ∂μ) ^ ((q - 1) / q)) :
    (∫⁻ x, h x ^ q ∂μ) ^ (1 / q) ≤ B := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hNm : ∀ N : ℕ, AEMeasurable (fun x => min (h x) (N : ℝ≥0∞)) μ :=
    fun N => hh.min aemeasurable_const
  -- The bound for each truncation `min(h, N)`.
  have htrunc : ∀ N : ℕ, ∫⁻ x, min (h x) (N : ℝ≥0∞) ^ q ∂μ ≤ B ^ q := by
    intro N
    have hfin : ∫⁻ x, min (h x) (N : ℝ≥0∞) ^ q ∂μ ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg hq0.le (ENNReal.natCast_ne_top N)) hsupp) ?_
      calc ∫⁻ x, min (h x) (N : ℝ≥0∞) ^ q ∂μ
          ≤ ∫⁻ x, {x | h x ≠ 0}.indicator (fun _ => (N : ℝ≥0∞) ^ q) x ∂μ := by
            refine lintegral_mono fun x => ?_
            by_cases hx : h x = 0
            · rw [hx, min_eq_left (zero_le), ENNReal.zero_rpow_of_pos hq0]
              exact zero_le
            · rw [Set.indicator_of_mem (show x ∈ {x | h x ≠ 0} from hx)]
              exact ENNReal.rpow_le_rpow (min_le_right _ _) hq0.le
        _ ≤ (N : ℝ≥0∞) ^ q * μ {x | h x ≠ 0} := lintegral_indicator_const_le _ _
    have e1 : ∀ x, min (h x) (N : ℝ≥0∞) ^ q =
        min (h x) (N : ℝ≥0∞) * min (h x) (N : ℝ≥0∞) ^ (q - 1) := fun x => by
      calc min (h x) (N : ℝ≥0∞) ^ q = min (h x) (N : ℝ≥0∞) ^ ((1 : ℝ) + (q - 1)) := by
            congr 1
            ring
        _ = min (h x) (N : ℝ≥0∞) ^ (1 : ℝ) * min (h x) (N : ℝ≥0∞) ^ (q - 1) :=
            ENNReal.rpow_add_of_nonneg _ _ zero_le_one hq1.le
        _ = _ := by rw [ENNReal.rpow_one]
    have e2 : ∀ x, (min (h x) (N : ℝ≥0∞) ^ (q - 1)) ^ (q / (q - 1)) =
        min (h x) (N : ℝ≥0∞) ^ q := fun x => by
      rw [← ENNReal.rpow_mul]
      congr 1
      field_simp
    have htest : ∫⁻ x, min (h x) (N : ℝ≥0∞) ^ q ∂μ ≤
        B * (∫⁻ x, min (h x) (N : ℝ≥0∞) ^ q ∂μ) ^ ((q - 1) / q) := by
      calc ∫⁻ x, min (h x) (N : ℝ≥0∞) ^ q ∂μ
          = ∫⁻ x, min (h x) (N : ℝ≥0∞) * min (h x) (N : ℝ≥0∞) ^ (q - 1) ∂μ :=
            lintegral_congr e1
        _ ≤ ∫⁻ x, h x * min (h x) (N : ℝ≥0∞) ^ (q - 1) ∂μ :=
            lintegral_mono fun x => by
              gcongr
              exact min_le_left _ _
        _ ≤ B * (∫⁻ x, (min (h x) (N : ℝ≥0∞) ^ (q - 1)) ^ (q / (q - 1)) ∂μ) ^ ((q - 1) / q) :=
            hdual _ ((hNm N).pow_const _)
        _ = B * (∫⁻ x, min (h x) (N : ℝ≥0∞) ^ q ∂μ) ^ ((q - 1) / q) := by
            simp only [e2]
    have h1 := rpow_one_div_le_of_le_mul_rpow hq hfin htest
    calc ∫⁻ x, min (h x) (N : ℝ≥0∞) ^ q ∂μ
        = ((∫⁻ x, min (h x) (N : ℝ≥0∞) ^ q ∂μ) ^ (1 / q)) ^ q := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
      _ ≤ B ^ q := ENNReal.rpow_le_rpow h1 hq0.le
  -- Monotone convergence.
  have hmon : ∀ x, Monotone fun N : ℕ => min (h x) (N : ℝ≥0∞) ^ q := fun x N M hNM =>
    ENNReal.rpow_le_rpow (min_le_min_left _ (Nat.cast_le.2 hNM)) hq0.le
  have hlim : ∫⁻ x, h x ^ q ∂μ = ⨆ N : ℕ, ∫⁻ x, min (h x) (N : ℝ≥0∞) ^ q ∂μ :=
    calc ∫⁻ x, h x ^ q ∂μ = ∫⁻ x, ⨆ N : ℕ, min (h x) (N : ℝ≥0∞) ^ q ∂μ :=
          lintegral_congr fun x => rpow_eq_iSup_min_natCast_rpow hq.le (h x)
      _ = ⨆ N : ℕ, ∫⁻ x, min (h x) (N : ℝ≥0∞) ^ q ∂μ :=
          lintegral_iSup' (fun N => (hNm N).pow_const q) (ae_of_all _ hmon)
  calc (∫⁻ x, h x ^ q ∂μ) ^ (1 / q) ≤ (B ^ q) ^ (1 / q) := by
        rw [hlim]
        exact ENNReal.rpow_le_rpow (iSup_le htrunc) (one_div_pos.2 hq0).le
    _ = B := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]

/-- `‖g‖_{L^r(μ)} = (∫ g^r dμ)^{1/r}` for `g ≥ 0` and `0 < r < ∞`. -/
theorem eLpNorm_ofReal_eq_lintegral {μ : Measure X} {g : X → ℝ≥0∞} (hg : AEMeasurable g μ)
    {r : ℝ} (hr : 0 < r) :
    eLpNorm g (ENNReal.ofReal r) μ = (∫⁻ x, g x ^ r ∂μ) ^ (1 / r) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hr) ENNReal.ofReal_ne_top
    hg.aestronglyMeasurable, ENNReal.toReal_ofReal hr.le]
  simp only [eNorm_eq_self]

/-- **Duality for `L^q(μ)`, norm form.** Let `1 < q` and let `h ≥ 0` vanish outside a set
of finite measure. If `∫ h g dμ ≤ B ‖g‖_{L^{q'}(μ)}` for every `g ≥ 0`, with
`q' = q / (q - 1)`, then `‖h‖_{L^q(μ)} ≤ B`. -/
theorem eLpNorm_le_of_forall_test {μ : Measure X} {h : X → ℝ≥0∞} (hh : AEMeasurable h μ)
    {q : ℝ} (hq : 1 < q) (hsupp : μ {x | h x ≠ 0} ≠ ⊤) {B : ℝ≥0∞}
    (hdual : ∀ g : X → ℝ≥0∞, AEMeasurable g μ →
      ∫⁻ x, h x * g x ∂μ ≤ B * eLpNorm g (ENNReal.ofReal (q / (q - 1))) μ) :
    eLpNorm h (ENNReal.ofReal q) μ ≤ B := by
  have hq0 : 0 < q := by linarith
  have hq' : 0 < q / (q - 1) := div_pos hq0 (by linarith)
  rw [eLpNorm_ofReal_eq_lintegral hh hq0]
  refine lintegral_rpow_le_of_forall_test_of_support hh hq hsupp fun g hg => ?_
  have h' := hdual g hg
  rwa [eLpNorm_ofReal_eq_lintegral hg hq', one_div_div] at h'

end Zygmund.Weighted
