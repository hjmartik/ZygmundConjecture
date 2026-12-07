module

public import Zygmund.MaximalEstimates.GlobalCoordinateEstimate
public import Zygmund.Weights.StrongMaximal
public import Zygmund.FixedFamily.Implications.FullGridStrong

/-! # Iterated `L log L` distribution estimates for full-grid maximal operators

This module proves the Jessen–Marcinkiewicz–Zygmund distribution inequality for the ordered
composition `M_{D^1} ⋯ M_{D^m}` of the one-coordinate dyadic maximal operators, in a dyadic
Orlicz form.

For a level `ρ ∈ (0, ∞)` and `k ∈ ℕ` write
`Φ_{k,ρ}(a) = ∑_{n ≥ 0, 2ⁿ ρ < a} (n + 1)ᵏ 2ⁿ ρ`, a dyadic discretization of
`a [log(a/ρ)]ᵏ` on `{a > ρ}`. The argument has three steps.

* **Truncated weak type.** For one cube grid, `s |{M H > 2s}| ≤ ∫_{H > s} H`: this is the
  weak `(1,1)` inequality for `H 1_{H > s}` together with `M(H 1_{H ≤ s}) ≤ s`
  (`Zygmund.Weighted.half_mul_measure_lt_cubeMaximal_le`). Integrating over the other
  coordinate blocks gives the same estimate for each coordinate operator `M_{D^j}`.
* **One Orlicz step.** If `s μ{G > 2s} ≤ ∫_{H > s} H` for every `s`, then
  `∫ Φ_{k,2ρ}(G) ≤ 4 ∫ Φ_{k+1,ρ}(H)`: summing the hypothesis over the levels `s = 2ⁿ ρ`
  and the pointwise bound `∑_{2ⁿ ρ < a} (n + 1)ᵏ a ≤ 2 Φ_{k+1,ρ}(a)`.
* **Iteration.** Applying the step once for each coordinate block gives
  `2^{m-1} ρ |{M_{D^1} ⋯ M_{D^m} F > 2^m ρ}| ≤ 2 · 4^{m-1} ∫ Φ_{m-1,ρ}(F)`.

Finally, at `ρ = λ / 2^m` the pointwise bound `Φ_{k,ρ}(b) ≤ 2 (m + 3)ᵏ λ u [log(e + u)]ᵏ`,
`u = b/λ`, gives the classical form
`|{M_{D^1} ⋯ M_{D^m} |f| > λ}| ≤ 8 · 4^{m-1} (m + 3)^{m-1} ∫ (|f|/λ) [log(e + |f|/λ)]^{m-1}`
with a constant depending only on `m`. This is the standard Jessen–Marcinkiewicz–Zygmund
argument by iteration of the one-parameter estimate in each coordinate block.

All functions take values in `[0, ∞]`.

## The endpoint for all dyadic rectangles

Every rectangular average is dominated almost everywhere by `M_{D^1} ⋯ M_{D^m} |f|`
(first inequality of the product of one-parameter dyadic maximal bounds), in grouped coordinates identified with `Point d`
by the measure preserving `flattenCoordinates`. For a family `E` of rectangles of a product
of half-open grids, the maximal function over the half-open rectangles agrees almost
everywhere with the one over `(lower, upper]` rectangles, and it is at most the maximal
function of the whole grid. This gives `jmzEndpoint`: the endpoint entry `α = m - 1` of the
first row of the table of dyadic classes, with a constant depending only on `m`.
-/

open MeasureTheory
open scoped ENNReal

open Zygmund.RectangleGeometry (CubeGrid)

@[expose] public section

namespace Zygmund.DyadicFamilies.EstimateImplications

noncomputable section

open Zygmund.Dyadic

/-! ## The dyadic Orlicz functions -/

/-- The dyadic Orlicz function `Φ_{k,ρ}(a) = ∑_{n ≥ 0, 2ⁿ ρ < a} (n + 1)ᵏ 2ⁿ ρ`, comparable
to `a [log(a/ρ)]ᵏ` for `a ≥ 2ρ`. -/
def dyadicLogOrlicz (k : ℕ) (ρ a : ℝ≥0∞) : ℝ≥0∞ :=
  ∑' n : ℕ, if 2 ^ n * ρ < a then ((n : ℝ≥0∞) + 1) ^ k * (2 ^ n * ρ) else 0

/-- For `ρ < a < ∞` there is a last dyadic level `2ᴶ ρ` below `a`, and `a ≤ 2ᴶ⁺¹ ρ`. -/
theorem exists_last_dyadic_level {ρ a : ℝ≥0∞} (hρ0 : 0 < ρ) (hρ : ρ ≠ ∞) (hρa : ρ < a)
    (ha : a ≠ ∞) :
    ∃ J : ℕ, (∀ n : ℕ, 2 ^ n * ρ < a ↔ n ≤ J) ∧ a ≤ 2 * (2 ^ J * ρ) := by
  have hex : ∃ n : ℕ, a ≤ 2 ^ n * ρ := by
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top ha hρ0.ne')
    refine ⟨n, ?_⟩
    have hn2 : a / ρ ≤ 2 ^ n := by
      refine hn.le.trans ?_
      exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    calc a = a / ρ * ρ := (ENNReal.div_mul_cancel hρ0.ne' hρ).symm
      _ ≤ 2 ^ n * ρ := mul_le_mul' hn2 le_rfl
  have hN : a ≤ 2 ^ Nat.find hex * ρ := Nat.find_spec hex
  have hN0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0, pow_zero, one_mul] at hN
    exact (not_le.mpr hρa) hN
  obtain ⟨J, hJ⟩ := Nat.exists_eq_succ_of_ne_zero hN0
  refine ⟨J, fun n => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · by_contra hn
    have hle : Nat.find hex ≤ n := by omega
    have : 2 ^ Nat.find hex * ρ ≤ 2 ^ n * ρ :=
      mul_le_mul' (pow_le_pow_right₀ one_le_two hle) le_rfl
    exact (not_le.mpr h) (hN.trans this)
  · have hlt : n < Nat.find hex := by omega
    exact lt_of_not_ge (Nat.find_min hex hlt)
  · rw [hJ, pow_succ] at hN
    calc a ≤ 2 ^ J * 2 * ρ := hN
      _ = 2 * (2 ^ J * ρ) := by ring

/-- A sum over the dyadic levels below `a` is a finite sum over `n ≤ J`. -/
theorem tsum_ite_dyadic_level_eq_sum {ρ a : ℝ≥0∞} {J : ℕ}
    (hlev : ∀ n : ℕ, 2 ^ n * ρ < a ↔ n ≤ J) (c : ℕ → ℝ≥0∞) :
    (∑' n : ℕ, if 2 ^ n * ρ < a then c n else 0) = ∑ n ∈ Finset.range (J + 1), c n := by
  rw [tsum_eq_sum (s := Finset.range (J + 1)) (fun n hn => ite_eq_right (fun h =>
    hn (Finset.mem_range.mpr (Nat.lt_succ_of_le ((hlev n).mp h)))))]
  exact Finset.sum_congr rfl fun n hn =>
    ite_eq_left ((hlev n).mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)))

/-- `Φ_{k,ρ}(∞) = ∞`: every level lies below `∞` and contributes at least `ρ`. -/
theorem dyadicLogOrlicz_top (k : ℕ) {ρ : ℝ≥0∞} (hρ0 : 0 < ρ) (hρ : ρ ≠ ∞) :
    dyadicLogOrlicz k ρ ∞ = ∞ := by
  have h : (∑' _ : ℕ, ρ) ≤ dyadicLogOrlicz k ρ ∞ := by
    unfold dyadicLogOrlicz
    refine tsum_le_tsum fun n => ?_
    have hfin : 2 ^ n * ρ < ∞ := ENNReal.mul_lt_top (by simp) hρ.lt_top
    rw [ite_eq_left hfin]
    calc ρ = 1 * (1 * ρ) := by rw [one_mul, one_mul]
      _ ≤ ((n : ℝ≥0∞) + 1) ^ k * (2 ^ n * ρ) :=
        mul_le_mul' (one_le_pow₀ le_add_self) (mul_le_mul' (one_le_pow₀ one_le_two) le_rfl)
  rw [ENNReal.tsum_const_eq_top_of_ne_zero hρ0.ne'] at h
  exact top_le_iff.mp h

/-- The dyadic level below `a` with the largest index bounds `Φ_{k,ρ}(a)` from below. -/
theorem last_level_le_dyadicLogOrlicz (k : ℕ) {ρ a : ℝ≥0∞} {J : ℕ}
    (hlev : ∀ n : ℕ, 2 ^ n * ρ < a ↔ n ≤ J) :
    ((J : ℝ≥0∞) + 1) ^ k * (2 ^ J * ρ) ≤ dyadicLogOrlicz k ρ a := by
  unfold dyadicLogOrlicz
  refine le_trans ?_ (le_tsum _ J)
  rw [ite_eq_left ((hlev J).mpr le_rfl)]

/-- The base truncation: `a 1_{a > ρ} ≤ 2 Φ_{0,ρ}(a)`. -/
theorem ite_lt_le_two_mul_dyadicLogOrlicz_zero {ρ : ℝ≥0∞} (hρ0 : 0 < ρ) (hρ : ρ ≠ ∞)
    (a : ℝ≥0∞) : (if ρ < a then a else 0) ≤ 2 * dyadicLogOrlicz 0 ρ a := by
  rcases eq_or_ne a ∞ with rfl | ha
  · rw [dyadicLogOrlicz_top 0 hρ0 hρ, ENNReal.mul_top two_ne_zero]
    exact le_top
  rcases le_or_gt a ρ with hle | hlt
  · rw [ite_eq_right (not_lt.mpr hle)]
    exact zero_le
  obtain ⟨J, hlev, hJ⟩ := exists_last_dyadic_level hρ0 hρ hlt ha
  rw [ite_eq_left hlt]
  calc a ≤ 2 * (2 ^ J * ρ) := hJ
    _ = 2 * (((J : ℝ≥0∞) + 1) ^ 0 * (2 ^ J * ρ)) := by rw [pow_zero, one_mul]
    _ ≤ 2 * dyadicLogOrlicz 0 ρ a :=
      mul_le_mul' le_rfl (last_level_le_dyadicLogOrlicz 0 hlev)

/-- The pointwise Orlicz gain: `∑_{2ⁿ ρ < a} (n + 1)ᵏ a ≤ 2 Φ_{k+1,ρ}(a)`. If `J` is the
last level below `a`, the left side is at most `(J + 1)ᵏ⁺¹ a ≤ 2 (J + 1)ᵏ⁺¹ 2ᴶ ρ`. -/
theorem tsum_ite_le_two_mul_dyadicLogOrlicz_succ (k : ℕ) {ρ : ℝ≥0∞} (hρ0 : 0 < ρ)
    (hρ : ρ ≠ ∞) (a : ℝ≥0∞) :
    (∑' n : ℕ, if 2 ^ n * ρ < a then ((n : ℝ≥0∞) + 1) ^ k * a else 0) ≤
      2 * dyadicLogOrlicz (k + 1) ρ a := by
  rcases eq_or_ne a ∞ with rfl | ha
  · rw [dyadicLogOrlicz_top (k + 1) hρ0 hρ, ENNReal.mul_top two_ne_zero]
    exact le_top
  rcases le_or_gt a ρ with hle | hlt
  · have hno : ∀ n : ℕ, ¬ (2 ^ n * ρ < a) := fun n h =>
      (not_lt.mpr hle) (lt_of_le_of_lt (le_mul_of_one_le_left' (one_le_pow₀ one_le_two)) h)
    simp [hno]
  obtain ⟨J, hlev, hJ⟩ := exists_last_dyadic_level hρ0 hρ hlt ha
  rw [tsum_ite_dyadic_level_eq_sum hlev]
  calc ∑ n ∈ Finset.range (J + 1), ((n : ℝ≥0∞) + 1) ^ k * a
      ≤ ∑ n ∈ Finset.range (J + 1), ((J : ℝ≥0∞) + 1) ^ k * a := by
        refine Finset.sum_le_sum fun n hn => mul_le_mul' (pow_le_pow_left₀ zero_le ?_ k) le_rfl
        have hnJ : n ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        exact add_le_add (Nat.cast_le.mpr hnJ) le_rfl
    _ = ((J : ℝ≥0∞) + 1) ^ (k + 1) * a := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ ((J : ℝ≥0∞) + 1) ^ (k + 1) * (2 * (2 ^ J * ρ)) := mul_le_mul' le_rfl hJ
    _ = 2 * (((J : ℝ≥0∞) + 1) ^ (k + 1) * (2 ^ J * ρ)) := by ring
    _ ≤ 2 * dyadicLogOrlicz (k + 1) ρ a :=
        mul_le_mul' le_rfl (last_level_le_dyadicLogOrlicz (k + 1) hlev)

/-! ## The one-step Orlicz estimate on a measure space -/

section MeasureSpace

variable {X : Type*} [MeasurableSpace X]

/-- Layer-cake form of the dyadic Orlicz integral:
`∫ Φ_{k,ρ}(G) dμ = ∑ₙ (n + 1)ᵏ 2ⁿ ρ μ{G > 2ⁿ ρ}`. -/
theorem lintegral_dyadicLogOrlicz (μ : Measure X) {G : X → ℝ≥0∞} (hG : Measurable G)
    (k : ℕ) (ρ : ℝ≥0∞) :
    ∫⁻ x, dyadicLogOrlicz k ρ (G x) ∂μ =
      ∑' n : ℕ, ((n : ℝ≥0∞) + 1) ^ k * (2 ^ n * ρ) * μ {x | 2 ^ n * ρ < G x} := by
  unfold dyadicLogOrlicz
  rw [lintegral_tsum fun n =>
    (Measurable.ite (measurableSet_lt measurable_const hG) measurable_const
      measurable_const).aemeasurable]
  refine tsum_congr fun n => ?_
  rw [← lintegral_indicator_const (measurableSet_lt measurable_const hG)]
  refine lintegral_congr fun x => ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]

/-- **One Orlicz step.** If `s μ{G > 2s} ≤ ∫_{H > s} H dμ` for every finite level `s`, then
`∫ Φ_{k,2ρ}(G) dμ ≤ 4 ∫ Φ_{k+1,ρ}(H) dμ`. -/
theorem lintegral_dyadicLogOrlicz_le_of_truncated_weak (μ : Measure X) {G H : X → ℝ≥0∞}
    (hG : Measurable G) (hH : Measurable H)
    (hweak : ∀ s : ℝ≥0∞, s ≠ ∞ →
      s * μ {x | 2 * s < G x} ≤ ∫⁻ x, {y | s < H y}.indicator H x ∂μ)
    (k : ℕ) {ρ : ℝ≥0∞} (hρ0 : 0 < ρ) (hρ : ρ ≠ ∞) :
    ∫⁻ x, dyadicLogOrlicz k (2 * ρ) (G x) ∂μ ≤ 4 * ∫⁻ x, dyadicLogOrlicz (k + 1) ρ (H x) ∂μ := by
  have hsum : ∫⁻ x, (∑' n : ℕ,
      if 2 ^ n * ρ < H x then ((n : ℝ≥0∞) + 1) ^ k * H x else 0) ∂μ =
      ∑' n : ℕ, ((n : ℝ≥0∞) + 1) ^ k * ∫⁻ x, {y | 2 ^ n * ρ < H y}.indicator H x ∂μ := by
    rw [lintegral_tsum fun n =>
      (Measurable.ite (measurableSet_lt measurable_const hH) (hH.const_mul _)
        measurable_const).aemeasurable]
    refine tsum_congr fun n => ?_
    rw [← lintegral_const_mul _ (hH.indicator (measurableSet_lt measurable_const hH))]
    refine lintegral_congr fun x => ?_
    by_cases h : 2 ^ n * ρ < H x
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, ite_eq_left h]
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, ite_eq_right h, mul_zero]
  calc ∫⁻ x, dyadicLogOrlicz k (2 * ρ) (G x) ∂μ
      = ∑' n : ℕ, ((n : ℝ≥0∞) + 1) ^ k * (2 ^ n * (2 * ρ)) *
          μ {x | 2 ^ n * (2 * ρ) < G x} := lintegral_dyadicLogOrlicz μ hG k (2 * ρ)
    _ = ∑' n : ℕ, 2 * (((n : ℝ≥0∞) + 1) ^ k *
          ((2 ^ n * ρ) * μ {x | 2 * (2 ^ n * ρ) < G x})) := by
        refine tsum_congr fun n => ?_
        have h2 : (2 : ℝ≥0∞) ^ n * (2 * ρ) = 2 * (2 ^ n * ρ) := by ring
        rw [h2]
        ring
    _ ≤ ∑' n : ℕ, 2 * (((n : ℝ≥0∞) + 1) ^ k *
          ∫⁻ x, {y | 2 ^ n * ρ < H y}.indicator H x ∂μ) :=
        tsum_le_tsum fun n => mul_le_mul' le_rfl
          (mul_le_mul' le_rfl (hweak _ (ENNReal.mul_ne_top (by simp) hρ)))
    _ = 2 * ∫⁻ x, (∑' n : ℕ,
          if 2 ^ n * ρ < H x then ((n : ℝ≥0∞) + 1) ^ k * H x else 0) ∂μ := by
        rw [ENNReal.tsum_mul_left, hsum]
    _ ≤ 2 * ∫⁻ x, 2 * dyadicLogOrlicz (k + 1) ρ (H x) ∂μ :=
        mul_le_mul' le_rfl (lintegral_mono fun x =>
          tsum_ite_le_two_mul_dyadicLogOrlicz_succ k hρ0 hρ (H x))
    _ = 4 * ∫⁻ x, dyadicLogOrlicz (k + 1) ρ (H x) ∂μ := by
        rw [lintegral_const_mul' 2 _ (by simp), ← mul_assoc]
        norm_num

end MeasureSpace

/-! ## Truncated weak type of the coordinate grid operators -/

/-- Truncated weak type for one cube grid: `s |{M_D H > 2s}| ≤ ∫_{H > s} H`. -/
theorem cubeGrid_truncated_weak {q : ℕ} (D : CubeGrid q) {H : (Fin q → ℝ) → ℝ≥0∞}
    (hH : Measurable H) (s : ℝ≥0∞) (hs : s ≠ ∞) :
    s * volume {y | 2 * s < Weighted.cubeMaximal volume D H y} ≤
      ∫⁻ y, {z | s < H z}.indicator H y := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  have hpos : 0 < s.toReal := ENNReal.toReal_pos hs0 hs
  have ht : 0 < 2 * s.toReal := by linarith
  have h := Weighted.half_mul_measure_lt_cubeMaximal_le volume D hH ht
  have e1 : ENNReal.ofReal (2 * s.toReal / 2) = s := by
    rw [show 2 * s.toReal / 2 = s.toReal by ring, ENNReal.ofReal_toReal hs]
  have e2 : ENNReal.ofReal (2 * s.toReal) = 2 * s := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_toReal hs, ENNReal.ofReal_ofNat]
  rw [e1, e2] at h
  exact h

variable {m : ℕ} {d : Fin m → ℕ}

/-- On the slice through `x` in the coordinate block `j`, the coordinate operator is
dominated by the one-parameter dyadic maximal function of the slice. -/
theorem coordinateGridMaximal_update_le_cubeMaximal (D : ∀ i, CubeGrid (d i)) (j : Fin m)
    (F : Specification.ProductPoint d → ℝ≥0∞) (x : Specification.ProductPoint d)
    (y : Fin (d j) → ℝ) :
    coordinateGridMaximal D j F (Function.update x j y) ≤
      Weighted.cubeMaximal volume (D j) (fun z => F (Function.update x j z)) y := by
  rw [coordinateGridMaximal_update]
  refine iSup_le fun Q => ?_
  obtain ⟨n, hn⟩ := Q.2
  by_cases hy : y ∈ (Q.1 : Set (Fin (d j) → ℝ))
  · rw [Set.indicator_of_mem hy]
    have h := Weighted.cubeAverage_le_cubeMaximal (ν := volume) (D := D j) (k := -n) hn hy
      (fun z => F (Function.update x j z))
    unfold Weighted.cubeAverage at h
    rw [ENNReal.div_eq_inv_mul] at h
    exact h
  · rw [Set.indicator_of_notMem hy]
    exact zero_le

/-- Truncated weak type of the coordinate operator `M_{D^j}`:
`s |{M_{D^j} F > 2s}| ≤ ∫_{F > s} F`, by the one-grid estimate on every slice. -/
theorem coordinateGridMaximal_truncated_weak (D : ∀ i, CubeGrid (d i)) (j : Fin m)
    {F : Specification.ProductPoint d → ℝ≥0∞} (hF : Measurable F) (s : ℝ≥0∞) (hs : s ≠ ∞) :
    s * volume {x | 2 * s < coordinateGridMaximal D j F x} ≤
      ∫⁻ x, {y | s < F y}.indicator F x := by
  have hM := measurable_coordinateGridMaximal D j F hF
  have hS : MeasurableSet {x | 2 * s < coordinateGridMaximal D j F x} :=
    measurableSet_lt measurable_const hM
  have hT : MeasurableSet {y | s < F y} := measurableSet_lt measurable_const hF
  rw [← lintegral_indicator_const hS]
  apply lintegral_le_of_lmarginal_le {j} (measurable_const.indicator hS) (hF.indicator hT)
  intro x
  simp only [lmarginal_singleton]
  have hxF : Measurable (fun y : Fin (d j) → ℝ => F (Function.update x j y)) :=
    hF.comp (measurable_update x (a := j))
  calc ∫⁻ y, {x | 2 * s < coordinateGridMaximal D j F x}.indicator (fun _ => s)
        (Function.update x j y)
      ≤ ∫⁻ y, {y | 2 * s < Weighted.cubeMaximal volume (D j)
          (fun z => F (Function.update x j z)) y}.indicator (fun _ => s) y := by
        refine lintegral_mono fun y => ?_
        by_cases hy : 2 * s < coordinateGridMaximal D j F (Function.update x j y)
        · have hy' : 2 * s < Weighted.cubeMaximal volume (D j)
              (fun z => F (Function.update x j z)) y :=
            lt_of_lt_of_le hy (coordinateGridMaximal_update_le_cubeMaximal D j F x y)
          simp only [Set.indicator_apply, Set.mem_ofPred_eq, ite_eq_left hy, ite_eq_left hy', le_rfl]
        · simp only [Set.indicator_apply, Set.mem_ofPred_eq, ite_eq_right hy]
          exact zero_le
    _ = s * volume {y | 2 * s < Weighted.cubeMaximal volume (D j)
          (fun z => F (Function.update x j z)) y} :=
        lintegral_indicator_const (measurableSet_lt measurable_const
          (Weighted.measurable_cubeMaximal _ _ _)) s
    _ ≤ ∫⁻ y, {z | s < F (Function.update x j z)}.indicator
          (fun z => F (Function.update x j z)) y :=
        cubeGrid_truncated_weak (D j) hxF s hs
    _ = ∫⁻ y, {y | s < F y}.indicator F (Function.update x j y) := by
        refine lintegral_congr fun y => ?_
        simp only [Set.indicator_apply, Set.mem_ofPred_eq]

/-! ## Iteration over the coordinate blocks -/

/-- Each coordinate operator gains one logarithm:
`∫ Φ_{k, 2^ℓ ρ}(M_{D^{j₁}} ⋯ M_{D^{j_ℓ}} F) ≤ 4^ℓ ∫ Φ_{k+ℓ, ρ}(F)` for an ordered list of
`ℓ` coordinate blocks. -/
theorem lintegral_dyadicLogOrlicz_foldr_coordinateGridMaximal_le
    (D : ∀ i, CubeGrid (d i)) {F : Specification.ProductPoint d → ℝ≥0∞} (hF : Measurable F)
    (order : List (Fin m)) (k : ℕ) {ρ : ℝ≥0∞} (hρ0 : 0 < ρ) (hρ : ρ ≠ ∞) :
    ∫⁻ x, dyadicLogOrlicz k (2 ^ order.length * ρ)
        (order.foldr (fun j G => coordinateGridMaximal D j G) F x) ≤
      4 ^ order.length * ∫⁻ x, dyadicLogOrlicz (k + order.length) ρ (F x) := by
  induction order generalizing k with
  | nil => simp
  | cons j order ih =>
      set G := order.foldr (fun j G => coordinateGridMaximal D j G) F with hG_def
      have hGm : Measurable G := measurable_foldr_coordinateGridMaximal D order F hF
      have hlev0 : 0 < 2 ^ order.length * ρ :=
        ENNReal.mul_pos (pow_ne_zero _ two_ne_zero) hρ0.ne'
      have hlev : 2 ^ order.length * ρ ≠ ∞ := ENNReal.mul_ne_top (by simp) hρ
      have hstep := lintegral_dyadicLogOrlicz_le_of_truncated_weak volume
        (measurable_coordinateGridMaximal D j G hGm) hGm
        (fun s hs => coordinateGridMaximal_truncated_weak D j hGm s hs) k hlev0 hlev
      have hpow : (2 : ℝ≥0∞) ^ (j :: order).length * ρ = 2 * (2 ^ order.length * ρ) := by
        rw [List.length_cons, pow_succ]
        ring
      calc ∫⁻ x, dyadicLogOrlicz k (2 ^ (j :: order).length * ρ)
            ((j :: order).foldr (fun j G => coordinateGridMaximal D j G) F x)
          = ∫⁻ x, dyadicLogOrlicz k (2 * (2 ^ order.length * ρ))
              (coordinateGridMaximal D j G x) := by
            rw [hpow]
            rfl
        _ ≤ 4 * ∫⁻ x, dyadicLogOrlicz (k + 1) (2 ^ order.length * ρ) (G x) := hstep
        _ ≤ 4 * (4 ^ order.length * ∫⁻ x, dyadicLogOrlicz (k + 1 + order.length) ρ (F x)) :=
            mul_le_mul' le_rfl (ih (k + 1))
        _ = 4 ^ (j :: order).length *
              ∫⁻ x, dyadicLogOrlicz (k + (j :: order).length) ρ (F x) := by
            rw [List.length_cons, pow_succ, show k + 1 + order.length = k + (order.length + 1) by
              omega]
            ring

/-- Distribution estimate for a nonempty ordered composition `M_{D^j} M_{D^{j₁}} ⋯ M_{D^{j_ℓ}}`:
`2^ℓ ρ |{M_{D^j} ⋯ F > 2^{ℓ+1} ρ}| ≤ 2 · 4^ℓ ∫ Φ_{ℓ,ρ}(F)`. -/
theorem volume_lt_coordinateGridMaximal_foldr_le (D : ∀ i, CubeGrid (d i))
    {F : Specification.ProductPoint d → ℝ≥0∞} (hF : Measurable F) (j : Fin m)
    (order : List (Fin m)) {ρ : ℝ≥0∞} (hρ0 : 0 < ρ) (hρ : ρ ≠ ∞) :
    2 ^ order.length * ρ * volume {x | 2 * (2 ^ order.length * ρ) <
        coordinateGridMaximal D j (order.foldr (fun i G => coordinateGridMaximal D i G) F) x} ≤
      2 * 4 ^ order.length * ∫⁻ x, dyadicLogOrlicz order.length ρ (F x) := by
  set G := order.foldr (fun i G => coordinateGridMaximal D i G) F with hG_def
  have hGm : Measurable G := measurable_foldr_coordinateGridMaximal D order F hF
  have hlev0 : 0 < 2 ^ order.length * ρ :=
    ENNReal.mul_pos (pow_ne_zero _ two_ne_zero) hρ0.ne'
  have hlev : 2 ^ order.length * ρ ≠ ∞ := ENNReal.mul_ne_top (by simp) hρ
  calc 2 ^ order.length * ρ * volume {x | 2 * (2 ^ order.length * ρ) <
        coordinateGridMaximal D j G x}
      ≤ ∫⁻ x, {y | 2 ^ order.length * ρ < G y}.indicator G x :=
        coordinateGridMaximal_truncated_weak D j hGm _ hlev
    _ ≤ ∫⁻ x, 2 * dyadicLogOrlicz 0 (2 ^ order.length * ρ) (G x) := by
        refine lintegral_mono fun x => ?_
        simp only [Set.indicator_apply, Set.mem_ofPred_eq]
        exact ite_lt_le_two_mul_dyadicLogOrlicz_zero hlev0 hlev (G x)
    _ = 2 * ∫⁻ x, dyadicLogOrlicz 0 (2 ^ order.length * ρ) (G x) :=
        lintegral_const_mul' 2 _ (by simp)
    _ ≤ 2 * (4 ^ order.length * ∫⁻ x, dyadicLogOrlicz (0 + order.length) ρ (F x)) :=
        mul_le_mul' le_rfl
          (lintegral_dyadicLogOrlicz_foldr_coordinateGridMaximal_le D hF order 0 hρ0 hρ)
    _ = 2 * 4 ^ order.length * ∫⁻ x, dyadicLogOrlicz order.length ρ (F x) := by
        rw [zero_add, mul_assoc]

/-- **Iterated `L log L` distribution inequality, dyadic form.** For `m = n + 1` coordinate
blocks and a level `ρ ∈ (0, ∞)`,
`2ⁿ ρ |{M_{D^1} ⋯ M_{D^m} F > 2^{n+1} ρ}| ≤ 2 · 4ⁿ ∫ Φ_{n,ρ}(F)`. -/
theorem volume_lt_iteratedGridMaximal_le_dyadicLogOrlicz {n : ℕ} {d : Fin (n + 1) → ℕ}
    (D : ∀ i, CubeGrid (d i)) {F : Specification.ProductPoint d → ℝ≥0∞} (hF : Measurable F)
    {ρ : ℝ≥0∞} (hρ0 : 0 < ρ) (hρ : ρ ≠ ∞) :
    2 ^ n * ρ * volume {x | 2 * (2 ^ n * ρ) < iteratedGridMaximal D F x} ≤
      2 * 4 ^ n * ∫⁻ x, dyadicLogOrlicz n ρ (F x) := by
  unfold iteratedGridMaximal
  have hlen : (List.finRange (n + 1)).length = n + 1 := List.length_finRange
  cases hL : List.finRange (n + 1) with
  | nil => rw [hL] at hlen; simp at hlen
  | cons j order =>
      rw [hL] at hlen
      have horder : order.length = n := by simpa using hlen
      have h := volume_lt_coordinateGridMaximal_foldr_le D hF j order hρ0 hρ
      rw [horder] at h
      simpa only [List.foldr_cons] using h

/-- The dyadic distribution inequality for an almost everywhere measurable input. -/
theorem volume_lt_iteratedGridMaximal_le_dyadicLogOrlicz_ae {n : ℕ} {d : Fin (n + 1) → ℕ}
    (D : ∀ i, CubeGrid (d i)) {F : Specification.ProductPoint d → ℝ≥0∞}
    (hF : AEMeasurable F volume) {ρ : ℝ≥0∞} (hρ0 : 0 < ρ) (hρ : ρ ≠ ∞) :
    2 ^ n * ρ * volume {x | 2 * (2 ^ n * ρ) < iteratedGridMaximal D F x} ≤
      2 * 4 ^ n * ∫⁻ x, dyadicLogOrlicz n ρ (F x) := by
  have hM := iteratedGridMaximal_ae_congr D F (hF.mk F) hF.ae_eq_mk
  have hset : volume {x | 2 * (2 ^ n * ρ) < iteratedGridMaximal D F x} =
      volume {x | 2 * (2 ^ n * ρ) < iteratedGridMaximal D (hF.mk F) x} := by
    apply measure_congr
    filter_upwards [hM] with x hx
    rw [hx]
  have hint : ∫⁻ x, dyadicLogOrlicz n ρ (F x) = ∫⁻ x, dyadicLogOrlicz n ρ (hF.mk F x) :=
    lintegral_congr_ae (hF.ae_eq_mk.fun_comp (dyadicLogOrlicz n ρ))
  rw [hset, hint]
  exact volume_lt_iteratedGridMaximal_le_dyadicLogOrlicz D hF.measurable_mk hρ0 hρ

/-! ## Comparison with `u [log(e + u)]ⁿ` -/

/-- The geometric sum `∑_{i < J} 2ⁱ ≤ 2ᴶ`. -/
theorem sum_range_two_pow_le (J : ℕ) : ∑ i ∈ Finset.range J, (2 : ℝ≥0∞) ^ i ≤ 2 ^ J := by
  induction J with
  | zero => simp
  | succ J ih =>
      rw [Finset.sum_range_succ, pow_succ]
      calc ∑ i ∈ Finset.range J, (2 : ℝ≥0∞) ^ i + 2 ^ J ≤ 2 ^ J + 2 ^ J := add_le_add ih le_rfl
        _ = 2 ^ J * 2 := by ring

/-- Upper bound of `Φ_{k,ρ}(a)` by its last level: if `J` is the last level with
`2ᴶ ρ < a`, then `Φ_{k,ρ}(a) ≤ (J + 1)ᵏ 2ᴶ⁺¹ ρ ≤ 2 (J + 1)ᵏ a`. -/
theorem dyadicLogOrlicz_le_of_last_level (k : ℕ) {ρ a : ℝ≥0∞} (hρ0 : 0 < ρ) (hρ : ρ ≠ ∞)
    (hρa : ρ < a) (ha : a ≠ ∞) :
    ∃ J : ℕ, 2 ^ J * ρ < a ∧ dyadicLogOrlicz k ρ a ≤ ((J : ℝ≥0∞) + 1) ^ k * (2 * a) := by
  obtain ⟨J, hlev, -⟩ := exists_last_dyadic_level hρ0 hρ hρa ha
  have hJ : 2 ^ J * ρ < a := (hlev J).mpr le_rfl
  refine ⟨J, hJ, ?_⟩
  unfold dyadicLogOrlicz
  rw [tsum_ite_dyadic_level_eq_sum hlev]
  calc ∑ n ∈ Finset.range (J + 1), ((n : ℝ≥0∞) + 1) ^ k * (2 ^ n * ρ)
      ≤ ∑ n ∈ Finset.range (J + 1), ((J : ℝ≥0∞) + 1) ^ k * (2 ^ n * ρ) := by
        refine Finset.sum_le_sum fun n hn => mul_le_mul' (pow_le_pow_left₀ zero_le ?_ k) le_rfl
        have hnJ : n ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        exact add_le_add (Nat.cast_le.mpr hnJ) le_rfl
    _ = ((J : ℝ≥0∞) + 1) ^ k * ((∑ n ∈ Finset.range (J + 1), (2 : ℝ≥0∞) ^ n) * ρ) := by
        rw [Finset.sum_mul, Finset.mul_sum]
    _ ≤ ((J : ℝ≥0∞) + 1) ^ k * (2 ^ (J + 1) * ρ) :=
        mul_le_mul' le_rfl (mul_le_mul' (sum_range_two_pow_le _) le_rfl)
    _ = ((J : ℝ≥0∞) + 1) ^ k * (2 * (2 ^ J * ρ)) := by ring
    _ ≤ ((J : ℝ≥0∞) + 1) ^ k * (2 * a) := mul_le_mul' le_rfl (mul_le_mul' le_rfl hJ.le)

/-- Pointwise comparison with the Orlicz function `u [log(e + u)]ᵏ`, `u = b/λ`, at the level
`ρ = λ / 2ᴺ`: `Φ_{k,ρ}(b) ≤ 2 (N + 3)ᵏ λ u [log(e + u)]ᵏ`. The last level `J` below `b`
satisfies `2ᴶ < 2ᴺ u`, hence `J + 1 ≤ (N + 3) log(e + u)`. -/
theorem dyadicLogOrlicz_ofReal_le (k N : ℕ) {lam : ℝ} (hlam : 0 < lam) (b : ℝ) :
    dyadicLogOrlicz k (ENNReal.ofReal (lam / 2 ^ N)) (ENNReal.ofReal b) ≤
      ENNReal.ofReal (2 * ((N : ℝ) + 3) ^ k * lam *
        (b / lam * Real.log (Real.exp 1 + b / lam) ^ k)) := by
  set ρ := ENNReal.ofReal (lam / 2 ^ N) with hρ_def
  have hρ0 : 0 < ρ := ENNReal.ofReal_pos.mpr (by positivity)
  have hρ : ρ ≠ ∞ := ENNReal.ofReal_ne_top
  rcases le_or_gt (ENNReal.ofReal b) ρ with hle | hlt
  · have hno : ∀ n : ℕ, ¬ (2 ^ n * ρ < ENNReal.ofReal b) := fun n h =>
      (not_lt.mpr hle) (lt_of_le_of_lt (le_mul_of_one_le_left' (one_le_pow₀ one_le_two)) h)
    have hzero : dyadicLogOrlicz k ρ (ENNReal.ofReal b) = 0 := by
      unfold dyadicLogOrlicz
      simp [hno]
    rw [hzero]
    exact zero_le
  obtain ⟨J, hJlt, hJ⟩ := dyadicLogOrlicz_le_of_last_level k hρ0 hρ hlt ENNReal.ofReal_ne_top
  refine hJ.trans ?_
  have hJreal : (2 : ℝ) ^ J * (lam / 2 ^ N) < b := by
    have h2 : (2 : ℝ≥0∞) ^ J * ρ = ENNReal.ofReal ((2 : ℝ) ^ J * (lam / 2 ^ N)) := by
      rw [hρ_def, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two,
        ENNReal.ofReal_ofNat]
    rw [h2] at hJlt
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp hJlt
  have hbpos : 0 < b := lt_of_le_of_lt (by positivity) hJreal
  set u := b / lam with hu_def
  set L := Real.log (Real.exp 1 + u) with hL_def
  have hu : 0 < u := div_pos hbpos hlam
  have hL1 : 1 ≤ L := by
    have h := Real.log_le_log (Real.exp_pos 1) (by linarith : Real.exp 1 ≤ Real.exp 1 + u)
    rwa [Real.log_exp, ← hL_def] at h
  have hLu : Real.log u ≤ L := Real.log_le_log hu (by linarith [Real.exp_pos 1])
  have h1 : (2 : ℝ) ^ J < 2 ^ N * u := by
    rw [hu_def, mul_div_assoc', lt_div_iff₀ hlam]
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)] at hJreal
    linarith [mul_comm b ((2 : ℝ) ^ N)]
  have hlog : (J : ℝ) * Real.log 2 < (N : ℝ) * Real.log 2 + Real.log u := by
    have h := Real.log_lt_log (by positivity) h1
    rwa [Real.log_mul (by positivity) hu.ne', Real.log_pow, Real.log_pow] at h
  have hl2 : 1 / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [Real.log_inv] at h
    linarith
  have hJL : (J : ℝ) + 1 ≤ ((N : ℝ) + 3) * L := by
    have hNL : (N : ℝ) ≤ N * L := le_mul_of_one_le_right (Nat.cast_nonneg N) hL1
    have hexp : ((N : ℝ) + 3) * L = N * L + 3 * L := by ring
    rcases le_or_gt (J : ℝ) N with hJN | hJN
    · linarith
    · have hpos : 0 < (J : ℝ) - N := by linarith
      have h3 : ((J : ℝ) - N) * (1 / 2) ≤ ((J : ℝ) - N) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hl2 hpos.le
      have h4 : ((J : ℝ) - N) * Real.log 2 < Real.log u := by
        linarith [show ((J : ℝ) - N) * Real.log 2 = J * Real.log 2 - N * Real.log 2 by ring]
      linarith
  have hcast : ((J : ℝ≥0∞) + 1) ^ k * (2 * ENNReal.ofReal b) =
      ENNReal.ofReal (((J : ℝ) + 1) ^ k * (2 * b)) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
      ENNReal.ofReal_add (Nat.cast_nonneg J) zero_le_one, ENNReal.ofReal_natCast,
      ENNReal.ofReal_one]
  rw [hcast]
  apply ENNReal.ofReal_le_ofReal
  have hpow : ((J : ℝ) + 1) ^ k ≤ ((N : ℝ) + 3) ^ k * L ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hJL k
  have hbu : b = lam * u := by
    rw [hu_def]
    field_simp
  calc ((J : ℝ) + 1) ^ k * (2 * b) ≤ ((N : ℝ) + 3) ^ k * L ^ k * (2 * b) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = 2 * ((N : ℝ) + 3) ^ k * lam * (u * L ^ k) := by
        rw [hbu]
        ring

/-- **Iterated `L log L` distribution inequality.** For `m = n + 1` coordinate blocks, an
almost everywhere strongly measurable `f` and `λ > 0`,
`|{M_{D^1} ⋯ M_{D^m} |f| > λ}| ≤ 8 · 4ⁿ (n + 4)ⁿ ∫ (|f|/λ) [log(e + |f|/λ)]ⁿ`.
The constant depends only on `n = m - 1`. -/
theorem volume_lt_iteratedGridMaximal_le_logPower {n : ℕ} {d : Fin (n + 1) → ℕ}
    (D : ∀ i, CubeGrid (d i)) {f : Specification.ProductPoint d → ℝ}
    (hf : AEStronglyMeasurable f volume) {lam : ℝ} (hlam : 0 < lam) :
    volume {x | ENNReal.ofReal lam < iteratedGridMaximal D (fun y => ENNReal.ofReal |f y|) x} ≤
      ENNReal.ofReal (8 * 4 ^ n * ((n : ℝ) + 4) ^ n) *
        ∫⁻ x, ENNReal.ofReal (|f x| / lam * Real.log (Real.exp 1 + |f x| / lam) ^ (n : ℝ)) := by
  have hF : AEMeasurable (fun y => ENNReal.ofReal |f y|) volume := by
    simpa only [Real.eNorm_eq_ofReal_abs] using hf.eNorm
  set ρ := ENNReal.ofReal (lam / 2 ^ (n + 1)) with hρ_def
  have hρ0 : 0 < ρ := ENNReal.ofReal_pos.mpr (by positivity)
  have hρ : ρ ≠ ∞ := ENNReal.ofReal_ne_top
  have hA : 2 ^ n * ρ = ENNReal.ofReal (lam / 2) := by
    rw [hρ_def, show (2 : ℝ≥0∞) ^ n = ENNReal.ofReal (2 ^ n) by
      rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hlev : 2 * (2 ^ n * ρ) = ENNReal.ofReal lam := by
    rw [hA, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul zero_le_two]
    congr 1
    ring
  have hmain := volume_lt_iteratedGridMaximal_le_dyadicLogOrlicz_ae D hF hρ0 hρ
  rw [hlev, hA] at hmain
  have hint : ∫⁻ x, dyadicLogOrlicz n ρ (ENNReal.ofReal |f x|) ≤
      ENNReal.ofReal (2 * ((n : ℝ) + 4) ^ n * lam) *
        ∫⁻ x, ENNReal.ofReal (|f x| / lam * Real.log (Real.exp 1 + |f x| / lam) ^ (n : ℝ)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_natCast]
    refine (dyadicLogOrlicz_ofReal_le n (n + 1) hlam |f x|).trans (le_of_eq ?_)
    congr 1
    push_cast
    ring
  have hz : ENNReal.ofReal (lam / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have key : ENNReal.ofReal (lam / 2) *
      volume {x | ENNReal.ofReal lam < iteratedGridMaximal D (fun y => ENNReal.ofReal |f y|) x} ≤
      ENNReal.ofReal (lam / 2) * (ENNReal.ofReal (8 * 4 ^ n * ((n : ℝ) + 4) ^ n) *
        ∫⁻ x, ENNReal.ofReal (|f x| / lam * Real.log (Real.exp 1 + |f x| / lam) ^ (n : ℝ))) := by
    calc _ ≤ 2 * 4 ^ n * ∫⁻ x, dyadicLogOrlicz n ρ (ENNReal.ofReal |f x|) := hmain
      _ ≤ 2 * 4 ^ n * (ENNReal.ofReal (2 * ((n : ℝ) + 4) ^ n * lam) *
          ∫⁻ x, ENNReal.ofReal (|f x| / lam * Real.log (Real.exp 1 + |f x| / lam) ^ (n : ℝ))) :=
          mul_le_mul' le_rfl hint
      _ = _ := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            show (2 : ℝ≥0∞) * 4 ^ n = ENNReal.ofReal (2 * 4 ^ n) by
              rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_pow (by norm_num),
                ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat],
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          ring
  exact (ENNReal.mul_le_mul_iff_right hz ENNReal.ofReal_ne_top).1 key

end

/-! ## The endpoint for families of dyadic rectangles -/

noncomputable section

open Zygmund.RectangleGeometry Zygmund.DyadicFamilies.FixedFamily
  Zygmund.Endpoint.Specification

/-- **Iterated `L log L` distribution inequality for the rectangular maximal function.** For
`m = n + 1` coordinate blocks, a family `E` of rectangles of a product of cube grids, an
almost everywhere strongly measurable `f` and `λ > 0`,
`|{M_E f > λ}| ≤ 8 · 4ⁿ (n + 4)ⁿ ∫ (|f|/λ) [log(e + |f|/λ)]ⁿ`, with the rectangles
`rectangle R`. The maximal function of `E` is at most that of the whole grid, which in grouped
coordinates is dominated almost everywhere by `M_{D^1} ⋯ M_{D^m} |f|`. -/
theorem volume_lt_setAverageMaximal_le_logPower {n : ℕ} {d : Fin (n + 1) → ℕ}
    (D : ∀ i, CubeGrid (d i)) {E : Set (Rectangle d)} (hE : E ⊆ gridRectangles D)
    {f : Point d → ℝ} (hf : AEStronglyMeasurable f volume) {lam : ℝ} (hlam : 0 < lam) :
    volume {x | ENNReal.ofReal lam < setAverageMaximal volume rectangle E f x} ≤
      ENNReal.ofReal (8 * 4 ^ n * ((n : ℝ) + 4) ^ n) *
        ∫⁻ x, ENNReal.ofReal (logPowerOrlicz n (|f x| / lam)) := by
  have hmp := Zygmund.Dyadic.Geometry.volume_preserving_flattenCoordinates d
  have hfe : AEStronglyMeasurable
      (fun z => f (Zygmund.Dyadic.Geometry.flattenCoordinates d z)) volume :=
    hf.comp_measurePreserving hmp
  calc volume {x | ENNReal.ofReal lam < setAverageMaximal volume rectangle E f x}
      ≤ volume {x | ENNReal.ofReal lam < maximal (gridRectangles D) f x} :=
        measure_mono fun x hx => lt_of_lt_of_le hx (FixedFamily.setAverageMaximal_mono hE f x)
    _ = volume (Zygmund.Dyadic.Geometry.flattenCoordinates d ⁻¹'
          {x | ENNReal.ofReal lam < maximal (gridRectangles D) f x}) :=
        (hmp.measure_preimage_equiv _).symm
    _ = volume {z | ENNReal.ofReal lam < Zygmund.Dyadic.Specification.productMaximal
          (gridRectangles D) (fun z => f (Zygmund.Dyadic.Geometry.flattenCoordinates d z))
          z} := by
        congr 1
        ext z
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, LabelCounting.maximal_flattenCoordinates]
    _ ≤ volume {z | ENNReal.ofReal lam < Zygmund.Dyadic.iteratedGridMaximal D
          (fun y => ENNReal.ofReal |f (Zygmund.Dyadic.Geometry.flattenCoordinates d y)|)
          z} := by
        refine measure_mono_ae ?_
        filter_upwards [Zygmund.Dyadic.productMaximal_le_iteratedGridMaximal_ae D _ hfe]
          with z hz hlt
        exact lt_of_lt_of_le hlt hz
    _ ≤ ENNReal.ofReal (8 * 4 ^ n * ((n : ℝ) + 4) ^ n) *
          ∫⁻ z, ENNReal.ofReal (logPowerOrlicz n
            (|f (Zygmund.Dyadic.Geometry.flattenCoordinates d z)| / lam)) :=
        volume_lt_iteratedGridMaximal_le_logPower D hfe hlam
    _ = ENNReal.ofReal (8 * 4 ^ n * ((n : ℝ) + 4) ^ n) *
          ∫⁻ x, ENNReal.ofReal (logPowerOrlicz n (|f x| / lam)) := by
        congr 1
        exact hmp.lintegral_comp_emb
          (Zygmund.Dyadic.Geometry.flattenCoordinates d).measurableEmbedding
          (fun x => ENNReal.ofReal (logPowerOrlicz n (|f x| / lam)))

/-- **Jessen–Marcinkiewicz–Zygmund endpoint for all dyadic rectangles** : for
`m ≥ 2`, every family `E` of rectangles of a product of half-open grids satisfies
`|{M_E f > λ}| ≤ K ∫ (|f|/λ) [log(e + |f|/λ)]^{m-1}` for locally integrable `f` and `λ > 0`,
with `K = 8 · 4^{m-1} (m + 3)^{m-1}` depending only on `m`. This is the endpoint entry
`α = m - 1` of the first row of the table of the estimates for the dyadic classes. -/
theorem jmzEndpoint : JMZEndpoint := by
  intro m d hm _
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hα : ((n + 1 : ℕ) : ℝ) - 1 = n := by push_cast; ring
  rw [hα]
  refine ⟨8 * 4 ^ n * ((n : ℝ) + 4) ^ n, fun G E hE _ f hf lam hlam => ?_⟩
  have hc : E.Countable := (halfOpenGridRectangles_countable G).mono hE
  -- The half-open and `(lower, upper]` conventions give the same level set up to a null set.
  have hset : {x | ENNReal.ofReal lam < setAverageMaximal volume rectangleIco E f x} =ᵐ[volume]
      {x | ENNReal.ofReal lam < setAverageMaximal volume rectangle E f x} := by
    filter_upwards [setAverageMaximal_rectangleIco_ae_eq Measure.AbsolutelyContinuous.rfl hc f]
      with x hx
    exact Iff.of_eq (congrArg (ENNReal.ofReal lam < ·) hx)
  rw [measure_congr hset]
  exact volume_lt_setAverageMaximal_le_logPower (fun i => (G i).toCubeGrid) hE
    hf.aestronglyMeasurable hlam

end

end Zygmund.DyadicFamilies.EstimateImplications
