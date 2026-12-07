module

public import Zygmund.Endpoint.Specification.RectangleAndWeightIdentities
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# The lower density inequality and the estimates on the slices

Let `v` be a positive locally integrable weight with rectangular bound `[v]_{A_s} ≤ A` and
`ν = v dx`. The first inequality of the rectangular weight density inequalities,
`A⁻¹ (|E|/|R|)^s ≤ ν(E)/ν(R)` for products of cubes `R` and `E ⊆ R`,
follows from Hölder's inequality. With `σ = v^{-1/(s-1)}`,
`|E| = ∫_E v^{1/s} v^{-1/s} ≤ ν(E)^{1/s} (∫_E σ)^{(s-1)/s}`, so
`|E|^s ≤ ν(E) (|R| ⟨σ⟩_R)^{s-1}`. Dividing by `|R|^s` and using `ν(R) = |R| ⟨v⟩_R`,
`(|E|/|R|)^s ≤ (ν(E)/ν(R)) ⟨v⟩_R ⟨σ⟩_R^{s-1} ≤ A ν(E)/ν(R)`.

Consequently the lower-density part of `DensityMaximalAndOverlapOnSlices` holds for every admissible slice
weight, and the estimates on the slices reduce to the strong maximal and overlap estimates.
-/

open MeasureTheory Set
open scoped ENNReal

public section

namespace Zygmund.Endpoint

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification

variable {m : ℕ} {d : Fin m → ℕ}

/-- Hölder's inequality in the proof of the rectangular weight density inequalities: for a positive weight `v`,
`s > 1` and any set `E`, `|E|^s ≤ (∫_E v) (∫_E v^{-1/(s-1)})^{s-1}`. It comes from
`|E| = ∫_E v^{1/s} v^{-1/s}` and Hölder with exponents `s` and `s/(s-1)`. -/
theorem volume_rpow_le_setLIntegral_mul {s : ℝ} (hs : 1 < s) {v : Point d → ℝ}
    (hv0 : ∀ x, 0 < v x) (hvm : AEMeasurable v volume) (E : Set (Point d)) :
    volume E ^ s ≤ (∫⁻ x in E, ENNReal.ofReal (v x)) *
      (∫⁻ x in E, ENNReal.ofReal (v x ^ (-(s - 1)⁻¹))) ^ (s - 1) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hs1 : 0 < s - 1 := sub_pos.2 hs
  have hpq : s.HolderConjugate (s / (s - 1)) := Real.HolderConjugate.conjExponent hs
  -- the factors `v^{1/s}` and `v^{-1/s}`, whose product is `1`
  have hfg : ∀ x, ((fun y => ENNReal.ofReal (v y ^ s⁻¹)) *
      fun y => ENNReal.ofReal (v y ^ (-s⁻¹))) x = 1 := by
    intro x
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (hv0 x).le _), ← Real.rpow_add (hv0 x),
      add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  have hf : ∀ x, ENNReal.ofReal (v x ^ s⁻¹) ^ s = ENNReal.ofReal (v x) := by
    intro x
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hv0 x).le _) hs0.le,
      ← Real.rpow_mul (hv0 x).le, inv_mul_cancel₀ hs0.ne', Real.rpow_one]
  have hg : ∀ x, ENNReal.ofReal (v x ^ (-s⁻¹)) ^ (s / (s - 1)) =
      ENNReal.ofReal (v x ^ (-(s - 1)⁻¹)) := by
    intro x
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hv0 x).le _) (by positivity),
      ← Real.rpow_mul (hv0 x).le]
    congr 2
    field_simp
  have hfm : AEMeasurable (fun y => ENNReal.ofReal (v y ^ s⁻¹)) (volume.restrict E) :=
    (hvm.pow_const _).ennreal_ofReal.restrict
  have hgm : AEMeasurable (fun y => ENNReal.ofReal (v y ^ (-s⁻¹))) (volume.restrict E) :=
    (hvm.pow_const _).ennreal_ofReal.restrict
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict E) hpq hfm hgm
  simp only [hfg, hf, hg, lintegral_one, Measure.restrict_apply_univ] at hH
  calc volume E ^ s
      ≤ ((∫⁻ x in E, ENNReal.ofReal (v x)) ^ (1 / s) *
          (∫⁻ x in E, ENNReal.ofReal (v x ^ (-(s - 1)⁻¹))) ^ (1 / (s / (s - 1)))) ^ s :=
        ENNReal.rpow_le_rpow hH hs0.le
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        one_div_mul_cancel hs0.ne', ENNReal.rpow_one]
      congr 2
      field_simp

/-- The first inequality of the rectangular weight density inequalities, from Hölder's inequality: if `v > 0` is
locally integrable with `[v]_{A_s} ≤ A`, then `A⁻¹ (|E|/|R|)^s ≤ ν(E)/ν(R)` for `ν = v dx`,
every product of cubes `R` and every `E ⊆ R`. -/
theorem lowerDensity_of_apBound {s A : ℝ} (hs : 1 < s) {v : Point d → ℝ}
    (hv0 : ∀ x, 0 < v x) (hv : LocallyIntegrable v volume) (hAp : ApBound s A v) :
    LowerDensity s A v := by
  intro R hR E hER _hE
  rcases le_or_gt A 0 with hA | hA
  · rw [ENNReal.ofReal_of_nonpos (inv_nonpos.2 hA), zero_mul]
    exact bot_le
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hs1 : 0 ≤ s - 1 := (sub_pos.2 hs).le
  have hvm : AEMeasurable v volume := hv.aestronglyMeasurable.aemeasurable
  have hAR := hAp R hR
  rw [withDensity_apply', withDensity_apply']
  -- the side length data: `r = |R|`, `V = ν(R)`, `S = ∫_R σ`, `e = ν(E)`
  set r := volume (rectangle R) with hr
  set V := ∫⁻ x in rectangle R, ENNReal.ofReal (v x) with hV
  set S := ∫⁻ x in rectangle R, ENNReal.ofReal (v x ^ (-(s - 1)⁻¹)) with hS
  set e := ∫⁻ x in E, ENNReal.ofReal (v x) with he
  have hr0 : r ≠ 0 := (volume_rectangle_pos R).ne'
  have hrtop : r ≠ ∞ := volume_rectangle_ne_top R
  -- `ν(R) < ∞`, since `R` lies in a compact box and `v` is locally integrable
  have hVtop : V ≠ ∞ := by
    have hK : IsCompact (univ.pi fun k => Icc (lowerCoord R k) (upperCoord R k)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hsub : rectangle R ⊆ univ.pi fun k => Icc (lowerCoord R k) (upperCoord R k) := by
      rw [rectangle_eq_pi]
      exact pi_mono fun _ _ => Ioc_subset_Icc_self
    exact (Integrable.lintegral_lt_top ((hv.integrableOn_isCompact hK).mono_set hsub)).ne
  -- `ν(R) > 0`: Hölder on `R` gives `|R|^s ≤ ν(R) (∫_R σ)^{s-1}`
  have hV0 : V ≠ 0 := by
    intro h0
    have hHR := volume_rpow_le_setLIntegral_mul hs hv0 hvm (rectangle R)
    rw [← hr, ← hV, h0, zero_mul, nonpos_iff_eq_zero, ENNReal.rpow_eq_zero_iff] at hHR
    rcases hHR with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hr0 h1
    · linarith
  -- Hölder on `E`: `|E|^s ≤ ν(E) (∫_R σ)^{s-1}`
  have hE : volume E ^ s ≤ e * S ^ (s - 1) := by
    refine (volume_rpow_le_setLIntegral_mul hs hv0 hvm E).trans ?_
    gcongr
    exact lintegral_mono_set hER
  -- the `A_s` bound in the form `⟨σ⟩_R^{s-1} ≤ |R| ν(R)⁻¹ A`
  have hY : (S / r) ^ (s - 1) ≤ r * V⁻¹ * ENNReal.ofReal A := by
    have h1 : r * V⁻¹ * (V / r) = 1 := by
      calc r * V⁻¹ * (V / r) = (r * r⁻¹) * (V * V⁻¹) := by rw [div_eq_mul_inv]; ring
        _ = 1 := by
          rw [ENNReal.mul_inv_cancel hr0 hrtop, ENNReal.mul_inv_cancel hV0 hVtop, one_mul]
    calc (S / r) ^ (s - 1) = r * V⁻¹ * ((V / r) * (S / r) ^ (s - 1)) := by
          rw [← mul_assoc, h1, one_mul]
      _ ≤ r * V⁻¹ * ENNReal.ofReal A := by gcongr
  have hrs : r⁻¹ ^ s = r⁻¹ ^ (s - 1) * r⁻¹ := by
    have h := ENNReal.rpow_add (s - 1) 1 (ENNReal.inv_ne_zero.2 hrtop) (ENNReal.inv_ne_top.2 hr0)
    rwa [sub_add_cancel, ENNReal.rpow_one] at h
  have hA' : ENNReal.ofReal A⁻¹ * ENNReal.ofReal A = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hA.le), inv_mul_cancel₀ hA.ne', ENNReal.ofReal_one]
  calc ENNReal.ofReal A⁻¹ * (volume E / r) ^ s
      = ENNReal.ofReal A⁻¹ * (volume E ^ s * r⁻¹ ^ (s - 1) * r⁻¹) := by
        rw [div_eq_mul_inv, ENNReal.mul_rpow_of_nonneg _ _ hs0.le, hrs, mul_assoc]
    _ ≤ ENNReal.ofReal A⁻¹ * (e * S ^ (s - 1) * r⁻¹ ^ (s - 1) * r⁻¹) := by gcongr
    _ = ENNReal.ofReal A⁻¹ * e * (S / r) ^ (s - 1) * r⁻¹ := by
        rw [div_eq_mul_inv S r, ENNReal.mul_rpow_of_nonneg _ _ hs1]
        ring
    _ ≤ ENNReal.ofReal A⁻¹ * e * (r * V⁻¹ * ENNReal.ofReal A) * r⁻¹ := by gcongr
    _ = (ENNReal.ofReal A⁻¹ * ENNReal.ofReal A) * (r * r⁻¹) * (e * V⁻¹) := by ring
    _ = e / V := by
        rw [hA', ENNReal.mul_inv_cancel hr0 hrtop, one_mul, one_mul, div_eq_mul_inv]

/-- The slice estimates follow from the strong maximal and overlap estimates
and the lower density inequality `lowerDensity_of_apBound`. -/
theorem densityMaximalAndOverlapOnSlices_of_maximal_overlap {n : ℕ} {d' : Fin n → ℕ} {s A C₁ c₂ C₂ : ℝ}
    (hs : 1 < s)
    (hmax : ∀ v : Point d' → ℝ, (∀ x, 0 < v x) → LocallyIntegrable v volume →
      ApBound s A v → StrongMaximalBound s C₁ v)
    (hover : ∀ v : Point d' → ℝ, (∀ x, 0 < v x) → LocallyIntegrable v volume →
      ApBound s A v → SparseOverlapExponential v ((2 : ℝ) ^ (-s) * A⁻¹) c₂ C₂) :
    DensityMaximalAndOverlapOnSlices n d' s A C₁ c₂ C₂ :=
  fun v hv0 hv hAp =>
    ⟨lowerDensity_of_apBound hs hv0 hv hAp, hmax v hv0 hv hAp, hover v hv0 hv hAp⟩

end Zygmund.Endpoint
