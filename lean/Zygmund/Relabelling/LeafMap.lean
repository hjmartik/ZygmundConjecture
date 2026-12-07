module

public import Mathlib.Analysis.BoxIntegral.Box.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Increasing affine maps between boxes

For boxes `U = ∏ⱼ (aⱼ, bⱼ]` and `V = ∏ⱼ (cⱼ, dⱼ]` in `ℝⁿ`, the map
`boxAffine U V` acts in each coordinate by the increasing affine function
`t ↦ cⱼ + (dⱼ - cⱼ) / (bⱼ - aⱼ) * (t - aⱼ)`. For cubes this is the translation and
dilation `T_{U,V}` mapping `U` onto `V` used in the proof of the relabelling construction (the generation relabelling construction).

The results are:

* `boxAffine U V` is continuous and measurable, with inverse `boxAffine V U`; it
  is packaged as the measurable equivalence `boxAffineEquiv U V`;
* `boxAffine U V ⁻¹' V = U` and `boxAffine U V '' U = V`;
* the pushforward of Lebesgue measure is `|U| / |V|` times Lebesgue measure;
* the change of variables
  `∫_U u (boxAffine U V y) dy = |U| / |V| * ∫_V u(x) dx`, equivalently the
  normalized averages of `u ∘ boxAffine U V` over `U` and of `u` over `V` agree.
-/

@[expose] public section

namespace Zygmund.DyadicFamilies.Relabelling

open BoxIntegral MeasureTheory Set
open scoped ENNReal

variable {n : ℕ}

/-- The increasing affine map of `ℝⁿ` sending the box `U` onto the box `V`, defined
coordinatewise by `y ↦ V.lower + (V.upper - V.lower) / (U.upper - U.lower) * (y - U.lower)`. -/
noncomputable def boxAffine (U V : Box (Fin n)) (y : Fin n → ℝ) : Fin n → ℝ :=
  fun j => V.lower j + (V.upper j - V.lower j) / (U.upper j - U.lower j) * (y j - U.lower j)

/-- Each side length of a box is positive. -/
private lemma side_pos (U : Box (Fin n)) (j : Fin n) : 0 < U.upper j - U.lower j :=
  sub_pos.mpr (U.lower_lt_upper j)

/-- The coordinate dilation ratio `(dⱼ - cⱼ) / (bⱼ - aⱼ)` is positive. -/
private lemma ratio_pos (U V : Box (Fin n)) (j : Fin n) :
    0 < (V.upper j - V.lower j) / (U.upper j - U.lower j) :=
  div_pos (side_pos V j) (side_pos U j)

theorem continuous_boxAffine (U V : Box (Fin n)) : Continuous (boxAffine U V) :=
  continuous_pi fun j =>
    continuous_const.add (continuous_const.mul ((continuous_apply j).sub continuous_const))

theorem measurable_boxAffine (U V : Box (Fin n)) : Measurable (boxAffine U V) :=
  (continuous_boxAffine U V).measurable

/-- `boxAffine V U` inverts `boxAffine U V`. -/
theorem boxAffine_boxAffine (U V : Box (Fin n)) (y : Fin n → ℝ) :
    boxAffine V U (boxAffine U V y) = y := by
  funext j
  have key : (U.upper j - U.lower j) / (V.upper j - V.lower j) *
      ((V.upper j - V.lower j) / (U.upper j - U.lower j)) = 1 := by
    field_simp [(side_pos U j).ne', (side_pos V j).ne']
  simp only [boxAffine]
  rw [add_sub_cancel_left, ← mul_assoc, key]
  ring

theorem boxAffine_injective (U V : Box (Fin n)) : Function.Injective (boxAffine U V) :=
  Function.LeftInverse.injective (boxAffine_boxAffine U V)

/-- `boxAffine U V` as a measurable equivalence of `ℝⁿ`, with inverse `boxAffine V U`. -/
noncomputable def boxAffineEquiv (U V : Box (Fin n)) : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) where
  toFun := boxAffine U V
  invFun := boxAffine V U
  left_inv := boxAffine_boxAffine U V
  right_inv := boxAffine_boxAffine V U
  measurable_toFun := measurable_boxAffine U V
  measurable_invFun := measurable_boxAffine V U

@[simp]
theorem coe_boxAffineEquiv (U V : Box (Fin n)) : ⇑(boxAffineEquiv U V) = boxAffine U V := rfl

/-- In one coordinate: for `a < b` and `c < d`, the increasing affine map sending
`(a, b]` to `(c, d]` takes `t` into `(c, d]` exactly when `t ∈ (a, b]`. -/
private lemma affine_mem_Ioc_iff {a b c d t : ℝ} (hab : a < b) (hcd : c < d) :
    c + (d - c) / (b - a) * (t - a) ∈ Ioc c d ↔ t ∈ Ioc a b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hdc : 0 < d - c := sub_pos.mpr hcd
  have hr : 0 < (d - c) / (b - a) := div_pos hdc hba
  have hscale : (d - c) / (b - a) * (b - a) = d - c := div_mul_cancel₀ _ hba.ne'
  simp only [mem_Ioc]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · by_contra h
      have h := not_lt.mp h
      have : (d - c) / (b - a) * (t - a) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hr.le (by linarith)
      linarith
    · by_contra h
      have h := not_le.mp h
      have : (d - c) / (b - a) * (b - a) < (d - c) / (b - a) * (t - a) :=
        mul_lt_mul_of_pos_left (by linarith) hr
      linarith
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have : 0 < (d - c) / (b - a) * (t - a) := mul_pos hr (by linarith)
      linarith
    · have : (d - c) / (b - a) * (t - a) ≤ (d - c) / (b - a) * (b - a) :=
        mul_le_mul_of_nonneg_left (by linarith) hr.le
      linarith

/-- A point lies in `U` exactly when its image under `boxAffine U V` lies in `V`. -/
theorem boxAffine_preimage (U V : Box (Fin n)) :
    boxAffine U V ⁻¹' (V : Set (Fin n → ℝ)) = U := by
  ext y
  simp only [mem_preimage, Box.mem_coe, Box.mem_def, boxAffine]
  exact forall_congr' fun j => affine_mem_Ioc_iff (U.lower_lt_upper j) (V.lower_lt_upper j)

theorem mapsTo_boxAffine (U V : Box (Fin n)) :
    MapsTo (boxAffine U V) (U : Set (Fin n → ℝ)) V := by
  intro y hy
  rw [← boxAffine_preimage U V] at hy
  exact hy

/-- `boxAffine U V` maps `U` onto `V`. -/
theorem boxAffine_image (U V : Box (Fin n)) :
    boxAffine U V '' (U : Set (Fin n → ℝ)) = V := by
  rw [image_eq_preimage_of_inverse (boxAffine_boxAffine U V) (boxAffine_boxAffine V U),
    boxAffine_preimage V U]

/-! ### Lebesgue measure -/

/-- The Lebesgue measure of a box is the product of its side lengths. -/
theorem volume_box_eq (U : Box (Fin n)) :
    volume (U : Set (Fin n → ℝ)) = ENNReal.ofReal (∏ j, (U.upper j - U.lower j)) := by
  rw [Box.coe_eq_pi, Real.volume_pi_Ioc, ENNReal.ofReal_prod_of_nonneg]
  intro j _
  exact (side_pos U j).le

theorem volume_box_ne_zero (U : Box (Fin n)) : volume (U : Set (Fin n → ℝ)) ≠ 0 := by
  rw [volume_box_eq]
  exact (ENNReal.ofReal_pos.mpr (Finset.prod_pos fun j _ => side_pos U j)).ne'

theorem volume_box_ne_top (U : Box (Fin n)) : volume (U : Set (Fin n → ℝ)) ≠ ∞ := by
  rw [volume_box_eq]
  exact ENNReal.ofReal_ne_top

/-- The volume ratio `|U| / |V|` is the product of the side-length ratios. -/
private lemma volume_div_volume (U V : Box (Fin n)) :
    volume (U : Set (Fin n → ℝ)) / volume (V : Set (Fin n → ℝ)) =
      ∏ j, ENNReal.ofReal ((U.upper j - U.lower j) / (V.upper j - V.lower j)) := by
  rw [volume_box_eq, volume_box_eq,
    ← ENNReal.ofReal_div_of_pos (Finset.prod_pos fun j _ => side_pos V j),
    ← Finset.prod_div_distrib, ENNReal.ofReal_prod_of_nonneg]
  intro j _
  exact (div_pos (side_pos U j) (side_pos V j)).le

/-- One-dimensional scaling: for `r > 0`, the preimage of `s` under
`t ↦ c + r * (t - a)` has Lebesgue measure `r⁻¹ |s|`. -/
private lemma volume_preimage_affine {a c r : ℝ} (hr : 0 < r) (s : Set ℝ) :
    volume ((fun t => c + r * (t - a)) ⁻¹' s) = ENNReal.ofReal r⁻¹ * volume s := by
  have h : (fun t => c + r * (t - a)) ⁻¹' s =
      (fun t => t + -a) ⁻¹' ((r * ·) ⁻¹' ((c + ·) ⁻¹' s)) := by
    ext t
    simp [sub_eq_add_neg]
  rw [h, measure_preimage_add_right, Real.volume_preimage_mul_left hr.ne',
    measure_preimage_add, abs_of_pos (inv_pos.mpr hr)]

/-- The pushforward of Lebesgue measure under `boxAffine U V` is `|U| / |V|` times
Lebesgue measure. -/
theorem map_boxAffine_volume (U V : Box (Fin n)) :
    Measure.map (boxAffine U V) volume =
      (volume (U : Set (Fin n → ℝ)) / volume (V : Set (Fin n → ℝ))) • volume := by
  have hc0 : volume (U : Set (Fin n → ℝ)) / volume (V : Set (Fin n → ℝ)) ≠ 0 :=
    (ENNReal.div_pos_iff.mpr ⟨volume_box_ne_zero U, volume_box_ne_top V⟩).ne'
  have hctop : volume (U : Set (Fin n → ℝ)) / volume (V : Set (Fin n → ℝ)) ≠ ∞ :=
    (ENNReal.div_lt_top (volume_box_ne_top U) (volume_box_ne_zero V)).ne
  -- Lebesgue measure agrees with `(|U| / |V|)⁻¹` times the pushforward on rectangles.
  have key : (volume : Measure (Fin n → ℝ)) =
      (volume (U : Set (Fin n → ℝ)) / volume (V : Set (Fin n → ℝ)))⁻¹ •
        Measure.map (boxAffine U V) volume := by
    conv_lhs => rw [volume_pi]
    refine Measure.pi_eq fun s hs => ?_
    have hpre : boxAffine U V ⁻¹' univ.pi s = univ.pi fun j =>
        (fun t => V.lower j + (V.upper j - V.lower j) / (U.upper j - U.lower j) *
          (t - U.lower j)) ⁻¹' s j := by
      ext y
      simp only [mem_preimage, mem_univ_pi, boxAffine]
    have h1 : ∀ j, volume ((fun t => V.lower j + (V.upper j - V.lower j) /
        (U.upper j - U.lower j) * (t - U.lower j)) ⁻¹' s j) =
        ENNReal.ofReal ((U.upper j - U.lower j) / (V.upper j - V.lower j)) * volume (s j) :=
      fun j => by rw [volume_preimage_affine (ratio_pos U V j), inv_div]
    rw [smul_apply, Measure.map_apply (measurable_boxAffine U V)
      (MeasurableSet.univ_pi hs), hpre, volume_pi_pi, smul_eq_mul,
      Finset.prod_congr rfl fun j _ => h1 j, Finset.prod_mul_distrib, ← mul_assoc,
      ← volume_div_volume, ENNReal.inv_mul_cancel hc0 hctop, one_mul]
  calc Measure.map (boxAffine U V) volume
      = (volume (U : Set (Fin n → ℝ)) / volume (V : Set (Fin n → ℝ))) •
          ((volume (U : Set (Fin n → ℝ)) / volume (V : Set (Fin n → ℝ)))⁻¹ •
            Measure.map (boxAffine U V) volume) := by
        rw [smul_smul, ENNReal.mul_inv_cancel hc0 hctop, one_smul]
    _ = _ := by rw [← key]

/-- The restriction of Lebesgue measure to `U` is carried by `boxAffine U V` to
`|U| / |V|` times the restriction of Lebesgue measure to `V`. -/
theorem map_boxAffine_volume_restrict (U V : Box (Fin n)) :
    Measure.map (boxAffine U V) (volume.restrict (U : Set (Fin n → ℝ))) =
      (volume (U : Set (Fin n → ℝ)) / volume (V : Set (Fin n → ℝ))) •
        volume.restrict (V : Set (Fin n → ℝ)) := by
  conv_lhs => rw [← boxAffine_preimage U V, ← coe_boxAffineEquiv U V]
  rw [← MeasurableEquiv.restrict_map, coe_boxAffineEquiv, map_boxAffine_volume,
    Measure.restrict_smul]

/-- Change of variables under `boxAffine U V`:
`∫_U u (boxAffine U V y) dy = |U| / |V| * ∫_V u(x) dx` for every `u : ℝⁿ → [0, ∞]`. -/
theorem lintegral_comp_boxAffine (U V : Box (Fin n)) (u : (Fin n → ℝ) → ℝ≥0∞) :
    ∫⁻ y in (U : Set (Fin n → ℝ)), u (boxAffine U V y) =
      volume (U : Set (Fin n → ℝ)) / volume (V : Set (Fin n → ℝ)) *
        ∫⁻ x in (V : Set (Fin n → ℝ)), u x := by
  calc ∫⁻ y in (U : Set (Fin n → ℝ)), u (boxAffine U V y)
      = ∫⁻ y, u (boxAffineEquiv U V y) ∂(volume.restrict (U : Set (Fin n → ℝ))) := rfl
    _ = ∫⁻ x, u x ∂(Measure.map (boxAffineEquiv U V)
          (volume.restrict (U : Set (Fin n → ℝ)))) :=
        (lintegral_map_equiv u (boxAffineEquiv U V)).symm
    _ = ∫⁻ x, u x ∂((volume (U : Set (Fin n → ℝ)) / volume (V : Set (Fin n → ℝ))) •
          volume.restrict (V : Set (Fin n → ℝ))) := by
        rw [coe_boxAffineEquiv, map_boxAffine_volume_restrict]
    _ = _ := by rw [lintegral_smul_measure, smul_eq_mul]

/-- Normalized averages are preserved: the average of `u ∘ boxAffine U V` over `U`
equals the average of `u` over `V`. -/
theorem lintegral_comp_boxAffine_div (U V : Box (Fin n)) (u : (Fin n → ℝ) → ℝ≥0∞) :
    (∫⁻ y in (U : Set (Fin n → ℝ)), u (boxAffine U V y)) / volume (U : Set (Fin n → ℝ)) =
      (∫⁻ x in (V : Set (Fin n → ℝ)), u x) / volume (V : Set (Fin n → ℝ)) := by
  rw [lintegral_comp_boxAffine, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  calc volume (U : Set (Fin n → ℝ)) * (volume (V : Set (Fin n → ℝ)))⁻¹ *
        (∫⁻ x in (V : Set (Fin n → ℝ)), u x) * (volume (U : Set (Fin n → ℝ)))⁻¹
      = (volume (U : Set (Fin n → ℝ)) * (volume (U : Set (Fin n → ℝ)))⁻¹) *
          ((∫⁻ x in (V : Set (Fin n → ℝ)), u x) * (volume (V : Set (Fin n → ℝ)))⁻¹) := by
        ring
    _ = _ := by rw [ENNReal.mul_inv_cancel (volume_box_ne_zero U) (volume_box_ne_top U),
        one_mul]

end Zygmund.DyadicFamilies.Relabelling
