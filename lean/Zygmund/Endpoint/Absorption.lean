module

public import Zygmund.Endpoint.YoungOrlicz
public import Zygmund.Endpoint.SparseOverlap

/-!
# The level-set pairing and the absorption step

The part of the proof of the weighted dyadic Zygmund endpoint that follows the selection.
For a finite family `F` with selected subfamily `G ⊆ F`, the testing condition
`μ(I) ≤ ∫_I f dμ` (`I ∈ G`) gives the pairing inequality on selected rectangles:
```
μ(sh F) ≤ C₁ ∑_{I ∈ G} μ(I) ≤ C₁ ∫_{sh G} f h_G dμ.
```
Young's inequality for logarithmic growth with `a = f`, `b = h_G`, followed by
the exponential overlap bound for the selected family and `sh G ⊆ sh F`, gives
```
μ(sh F) ≤ C₃ ∫ f [log(e + f)]^k dμ + ½ μ(sh G) ≤ C₃ ∫ f [log(e + f)]^k dμ + ½ μ(sh F).
```
Since `μ(sh F) < ∞` for a finite family of rectangles of finite measure, the last term is
moved to the left: `μ(sh F) ≤ 2 C₃ ∫ f [log(e + f)]^k dμ`.
-/

open MeasureTheory Set
open scoped ENNReal

public section

namespace Zygmund.Endpoint

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification

noncomputable section

/-- The Orlicz function `u [log(e + u)]^k` is measurable. -/
theorem measurable_logOrlicz (k : ℕ) : Measurable (logOrlicz k) := by
  unfold logOrlicz
  fun_prop

section Pairing

variable {m : ℕ} {d : Fin m → ℕ}

/-- The union bound for the shadow of a finite family: `μ(sh G) ≤ ∑_{I ∈ G} μ(I)`. -/
theorem measure_shadow_finset_le (μ : Measure (Point d)) (s : Finset (Rectangle d)) :
    μ (shadow (↑s : Set (Rectangle d))) ≤ ∑ R ∈ s, μ (rectangle R) := by
  have hsh : shadow (↑s : Set (Rectangle d)) = ⋃ R ∈ s, rectangle R := by
    ext x
    simp [shadow]
  rw [hsh]
  exact measure_biUnion_finset_le s _

/-- The overlap of a finite family is finite at every point. -/
theorem overlap_finset_ne_top (s : Finset (Rectangle d)) (x : Point d) :
    overlap (↑s : Set (Rectangle d)) x ≠ ∞ := by
  rw [overlap_finset]
  exact ENNReal.sum_ne_top.mpr fun R _ => by
    by_cases hx : x ∈ rectangle R <;> simp [hx]

/-- Summing integrals over the members of a finite family produces the overlap:
`∑_{I ∈ G} ∫_I φ dμ = ∫_{sh G} φ h_G dμ`. -/
theorem sum_setLIntegral_eq_setLIntegral_mul_overlap (μ : Measure (Point d))
    (s : Finset (Rectangle d)) {φ : Point d → ℝ≥0∞} (hφ : AEMeasurable φ μ) :
    ∑ R ∈ s, ∫⁻ y in rectangle R, φ y ∂μ =
      ∫⁻ x in shadow (↑s : Set (Rectangle d)), φ x * overlap (↑s : Set (Rectangle d)) x ∂μ := by
  -- pointwise, `φ h_G = ∑_{I ∈ G} 1_I φ`
  have hpt : ∀ x, φ x * overlap (↑s : Set (Rectangle d)) x =
      ∑ R ∈ s, (rectangle R).indicator φ x := by
    intro x
    rw [overlap_finset, Finset.mul_sum]
    refine Finset.sum_congr rfl fun R _ => ?_
    by_cases hx : x ∈ rectangle R <;> simp [hx]
  rw [lintegral_congr hpt, lintegral_finsetSum' s fun R _ =>
    hφ.restrict.indicator (measurableSet_rectangle R)]
  -- each `I ∈ G` lies in `sh G`, so `∫_{sh G} 1_I φ dμ = ∫_I φ dμ`
  refine Finset.sum_congr rfl fun R hR => ?_
  rw [lintegral_indicator (measurableSet_rectangle R),
    Measure.restrict_restrict (measurableSet_rectangle R),
    inter_eq_left.mpr (rectangle_subset_shadow (Finset.mem_coe.mpr hR))]

/-- The second inequality of the pairing inequality on selected rectangles: under the testing condition
`μ(I) ≤ ∫_I g dμ` for every `I` in the finite family `G`,
`μ(sh G) ≤ ∑_{I ∈ G} μ(I) ≤ ∫_{sh G} g h_G dμ`. -/
theorem measure_shadow_le_setLIntegral_mul_overlap (μ : Measure (Point d))
    {G : Set (Rectangle d)} (hG : G.Finite) {g : Point d → ℝ} (hg : AEMeasurable g μ)
    (htest : ∀ R ∈ G, μ (rectangle R) ≤ ∫⁻ y in rectangle R, ENNReal.ofReal (g y) ∂μ) :
    μ (shadow G) ≤ ∫⁻ x in shadow G, ENNReal.ofReal (g x) * overlap G x ∂μ := by
  obtain ⟨s, rfl⟩ := hG.exists_finset_coe
  calc μ (shadow (↑s : Set (Rectangle d))) ≤ ∑ R ∈ s, μ (rectangle R) :=
        measure_shadow_finset_le μ s
    _ ≤ ∑ R ∈ s, ∫⁻ y in rectangle R, ENNReal.ofReal (g y) ∂μ :=
        Finset.sum_le_sum fun R hR => htest R (Finset.mem_coe.mpr hR)
    _ = _ := sum_setLIntegral_eq_setLIntegral_mul_overlap μ s
        (ENNReal.measurable_ofReal.comp_aemeasurable hg)

end Pairing

/-- The logarithmic Young function at a point with finite overlap, written in `[0, ∞]`:
if `C₁ a b ≤ C₃ a [log(e + a)]^k + (2 C₂)⁻¹ exp(c b^{1/k})` for all `a, b ≥ 0`, then for
`a ≥ 0` and finite `h ∈ [0, ∞]`,
`C₁ (a h) ≤ C₃ a [log(e + a)]^k + (2 C₂)⁻¹ exp(c h^{1/k})`. -/
theorem ofReal_mul_le_of_young {k : ℕ} {C₁ C₂ C₃ c : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂)
    (hC₃ : 0 ≤ C₃) (hc : 0 ≤ c)
    (hY : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      C₁ * a * b ≤ C₃ * logOrlicz k a + (2 * C₂)⁻¹ * Real.exp (c * b ^ ((k : ℝ)⁻¹)))
    {a : ℝ} (ha : 0 ≤ a) {h : ℝ≥0∞} (hh : h ≠ ∞) :
    ENNReal.ofReal C₁ * (ENNReal.ofReal a * h) ≤
      ENNReal.ofReal C₃ * ENNReal.ofReal (logOrlicz k a) +
        ENNReal.ofReal ((2 * C₂)⁻¹) * exp (ENNReal.ofReal c * h ^ ((k : ℝ)⁻¹)) := by
  have hb : 0 ≤ h.toReal := ENNReal.toReal_nonneg
  have hk : (0 : ℝ) ≤ (k : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg k)
  have hpow : 0 ≤ c * h.toReal ^ ((k : ℝ)⁻¹) := mul_nonneg hc (Real.rpow_nonneg hb _)
  rw [← ENNReal.ofReal_toReal hh, ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hC₁,
    ENNReal.ofReal_rpow_of_nonneg hb hk, ← ENNReal.ofReal_mul hc, exp_ofReal hpow,
    ← ENNReal.ofReal_mul hC₃,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * C₂)),
    ← ENNReal.ofReal_add (mul_nonneg hC₃ (logOrlicz_nonneg ha)) (by positivity), ← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (hY a h.toReal ha hb)

/-- The absorption step in the proof of the weighted dyadic Zygmund endpoint.

For constants `C₁ ≥ 0` and `c, C₂ > 0`, let `C₃` be the constant of the logarithmic Young function. Let `F` be a
finite family of rectangles of finite `μ`-measure, `G ⊆ F`, and `g ≥ 0` with
`μ(I) ≤ ∫_I g dμ` for `I ∈ G`. If `μ(sh F) ≤ C₁ μ(sh G)` (comparison of the shadows of the original and selected families) and
`∫_{sh G} exp(c h_G^{1/k}) dμ ≤ C₂ μ(sh G)` (the exponential overlap estimate for the selected family), then
`μ(sh F) ≤ 2 C₃ ∫ g [log(e + g)]^k dμ`.

The proof combines the pairing inequality on selected rectangles, the logarithmic Young function with `a = g` and `b = h_G`, the
exponential estimate, and moves `½ μ(sh F)` to the left, using `μ(sh F) < ∞`. -/
theorem measure_shadow_le_of_absorption (k : ℕ) (hk : 1 ≤ k) {C₁ c C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hc : 0 < c) (hC₂ : 0 < C₂) :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ {m : ℕ} {d : Fin m → ℕ} (μ : Measure (Point d))
      (F G : Set (Rectangle d)) (g : Point d → ℝ),
      F.Finite → G ⊆ F → AEMeasurable g μ → (∀ x, 0 ≤ g x) →
      (∀ R ∈ F, μ (rectangle R) ≠ ∞) →
      (∀ R ∈ G, μ (rectangle R) ≤ ∫⁻ y in rectangle R, ENNReal.ofReal (g y) ∂μ) →
      μ (shadow F) ≤ ENNReal.ofReal C₁ * μ (shadow G) →
      ∫⁻ x in shadow G, exp (ENNReal.ofReal c * overlap G x ^ ((k : ℝ)⁻¹)) ∂μ ≤
        ENNReal.ofReal C₂ * μ (shadow G) →
      μ (shadow F) ≤ ENNReal.ofReal (2 * C₃) * ∫⁻ x, ENNReal.ofReal (logOrlicz k (g x)) ∂μ := by
  -- `C₃` is the constant of the logarithmic Young function for `C₁, C₂, c`; it does not depend on `μ`, `F`, `G`.
  obtain ⟨C₃, hC₃, hY⟩ := young_orlicz k hk hC₁ hC₂ hc
  refine ⟨C₃, hC₃, ?_⟩
  intro m d μ F G g hF hGF hg hg0 hfin htest hsel hexp
  -- `μ(sh F) < ∞`: `F` is a finite family of rectangles of finite measure
  have hF_fin : μ (shadow F) ≠ ∞ := by
    obtain ⟨t, rfl⟩ := hF.exists_finset_coe
    exact ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr fun R hR => hfin R hR)
      (measure_shadow_finset_le μ t)
  have hpair := measure_shadow_le_setLIntegral_mul_overlap μ (hF.subset hGF) hg htest
  obtain ⟨s, rfl⟩ := (hF.subset hGF).exists_finset_coe
  have hL : AEMeasurable (fun x => ENNReal.ofReal (logOrlicz k (g x))) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable ((measurable_logOrlicz k).comp_aemeasurable hg)
  -- `(2 C₂)⁻¹ C₂ μ(sh G) ≤ ½ μ(sh F)`
  have hhalf : ENNReal.ofReal ((2 * C₂)⁻¹) * (ENNReal.ofReal C₂ * μ (shadow (↑s : Set _))) ≤
      μ (shadow F) / 2 := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * C₂)),
      show (2 * C₂)⁻¹ * C₂ = 2⁻¹ by field_simp, ENNReal.ofReal_inv_of_pos two_pos,
      ENNReal.ofReal_ofNat, div_eq_mul_inv]
    exact (mul_comm _ _).trans_le (mul_le_mul' (measure_mono (shadow_mono hGF)) le_rfl)
  -- `μ(sh F) ≤ C₃ ∫ g [log(e + g)]^k dμ + ½ μ(sh F)`
  have hmain : μ (shadow F) ≤
      ENNReal.ofReal C₃ * ∫⁻ x, ENNReal.ofReal (logOrlicz k (g x)) ∂μ + μ (shadow F) / 2 := by
    calc μ (shadow F) ≤ ENNReal.ofReal C₁ * μ (shadow (↑s : Set _)) := hsel
      _ ≤ ENNReal.ofReal C₁ * ∫⁻ x in shadow (↑s : Set _),
            ENNReal.ofReal (g x) * overlap (↑s : Set _) x ∂μ := mul_le_mul' le_rfl hpair
      _ = ∫⁻ x in shadow (↑s : Set _),
            ENNReal.ofReal C₁ * (ENNReal.ofReal (g x) * overlap (↑s : Set _) x) ∂μ :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ x in shadow (↑s : Set _),
            (ENNReal.ofReal C₃ * ENNReal.ofReal (logOrlicz k (g x)) +
              ENNReal.ofReal ((2 * C₂)⁻¹) *
                exp (ENNReal.ofReal c * overlap (↑s : Set _) x ^ ((k : ℝ)⁻¹))) ∂μ :=
          lintegral_mono fun x =>
            ofReal_mul_le_of_young hC₁ hC₂ hC₃ hc.le hY (hg0 x) (overlap_finset_ne_top s x)
      _ = ENNReal.ofReal C₃ * ∫⁻ x in shadow (↑s : Set _), ENNReal.ofReal (logOrlicz k (g x)) ∂μ +
            ENNReal.ofReal ((2 * C₂)⁻¹) * ∫⁻ x in shadow (↑s : Set _),
              exp (ENNReal.ofReal c * overlap (↑s : Set _) x ^ ((k : ℝ)⁻¹)) ∂μ := by
          rw [lintegral_add_left' (hL.const_mul _).restrict,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal C₃ * ∫⁻ x, ENNReal.ofReal (logOrlicz k (g x)) ∂μ +
            ENNReal.ofReal ((2 * C₂)⁻¹) * (ENNReal.ofReal C₂ * μ (shadow (↑s : Set _))) :=
          add_le_add (mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _))
            (mul_le_mul' le_rfl hexp)
      _ ≤ _ := add_le_add le_rfl hhalf
  -- absorption: `½ μ(sh F) ≤ C₃ ∫ g [log(e + g)]^k dμ`, since `μ(sh F) < ∞`
  have hhalf_ne : μ (shadow F) / 2 ≠ ∞ := ENNReal.div_ne_top hF_fin two_ne_zero
  have habs : μ (shadow F) / 2 ≤
      ENNReal.ofReal C₃ * ∫⁻ x, ENNReal.ofReal (logOrlicz k (g x)) ∂μ := by
    refine (ENNReal.add_le_add_iff_right hhalf_ne).mp ?_
    rwa [ENNReal.add_halves]
  calc μ (shadow F) = 2 * (μ (shadow F) / 2) :=
        (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
    _ ≤ 2 * (ENNReal.ofReal C₃ * ∫⁻ x, ENNReal.ofReal (logOrlicz k (g x)) ∂μ) :=
        mul_le_mul' le_rfl habs
    _ = _ := by rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_assoc]

end

end Zygmund.Endpoint
