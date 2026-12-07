module

public import Zygmund.Weights.SparseMoments
public import Zygmund.Weights.PowerSubstitution

/-!
# Rectangular `A_s` weights: density bounds and exponents

Elementary consequences of the definition of the rectangular characteristic
`[w]_{A_s} = sup_R ⟨w⟩_R ⟨w^{-1/(s-1)}⟩_R^{s-1}`, the supremum over products of cubes `R`,
for `dμ = w dx`. Write `σ = w^{-1/(s-1)}`.

* The lower density bound of the rectangular weight density inequalities: for measurable `E ⊆ R`,
  `(|E| / |R|)^s ≤ [w]_{A_s} μ(E) / μ(R)`. By Hölder's inequality with exponents `s, s'`,
  `|E| = ∫_E w^{1/s} σ^{1/s'} ≤ μ(E)^{1/s} (∫_R σ)^{1/s'}`, so
  `|E|^s ≤ μ(E) (∫_R σ)^{s-1}`; divide by `|R|^s`.
* Monotonicity in the exponent: `[w]_{A_{s₂}} ≤ [w]_{A_s}` for `1 < s ≤ s₂`, since
  `w^{-1/(s₂-1)} = σ^{1/b}` with `b = (s₂-1)/(s-1) ≥ 1` and `⟨σ^{1/b}⟩_R ≤ ⟨σ⟩_R^{1/b}`.
* The dual weight: with `r = s / (s - 1)`, `σ^{-1/(r-1)} = w`, hence
  `[σ]_{A_r} = sup_R ⟨σ⟩_R ⟨w⟩_R^{r-1} = [w]_{A_s}^{r-1}`.
* From a reverse Hölder inequality `⟨w^{1+ε}⟩_R^{1/(1+ε)} ≤ C ⟨w⟩_R`: the upper density
  bound `μ(E) / μ(R) ≤ C (|E| / |R|)^{ε/(1+ε)}` of the rectangular weight density inequalities, and the openness
  `[σ]_{A_q} ≤ C^{r-1} [σ]_{A_r}` with `q = 1 + (r - 1)/(1 + ε) < r`, used in the proof of
  the change of measure; here `σ^{-1/(q-1)} = w^{1+ε}`.

Lebesgue averages are `⟨F⟩_R = measureAverage volume R F`.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.Weighted

open Zygmund.RectangleGeometry

variable {m : ℕ} {d : Fin m → ℕ}

noncomputable section

/-! ## Powers and suprema in `[0, ∞]` -/

/-- `x ↦ x^p` commutes with suprema in `[0, ∞]` for `p > 0`. -/
theorem iSup_rpow_eq {ι : Sort*} (f : ι → ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    (⨆ i, f i) ^ p = ⨆ i, f i ^ p := by
  refine le_antisymm ?_ (iSup_le fun i => ENNReal.rpow_le_rpow (le_iSup f i) hp.le)
  have h : (⨆ i, f i) ≤ (⨆ i, f i ^ p) ^ (1 / p) := iSup_le fun i =>
    calc f i = (f i ^ p) ^ (1 / p) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
      _ ≤ (⨆ i, f i ^ p) ^ (1 / p) :=
          ENNReal.rpow_le_rpow (le_iSup (fun i => f i ^ p) i) (one_div_pos.2 hp).le
  calc (⨆ i, f i) ^ p ≤ ((⨆ i, f i ^ p) ^ (1 / p)) ^ p := ENNReal.rpow_le_rpow h hp.le
    _ = ⨆ i, f i ^ p := by rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

/-- `V^{-1} V^{-(s-1)} = V^{-s}` for `0 < V < ∞`. -/
theorem inv_mul_inv_rpow_sub_one {V : ℝ≥0∞} (hV0 : V ≠ 0) (hVt : V ≠ ⊤) (s : ℝ) :
    V⁻¹ * V⁻¹ ^ (s - 1) = V⁻¹ ^ s := by
  conv_rhs => rw [show s = 1 + (s - 1) by ring]
  rw [ENNReal.rpow_add _ _ (ENNReal.inv_ne_zero.2 hVt) (ENNReal.inv_ne_top.2 hV0),
    ENNReal.rpow_one]

/-! ## The weighted measure -/

theorem weightedMeasure_apply (w : Point d → ℝ) {E : Set (Point d)} (hE : MeasurableSet E) :
    weightedMeasure w E = ∫⁻ x in E, ENNReal.ofReal (w x) :=
  withDensity_apply _ hE

/-- A rectangle has positive `μ`-measure when `w > 0`. -/
theorem weightedMeasure_rectangle_ne_zero {w : Point d → ℝ} (hw : IsWeight w) (R : Rectangle d) :
    weightedMeasure w (rectangle R) ≠ 0 := by
  rw [weightedMeasure_apply w (measurableSet_rectangle R)]
  intro h0
  have hae := (lintegral_eq_zero_iff'
    (hw.2.aestronglyMeasurable.aemeasurable.ennreal_ofReal.restrict)).1 h0
  have h1 := ae_iff.1 hae
  have hset : {x | ¬ ENNReal.ofReal (w x) = (0 : Point d → ℝ≥0∞) x} = Set.univ := by
    ext x
    simp [ENNReal.ofReal_eq_zero, hw.1 x]
  rw [hset, Measure.restrict_apply_univ] at h1
  exact volume_rectangle_ne_zero R h1

/-- Each product of cubes contributes to the characteristic:
`⟨w⟩_R ⟨w^{-1/(s-1)}⟩_R^{s-1} ≤ [w]_{A_s}`. -/
theorem measureAverage_mul_le_rectangularCharacteristic {s : ℝ} {w : Point d → ℝ}
    {R : Rectangle d} (hR : R ∈ cubeRectangles d) :
    measureAverage volume R (fun x => ENNReal.ofReal (w x)) *
        measureAverage volume R (fun x => ENNReal.ofReal (w x ^ (-(s - 1)⁻¹))) ^ (s - 1) ≤
      rectangularCharacteristic s w :=
  le_iSup₂_of_le (f := fun R (_ : R ∈ cubeRectangles d) =>
    measureAverage volume R (fun x => ENNReal.ofReal (w x)) *
      measureAverage volume R (fun x => ENNReal.ofReal (w x ^ (-(s - 1)⁻¹))) ^ (s - 1)) R hR le_rfl

/-! ## The lower density bound -/

/-- The pointwise identity `w^{1/s} σ^{1/s'} = 1` behind the lower density bound, with
`σ = w^{-1/(s-1)}` and `1/s' = 1 - 1/s`. -/
theorem ofReal_rpow_mul_ofReal_rpow_eq_one {s y : ℝ} (hs : 1 < s) (hy : 0 < y) :
    ENNReal.ofReal y ^ (1 / s) * ENNReal.ofReal (y ^ (-(s - 1)⁻¹)) ^ (1 - 1 / s) = 1 := by
  have hs0 : s ≠ 0 := by linarith
  have hs1 : s - 1 ≠ 0 := by linarith
  rw [ENNReal.ofReal_rpow_of_pos hy, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hy _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hy.le _), ← Real.rpow_mul hy.le,
    ← Real.rpow_add hy]
  have h : 1 / s + -(s - 1)⁻¹ * (1 - 1 / s) = 0 := by
    first
      | (field_simp; done)
      | (field_simp; ring)
  rw [h, Real.rpow_zero, ENNReal.ofReal_one]

/-- Hölder's inequality for the lower density bound: `|E|^s ≤ μ(E) (∫_S σ)^{s-1}` for
`E ⊆ S`, with `σ = w^{-1/(s-1)}`. -/
theorem volume_rpow_le_weightedMeasure_mul {w : Point d → ℝ} (hw : IsWeight w) {s : ℝ}
    (hs : 1 < s) {E S : Set (Point d)} (hE : MeasurableSet E) (hES : E ⊆ S) :
    volume E ^ s ≤
      weightedMeasure w E * (∫⁻ x in S, ENNReal.ofReal (w x ^ (-(s - 1)⁻¹))) ^ (s - 1) := by
  have hs0 : 0 < s := by linarith
  have hwm : AEMeasurable w volume := hw.2.aestronglyMeasurable.aemeasurable
  have hF : AEMeasurable (fun x => ENNReal.ofReal (w x)) volume := hwm.ennreal_ofReal
  have hG : AEMeasurable (fun x => ENNReal.ofReal (w x ^ (-(s - 1)⁻¹))) volume :=
    (hwm.pow_const _).ennreal_ofReal
  have hp : 0 ≤ 1 / s := (one_div_pos.2 hs0).le
  have hq : 0 ≤ 1 - 1 / s := sub_nonneg.2 ((div_le_one hs0).2 hs.le)
  have hHolder : volume E ≤ (∫⁻ x in E, ENNReal.ofReal (w x)) ^ (1 / s) *
      (∫⁻ x in S, ENNReal.ofReal (w x ^ (-(s - 1)⁻¹))) ^ (1 - 1 / s) :=
    calc volume E = ∫⁻ _ in E, (1 : ℝ≥0∞) := by rw [setLIntegral_one]
      _ = ∫⁻ x in E, ENNReal.ofReal (w x) ^ (1 / s) *
            ENNReal.ofReal (w x ^ (-(s - 1)⁻¹)) ^ (1 - 1 / s) :=
          lintegral_congr fun x => (ofReal_rpow_mul_ofReal_rpow_eq_one hs (hw.1 x)).symm
      _ ≤ (∫⁻ x in E, ENNReal.ofReal (w x)) ^ (1 / s) *
            (∫⁻ x in E, ENNReal.ofReal (w x ^ (-(s - 1)⁻¹))) ^ (1 - 1 / s) :=
          ENNReal.lintegral_mul_norm_pow_le hF.restrict hG.restrict hp hq (by ring)
      _ ≤ _ := by
          gcongr
  rw [weightedMeasure_apply w hE]
  calc volume E ^ s
      ≤ ((∫⁻ x in E, ENNReal.ofReal (w x)) ^ (1 / s) *
          (∫⁻ x in S, ENNReal.ofReal (w x ^ (-(s - 1)⁻¹))) ^ (1 - 1 / s)) ^ s :=
        ENNReal.rpow_le_rpow hHolder hs0.le
    _ = (∫⁻ x in E, ENNReal.ofReal (w x)) *
          (∫⁻ x in S, ENNReal.ofReal (w x ^ (-(s - 1)⁻¹))) ^ (s - 1) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hs0.ne', ENNReal.rpow_one,
          show (1 - 1 / s) * s = s - 1 by field_simp]

/-- The division step of the lower density bound: from `a^s ≤ M T^{s-1}`,
`(a / V)^s ≤ (W / V) (T / V)^{s-1} (M / W)` for `0 < V, W < ∞`. -/
theorem div_rpow_le_of_rpow_le_mul {a V W M T : ℝ≥0∞} {s : ℝ} (hs : 1 < s) (hV0 : V ≠ 0)
    (hVt : V ≠ ⊤) (hW0 : W ≠ 0) (hWt : W ≠ ⊤) (h : a ^ s ≤ M * T ^ (s - 1)) :
    (a / V) ^ s ≤ (W / V * (T / V) ^ (s - 1)) * (M / W) := by
  have hs0 : 0 ≤ s := by linarith
  have hs1 : 0 ≤ s - 1 := by linarith
  calc (a / V) ^ s = a ^ s * V⁻¹ ^ s := by
        rw [div_eq_mul_inv, ENNReal.mul_rpow_of_nonneg _ _ hs0]
    _ ≤ (M * T ^ (s - 1)) * V⁻¹ ^ s := by gcongr
    _ = (W * W⁻¹) * (M * T ^ (s - 1) * (V⁻¹ * V⁻¹ ^ (s - 1))) := by
        rw [ENNReal.mul_inv_cancel hW0 hWt, one_mul, inv_mul_inv_rpow_sub_one hV0 hVt]
    _ = (W / V * (T / V) ^ (s - 1)) * (M / W) := by
        rw [div_eq_mul_inv W, div_eq_mul_inv T, div_eq_mul_inv M,
          ENNReal.mul_rpow_of_nonneg _ _ hs1]
        ring

/-- **Lower density bound** (the rectangular weight density inequalities, first inequality). For `w ∈ A_s`, a
product of cubes `R` and measurable `E ⊆ R`,
`(|E| / |R|)^s ≤ [w]_{A_s} μ(E) / μ(R)`. -/
theorem volume_div_rpow_le_rectangularCharacteristic_mul {w : Point d → ℝ} (hw : IsWeight w)
    {s : ℝ} (hs : 1 < s) {R : Rectangle d} (hR : R ∈ cubeRectangles d) {E : Set (Point d)}
    (hE : MeasurableSet E) (hER : E ⊆ rectangle R) :
    (volume E / volume (rectangle R)) ^ s ≤
      rectangularCharacteristic s w *
        (weightedMeasure w E / weightedMeasure w (rectangle R)) := by
  have hchar := measureAverage_mul_le_rectangularCharacteristic (s := s) (w := w) hR
  have hW0 := weightedMeasure_rectangle_ne_zero hw R
  have hWt := weightedMeasure_rectangle_ne_top hw.2 R
  have hpow := volume_rpow_le_weightedMeasure_mul hw hs hE hER
  have hmain := div_rpow_le_of_rpow_le_mul hs (volume_rectangle_ne_zero R)
    (volume_rectangle_ne_top R) hW0 hWt hpow
  refine hmain.trans ?_
  gcongr
  rw [weightedMeasure_apply w (measurableSet_rectangle R)]
  exact hchar

/-! ## Monotonicity in the exponent -/

/-- `(w^{-1/(s₂-1)})^b = w^{-1/(s-1)}` for `b = (s₂-1)/(s-1)`. -/
theorem ofReal_rpow_rpow_exponent {s s₂ y : ℝ} (hs : 1 < s) (hs₂ : 1 < s₂) (hy : 0 ≤ y) :
    ENNReal.ofReal (y ^ (-(s₂ - 1)⁻¹)) ^ ((s₂ - 1) / (s - 1)) =
      ENNReal.ofReal (y ^ (-(s - 1)⁻¹)) := by
  have hs1 : s - 1 ≠ 0 := by linarith
  have hs21 : s₂ - 1 ≠ 0 := by linarith
  have hb : 0 ≤ (s₂ - 1) / (s - 1) := div_nonneg (by linarith) (by linarith)
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hy _) hb, ← Real.rpow_mul hy]
  congr 2
  field_simp

/-- **Monotonicity of the characteristic in the exponent.** For `w ≥ 0` and
`1 < s ≤ s₂`, `[w]_{A_{s₂}} ≤ [w]_{A_s}`: with `b = (s₂-1)/(s-1) ≥ 1`,
`⟨w^{-1/(s₂-1)}⟩_R ≤ ⟨w^{-1/(s-1)}⟩_R^{1/b}`, and `(s₂ - 1)/b = s - 1`. -/
theorem rectangularCharacteristic_anti {w : Point d → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hwm : AEMeasurable w volume) {s s₂ : ℝ} (hs : 1 < s) (hss : s ≤ s₂) :
    rectangularCharacteristic s₂ w ≤ rectangularCharacteristic s w := by
  have hs1 : 0 < s - 1 := by linarith
  have hs₂ : 1 < s₂ := by linarith
  have hs21 : 0 < s₂ - 1 := by linarith
  have hb : 1 ≤ (s₂ - 1) / (s - 1) := (one_le_div hs1).2 (by linarith)
  have hb0 : 0 < (s₂ - 1) / (s - 1) := by linarith
  refine iSup₂_le fun R hR => le_iSup₂_of_le R hR ?_
  gcongr measureAverage volume R (fun x => ENNReal.ofReal (w x)) * ?_
  -- Jensen's inequality for the power `1/b`.
  have hJ : measureAverage volume R (fun x => ENNReal.ofReal (w x ^ (-(s₂ - 1)⁻¹))) ≤
      measureAverage volume R (fun x => ENNReal.ofReal (w x ^ (-(s - 1)⁻¹))) ^
        (1 / ((s₂ - 1) / (s - 1))) := by
    have h := setAverage_le_setAverage_rpow (ν := volume) (S := rectangle R)
      (f := fun x => ENNReal.ofReal (w x ^ (-(s₂ - 1)⁻¹))) (hwm.pow_const _).ennreal_ofReal hb
    simp only [ofReal_rpow_rpow_exponent hs hs₂ (hw _)] at h
    exact h
  calc measureAverage volume R (fun x => ENNReal.ofReal (w x ^ (-(s₂ - 1)⁻¹))) ^ (s₂ - 1)
      ≤ (measureAverage volume R (fun x => ENNReal.ofReal (w x ^ (-(s - 1)⁻¹))) ^
          (1 / ((s₂ - 1) / (s - 1)))) ^ (s₂ - 1) := ENNReal.rpow_le_rpow hJ hs21.le
    _ = measureAverage volume R (fun x => ENNReal.ofReal (w x ^ (-(s - 1)⁻¹))) ^ (s - 1) := by
        rw [← ENNReal.rpow_mul]
        congr 1
        field_simp

/-! ## The dual weight -/

/-- `(w^{-1/(s-1)})^{-1/(r-1)} = w` for `r = s / (s - 1)`. -/
theorem rpow_dual_rpow_eq {s y : ℝ} (hs : 1 < s) (hy : 0 ≤ y) :
    (y ^ (-(s - 1)⁻¹)) ^ (-(s / (s - 1) - 1)⁻¹) = y := by
  have hs1 : s - 1 ≠ 0 := by linarith
  have hr : s / (s - 1) - 1 = (s - 1)⁻¹ := by
    field_simp
    ring
  rw [hr, inv_inv, ← Real.rpow_mul hy, neg_mul_neg, inv_mul_cancel₀ hs1, Real.rpow_one]

/-- **The dual weight.** For `w ≥ 0`, `s > 1`, `r = s / (s - 1)` and
`σ = w^{-1/(s-1)}`, `[σ]_{A_r} = [w]_{A_s}^{r-1}`: both sides equal
`sup_R ⟨σ⟩_R ⟨w⟩_R^{1/(s-1)}`. -/
theorem rectangularCharacteristic_dual {w : Point d → ℝ} (hw : ∀ x, 0 ≤ w x) {s : ℝ}
    (hs : 1 < s) :
    rectangularCharacteristic (s / (s - 1)) (fun x => w x ^ (-(s - 1)⁻¹)) =
      rectangularCharacteristic s w ^ (s / (s - 1) - 1) := by
  have hs1 : s - 1 ≠ 0 := by linarith
  have hr : s / (s - 1) - 1 = (s - 1)⁻¹ := by
    field_simp
    ring
  have hr0 : 0 < (s - 1)⁻¹ := inv_pos.2 (by linarith)
  have hfun : (fun x => ENNReal.ofReal ((w x ^ (-(s - 1)⁻¹)) ^ (-(s / (s - 1) - 1)⁻¹))) =
      fun x => ENNReal.ofReal (w x) := funext fun x => by rw [rpow_dual_rpow_eq hs (hw x)]
  unfold rectangularCharacteristic
  rw [hfun, hr, iSup_rpow_eq _ hr0]
  refine iSup_congr fun R => ?_
  rw [iSup_rpow_eq _ hr0]
  refine iSup_congr fun _ => ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul, mul_inv_cancel₀ hs1,
    ENNReal.rpow_one, mul_comm]

/-! ### The dual weight is a weight

If `[w]_{A_s} < ∞`, then `⟨σ⟩_R < ∞` on every product of cubes `R`, since `⟨w⟩_R > 0`.
Every point is interior to a product of cubes (the cube of side `2` centred at the point in
each block), so `σ` is locally integrable. -/

/-- The product of the cubes of side `2` centred at `x` in each coordinate block. -/
def centredCube (x : Point d) : Rectangle d := fun i =>
  ⟨fun j => x (finSigmaFinEquiv ⟨i, j⟩) - 1, fun j => x (finSigmaFinEquiv ⟨i, j⟩) + 1,
    fun _ => by linarith⟩

theorem centredCube_mem_cubeRectangles (x : Point d) : centredCube x ∈ cubeRectangles d := by
  intro i j j'
  simp only [centredCube]
  ring

theorem rectangle_centredCube_mem_nhds (x : Point d) : rectangle (centredCube x) ∈ nhds x := by
  rw [rectangle_eq_pi]
  refine Filter.mem_of_superset ((isOpen_set_pi Set.finite_univ
    fun k _ => isOpen_Ioo (a := x k - 1) (b := x k + 1)).mem_nhds
      (Set.mem_univ_pi.2 fun k => ⟨by linarith, by linarith⟩)) ?_
  refine Set.pi_mono fun k _ => ?_
  simp only [centredCube, Sigma.eta, Equiv.apply_symm_apply]
  exact Set.Ioo_subset_Ioc_self

/-- For `w ∈ A_s`, the dual weight `σ = w^{-1/(s-1)}` is locally integrable. -/
theorem locallyIntegrable_dual {w : Point d → ℝ} (hw : IsWeight w) {s : ℝ} (hs : 1 < s)
    (hA : rectangularCharacteristic s w ≠ ⊤) :
    LocallyIntegrable (fun x => w x ^ (-(s - 1)⁻¹)) volume := by
  intro x
  refine ⟨rectangle (centredCube x), rectangle_centredCube_mem_nhds x, ?_⟩
  have hV0 := volume_rectangle_ne_zero (centredCube x)
  have hVt := volume_rectangle_ne_top (centredCube x)
  have hσm : AEMeasurable (fun x => w x ^ (-(s - 1)⁻¹)) volume :=
    hw.2.aestronglyMeasurable.aemeasurable.pow_const _
  have hchar := measureAverage_mul_le_rectangularCharacteristic (s := s) (w := w)
    (centredCube_mem_cubeRectangles x)
  have hW : measureAverage volume (centredCube x) (fun x => ENNReal.ofReal (w x)) ≠ 0 := by
    have h0 : ∫⁻ y in rectangle (centredCube x), ENNReal.ofReal (w y) ≠ 0 := by
      rw [← weightedMeasure_apply w (measurableSet_rectangle _)]
      exact weightedMeasure_rectangle_ne_zero hw _
    exact (ENNReal.div_pos_iff.2 ⟨h0, hVt⟩).ne'
  have hT : measureAverage volume (centredCube x)
      (fun x => ENNReal.ofReal (w x ^ (-(s - 1)⁻¹))) ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos (sub_pos.2 hs), ENNReal.mul_top hW, top_le_iff] at hchar
    exact hA hchar
  have hint : ∫⁻ y in rectangle (centredCube x), ENNReal.ofReal (w y ^ (-(s - 1)⁻¹)) ≠ ⊤ := by
    have h : ∫⁻ y in rectangle (centredCube x), ENNReal.ofReal (w y ^ (-(s - 1)⁻¹)) =
        volume (rectangle (centredCube x)) * measureAverage volume (centredCube x)
          (fun x => ENNReal.ofReal (w x ^ (-(s - 1)⁻¹))) := by
      rw [measureAverage, ENNReal.mul_div_cancel hV0 hVt]
    rw [h]
    exact ENNReal.mul_ne_top hVt hT
  refine Integrable.congr (integrable_toReal_of_lintegral_ne_top hσm.ennreal_ofReal.restrict hint)
    ?_
  filter_upwards with y
  exact ENNReal.toReal_ofReal (Real.rpow_nonneg (hw.1 y).le _)

/-- **The dual weight of an `A_s` weight.** If `w ∈ A_s`, then `σ = w^{-1/(s-1)} ∈ A_r`
with `r = s / (s - 1)`, and `[σ]_{A_r} = [w]_{A_s}^{r-1}`. -/
theorem rectangularAp_dual {w : Point d → ℝ} {s : ℝ} (hw : RectangularAp s w) :
    RectangularAp (s / (s - 1)) (fun x => w x ^ (-(s - 1)⁻¹)) := by
  obtain ⟨hs, hW, hA⟩ := hw
  have hs1 : 0 < s - 1 := by linarith
  refine ⟨(one_lt_div hs1).2 (by linarith),
    ⟨fun x => Real.rpow_pos_of_pos (hW.1 x) _, locallyIntegrable_dual hW hs hA.ne⟩, ?_⟩
  rw [rectangularCharacteristic_dual (fun x => (hW.1 x).le) hs]
  exact (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 ((one_le_div hs1).2 (by linarith)))
    hA.ne).lt_top

/-! ## Consequences of a reverse Hölder inequality -/

/-- The division step of the upper density bound: if `u + t = 1`, `t ≥ 0` and
`M ≤ V^u (c W / V) e^t` with `0 < V, W < ∞`, then `M / W ≤ c (e / V)^t`. -/
theorem div_le_of_le_rpow_mul {M W V e c : ℝ≥0∞} {u t : ℝ} (hut : u + t = 1) (ht : 0 ≤ t)
    (hV0 : V ≠ 0) (hVt : V ≠ ⊤) (hW0 : W ≠ 0) (hWt : W ≠ ⊤)
    (h : M ≤ V ^ u * (c * (W / V)) * e ^ t) :
    M / W ≤ c * (e / V) ^ t := by
  have hV : V ^ u * V⁻¹ = V⁻¹ ^ t := by
    rw [← ENNReal.rpow_neg_one V, ← ENNReal.rpow_add _ _ hV0 hVt, ← ENNReal.rpow_mul]
    congr 1
    linarith
  calc M / W = M * W⁻¹ := div_eq_mul_inv _ _
    _ ≤ (V ^ u * (c * (W / V)) * e ^ t) * W⁻¹ := by gcongr
    _ = c * e ^ t * (V ^ u * V⁻¹) * (W * W⁻¹) := by
        rw [div_eq_mul_inv W V]
        ring
    _ = c * (e / V) ^ t := by
        rw [hV, ENNReal.mul_inv_cancel hW0 hWt, mul_one, div_eq_mul_inv,
          ENNReal.mul_rpow_of_nonneg _ _ ht]
        ring

/-- **Upper density bound** (the rectangular weight density inequalities, second inequality). If
`⟨w^{1+ε}⟩_R^{1/(1+ε)} ≤ C ⟨w⟩_R` on a rectangle `R`, then for measurable `E ⊆ R`,
`μ(E) / μ(R) ≤ C (|E| / |R|)^{ε/(1+ε)}`. By Hölder's inequality,
`μ(E) ≤ (∫_R w^{1+ε})^{1/(1+ε)} |E|^{ε/(1+ε)} = |R|^{1/(1+ε)} ⟨w^{1+ε}⟩_R^{1/(1+ε)}
|E|^{ε/(1+ε)}`. -/
theorem weightedMeasure_div_le_of_reverseHolder {w : Point d → ℝ} (hw : IsWeight w) {ε C : ℝ}
    (hε : 0 < ε) {R : Rectangle d}
    (hRH : measureAverage volume R (fun x => ENNReal.ofReal (w x ^ (1 + ε))) ^ (1 / (1 + ε)) ≤
      ENNReal.ofReal C * measureAverage volume R (fun x => ENNReal.ofReal (w x)))
    {E : Set (Point d)} (hE : MeasurableSet E) (hER : E ⊆ rectangle R) :
    weightedMeasure w E / weightedMeasure w (rectangle R) ≤
      ENNReal.ofReal C * (volume E / volume (rectangle R)) ^ (ε / (1 + ε)) := by
  have ha : 1 ≤ 1 + ε := by linarith
  have ha0 : 0 < 1 + ε := by linarith
  have hV0 := volume_rectangle_ne_zero R
  have hVt := volume_rectangle_ne_top R
  have ht : 1 - 1 / (1 + ε) = ε / (1 + ε) := by
    field_simp
    ring
  have hut : 1 / (1 + ε) + ε / (1 + ε) = 1 := by
    field_simp
  have hwm : AEMeasurable w volume := hw.2.aestronglyMeasurable.aemeasurable
  refine div_le_of_le_rpow_mul hut (div_nonneg hε.le ha0.le) hV0 hVt
    (weightedMeasure_rectangle_ne_zero hw R) (weightedMeasure_rectangle_ne_top hw.2 R) ?_
  have hpow : ∀ x, ENNReal.ofReal (w x) ^ (1 + ε) = ENNReal.ofReal (w x ^ (1 + ε)) := fun x =>
    ENNReal.ofReal_rpow_of_nonneg (hw.1 x).le ha0.le
  have hint : ∫⁻ x in rectangle R, ENNReal.ofReal (w x ^ (1 + ε)) =
      volume (rectangle R) *
        measureAverage volume R (fun x => ENNReal.ofReal (w x ^ (1 + ε))) := by
    rw [measureAverage, ENNReal.mul_div_cancel hV0 hVt]
  rw [weightedMeasure_apply w hE]
  calc ∫⁻ x in E, ENNReal.ofReal (w x)
      ≤ (∫⁻ x in E, ENNReal.ofReal (w x) ^ (1 + ε)) ^ (1 / (1 + ε)) *
          volume E ^ (1 - 1 / (1 + ε)) :=
        setLIntegral_le_rpow_mul_measure hwm.ennreal_ofReal ha
    _ ≤ (∫⁻ x in rectangle R, ENNReal.ofReal (w x ^ (1 + ε))) ^ (1 / (1 + ε)) *
          volume E ^ (ε / (1 + ε)) := by
        simp only [hpow, ht]
        gcongr
    _ = volume (rectangle R) ^ (1 / (1 + ε)) *
          measureAverage volume R (fun x => ENNReal.ofReal (w x ^ (1 + ε))) ^ (1 / (1 + ε)) *
          volume E ^ (ε / (1 + ε)) := by
        rw [hint, ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 ha0).le]
    _ ≤ volume (rectangle R) ^ (1 / (1 + ε)) *
          (ENNReal.ofReal C * measureAverage volume R (fun x => ENNReal.ofReal (w x))) *
          volume E ^ (ε / (1 + ε)) := by
        gcongr
    _ = volume (rectangle R) ^ (1 / (1 + ε)) *
          (ENNReal.ofReal C * (weightedMeasure w (rectangle R) / volume (rectangle R))) *
          volume E ^ (ε / (1 + ε)) := by
        rw [weightedMeasure_apply w (measurableSet_rectangle R)]
        rfl

/-- **Openness for the dual weight.** Let `w ≥ 0`, `s > 1`, `r = s / (s - 1)` and
`σ = w^{-1/(s-1)}`. If `⟨w^{1+ε}⟩_R^{1/(1+ε)} ≤ C ⟨w⟩_R` on every product of cubes, then
with `q = 1 + (r - 1)/(1 + ε)`, `[σ]_{A_q} ≤ C^{r-1} [σ]_{A_r}`. Here
`σ^{-1/(q-1)} = w^{1+ε}` and `σ^{-1/(r-1)} = w`, and
`⟨w^{1+ε}⟩_R^{(r-1)/(1+ε)} ≤ (C ⟨w⟩_R)^{r-1}`. -/
theorem rectangularCharacteristic_dual_le_of_reverseHolder {w : Point d → ℝ}
    (hw : ∀ x, 0 ≤ w x) {s ε C : ℝ} (hs : 1 < s) (hε : 0 < ε)
    (hRH : ∀ R ∈ cubeRectangles d,
      measureAverage volume R (fun x => ENNReal.ofReal (w x ^ (1 + ε))) ^ (1 / (1 + ε)) ≤
        ENNReal.ofReal C * measureAverage volume R (fun x => ENNReal.ofReal (w x))) :
    rectangularCharacteristic (1 + (s / (s - 1) - 1) / (1 + ε)) (fun x => w x ^ (-(s - 1)⁻¹)) ≤
      ENNReal.ofReal C ^ (s / (s - 1) - 1) *
        rectangularCharacteristic (s / (s - 1)) (fun x => w x ^ (-(s - 1)⁻¹)) := by
  have hs1 : s - 1 ≠ 0 := by linarith
  have ha0 : 1 + ε ≠ 0 := by linarith
  have hr : s / (s - 1) - 1 = (s - 1)⁻¹ := by
    field_simp
    ring
  have hr0 : 0 < (s - 1)⁻¹ := inv_pos.2 (by linarith)
  have hq1 : 1 + (s / (s - 1) - 1) / (1 + ε) - 1 = (s - 1)⁻¹ / (1 + ε) := by
    rw [hr]
    ring
  have hfun : (fun x => ENNReal.ofReal
      ((w x ^ (-(s - 1)⁻¹)) ^ (-(1 + (s / (s - 1) - 1) / (1 + ε) - 1)⁻¹))) =
      fun x => ENNReal.ofReal (w x ^ (1 + ε)) := funext fun x => by
    rw [hq1, ← Real.rpow_mul (hw x)]
    congr 2
    field_simp
  have hfun' : (fun x => ENNReal.ofReal ((w x ^ (-(s - 1)⁻¹)) ^ (-(s / (s - 1) - 1)⁻¹))) =
      fun x => ENNReal.ofReal (w x) := funext fun x => by rw [rpow_dual_rpow_eq hs (hw x)]
  unfold rectangularCharacteristic
  rw [hfun, hfun', hq1, hr]
  refine iSup₂_le fun R hR => ?_
  calc measureAverage volume R (fun x => ENNReal.ofReal (w x ^ (-(s - 1)⁻¹))) *
        measureAverage volume R (fun x => ENNReal.ofReal (w x ^ (1 + ε))) ^
          ((s - 1)⁻¹ / (1 + ε))
      = measureAverage volume R (fun x => ENNReal.ofReal (w x ^ (-(s - 1)⁻¹))) *
          (measureAverage volume R (fun x => ENNReal.ofReal (w x ^ (1 + ε))) ^
            (1 / (1 + ε))) ^ (s - 1)⁻¹ := by
        rw [← ENNReal.rpow_mul]
        congr 2
        field_simp
    _ ≤ measureAverage volume R (fun x => ENNReal.ofReal (w x ^ (-(s - 1)⁻¹))) *
          (ENNReal.ofReal C * measureAverage volume R (fun x => ENNReal.ofReal (w x))) ^
            (s - 1)⁻¹ := by
        gcongr
        exact hRH R hR
    _ = ENNReal.ofReal C ^ (s - 1)⁻¹ *
          (measureAverage volume R (fun x => ENNReal.ofReal (w x ^ (-(s - 1)⁻¹))) *
            measureAverage volume R (fun x => ENNReal.ofReal (w x)) ^ (s - 1)⁻¹) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
        ring
    _ ≤ ENNReal.ofReal C ^ (s - 1)⁻¹ *
          ⨆ R ∈ cubeRectangles d,
            measureAverage volume R (fun x => ENNReal.ofReal (w x ^ (-(s - 1)⁻¹))) *
              measureAverage volume R (fun x => ENNReal.ofReal (w x)) ^ (s - 1)⁻¹ := by
        gcongr
        exact le_iSup₂_of_le (f := fun R (_ : R ∈ cubeRectangles d) =>
          measureAverage volume R (fun x => ENNReal.ofReal (w x ^ (-(s - 1)⁻¹))) *
            measureAverage volume R (fun x => ENNReal.ofReal (w x)) ^ (s - 1)⁻¹) R hR le_rfl

end

end Zygmund.Weighted
