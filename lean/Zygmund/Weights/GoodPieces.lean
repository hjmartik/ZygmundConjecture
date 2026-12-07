module

public import Zygmund.Weights.SetDensity

/-!
# Good pieces of sparse sets

The pointwise part of the proof of the comparison of weighted and Lebesgue maximal operators, for `dμ = w dx`.
Let `R` be a rectangle and `⟨w⟩_R = μ(R) / |R|`.

* Averages: `∫_R |f| dμ = ∫_R |w f| dx`, hence
  `⟨|f|⟩^μ_R ⟨w⟩_R = ⟨|w f|⟩_R ≤ M_G(w f)(x)` for `x ∈ R ∈ G`.
* Weighted pieces (the selected pieces for the density measure): if `E ⊆ R` and `|E| ≥ |R| / 2`, the lower density
  bound of the rectangular weight density inequalities gives `μ(E) ≥ η μ(R)` with `η = 2^{-s} / max(A, 1)`
  whenever `[w]_{A_s} ≤ A`.
* The large values `B_R = {x ∈ R : w(x) > K ⟨w⟩_R}`: Chebyshev's inequality gives
  `|B_R| ≤ |R| / K`, and the upper density bound of the rectangular weight density inequalities gives
  `μ(B_R) ≤ η μ(R) / 2` for the choice `K = (2 max(C, 1) / η)^{(1+ε)/ε}`, where
  `⟨w^{1+ε}⟩_R^{1/(1+ε)} ≤ C ⟨w⟩_R`.
* The good piece `E*_R = E_R \ B_R` has `μ(E*_R) ≥ η μ(R) / 2`, and on it
  `w(x)⁻¹ M_G(w f)(x) ≥ ⟨|f|⟩^μ_R / K`.

The set `B_R` need not be measurable, since `w` is only almost everywhere measurable; the
proof removes a measurable hull of `B_R` inside `R`, which has the same Lebesgue measure.
-/

open MeasureTheory
open scoped ENNReal

public section

namespace Zygmund.Weighted

open Zygmund.RectangleGeometry

variable {m : ℕ} {d : Fin m → ℕ}

noncomputable section

/-! ## Averages with respect to `w dx` -/

/-- `∫_S |f| dμ = ∫_S |w f| dx` for `dμ = w dx` with `w ≥ 0`. -/
theorem setLIntegral_weightedMeasure_abs {w : Point d → ℝ} (hw0 : ∀ x, 0 ≤ w x)
    (hwm : AEMeasurable w volume) {S : Set (Point d)} (hS : MeasurableSet S) (f : Point d → ℝ) :
    ∫⁻ y in S, ENNReal.ofReal |f y| ∂(weightedMeasure w) =
      ∫⁻ y in S, ENNReal.ofReal |w y * f y| ∂volume := by
  unfold weightedMeasure
  rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ _
    hwm.ennreal_ofReal.restrict _ hS (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine lintegral_congr fun y => ?_
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (hw0 y), abs_mul, abs_of_nonneg (hw0 y)]

/-- `⟨|f|⟩^μ_R ⟨w⟩_R = ⟨|w f|⟩_R ≤ M_G(w f)(x)` for `x ∈ R ∈ G`, where
`⟨w⟩_R = μ(R) / |R|`. -/
theorem measureAverage_mul_le_maximal {w : Point d → ℝ} (hw : IsWeight w)
    {G : Set (Rectangle d)} {R : Rectangle d} (hR : R ∈ G) {x : Point d} (hx : x ∈ rectangle R)
    (f : Point d → ℝ) :
    measureAverage (weightedMeasure w) R (fun y => ENNReal.ofReal |f y|) *
        (weightedMeasure w (rectangle R) / volume (rectangle R)) ≤
      maximal G (fun y => w y * f y) x := by
  have h0 := weightedMeasure_rectangle_ne_zero hw R
  have ht := weightedMeasure_rectangle_ne_top hw.2 R
  have hav : measureAverage (weightedMeasure w) R (fun y => ENNReal.ofReal |f y|) *
      (weightedMeasure w (rectangle R) / volume (rectangle R)) =
      (∫⁻ y in rectangle R, ENNReal.ofReal |w y * f y| ∂volume) / volume (rectangle R) := by
    simp only [measureAverage, div_eq_mul_inv]
    rw [mul_assoc, ← mul_assoc (weightedMeasure w (rectangle R))⁻¹,
      ENNReal.inv_mul_cancel h0 ht, one_mul,
      setLIntegral_weightedMeasure_abs (fun y => (hw.1 y).le)
        hw.2.aestronglyMeasurable.aemeasurable (measurableSet_rectangle R)]
  rw [hav]
  exact average_le_maximal hR hx _

/-- **The pointwise bound on a good piece.** If `x ∈ R ∈ G` and `w(x) ≤ K ⟨w⟩_R`, then
`⟨|f|⟩^μ_R / K ≤ w(x)⁻¹ M_G(w f)(x)`. -/
theorem measureAverage_div_le_inv_mul_maximal {w : Point d → ℝ} (hw : IsWeight w) {K : ℝ}
    (hK : 0 < K) {G : Set (Rectangle d)} {R : Rectangle d} (hR : R ∈ G) {x : Point d}
    (hx : x ∈ rectangle R)
    (hwx : ENNReal.ofReal (w x) ≤
      ENNReal.ofReal K * (weightedMeasure w (rectangle R) / volume (rectangle R)))
    (f : Point d → ℝ) :
    measureAverage (weightedMeasure w) R (fun y => ENNReal.ofReal |f y|) / ENNReal.ofReal K ≤
      (ENNReal.ofReal (w x))⁻¹ * maximal G (fun y => w y * f y) x := by
  set a := weightedMeasure w (rectangle R) / volume (rectangle R) with ha
  set v := measureAverage (weightedMeasure w) R (fun y => ENNReal.ofReal |f y|)
  have ha0 : a ≠ 0 :=
    (ENNReal.div_pos_iff.2 ⟨weightedMeasure_rectangle_ne_zero hw R,
      volume_rectangle_ne_top R⟩).ne'
  have hat : a ≠ ⊤ := ENNReal.div_ne_top (weightedMeasure_rectangle_ne_top hw.2 R)
    (volume_rectangle_ne_zero R)
  have hK0 : ENNReal.ofReal K ≠ 0 := (ENNReal.ofReal_pos.2 hK).ne'
  calc v / ENNReal.ofReal K
      = (ENNReal.ofReal K * a)⁻¹ * (v * a) := by
        rw [ENNReal.mul_inv (Or.inl hK0) (Or.inl ENNReal.ofReal_ne_top), div_eq_mul_inv]
        calc v * (ENNReal.ofReal K)⁻¹ = v * (ENNReal.ofReal K)⁻¹ * (a⁻¹ * a) := by
              rw [ENNReal.inv_mul_cancel ha0 hat, mul_one]
          _ = (ENNReal.ofReal K)⁻¹ * a⁻¹ * (v * a) := by ring
    _ ≤ (ENNReal.ofReal (w x))⁻¹ * maximal G (fun y => w y * f y) x :=
        mul_le_mul' (ENNReal.inv_le_inv.2 hwx) (measureAverage_mul_le_maximal hw hR hx f)

/-! ## Weighted pieces and large values of `w` -/

/-- `2^{-s} / max(A, 1)` as an element of `[0, ∞]`. -/
theorem ofReal_half_rpow_div {s A : ℝ} :
    ENNReal.ofReal ((1 / 2) ^ s / max A 1) =
      ENNReal.ofReal (1 / 2) ^ s / ENNReal.ofReal (max A 1) := by
  rw [ENNReal.ofReal_div_of_pos (lt_of_lt_of_le one_pos (le_max_right A 1)),
    ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-- **Weighted pieces** (the selected pieces for the density measure). If `[w]_{A_s} ≤ A`, `R` is a product of cubes
and `E ⊆ R` is measurable with `|E| ≥ |R| / 2`, then `μ(E) ≥ η μ(R)` with
`η = 2^{-s} / max(A, 1)`. -/
theorem ofReal_mul_weightedMeasure_le_of_half {w : Point d → ℝ} (hw : IsWeight w) {s A : ℝ}
    (hs : 1 < s) (hA : rectangularCharacteristic s w ≤ ENNReal.ofReal A) {R : Rectangle d}
    (hR : R ∈ cubeRectangles d) {E : Set (Point d)} (hE : MeasurableSet E)
    (hER : E ⊆ rectangle R) (hhalf : ENNReal.ofReal (1 / 2) * volume (rectangle R) ≤ volume E) :
    ENNReal.ofReal ((1 / 2) ^ s / max A 1) * weightedMeasure w (rectangle R) ≤
      weightedMeasure w E := by
  have hW0 := weightedMeasure_rectangle_ne_zero hw R
  have hWt := weightedMeasure_rectangle_ne_top hw.2 R
  have hA1 : ENNReal.ofReal (max A 1) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (lt_of_lt_of_le one_pos (le_max_right A 1))).ne'
  have hfrac : ENNReal.ofReal (1 / 2) ≤ volume E / volume (rectangle R) :=
    (ENNReal.le_div_iff_mul_le (Or.inl (volume_rectangle_ne_zero R))
      (Or.inl (volume_rectangle_ne_top R))).2 hhalf
  have hdens := volume_div_rpow_le_rectangularCharacteristic_mul hw hs hR hE hER
  have h1 : ENNReal.ofReal (1 / 2) ^ s ≤
      ENNReal.ofReal (max A 1) * (weightedMeasure w E / weightedMeasure w (rectangle R)) :=
    calc ENNReal.ofReal (1 / 2) ^ s ≤ (volume E / volume (rectangle R)) ^ s :=
          ENNReal.rpow_le_rpow hfrac (by linarith)
      _ ≤ rectangularCharacteristic s w *
            (weightedMeasure w E / weightedMeasure w (rectangle R)) := hdens
      _ ≤ ENNReal.ofReal (max A 1) *
            (weightedMeasure w E / weightedMeasure w (rectangle R)) := by
          gcongr
          exact hA.trans (ENNReal.ofReal_le_ofReal (le_max_left A 1))
  have h2 : ENNReal.ofReal ((1 / 2) ^ s / max A 1) ≤
      weightedMeasure w E / weightedMeasure w (rectangle R) := by
    rw [ofReal_half_rpow_div, ENNReal.div_le_iff_le_mul (Or.inl hA1)
      (Or.inl ENNReal.ofReal_ne_top)]
    simpa only [mul_comm] using h1
  exact (ENNReal.le_div_iff_mul_le (Or.inl hW0) (Or.inl hWt)).1 h2

/-- **Chebyshev's inequality for the large values of `w`.** With `⟨w⟩_R = μ(R) / |R|`,
the set `B_R = {x ∈ R : w(x) > K ⟨w⟩_R}` has `K |B_R| ≤ |R|`. -/
theorem ofReal_mul_volume_largeValues_le {w : Point d → ℝ} (hw : IsWeight w) (K : ℝ)
    (R : Rectangle d) :
    ENNReal.ofReal K * volume (rectangle R ∩ {x | ENNReal.ofReal K *
        (weightedMeasure w (rectangle R) / volume (rectangle R)) < ENNReal.ofReal (w x)}) ≤
      volume (rectangle R) := by
  set a := weightedMeasure w (rectangle R) / volume (rectangle R) with ha
  have ha0 : a ≠ 0 :=
    (ENNReal.div_pos_iff.2 ⟨weightedMeasure_rectangle_ne_zero hw R,
      volume_rectangle_ne_top R⟩).ne'
  have hat : a ≠ ⊤ := ENNReal.div_ne_top (weightedMeasure_rectangle_ne_top hw.2 R)
    (volume_rectangle_ne_zero R)
  have hcheb := mul_meas_ge_le_lintegral₀ (μ := volume.restrict (rectangle R))
    (hw.2.aestronglyMeasurable.aemeasurable.ennreal_ofReal (f := w)).restrict
    (ENNReal.ofReal K * a)
  rw [Measure.restrict_apply' (measurableSet_rectangle R),
    ← weightedMeasure_apply w (measurableSet_rectangle R)] at hcheb
  have hsub : rectangle R ∩ {x | ENNReal.ofReal K * a < ENNReal.ofReal (w x)} ⊆
      {x | ENNReal.ofReal K * a ≤ ENNReal.ofReal (w x)} ∩ rectangle R :=
    fun x hx =>
      ⟨show ENNReal.ofReal K * a ≤ ENNReal.ofReal (w x) from le_of_lt hx.2, hx.1⟩
  have hμ : weightedMeasure w (rectangle R) = a * volume (rectangle R) := by
    rw [ha, ENNReal.div_mul_cancel (volume_rectangle_ne_zero R) (volume_rectangle_ne_top R)]
  have h1 : a * (ENNReal.ofReal K *
      volume (rectangle R ∩ {x | ENNReal.ofReal K * a < ENNReal.ofReal (w x)})) ≤
      a * volume (rectangle R) := by
    rw [← hμ]
    calc a * (ENNReal.ofReal K *
          volume (rectangle R ∩ {x | ENNReal.ofReal K * a < ENNReal.ofReal (w x)}))
        = ENNReal.ofReal K * a *
          volume (rectangle R ∩ {x | ENNReal.ofReal K * a < ENNReal.ofReal (w x)}) := by ring
      _ ≤ ENNReal.ofReal K * a *
          volume ({x | ENNReal.ofReal K * a ≤ ENNReal.ofReal (w x)} ∩ rectangle R) := by
          gcongr
      _ ≤ _ := hcheb
  -- Cancel the factor `a ∈ (0, ∞)`.
  calc ENNReal.ofReal K *
        volume (rectangle R ∩ {x | ENNReal.ofReal K * a < ENNReal.ofReal (w x)})
      = a⁻¹ * (a * (ENNReal.ofReal K *
          volume (rectangle R ∩ {x | ENNReal.ofReal K * a < ENNReal.ofReal (w x)}))) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel ha0 hat, one_mul]
    _ ≤ a⁻¹ * (a * volume (rectangle R)) := by gcongr
    _ = volume (rectangle R) := by rw [← mul_assoc, ENNReal.inv_mul_cancel ha0 hat, one_mul]

/-- **The good piece.** Suppose `R ∈ G`, `E ⊆ R` is measurable with `μ(E) ≥ η μ(R)`, and every
measurable `B ⊆ R` with `K |B| ≤ |R|` has `μ(B) ≤ η μ(R) / 2`. Then there is a measurable
`E* ⊆ E` with `μ(E*) ≥ η μ(R) / 2` on which `w(x) ≤ K ⟨w⟩_R`; it is `E` with a measurable
hull of `B_R = {x ∈ R : w(x) > K ⟨w⟩_R}` removed. -/
theorem exists_goodPiece {w : Point d → ℝ} (hw : IsWeight w) {η K : ℝ} (hη : 0 ≤ η)
    {R : Rectangle d} {E : Set (Point d)} (hE : MeasurableSet E)
    (hER : E ⊆ rectangle R)
    (hEμ : ENNReal.ofReal η * weightedMeasure w (rectangle R) ≤ weightedMeasure w E)
    (hbad : ∀ B : Set (Point d), MeasurableSet B → B ⊆ rectangle R →
      ENNReal.ofReal K * volume B ≤ volume (rectangle R) →
        weightedMeasure w B ≤ ENNReal.ofReal (η / 2) * weightedMeasure w (rectangle R)) :
    ∃ E' ⊆ E, MeasurableSet E' ∧
      ENNReal.ofReal (η / 2) * weightedMeasure w (rectangle R) ≤ weightedMeasure w E' ∧
      ∀ x ∈ E', ENNReal.ofReal (w x) ≤
        ENNReal.ofReal K * (weightedMeasure w (rectangle R) / volume (rectangle R)) := by
  set a := weightedMeasure w (rectangle R) / volume (rectangle R)
  set B := rectangle R ∩ {x | ENNReal.ofReal K * a < ENNReal.ofReal (w x)} with hB
  -- A measurable hull of `B_R` inside `R`.
  set B' := toMeasurable volume B ∩ rectangle R with hB'
  have hB'm : MeasurableSet B' := (measurableSet_toMeasurable _ _).inter
    (measurableSet_rectangle R)
  have hBB' : B ⊆ B' := fun x hx => ⟨subset_toMeasurable _ _ hx, hx.1⟩
  have hB'vol : volume B' ≤ volume B :=
    (measure_mono Set.inter_subset_left).trans (measure_toMeasurable B).le
  have hB'μ : weightedMeasure w B' ≤ ENNReal.ofReal (η / 2) * weightedMeasure w (rectangle R) :=
    hbad B' hB'm Set.inter_subset_right
      ((by gcongr : ENNReal.ofReal K * volume B' ≤ ENNReal.ofReal K * volume B).trans
        (ofReal_mul_volume_largeValues_le hw K R))
  refine ⟨E \ B', Set.sdiff_subset, hE.diff hB'm, ?_, ?_⟩
  · -- `η μ(R) ≤ μ(E) ≤ μ(B') + μ(E \ B')` and `μ(B') ≤ η μ(R) / 2`.
    have hsplit : ENNReal.ofReal η * weightedMeasure w (rectangle R) =
        ENNReal.ofReal (η / 2) * weightedMeasure w (rectangle R) +
          ENNReal.ofReal (η / 2) * weightedMeasure w (rectangle R) := by
      rw [← add_mul, ← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]
    have hfin : ENNReal.ofReal (η / 2) * weightedMeasure w (rectangle R) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (weightedMeasure_rectangle_ne_top hw.2 R)
    refine ENNReal.le_of_add_le_add_left hfin ?_
    calc ENNReal.ofReal (η / 2) * weightedMeasure w (rectangle R) +
          ENNReal.ofReal (η / 2) * weightedMeasure w (rectangle R)
        = ENNReal.ofReal η * weightedMeasure w (rectangle R) := hsplit.symm
      _ ≤ weightedMeasure w E := hEμ
      _ ≤ weightedMeasure w (E ∩ B') + weightedMeasure w (E \ B') :=
          measure_le_inter_add_sdiff _ _ _
      _ ≤ ENNReal.ofReal (η / 2) * weightedMeasure w (rectangle R) + weightedMeasure w (E \ B') := by
          gcongr
          exact (measure_mono Set.inter_subset_right).trans hB'μ
  · -- Outside `B_R`, `w(x) ≤ K ⟨w⟩_R`.
    intro x hx
    by_contra hlt
    exact hx.2 (hBB' ⟨hER hx.1, lt_of_not_ge hlt⟩)

/-- **Small large-value sets.** Suppose `⟨w^{1+ε}⟩_R^{1/(1+ε)} ≤ C ⟨w⟩_R` with `ε > 0`, and
`0 < η`. With `K = (2 max(C, 1) / η)^{(1+ε)/ε}`, every measurable `B ⊆ R` with `K |B| ≤ |R|`
has `μ(B) ≤ η μ(R) / 2`: by the upper density bound of the rectangular weight density inequalities,
`μ(B) / μ(R) ≤ C (|B| / |R|)^{ε/(1+ε)} ≤ max(C, 1) K^{-ε/(1+ε)} = η / 2`. -/
theorem weightedMeasure_le_of_reverseHolder {w : Point d → ℝ} (hw : IsWeight w) {ε C η : ℝ}
    (hε : 0 < ε) (hη : 0 < η) {R : Rectangle d}
    (hRH : measureAverage volume R (fun x => ENNReal.ofReal (w x ^ (1 + ε))) ^ (1 / (1 + ε)) ≤
      ENNReal.ofReal C * measureAverage volume R (fun x => ENNReal.ofReal (w x)))
    {B : Set (Point d)} (hB : MeasurableSet B) (hBR : B ⊆ rectangle R)
    (hKB : ENNReal.ofReal ((2 * max C 1 / η) ^ ((1 + ε) / ε)) * volume B ≤ volume (rectangle R)) :
    weightedMeasure w B ≤ ENNReal.ofReal (η / 2) * weightedMeasure w (rectangle R) := by
  set C1 := max C 1 with hC1
  have hC1 : 0 < C1 := lt_of_lt_of_le one_pos (le_max_right C 1)
  have hδ : 0 < ε / (1 + ε) := div_pos hε (by linarith)
  set K := (2 * C1 / η) ^ ((1 + ε) / ε) with hKdef
  have hbase : 0 < 2 * C1 / η := by positivity
  have hK : 0 < K := Real.rpow_pos_of_pos hbase _
  -- `K^{-ε/(1+ε)} = η / (2 max(C, 1))`.
  have hKpow : K⁻¹ ^ (ε / (1 + ε)) = η / (2 * C1) := by
    rw [Real.inv_rpow hK.le, hKdef, ← Real.rpow_mul hbase.le,
      show (1 + ε) / ε * (ε / (1 + ε)) = 1 by field_simp, Real.rpow_one, inv_div]
  have hW0 := weightedMeasure_rectangle_ne_zero hw R
  have hWt := weightedMeasure_rectangle_ne_top hw.2 R
  have hV0 := volume_rectangle_ne_zero R
  have hVt := volume_rectangle_ne_top R
  have hdens := weightedMeasure_div_le_of_reverseHolder hw hε hRH hB hBR
  -- `|B| / |R| ≤ K⁻¹`.
  have hfrac : volume B / volume (rectangle R) ≤ ENNReal.ofReal K⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hK, ENNReal.div_le_iff hV0 hVt]
    calc volume B = (ENNReal.ofReal K)⁻¹ * (ENNReal.ofReal K * volume B) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hK).ne'
            ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal K)⁻¹ * volume (rectangle R) := by gcongr
  have hratio : weightedMeasure w B / weightedMeasure w (rectangle R) ≤
      ENNReal.ofReal (η / 2) :=
    calc weightedMeasure w B / weightedMeasure w (rectangle R)
        ≤ ENNReal.ofReal C * (volume B / volume (rectangle R)) ^ (ε / (1 + ε)) := hdens
      _ ≤ ENNReal.ofReal C1 * ENNReal.ofReal K⁻¹ ^ (ε / (1 + ε)) := by
          gcongr
          exact le_max_left C 1
      _ = ENNReal.ofReal (η / 2) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 hK.le) hδ.le, hKpow,
            ← ENNReal.ofReal_mul hC1.le]
          congr 1
          field_simp
  rw [ENNReal.div_le_iff hW0 hWt] at hratio
  exact hratio

end

end Zygmund.Weighted
