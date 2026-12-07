module

public import Zygmund.Weights.SmallExponent

/-!
# Change of measure

Suppose the Lebesgue maximal operator over `G` has bound
`‖M_G f‖_p ≤ C₀ (p')^k ‖f‖_p` for `1 < p ≤ 2`. The weighted operator
over the same family has `L^p(w dx)` bound with growth `(p')^k` for
all `1 < p < ∞`. The constant depends on `d, s, A, C₀, k` when
`[w]_{A_s} ≤ A`.

The argument assumes the comparison of the two maximal operators on
`G`, the weighted full-grid strong maximal estimate and the rectangular
reverse Hölder inequality. Put `s₂ = max(s,2)`, `r = s₂' ≤ 2` and
`σ = w^{1-r}`. The dual characteristic is
`[σ]_{A_r} = [w]_{A_{s₂}}^{r-1}`. Reverse Hölder gives an exponent
`q = 1 + (r-1)/(1+ε) ∈ (1,r)` with
`[σ]_{A_q} ≤ C_RH^{r-1} A^{r-1}`.

For `1 < p ≤ q`, compare the operators and use
`‖w⁻¹ F‖_{L^p(w dx)} = ‖F‖_{L^p(w^{1-p})}` to reduce to the
interpolation estimate in `Zygmund.Weights.SmallExponent`.
For `p ≥ q`, Hölder on each rectangle gives
`M_{G,μ} f ≤ [M_{G,μ}(|f|^{p/q})]^{q/p}`, and the bound at `q`
applies.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.Weighted

open Zygmund.RectangleGeometry

variable {m : ℕ} {d : Fin m → ℕ}

noncomputable section

/-! ## Changing the weight in the norms -/

/-- Lebesgue measure is absolutely continuous with respect to `w dx` when `w > 0`; thus
`μ`-measurable functions are Lebesgue measurable. -/
theorem volume_absolutelyContinuous_weightedMeasure {w : Point d → ℝ} (hw : IsWeight w) :
    volume ≪ weightedMeasure w :=
  withDensity_absolutelyContinuous' hw.2.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun x => by simp [hw.1 x])

/-- `‖w⁻¹ F‖_{L^p(w dx)} = ‖F‖_{L^p(w^{1-p} dx)}` for `F ≥ 0`. -/
theorem eLpNorm_inv_mul_eq {w : Point d → ℝ} (hw : IsWeight w) {F : Point d → ℝ≥0∞}
    (hF : AEMeasurable F volume) {p : ℝ} (hp : 0 < p) :
    eLpNorm (fun x => (ENNReal.ofReal (w x))⁻¹ * F x) (ENNReal.ofReal p) (weightedMeasure w) =
      eLpNorm F (ENNReal.ofReal p) (weightedMeasure fun x => w x ^ (1 - p)) := by
  have hwm : AEMeasurable w volume := hw.2.aestronglyMeasurable.aemeasurable
  have hm : AEMeasurable (fun x => (ENNReal.ofReal (w x))⁻¹ * F x) volume :=
    hwm.ennreal_ofReal.inv.mul hF
  rw [eLpNorm_weightedMeasure_ennreal hwm hm hp, eLpNorm_weightedMeasure_ennreal (hwm.pow_const _) hF hp]
  congr 1
  refine lintegral_congr fun x => ?_
  have h0 : ENNReal.ofReal (w x) ≠ 0 := by simp [hw.1 x]
  have ht : ENNReal.ofReal (w x) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.inv_rpow,
    ← ENNReal.ofReal_rpow_of_pos (hw.1 x), ENNReal.rpow_sub _ _ h0 ht, ENNReal.rpow_one,
    div_eq_mul_inv]
  ring

/-- `‖w f‖_{L^p(w^{1-p} dx)} = ‖f‖_{L^p(w dx)}`. -/
theorem eLpNorm_weight_mul_eq {w : Point d → ℝ} (hw : IsWeight w) {f : Point d → ℝ}
    (hf : AEMeasurable f volume) {p : ℝ} (hp : 0 < p) :
    eLpNorm (fun x => w x * f x) (ENNReal.ofReal p) (weightedMeasure fun x => w x ^ (1 - p)) =
      eLpNorm f (ENNReal.ofReal p) (weightedMeasure w) := by
  have hwm : AEMeasurable w volume := hw.2.aestronglyMeasurable.aemeasurable
  have hm : AEMeasurable (fun x => w x * f x) volume := hwm.mul hf
  rw [eLpNorm_weightedMeasure_real (hwm.pow_const _) hm hp, eLpNorm_weightedMeasure_real hwm hf hp]
  congr 1
  refine lintegral_congr fun x => ?_
  have h0 : ENNReal.ofReal (w x) ≠ 0 := by simp [hw.1 x]
  have ht : ENNReal.ofReal (w x) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [abs_mul, abs_of_pos (hw.1 x), ENNReal.ofReal_mul (hw.1 x).le,
    ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.ofReal_rpow_of_pos (hw.1 x),
    mul_comm (ENNReal.ofReal (w x) ^ p), mul_assoc, ← ENNReal.rpow_add _ _ h0 ht,
    show p + (1 - p) = (1 : ℝ) by ring, ENNReal.rpow_one]

/-- A norm inequality persists for larger constants. -/
theorem MaximalBound.mono_const {μ : Measure (Point d)} {G : Set (Rectangle d)} {p B B' : ℝ}
    (h : MaximalBound μ G p B) (hB : B ≤ B') : MaximalBound μ G p B' :=
  fun f hf => (h f hf).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hB) le_rfl)

/-! ## The range `1 < p ≤ q` -/

/-- **The range `1 < p ≤ q`.** If `M_{G,μ}` satisfies the same-family comparison
`‖M_{G,μ} f‖_{L^p(μ)} ≤ C ‖w⁻¹ M_G(w f)‖_{L^p(μ)}` at `p` and `M_G` satisfies
the estimate after interpolation, `‖M_G g‖_{L^p(w^{1-p})} ≤ K ‖g‖_{L^p(w^{1-p})}`, then
`‖M_{G,μ} f‖_{L^p(μ)} ≤ max(C, 0) K ‖f‖_{L^p(μ)}`: apply both with `g = w f`. -/
theorem maximalBound_of_comparison_of_interpolated {w : Point d → ℝ} (hw : IsWeight w)
    {G : Set (Rectangle d)} (hG : G.Countable) {p C K : ℝ} (hp : 1 < p)
    (hcmp : ∀ f : Point d → ℝ, AEMeasurable f (weightedMeasure w) →
      eLpNorm (measureMaximal (weightedMeasure w) G f) (ENNReal.ofReal p) (weightedMeasure w) ≤
        ENNReal.ofReal C *
          eLpNorm (fun x => (ENNReal.ofReal (w x))⁻¹ * maximal G (fun y => w y * f y) x)
            (ENNReal.ofReal p) (weightedMeasure w))
    (hint : ∀ g : Point d → ℝ, AEMeasurable g volume →
      eLpNorm (maximal G g) (ENNReal.ofReal p) (weightedMeasure fun x => w x ^ (1 - p)) ≤
        ENNReal.ofReal K * eLpNorm g (ENNReal.ofReal p) (weightedMeasure fun x => w x ^ (1 - p))) :
    MaximalBound (weightedMeasure w) G p (max C 0 * K) := by
  intro f hf
  have hp0 : 0 < p := by linarith
  have hfv : AEMeasurable f volume := hf.mono_ac (volume_absolutelyContinuous_weightedMeasure hw)
  have hwf : AEMeasurable (fun y => w y * f y) volume :=
    hw.2.aestronglyMeasurable.aemeasurable.mul hfv
  calc eLpNorm (measureMaximal (weightedMeasure w) G f) (ENNReal.ofReal p) (weightedMeasure w)
      ≤ ENNReal.ofReal C *
          eLpNorm (fun x => (ENNReal.ofReal (w x))⁻¹ * maximal G (fun y => w y * f y) x)
            (ENNReal.ofReal p) (weightedMeasure w) := hcmp f hf
    _ = ENNReal.ofReal C * eLpNorm (maximal G fun y => w y * f y) (ENNReal.ofReal p)
          (weightedMeasure fun x => w x ^ (1 - p)) := by
        rw [eLpNorm_inv_mul_eq hw (measurable_maximal hG _).aemeasurable hp0]
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal K * eLpNorm (fun y => w y * f y) (ENNReal.ofReal p)
          (weightedMeasure fun x => w x ^ (1 - p))) :=
        mul_le_mul' le_rfl (hint _ hwf)
    _ = ENNReal.ofReal C * (ENNReal.ofReal K * eLpNorm f (ENNReal.ofReal p) (weightedMeasure w)) := by
        rw [eLpNorm_weight_mul_eq hw hfv hp0]
    _ ≤ ENNReal.ofReal (max C 0 * K) * eLpNorm f (ENNReal.ofReal p) (weightedMeasure w) := by
        rw [ENNReal.ofReal_mul (le_max_right _ _), mul_assoc]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl

/-! ## The range `p ≥ q`: power substitution -/

/-- Hölder's inequality on each rectangle: for `0 < q ≤ p`,
`M_{G,μ} f ≤ [M_{G,μ}(|f|^{p/q})]^{q/p}`. -/
theorem measureMaximal_le_rpow (μ : Measure (Point d)) (G : Set (Rectangle d))
    {f : Point d → ℝ} (hf : AEMeasurable f μ) {p q : ℝ} (hq : 0 < q) (hqp : q ≤ p)
    (x : Point d) :
    measureMaximal μ G f x ≤ measureMaximal μ G (fun y => |f y| ^ (p / q)) x ^ (q / p) := by
  have hp : 0 < p := by linarith
  have ha : 1 ≤ p / q := (one_le_div hq).2 hqp
  have hpow : ∀ y, ENNReal.ofReal |f y| ^ (p / q) = ENNReal.ofReal |(|f y| ^ (p / q))| :=
    fun y => by
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (div_pos hp hq).le]
  refine iSup₂_le fun R hR => iSup_le fun hx => ?_
  calc measureAverage μ R (fun y => ENNReal.ofReal |f y|)
      ≤ (measureAverage μ R fun y => ENNReal.ofReal |f y| ^ (p / q)) ^ (1 / (p / q)) :=
        setAverage_le_setAverage_rpow (aemeasurable_ofReal_abs hf) ha
    _ = (measureAverage μ R fun y => ENNReal.ofReal |(|f y| ^ (p / q))|) ^ (q / p) := by
        simp only [hpow, one_div_div]
    _ ≤ measureMaximal μ G (fun y => |f y| ^ (p / q)) x ^ (q / p) :=
        ENNReal.rpow_le_rpow (measureAverage_le_measureMaximal hR hx _) (div_pos hq hp).le

/-- **Power substitution.** For `0 < q ≤ p`, a bound
`‖M_{G,μ} f‖_{L^q(μ)} ≤ K ‖f‖_{L^q(μ)}` gives
`‖M_{G,μ} f‖_{L^p(μ)} ≤ K^{q/p} ‖f‖_{L^p(μ)} ≤ max(K, 1) ‖f‖_{L^p(μ)}`. -/
theorem maximalBound_of_le_exponent {μ : Measure (Point d)} {G : Set (Rectangle d)}
    (hG : G.Countable) {p q K : ℝ} (hq : 0 < q) (hqp : q ≤ p) (hK : MaximalBound μ G q K) :
    MaximalBound μ G p (max K 1) := by
  intro f hf
  have hp : 0 < p := by linarith
  have hp0 : p ≠ 0 := hp.ne'
  have hq0 : q ≠ 0 := hq.ne'
  have hqp0 : 0 < q / p := div_pos hq hp
  have hh : AEMeasurable (fun y => |f y| ^ (p / q)) μ :=
    (continuous_abs.measurable.comp_aemeasurable hf).pow_const _
  -- `‖|f|^{p/q}‖_{L^q(μ)}^q = ‖f‖_{L^p(μ)}^p`.
  have hI : ∀ y, ENNReal.ofReal |(|f y| ^ (p / q))| ^ q = ENNReal.ofReal |f y| ^ p := fun y => by
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hq.le,
      ← Real.rpow_mul (abs_nonneg _), div_mul_cancel₀ p hq.ne',
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  have h := hK _ hh
  rw [eLpNorm_ofReal_eq_lintegral_rpow_eNorm
      (measurable_measureMaximal μ hG _).aestronglyMeasurable hq,
    eLpNorm_ofReal_eq_lintegral_rpow_eNorm hh.aestronglyMeasurable hq] at h
  simp only [eNorm_eq_self, Real.eNorm_eq_ofReal_abs, hI] at h
  rw [eLpNorm_ofReal_eq_lintegral_rpow_eNorm
      (measurable_measureMaximal μ hG _).aestronglyMeasurable hp,
    eLpNorm_ofReal_eq_lintegral_rpow_eNorm hf.aestronglyMeasurable hp]
  simp only [eNorm_eq_self, Real.eNorm_eq_ofReal_abs]
  calc (∫⁻ x, measureMaximal μ G f x ^ p ∂μ) ^ (1 / p)
      ≤ (∫⁻ x, measureMaximal μ G (fun y => |f y| ^ (p / q)) x ^ q ∂μ) ^ (1 / p) := by
        refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) (one_div_pos.2 hp).le
        calc measureMaximal μ G f x ^ p
            ≤ (measureMaximal μ G (fun y => |f y| ^ (p / q)) x ^ (q / p)) ^ p :=
              ENNReal.rpow_le_rpow (measureMaximal_le_rpow μ G hf hq hqp x) hp.le
          _ = measureMaximal μ G (fun y => |f y| ^ (p / q)) x ^ q := by
              rw [← ENNReal.rpow_mul, div_mul_cancel₀ q hp.ne']
    _ = ((∫⁻ x, measureMaximal μ G (fun y => |f y| ^ (p / q)) x ^ q ∂μ) ^ (1 / q)) ^
          (q / p) := by
        rw [← ENNReal.rpow_mul]
        congr 1
        field_simp
    _ ≤ (ENNReal.ofReal K * (∫⁻ y, ENNReal.ofReal |f y| ^ p ∂μ) ^ (1 / q)) ^ (q / p) :=
        ENNReal.rpow_le_rpow h hqp0.le
    _ = ENNReal.ofReal K ^ (q / p) * (∫⁻ y, ENNReal.ofReal |f y| ^ p ∂μ) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hqp0.le, ← ENNReal.rpow_mul]
        congr 2
        field_simp
    _ ≤ ENNReal.ofReal (max K 1) * (∫⁻ y, ENNReal.ofReal |f y| ^ p ∂μ) ^ (1 / p) := by
        refine mul_le_mul' ?_ le_rfl
        calc ENNReal.ofReal K ^ (q / p) ≤ ENNReal.ofReal (max K 1) ^ (q / p) :=
              ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (le_max_left _ _)) hqp0.le
          _ ≤ ENNReal.ofReal (max K 1) ^ (1 : ℝ) :=
              ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.2 (le_max_right _ _))
                ((div_le_one hp).2 hqp)
          _ = ENNReal.ofReal (max K 1) := ENNReal.rpow_one _

/-! ## The change of measure -/

/-- **Change of measure** from comparison of weighted and Lebesgue maximal operators
on the same family, the weighted strong maximal estimate and the
reverse Hölder inequality. For `s > 1`, `A`, `C₀` and `k ≥ 0` the constant is
`C = max(1, max(C_cmp, 0) K (q')^k)` with
`K = max(C₀, 0) ((r-1)/(r-q))^k + max(C_SM, 0)`, where `r = s₂/(s₂-1)` for
`s₂ = max(s, 2)`, `q = 1 + (r-1)/(1+ε)`, `ε` is the reverse Hölder exponent at `(s₂, A)`,
`C_cmp` the comparison constant at `(s, A)` and `C_SM` the strong maximal constant at
exponent `q` for the bound `C_RH^{r-1} A^{r-1}` on `[w^{1-r}]_{A_q}`. -/
theorem weightedMaximalTransfer_of_comparison {m : ℕ} (d : Fin m → ℕ)
    (hcmp : WeightedMaximalComparison d) (hSM : WeightedFullGridBoundAtWeightExponent d)
    (hRH : RectangularReverseHolderPrinciple d) : WeightedMaximalTransfer d := by
  intro hd s hs A C₀ k hk
  /- The weight data: `s₂ = max(s, 2)`, `r = s₂' ∈ (1, 2]`, and `q ∈ (1, r)` from the
  reverse Hölder inequality at `(s₂, A)`. -/
  set s₂ := max s 2
  have hs₂2 : 2 ≤ s₂ := le_max_right _ _
  have hss₂ : s ≤ s₂ := le_max_left _ _
  have hs₂ : 1 < s₂ := by linarith
  have hs₂1 : s₂ - 1 ≠ 0 := by linarith
  set r := s₂ / (s₂ - 1) with hrdef
  have hr1 : 1 < r := (one_lt_div (by linarith)).2 (by linarith)
  have hr2 : r ≤ 2 := by
    rw [hrdef, div_le_iff₀ (by linarith)]
    linarith
  obtain ⟨ε, CRH, hε, hRHw⟩ := hRH hd s₂ hs₂ A
  set q := 1 + (r - 1) / (1 + ε)
  have hq1 : 1 < q := by
    have : 0 < (r - 1) / (1 + ε) := div_pos (by linarith) (by linarith)
    linarith
  have hqr : q < r := by
    have : (r - 1) / (1 + ε) < r - 1 := div_lt_self (by linarith) (by linarith)
    linarith
  set A' := (ENNReal.ofReal CRH ^ (r - 1) * ENNReal.ofReal A ^ (r - 1)).toReal with hA'def
  obtain ⟨CSM, hCSM⟩ := hSM hd q hq1 A'
  obtain ⟨Ccmp, hCcmp⟩ := hcmp hd s hs A
  set K := max C₀ 0 * ((r - 1) / (r - q)) ^ k + max CSM 0
  have hK : 0 ≤ K := add_nonneg (mul_nonneg (le_max_right _ _)
    (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _)) (le_max_right _ _)
  refine ⟨max 1 (max Ccmp 0 * K * (q / (q - 1)) ^ k), ?_⟩
  intro D G hGD hM w hw hA p hp
  have hG : G.Countable := (gridRectangles_countable D).mono hGD
  have hwm : AEMeasurable w volume := hw.2.aestronglyMeasurable.aemeasurable
  have hw0 : ∀ x, 0 ≤ w x := fun x => (hw.1 x).le
  -- `[w]_{A_{s₂}} ≤ [w]_{A_s} ≤ A`.
  have hA₂ : rectangularCharacteristic s₂ w ≤ ENNReal.ofReal A :=
    (rectangularCharacteristic_anti hw0 hwm hs hss₂).trans hA
  -- The dual weight `σ = w^{1-r} = w^{-1/(s₂-1)}` is a weight.
  have hσfun : (fun x => w x ^ (1 - r)) = fun x => w x ^ (-(s₂ - 1)⁻¹) := by
    funext x
    congr 1
    rw [hrdef]
    first
      | (field_simp; done)
      | (field_simp; ring)
  have hσ : IsWeight (fun x => w x ^ (1 - r)) := by
    rw [hσfun]
    exact ⟨fun x => Real.rpow_pos_of_pos (hw.1 x) _,
      locallyIntegrable_dual hw hs₂ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hA₂)⟩
  -- Openness: `[σ]_{A_q} ≤ C_RH^{r-1} [σ]_{A_r} = C_RH^{r-1} [w]_{A_{s₂}}^{r-1} ≤ A'`.
  have hσA : rectangularCharacteristic q (fun x => w x ^ (1 - r)) ≤ ENNReal.ofReal A' := by
    rw [hσfun, hA'def, ENNReal.ofReal_toReal (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top))]
    calc rectangularCharacteristic q (fun x => w x ^ (-(s₂ - 1)⁻¹))
        ≤ ENNReal.ofReal CRH ^ (r - 1) *
            rectangularCharacteristic r (fun x => w x ^ (-(s₂ - 1)⁻¹)) :=
          rectangularCharacteristic_dual_le_of_reverseHolder hw0 hs₂ hε (hRHw w hw hA₂)
      _ = ENNReal.ofReal CRH ^ (r - 1) * rectangularCharacteristic s₂ w ^ (r - 1) := by
          rw [hrdef, rectangularCharacteristic_dual hw0 hs₂]
      _ ≤ ENNReal.ofReal CRH ^ (r - 1) * ENNReal.ofReal A ^ (r - 1) :=
          mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hA₂ (by linarith))
  /- The weighted estimate for the fixed family:
  `‖M_G g‖_{L^q(σ)} ≤ ‖M_𝒟 g‖_{L^q(σ)} ≤ C_SM ‖g‖_{L^q(σ)}`. -/
  have hfix : ∀ g : Point d → ℝ, AEMeasurable g volume →
      eLpNorm (maximal G g) (ENNReal.ofReal q) (weightedMeasure fun x => w x ^ (1 - r)) ≤
        ENNReal.ofReal CSM *
          eLpNorm g (ENNReal.ofReal q) (weightedMeasure fun x => w x ^ (1 - r)) := by
    intro g hg
    refine le_trans ?_ (hCSM _ hσ hσA D g hg)
    have hσm : AEMeasurable (fun x => w x ^ (1 - r)) volume := hwm.pow_const _
    rw [eLpNorm_weightedMeasure_ennreal hσm (measurable_maximal hG g).aemeasurable
        (by linarith),
      eLpNorm_weightedMeasure_ennreal hσm
        (measurable_maximal (gridRectangles_countable D) g).aemeasurable (by linarith)]
    refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) (one_div_pos.2 (by linarith)).le
    exact mul_le_mul' (ENNReal.rpow_le_rpow (maximal_mono hGD g x) (by linarith)) le_rfl
  /- The range `1 < p ≤ q`: the comparison and the estimate after interpolation. -/
  have step1 : ∀ p : ℝ, 1 < p → p ≤ q →
      MaximalBound (weightedMeasure w) G p (max Ccmp 0 * (K * (p / (p - 1)) ^ k)) :=
    fun p hp hpq => maximalBound_of_comparison_of_interpolated hw hG hp
      (fun f hf => hCcmp w hw hA D G hGD p hp f hf)
      (fun g hg => eLpNorm_maximal_le_interpolation hw hG hq1 hqr hr2 hk hM hfix hp hpq hg)
  have hp' : 1 ≤ p / (p - 1) := (one_le_div (by linarith)).2 (by linarith)
  have hpk : 1 ≤ (p / (p - 1)) ^ k := Real.one_le_rpow hp' hk
  have hqk : 1 ≤ (q / (q - 1)) ^ k :=
    Real.one_le_rpow ((one_le_div (by linarith)).2 (by linarith)) hk
  have hCK : 0 ≤ max Ccmp 0 * K := mul_nonneg (le_max_right _ _) hK
  rcases le_or_gt p q with hpq | hqp
  · refine (step1 p hp hpq).mono_const ?_
    calc max Ccmp 0 * (K * (p / (p - 1)) ^ k) = max Ccmp 0 * K * (p / (p - 1)) ^ k := by ring
      _ ≤ max Ccmp 0 * K * (q / (q - 1)) ^ k * (p / (p - 1)) ^ k :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hCK hqk) (by linarith)
      _ ≤ max 1 (max Ccmp 0 * K * (q / (q - 1)) ^ k) * (p / (p - 1)) ^ k :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  · /- The range `p ≥ q`: power substitution and the estimate at the fixed exponent `q`. -/
    refine (maximalBound_of_le_exponent hG (by linarith) hqp.le (step1 q hq1 le_rfl)).mono_const ?_
    calc max (max Ccmp 0 * (K * (q / (q - 1)) ^ k)) 1
        = max 1 (max Ccmp 0 * K * (q / (q - 1)) ^ k) := by rw [max_comm, mul_assoc]
      _ ≤ max 1 (max Ccmp 0 * K * (q / (q - 1)) ^ k) * (p / (p - 1)) ^ k :=
          le_mul_of_one_le_right (zero_le_one.trans (le_max_left _ _)) hpk

end

end Zygmund.Weighted
