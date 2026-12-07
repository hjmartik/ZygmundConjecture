module

public import Zygmund.MaximalEstimates.Dyadic.Statements
public import Zygmund.Weights.RectangularWeights

/-!
# Maximal estimates and sparse overlap: selection, density comparison and change of measure

Proofs of the statements of maximal estimates and sparse overlap that concern a measure `dμ = ϱ dx` with a
rectangular `A_∞` density, before the weak incomparability enters:

* `selection`: the ordered Córdoba–Fefferman selection;
* `rectangularDensity`: the two rectangular weight density inequalities, the lower one
  from Hölder's inequality and the upper one from the reverse Hölder inequality;
* `weightedFullGridMaximal`: the weighted strong maximal estimate `M_𝒟 : L^s(μ) → L^s(μ)`;
* `weightedComparison`: comparison of weighted and Lebesgue maximal operators on the same family;
* `weightedTransfer`: the change of measure;
* `intrinsicFullGridL2`: the bound `‖M_{𝒟,μ} f‖_{L²(μ)} ≲_μ ‖f‖_{L²(μ)}`.

The weighted strong maximal estimate is proved by iterating the one-parameter weighted
bound over the coordinate blocks, using that slices of a rectangular `A_s` weight satisfy
the one-parameter `A_s` condition with the same bound. The reverse Hölder inequality for
rectangular `A_s` weights is proved by the same slicing. These are the standard facts
invoked in the proof of the comparison of weighted and Lebesgue maximal operators.

For `m ≥ 2` the intrinsic `L²` bound is proved at a single exponent. With
`s₂ = max(s, 2)` and `r = s₂' ≤ 2`, the comparison the comparison of weighted and Lebesgue maximal operators at the
exponent `r` and the weighted strong maximal estimate for the dual weight `ϱ^{1-r}` on
`L^r(ϱ^{1-r})`, both at the same exponent `r`, where
`[ϱ^{1-r}]_{A_r} = [ϱ]_{A_{s₂}}^{r-1}`, give `M_{𝒟,μ} : L^r(μ) → L^r(μ)`; Hölder's inequality
on each rectangle, `M_{𝒟,μ} f ≤ [M_{𝒟,μ}(|f|^{2/r})]^{r/2}`, then gives the bound on `L²(μ)`.
This argument uses neither the openness of the `A_p` classes, nor the interpolation of the
change of measure, nor the product of one-parameter dyadic maximal bounds.
This uses `m ≥ 2`, as the comparison does. With a single block, `M_{𝒟,μ}` is the dyadic
maximal function of the measure `μ` and the dyadic Doob inequality applies; with no blocks
the space is a point.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.Maximal

open Zygmund.RectangleGeometry Zygmund.Weighted

noncomputable section

/-- **Córdoba–Fefferman selection**, for `m = n + 1 ≥ 2`. The selection
passes to the inclusion-maximal members, orders them by nonincreasing last side length and
includes `I_j` exactly when `|A_j| ≤ |I_j'| / 2`. -/
theorem selection : Selection := fun _ hn d => cordobaFeffermanSelection hn d

/-! ## Rectangular weight density inequalities -/

/-- Clearing denominators in the lower density bound: if `(a / V)^s ≤ K (b / W)` with
`0 < V, W < ∞`, then `a^s W ≤ K b V^s`. -/
theorem rpow_mul_le_of_div_rpow_le {a V b W K : ℝ≥0∞} {s : ℝ} (hs : 0 ≤ s) (hV0 : V ≠ 0)
    (hVt : V ≠ ⊤) (hW0 : W ≠ 0) (hWt : W ≠ ⊤) (h : (a / V) ^ s ≤ K * (b / W)) :
    a ^ s * W ≤ K * b * V ^ s :=
  calc a ^ s * W = (a / V) ^ s * V ^ s * W := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hs, ENNReal.div_mul_cancel hV0 hVt]
    _ ≤ K * (b / W) * V ^ s * W := by gcongr
    _ = K * b * V ^ s * (W⁻¹ * W) := by rw [div_eq_mul_inv]; ring
    _ = K * b * V ^ s := by rw [ENNReal.inv_mul_cancel hW0 hWt, mul_one]

/-- Clearing denominators in the upper density bound: if `b / W ≤ c (a / V)^t` with
`0 < V, W < ∞` and `t ≥ 0`, then `b V^t ≤ c W a^t`. -/
theorem mul_rpow_le_of_div_le_rpow {a V b W c : ℝ≥0∞} {t : ℝ} (ht : 0 ≤ t) (hV0 : V ≠ 0)
    (hVt : V ≠ ⊤) (hW0 : W ≠ 0) (hWt : W ≠ ⊤) (h : b / W ≤ c * (a / V) ^ t) :
    b * V ^ t ≤ c * W * a ^ t :=
  calc b * V ^ t = b / W * W * V ^ t := by rw [ENNReal.div_mul_cancel hW0 hWt]
    _ ≤ c * (a / V) ^ t * W * V ^ t := by gcongr
    _ = c * W * ((a / V) * V) ^ t := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ ht]; ring
    _ = c * W * a ^ t := by rw [ENNReal.div_mul_cancel hV0 hVt]

/-- **Rectangular weight density inequalities**: for `ϱ ∈ A_s`,
`[ϱ]_{A_s}⁻¹ (|E|/|R|)^s ≤ μ(E)/μ(R) ≲_μ (|E|/|R|)^δ` for every product of cubes `R` and
measurable `E ⊂ R`. The first inequality is Hölder's inequality
`|E| = ∫_E ϱ^{1/s} ϱ^{-1/s} ≤ μ(E)^{1/s} (∫_R ϱ^{-1/(s-1)})^{1/s'}`. The second, with
`δ = ε/(1+ε)`, is Hölder's inequality `μ(E) ≤ (∫_R ϱ^{1+ε})^{1/(1+ε)} |E|^{δ}` combined with
the reverse Hölder inequality `⟨ϱ^{1+ε}⟩_R^{1/(1+ε)} ≲ ⟨ϱ⟩_R`. -/
theorem rectangularDensity : RectangularDensity := by
  intro m d hd s hs A
  obtain ⟨ε, CRH, hε, hRH⟩ := rectangularReverseHolderPrinciple d hd s hs A
  refine ⟨CRH, ε / (1 + ε), div_pos hε (by linarith), ?_⟩
  intro w hw hA R hR E hER hE
  have hV0 := volume_rectangle_ne_zero R
  have hVt := volume_rectangle_ne_top R
  have hW0 := weightedMeasure_rectangle_ne_zero hw R
  have hWt := weightedMeasure_rectangle_ne_top hw.2 R
  refine ⟨?_, ?_⟩
  · exact rpow_mul_le_of_div_rpow_le (by linarith) hV0 hVt hW0 hWt
      (volume_div_rpow_le_rectangularCharacteristic_mul hw hs hR hE hER)
  · exact mul_rpow_le_of_div_le_rpow (div_nonneg hε.le (by linarith)) hV0 hVt hW0 hWt
      (weightedMeasure_div_le_of_reverseHolder hw hε (hRH w hw hA R hR) hE hER)

/-! ## Maximal estimates for `dμ = ϱ dx` -/

/-- **Weighted strong maximal estimate**: for `ϱ ∈ A_s`, the Lebesgue-average maximal
function over the whole grid is bounded on `L^s(μ)`, uniformly in the grids. -/
theorem weightedFullGridMaximal : WeightedFullGridMaximal :=
  fun _ d => weightedFullGridBoundAtWeightExponent d

/-- **Same-family comparison** (the comparison of weighted and Lebesgue maximal operators):
`‖M_{G,μ} f‖_{L^p(μ)} ≲_μ ‖ϱ⁻¹ M_G(ϱ f)‖_{L^p(μ)}`. The proof bounds the distribution
function of `M_{G,μ} f` through the ordered selection, the density comparison and the
weighted strong maximal estimate, removes the sets where `ϱ > K ⟨ϱ⟩_R`, integrates in the
level and passes from finite to arbitrary families by monotone convergence. -/
theorem weightedComparison : WeightedComparison :=
  fun _ hm d => weightedMaximalComparison hm d

/-- **Change of measure**: the assumed Lebesgue bound
`‖M_G f‖_p ≤ C₀ (p')^k ‖f‖_p`, `1 < p ≤ 2`, gives
`‖M_{G,μ} f‖_{L^p(μ)} ≲_{μ,C₀,k} (p')^k ‖f‖_{L^p(μ)}` for `1 < p < ∞`. For `1 < p ≤ q` the
comparison reduces the bound to `L^p(ϱ^{1-p})`, which is obtained by interpolating the
assumed bound with the weighted strong maximal estimate on `L^q(ϱ^{1-r})`; the range
`p ≥ q` follows by Hölder's inequality on each rectangle. -/
theorem weightedTransfer : WeightedTransfer :=
  fun _ hm d => weightedMaximalTransfer hm d

/-- **The intrinsic full-grid `L²` bound for `m ≥ 2`**: for `ϱ ∈ A_s`,
`‖M_{𝒟,μ} f‖_{L²(μ)} ≲_μ ‖f‖_{L²(μ)}`, uniformly in the grids. With `s₂ = max(s, 2)` and
`r = s₂/(s₂-1) ∈ (1, 2]`, the comparison of weighted and Lebesgue maximal operators at the exponent
`r` and the weighted strong maximal estimate for the dual weight `σ = ϱ^{1-r}`, which has
`[σ]_{A_r} = [ϱ]_{A_{s₂}}^{r-1} ≤ [ϱ]_{A_s}^{r-1}`, give the bound on `L^r(μ)`. Hölder's
inequality on each rectangle passes from `r` to `2`. -/
theorem intrinsicFullGridL2_of_two_le {m : ℕ} (hm : 2 ≤ m) (d : Fin m → ℕ)
    (hd : ∀ i, 0 < d i) (s : ℝ) (hs : 1 < s) (A : ℝ) : ∃ C : ℝ,
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ D : ∀ i, CubeGrid (d i), MaximalBound (weightedMeasure w) (gridRectangles D) 2 C := by
  -- The exponents: `s₂ = max(s, 2)` and `r = s₂' ∈ (1, 2]`.
  set s₂ := max s 2
  have hs₂2 : 2 ≤ s₂ := le_max_right _ _
  have hss₂ : s ≤ s₂ := le_max_left _ _
  have hs₂ : 1 < s₂ := by linarith
  set r := s₂ / (s₂ - 1) with hrdef
  have hr1 : 1 < r := (one_lt_div (by linarith)).2 (by linarith)
  have hr2 : r ≤ 2 := by
    rw [hrdef, div_le_iff₀ (by linarith)]
    linarith
  -- The constants, chosen before the weight and the grids.
  set A' := (ENNReal.ofReal A ^ (r - 1)).toReal with hA'def
  obtain ⟨CSM, hCSM⟩ := weightedFullGridBoundAtWeightExponent d hd r hr1 A'
  obtain ⟨Ccmp, hCcmp⟩ := weightedMaximalComparison hm d hd s hs A
  refine ⟨max (max Ccmp 0 * CSM) 1, fun w hw hA D => ?_⟩
  have hG : (gridRectangles D).Countable := gridRectangles_countable D
  have hwm : AEMeasurable w volume := hw.2.aestronglyMeasurable.aemeasurable
  have hw0 : ∀ x, 0 ≤ w x := fun x => (hw.1 x).le
  have hA₂ : rectangularCharacteristic s₂ w ≤ ENNReal.ofReal A :=
    (rectangularCharacteristic_anti hw0 hwm hs hss₂).trans hA
  -- The dual weight `σ = ϱ^{1-r} = ϱ^{-1/(s₂-1)}`.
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
  -- `[σ]_{A_r} = [ϱ]_{A_{s₂}}^{r-1} ≤ A^{r-1}`.
  have hσA : rectangularCharacteristic r (fun x => w x ^ (1 - r)) ≤ ENNReal.ofReal A' := by
    rw [hσfun, hA'def, ENNReal.ofReal_toReal
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top), hrdef,
      rectangularCharacteristic_dual hw0 hs₂]
    exact ENNReal.rpow_le_rpow hA₂ (by rw [← hrdef]; linarith)
  -- The bound on `L^r(μ)`: the comparison and the strong maximal estimate on `L^r(σ)`.
  have hr : MaximalBound (weightedMeasure w) (gridRectangles D) r (max Ccmp 0 * CSM) :=
    maximalBound_of_comparison_of_interpolated hw hG hr1
      (fun f hf => hCcmp w hw hA D (gridRectangles D) subset_rfl r hr1 f hf)
      (fun g hg => hCSM _ hσ hσA D g hg)
  -- Hölder's inequality on each rectangle passes from `r` to `2`.
  exact maximalBound_of_le_exponent hG (by linarith) hr2 hr

/-! ### Fewer than two parameters -/

/-- With no coordinate blocks the space is a single point and `M_{𝒟,μ} f ≤ |f|`. -/
theorem intrinsicMaximal_zero (d : Fin 0 → ℕ) (w : Point d → ℝ)
    (D : ∀ i, CubeGrid (d i)) :
    MaximalBound (weightedMeasure w) (gridRectangles D) 2 1 := by
  have : IsEmpty (Fin (∑ i : Fin 0, d i)) := by
    rw [Fin.sum_univ_zero]
    infer_instance
  have : Unique (Point d) := Pi.uniqueOfIsEmpty _
  intro f _hf
  rw [ENNReal.ofReal_one, one_mul]
  refine eLpNorm_mono_eNorm
    (measurable_measureMaximal _ (gridRectangles_countable D) f).aestronglyMeasurable
    fun z => ?_
  rw [eNorm_eq_self, Real.eNorm_eq_ofReal_abs]
  refine iSup₂_le fun R _ => iSup_le fun _ => ?_
  unfold measureAverage
  rw [lintegral_unique, Measure.restrict_apply_univ]
  refine ENNReal.div_le_of_le_mul (le_of_eq ?_)
  congr 4
  exact Subsingleton.elim _ _

/-- **The one-parameter intrinsic bound.** With a single coordinate block,
`‖M_{𝒟,μ} f‖_{L²(μ)} ≤ (2² · 2)^{1/2} ‖f‖_{L²(μ)}` for every positive locally integrable
density: the maximal function over the grid rectangles is the dyadic maximal function of
the measure `μ`, and the dyadic Doob inequality applies. -/
theorem intrinsicMaximal_one (d : Fin (0 + 1) → ℕ) (w : Point d → ℝ) (hw : IsWeight w)
    (D : ∀ i, CubeGrid (d i)) :
    MaximalBound (weightedMeasure w) (gridRectangles D) 2
      (((2 : ℝ) ^ (2 : ℝ) * 2 / (2 - 1)) ^ (1 / 2 : ℝ)) := by
  have : IsEmpty (Fin (∑ i : Fin 0, d i.castSucc)) := by
    rw [Fin.sum_univ_zero]
    infer_instance
  have : Unique (Point (fun i : Fin 0 => d i.castSucc)) := Pi.uniqueOfIsEmpty _
  obtain ⟨w', hw'm, hw'0, hw'e⟩ := hw.exists_measurable_pos_ae_eq
  rw [← weightedMeasure_congr_ae hw'e]
  intro f hf
  rw [measureMaximal_congr_ae _ hf.ae_eq_mk, eLpNorm_congr_ae hf.ae_eq_mk]
  set g := hf.mk f
  have hg : Measurable g := hf.measurable_mk
  set μ := weightedMeasure w'
  set W : Point d → ℝ≥0∞ := fun z => ENNReal.ofReal (w' z) with hWdef
  have hW : Measurable W := hw'm.ennreal_ofReal
  set G : Point d → ℝ≥0∞ := fun z => ENNReal.ofReal |g z| with hGdef
  have hG : Measurable G := (continuous_abs.measurable.comp hg).ennreal_ofReal
  set M := measureMaximal μ (gridRectangles D) g
  have hM : Measurable M := measurable_measureMaximal μ (gridRectangles_countable D) g
  set y₀ : Point (fun i : Fin 0 => d i.castSucc) := default
  have hY : volume (Set.univ : Set (Point (fun i : Fin 0 => d i.castSucc))) = 1 := by
    rw [MeasureTheory.volume_pi, Measure.pi_univ]
    exact Fintype.prod_empty _
  have happ : Measurable fun t : Fin (d (Fin.last 0)) → ℝ => appendLastPoint y₀ t :=
    measurable_appendLastPoint.comp (measurable_const.prodMk measurable_id)
  -- Integrals against `μ` are integrals over the last block at the single point `y₀`.
  have hint : ∀ F : Point d → ℝ≥0∞, Measurable F →
      ∫⁻ z, F z ∂μ = ∫⁻ t, W (appendLastPoint y₀ t) * F (appendLastPoint y₀ t) := by
    intro F hF
    calc ∫⁻ z, F z ∂μ = ∫⁻ z, F z * W z := lintegral_weightedMeasure hw'm.aemeasurable F
      _ = ∫⁻ x, ∫⁻ t, F (appendLastPoint x t) * W (appendLastPoint x t) :=
          lintegral_eq_lintegral_lintegral_appendLastPoint (hF.mul hW)
      _ = ∫⁻ t, F (appendLastPoint y₀ t) * W (appendLastPoint y₀ t) := by
          rw [lintegral_unique, hY, mul_one]
          rfl
      _ = _ := lintegral_congr fun t => mul_comm _ _
  set ν := volume.withDensity fun t => W (appendLastPoint y₀ t)
  have hν : ∀ H : (Fin (d (Fin.last 0)) → ℝ) → ℝ≥0∞, Measurable H →
      ∫⁻ t, H t ∂ν = ∫⁻ t, W (appendLastPoint y₀ t) * H t := fun H hH =>
    lintegral_withDensity_eq_lintegral_mul _ (hW.comp happ) hH
  -- Every average over a grid rectangle is an average over its last factor for `ν`.
  have hmem : ∀ (R : Rectangle d) (t : Fin (d (Fin.last 0)) → ℝ),
      appendLastPoint y₀ t ∈ rectangle R ↔ t ∈ (R (Fin.last 0) : Set _) := by
    intro R t
    rw [appendLastPoint_mem_rectangle_iff]
    exact ⟨fun h => h.2, fun h => ⟨mem_rectangle_iff.2 fun i => i.elim0, h⟩⟩
  have havg : ∀ R : Rectangle d, measureAverage μ R G =
      Weighted.cubeAverage ν (R (Fin.last 0)) (fun t => G (appendLastPoint y₀ t)) := by
    intro R
    unfold measureAverage Weighted.cubeAverage
    have hR := measurableSet_rectangle R
    have hRl : MeasurableSet (R (Fin.last 0) : Set (Fin (d (Fin.last 0)) → ℝ)) :=
      measurableSet_box _
    have h1 : ∫⁻ z in rectangle R, G z ∂μ =
        ∫⁻ t in (R (Fin.last 0) : Set _), G (appendLastPoint y₀ t) ∂ν := by
      rw [← lintegral_indicator hR, hint _ (hG.indicator hR), ← lintegral_indicator hRl,
        hν ((R (Fin.last 0) : Set (Fin (d (Fin.last 0)) → ℝ)).indicator
          fun t => G (appendLastPoint y₀ t)) ((hG.comp happ).indicator hRl)]
      refine lintegral_congr fun t => ?_
      by_cases ht : t ∈ (R (Fin.last 0) : Set (Fin (d (Fin.last 0)) → ℝ))
      · rw [Set.indicator_of_mem ((hmem R t).2 ht), Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem (fun h => ht ((hmem R t).1 h)),
          Set.indicator_of_notMem ht]
    have h2 : μ (rectangle R) = ν (R (Fin.last 0) : Set _) := by
      rw [← lintegral_indicator_one hR, ← lintegral_indicator_one hRl,
        hint ((rectangle R).indicator 1) (measurable_one.indicator hR),
        hν ((R (Fin.last 0) : Set (Fin (d (Fin.last 0)) → ℝ)).indicator 1)
          (measurable_one.indicator hRl)]
      refine lintegral_congr fun t => ?_
      by_cases ht : t ∈ (R (Fin.last 0) : Set (Fin (d (Fin.last 0)) → ℝ))
      · rw [Set.indicator_of_mem ((hmem R t).2 ht), Set.indicator_of_mem ht]
        rfl
      · rw [Set.indicator_of_notMem (fun h => ht ((hmem R t).1 h)),
          Set.indicator_of_notMem ht]
    rw [h1, h2]
  -- The maximal function is dominated by the dyadic maximal function of `ν`.
  have hcomp : ∀ t, M (appendLastPoint y₀ t) ≤
      cubeMaximal ν (D (Fin.last 0)) (fun t => G (appendLastPoint y₀ t)) t := by
    intro t
    refine iSup₂_le fun R hR => iSup_le fun hx => ?_
    obtain ⟨k, hk⟩ := hR (Fin.last 0)
    rw [havg R]
    exact cubeAverage_le_cubeMaximal hk ((hmem R t).1 hx) _
  -- The dyadic Doob inequality for `ν` at the exponent `2`.
  have hkey : ∫⁻ z, M z ^ (2 : ℝ) ∂μ ≤
      ENNReal.ofReal ((2 : ℝ) ^ (2 : ℝ) * 2 / (2 - 1)) * ∫⁻ z, G z ^ (2 : ℝ) ∂μ := by
    have hGa : Measurable fun t => G (appendLastPoint y₀ t) := hG.comp happ
    rw [hint _ (hM.pow_const _), hint _ (hG.pow_const _)]
    calc ∫⁻ t, W (appendLastPoint y₀ t) * M (appendLastPoint y₀ t) ^ (2 : ℝ)
        ≤ ∫⁻ t, W (appendLastPoint y₀ t) *
            cubeMaximal ν (D (Fin.last 0)) (fun t => G (appendLastPoint y₀ t)) t ^ (2 : ℝ) :=
          lintegral_mono fun t => mul_le_mul' le_rfl
            (ENNReal.rpow_le_rpow (hcomp t) (by norm_num))
      _ = ∫⁻ t, cubeMaximal ν (D (Fin.last 0)) (fun t => G (appendLastPoint y₀ t)) t ^ (2 : ℝ)
            ∂ν := (hν _ ((measurable_cubeMaximal ν _ _).pow_const _)).symm
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 : ℝ) * 2 / (2 - 1)) *
            ∫⁻ t, G (appendLastPoint y₀ t) ^ (2 : ℝ) ∂ν :=
          lintegral_cubeMaximal_rpow_le ν (D (Fin.last 0)) hGa (by norm_num)
      _ = _ := by rw [hν _ (hGa.pow_const _)]
  rw [eLpNorm_ofReal_eq_lintegral_rpow_eNorm hM.aestronglyMeasurable (by norm_num : (0 : ℝ) < 2),
    eLpNorm_ofReal_eq_lintegral_rpow_eNorm hg.aestronglyMeasurable (by norm_num : (0 : ℝ) < 2)]
  simp only [eNorm_eq_self, Real.eNorm_eq_ofReal_abs]
  rw [← ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num),
    ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact ENNReal.rpow_le_rpow hkey (by norm_num)

/-- **The intrinsic full-grid `L²` bound**: for `ϱ ∈ A_s`,
`‖M_{𝒟,μ} f‖_{L²(μ)} ≲_μ ‖f‖_{L²(μ)}`, uniformly in the grids. For `m ≥ 2` this is
`intrinsicFullGridL2_of_two_le` (comparison at `r = max(s,2)'`, the weighted strong maximal
estimate for `ϱ^{1-r}` on `L^r(ϱ^{1-r})`, and Hölder's inequality from `r` to `2`); with one
block it is the dyadic Doob inequality for `μ`, and with no blocks the space is a point. -/
theorem intrinsicFullGridL2 : IntrinsicFullGridL2 := by
  intro m d hd s hs A
  rcases le_or_gt 2 m with hm | hm
  · exact intrinsicFullGridL2_of_two_le hm d hd s hs A
  · obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · exact ⟨1, fun w _ _ D => intrinsicMaximal_zero d w D⟩
    · exact ⟨_, fun w hw _ D => intrinsicMaximal_one d w hw D⟩

end

end Zygmund.DyadicFamilies.Maximal
