module

public import Zygmund.Weights.StrongMaximalInduction
public import Mathlib.MeasureTheory.Integral.Layercake

/-!
# The reverse Hölder inequality for rectangular weights

The proof follows the argument of R. R. Coifman and C. Fefferman,
*Weighted norm inequalities for maximal functions and singular integrals*,
Studia Math. 51 (1974). See also J. García-Cuerva and J. L. Rubio de Francia,
*Weighted norm inequalities and related topics*, Chapter IV.

The result is `rectangularReverseHolderPrinciple`: for `s > 1` and `A` there are `ε > 0` and `C` such
that `⟨w^{1+ε}⟩_R^{1/(1+ε)} ≤ C ⟨w⟩_R` for every weight with `[w]_{A_s} ≤ A` and every product
of cubes `R`; explicitly `ε = β²/2^{N+2}` with `β = (2^{s-1} max(A, 1))⁻¹`,
`N = d₁ + ⋯ + d_m`, and `C = 2^m`. The proof has four steps.

* **Gehring's lemma in level-set form** (`lintegral_rpow_le_of_levelSet`). If `v ≥ 0` is
  integrable and `∫_{v > t} v ≤ K t μ{v > β t}` for all `t ≥ λ₀`, then
  `∫ v^{1+ε} ≤ 2 λ₀^ε ∫ v` as soon as `ε K β^{-(1+ε)}/(1+ε) ≤ 1/2`. The proof integrates the
  hypothesis against `t^{ε-1} dt` (layer-cake formula) for the truncations `min(v, N)`, absorbs
  the right-hand side and lets `N → ∞`.
* **One parameter** (`cubeAverage_rpow_le_of_gridAp`). In a cube `P` of a dyadic grid, the
  `A_p` condition on the grid cubes inside `P` shows that each such cube `Q` with `⟨v⟩_Q ≥ t`
  is at least half filled by `{v > β t}`; the Calderón–Zygmund decomposition of `P` at height
  `t ≥ ⟨v⟩_P` then gives the hypothesis of Gehring's lemma with `K = 2^{n+1}`, and
  `⟨v^{1+ε}⟩_P ≤ 2 ⟨v⟩_P^{1+ε}`.
* **Products of grid cubes** (`measureAverage_rpow_le_of_gridCharacteristic`). Induction over
  the coordinate blocks: almost every slice `w(·, t)` inherits the characteristic bound, and by
  Jensen's inequality the slice averages `t ↦ ⟨w(·, t)⟩_{R'}` satisfy the one-parameter `A_s`
  condition in the last block.
* **Arbitrary products of cubes** (`rectangularReverseHolderPrinciple`). A coordinatewise affine map
  carries the unit cubes of the standard dyadic grids (`standardGrid`) onto `R` and preserves
  averages over products of cubes (`measureAverage_comp_affineMap`).
-/

open MeasureTheory
open scoped ENNReal

public section

namespace Zygmund.Weighted

open Zygmund.RectangleGeometry

/-! ## Gehring's lemma in level-set form -/

section Gehring

variable {α : Type*} [MeasurableSpace α]

/-- **Layer-cake formula for powers.** For measurable `f ≥ 0` and `r > -1`,
`∫ f^{r+1}/(r+1) dμ = ∫_0^∞ μ{f > t} t^r dt`. -/
theorem lintegral_ofReal_rpow_div_eq (μ : Measure α) {f : α → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) {r : ℝ} (hr : -1 < r) :
    ∫⁻ x, ENNReal.ofReal (f x ^ (r + 1) / (r + 1)) ∂μ =
      ∫⁻ t in Set.Ioi 0, μ {a | t < f a} * ENNReal.ofReal (t ^ r) := by
  have h := lintegral_comp_eq_lintegral_meas_lt_mul μ
    (Filter.Eventually.of_forall fun x => by simpa using hf0 x) hf.aemeasurable
    (fun t _ => intervalIntegral.intervalIntegrable_rpow' hr)
    ((ae_restrict_iff' measurableSet_Ioi).2
      (Filter.Eventually.of_forall fun t ht => Real.rpow_nonneg (le_of_lt ht) r))
  have hint : ∀ x, ∫ t in (0 : ℝ)..f x, t ^ r = f x ^ (r + 1) / (r + 1) := fun x => by
    rw [integral_rpow (Or.inl hr), Real.zero_rpow (by linarith : r + 1 ≠ 0), sub_zero]
  simp only [hint] at h
  exact h

/-- The pointwise truncation estimate behind Gehring's lemma: for `0 < β ≤ 1`, `N ≥ 0` and
`v ≥ 0`, `min(v/β, N)^{1+ε} ≤ β^{-(1+ε)} v min(v, N)^ε`. -/
theorem min_div_rpow_le {v β N ε : ℝ} (hv : 0 ≤ v) (hβ : 0 < β) (hβ1 : β ≤ 1) (hN : 0 ≤ N)
    (hε : 0 < ε) :
    min (v / β) N ^ (ε + 1) ≤ v * min v N ^ ε / β ^ (1 + ε) := by
  have hm0 : 0 ≤ min v N := le_min hv hN
  have h1 : min (v / β) N ≤ min v N / β := by
    rw [le_div_iff₀ hβ]
    refine le_min ?_ ?_
    · calc min (v / β) N * β ≤ v / β * β := mul_le_mul_of_nonneg_right (min_le_left _ _) hβ.le
        _ = v := div_mul_cancel₀ v hβ.ne'
    · calc min (v / β) N * β ≤ N * β := mul_le_mul_of_nonneg_right (min_le_right _ _) hβ.le
        _ ≤ N * 1 := mul_le_mul_of_nonneg_left hβ1 hN
        _ = N := mul_one N
  have h0 : 0 ≤ min (v / β) N := le_min (div_nonneg hv hβ.le) hN
  calc min (v / β) N ^ (ε + 1) ≤ (min v N / β) ^ (ε + 1) :=
        Real.rpow_le_rpow h0 h1 (by linarith)
    _ = min v N ^ ε * min v N / β ^ (1 + ε) := by
        rw [Real.div_rpow hm0 hβ.le, Real.rpow_add' hm0 (by linarith), Real.rpow_one, add_comm ε 1]
    _ ≤ v * min v N ^ ε / β ^ (1 + ε) := by
        refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hβ.le _)
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hm0 _)

/-- Absorption in `[0, ∞]`: if `x < ∞` and `x ≤ a + c x` with `c ≤ 1/2`, then `x ≤ 2 a`. -/
theorem le_two_mul_of_le_add_mul {x a c : ℝ≥0∞} (hx : x ≠ ⊤) (hc : c ≤ 2⁻¹)
    (h : x ≤ a + c * x) : x ≤ 2 * a := by
  have hx2 : x / 2 ≠ ⊤ := ENNReal.div_ne_top hx two_ne_zero
  have h1 : x / 2 + x / 2 ≤ a + x / 2 := by
    rw [ENNReal.add_halves]
    calc x ≤ a + c * x := h
      _ ≤ a + 2⁻¹ * x := add_le_add le_rfl (mul_le_mul' hc le_rfl)
      _ = a + x / 2 := by rw [ENNReal.div_eq_inv_mul]
  have h2 : x / 2 ≤ a := (ENNReal.add_le_add_iff_right hx2).1 h1
  calc x = 2 * (x / 2) := (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
    _ ≤ 2 * a := mul_le_mul' le_rfl h2

/-- **Gehring's lemma, truncated form.** Under the hypotheses of
`lintegral_rpow_le_of_levelSet`, for every `N`,
`∫ v min(v, N)^ε / ε dμ ≤ 2 λ₀^ε/ε ∫ v dμ`. With `ν = v dμ`, the layer-cake formula gives
`∫ min(v,N)^ε/ε dν = ∫_0^∞ ν{min(v,N) > t} t^{ε-1} dt`. For `t < λ₀` bound
`ν{…} ≤ ∫ v`; for `λ₀ ≤ t < N` the hypothesis gives `ν{v > t} ≤ K t μ{min(v/β, N) > t}`, and
for `t ≥ N` the set is empty. A second layer-cake formula and `min_div_rpow_le` bound the
result by `∫ v λ₀^ε/ε + ε K β^{-(1+ε)}/(1+ε) ∫ min(v,N)^ε/ε dν`; the last integral is
finite and is absorbed. -/
theorem lintegral_truncation_le_of_levelSet (μ : Measure α) {v : α → ℝ} (hv : Measurable v)
    (hv0 : ∀ x, 0 ≤ v x) (hfin : ∫⁻ x, ENNReal.ofReal (v x) ∂μ ≠ ⊤) {K β l ε : ℝ}
    (hK : 0 ≤ K) (hβ : 0 < β) (hβ1 : β ≤ 1) (hl : 0 ≤ l) (hε : 0 < ε)
    (hsmall : K * (ε / (β ^ (1 + ε) * (1 + ε))) ≤ 1 / 2)
    (hlevel : ∀ t, l ≤ t → ∫⁻ x in {x | t < v x}, ENNReal.ofReal (v x) ∂μ ≤
      ENNReal.ofReal (K * t) * μ {x | β * t < v x}) (N : ℕ) :
    ∫⁻ x, ENNReal.ofReal (min (v x) N ^ ε / ε) ∂(μ.withDensity fun x => ENNReal.ofReal (v x)) ≤
      2 * ((∫⁻ x, ENNReal.ofReal (v x) ∂μ) * ENNReal.ofReal (l ^ ε / ε)) := by
  set V : α → ℝ≥0∞ := fun x => ENNReal.ofReal (v x) with hVdef
  have hV : Measurable V := hv.ennreal_ofReal
  set ν := μ.withDensity V with hνdef
  set C0 := ∫⁻ x, V x ∂μ with hC0
  have hνuniv : ν Set.univ = C0 := by
    rw [hνdef, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  set vN : α → ℝ := fun x => min (v x) (N : ℝ) with hvNdef
  have hvN : Measurable vN := hv.min measurable_const
  have hvN0 : ∀ x, 0 ≤ vN x := fun x => le_min (hv0 x) N.cast_nonneg
  set f₂ : α → ℝ := fun x => min (v x / β) (N : ℝ) with hf₂def
  have hf₂ : Measurable f₂ := (hv.div_const β).min measurable_const
  have hf₂0 : ∀ x, 0 ≤ f₂ x := fun x => le_min (div_nonneg (hv0 x) hβ.le) N.cast_nonneg
  set I := ∫⁻ x, ENNReal.ofReal (vN x ^ ε / ε) ∂ν with hIdef
  -- the layer-cake formula for `I`
  have hA : I = ∫⁻ t in Set.Ioi 0, ν {a | t < vN a} * ENNReal.ofReal (t ^ (ε - 1)) := by
    have h := lintegral_ofReal_rpow_div_eq ν hvN hvN0 (r := ε - 1) (by linarith)
    rw [sub_add_cancel] at h
    exact h
  -- the pointwise bound in `t`
  have hB : ∀ t ∈ Set.Ioi (0 : ℝ), ν {a | t < vN a} * ENNReal.ofReal (t ^ (ε - 1)) ≤
      C0 * ((Measure.dirac ()) {_a : Unit | t < l} * ENNReal.ofReal (t ^ (ε - 1))) +
        ENNReal.ofReal K * (μ {a | t < f₂ a} * ENNReal.ofReal (t ^ ε)) := by
    intro t ht
    have ht0 : 0 < t := ht
    by_cases htl : t < l
    · have hset : {_a : Unit | t < l} = Set.univ := by ext; simp [htl]
      rw [hset, measure_univ, one_mul]
      calc ν {a | t < vN a} * ENNReal.ofReal (t ^ (ε - 1))
          ≤ ν Set.univ * ENNReal.ofReal (t ^ (ε - 1)) :=
            mul_le_mul' (measure_mono (Set.subset_univ _)) le_rfl
        _ = C0 * ENNReal.ofReal (t ^ (ε - 1)) := by rw [hνuniv]
        _ ≤ _ := le_self_add
    · have hset : {_a : Unit | t < l} = ∅ := by ext; simp [htl]
      rw [hset, measure_empty, zero_mul, mul_zero, zero_add]
      replace htl : l ≤ t := not_lt.1 htl
      by_cases htN : t < N
      · have hsub : {a | t < vN a} ⊆ {a | t < v a} := fun a (ha : t < vN a) =>
          (show t < v a from lt_of_lt_of_le ha (min_le_left _ _))
        have hsub2 : {a | β * t < v a} ⊆ {a | t < f₂ a} := by
          intro a ha
          refine lt_min ?_ htN
          rw [lt_div_iff₀ hβ]
          have : β * t < v a := ha
          linarith
        have hνle : ν {a | t < vN a} ≤ ENNReal.ofReal (K * t) * μ {a | t < f₂ a} :=
          calc ν {a | t < vN a} ≤ ν {a | t < v a} := measure_mono hsub
            _ = ∫⁻ x in {x | t < v x}, V x ∂μ :=
                withDensity_apply _ (measurableSet_lt measurable_const hv)
            _ ≤ ENNReal.ofReal (K * t) * μ {x | β * t < v x} := hlevel t htl
            _ ≤ _ := mul_le_mul' le_rfl (measure_mono hsub2)
        have hpow : t ^ ε = t * t ^ (ε - 1) := by
          rw [Real.rpow_sub_one ht0.ne', mul_div_cancel₀ _ ht0.ne']
        calc ν {a | t < vN a} * ENNReal.ofReal (t ^ (ε - 1))
            ≤ ENNReal.ofReal (K * t) * μ {a | t < f₂ a} * ENNReal.ofReal (t ^ (ε - 1)) :=
              mul_le_mul' hνle le_rfl
          _ = ENNReal.ofReal K * (μ {a | t < f₂ a} * ENNReal.ofReal (t ^ ε)) := by
              rw [hpow, ENNReal.ofReal_mul hK, ENNReal.ofReal_mul ht0.le]
              ring
      · replace htN : (N : ℝ) ≤ t := not_lt.1 htN
        have hset2 : {a | t < vN a} = ∅ := by
          ext a
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
          exact (min_le_right _ _).trans htN
        rw [hset2, measure_empty, zero_mul]
        exact bot_le
  -- the two layer-cake integrals on the right
  have hdirac : ∫⁻ t in Set.Ioi 0, (Measure.dirac ()) {_a : Unit | t < l} *
      ENNReal.ofReal (t ^ (ε - 1)) = ENNReal.ofReal (l ^ ε / ε) := by
    have h := lintegral_ofReal_rpow_div_eq (Measure.dirac ()) (f := fun _ : Unit => l)
      measurable_const (fun _ => hl) (r := ε - 1) (by linarith)
    rw [sub_add_cancel, lintegral_const, measure_univ, mul_one] at h
    exact h.symm
  have hf₂cake : ∫⁻ t in Set.Ioi 0, μ {a | t < f₂ a} * ENNReal.ofReal (t ^ ε) =
      ∫⁻ x, ENNReal.ofReal (f₂ x ^ (ε + 1) / (ε + 1)) ∂μ :=
    (lintegral_ofReal_rpow_div_eq μ hf₂ hf₂0 (r := ε) (by linarith)).symm
  have hmeas2 : Measurable fun t : ℝ =>
      ENNReal.ofReal K * (μ {a | t < f₂ a} * ENNReal.ofReal (t ^ ε)) := by
    refine measurable_const.mul (Measurable.mul ?_ ?_)
    · exact Antitone.measurable fun t t' h => measure_mono fun a ha => lt_of_le_of_lt h ha
    · exact (Real.continuous_rpow_const hε.le).measurable.ennreal_ofReal
  have hC : I ≤ C0 * ENNReal.ofReal (l ^ ε / ε) +
      ENNReal.ofReal K * ∫⁻ x, ENNReal.ofReal (f₂ x ^ (ε + 1) / (ε + 1)) ∂μ := by
    rw [hA]
    calc ∫⁻ t in Set.Ioi 0, ν {a | t < vN a} * ENNReal.ofReal (t ^ (ε - 1))
        ≤ ∫⁻ t in Set.Ioi 0, (C0 * ((Measure.dirac ()) {_a : Unit | t < l} *
            ENNReal.ofReal (t ^ (ε - 1))) +
          ENNReal.ofReal K * (μ {a | t < f₂ a} * ENNReal.ofReal (t ^ ε))) :=
          setLIntegral_mono' measurableSet_Ioi hB
      _ = C0 * (∫⁻ t in Set.Ioi 0, (Measure.dirac ()) {_a : Unit | t < l} *
            ENNReal.ofReal (t ^ (ε - 1))) +
          ENNReal.ofReal K * (∫⁻ t in Set.Ioi 0, μ {a | t < f₂ a} * ENNReal.ofReal (t ^ ε)) := by
          rw [lintegral_add_right _ hmeas2, lintegral_const_mul' _ _ hfin,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = _ := by rw [hdirac, hf₂cake]
  -- comparison of the second integral with `I`
  have hD : ∫⁻ x, ENNReal.ofReal (f₂ x ^ (ε + 1) / (ε + 1)) ∂μ ≤
      ENNReal.ofReal (ε / (β ^ (1 + ε) * (1 + ε))) * I := by
    rw [hIdef, hνdef, lintegral_withDensity_eq_lintegral_mul _ hV
      ((hvN.pow_const ε).div_const ε).ennreal_ofReal,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    have hc0 : 0 ≤ ε / (β ^ (1 + ε) * (1 + ε)) := by
      have := Real.rpow_nonneg hβ.le (1 + ε)
      positivity
    simp only [Pi.mul_apply, hVdef]
    rw [← ENNReal.ofReal_mul (hv0 x), ← ENNReal.ofReal_mul hc0]
    refine ENNReal.ofReal_le_ofReal ?_
    have hb : 0 < β ^ (1 + ε) := Real.rpow_pos_of_pos hβ _
    have key := min_div_rpow_le (hv0 x) hβ hβ1 N.cast_nonneg hε
    have hε1 : 0 < ε + 1 := by linarith
    calc f₂ x ^ (ε + 1) / (ε + 1) ≤ v x * vN x ^ ε / β ^ (1 + ε) / (ε + 1) :=
          div_le_div_of_nonneg_right key hε1.le
      _ = ε / (β ^ (1 + ε) * (1 + ε)) * (v x * (vN x ^ ε / ε)) := by
          field_simp
          ring
  -- finiteness of `I`
  have hIfin : I ≠ ⊤ := by
    have hle : I ≤ ∫⁻ _x, ENNReal.ofReal ((N : ℝ) ^ ε / ε) ∂ν := by
      refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
      exact div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (hvN0 x) (min_le_right _ _) hε.le) hε.le
    rw [lintegral_const, hνuniv] at hle
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hle
  -- absorption
  have hhalf : ENNReal.ofReal K * ENNReal.ofReal (ε / (β ^ (1 + ε) * (1 + ε))) ≤ 2⁻¹ := by
    rw [← ENNReal.ofReal_mul hK]
    calc ENNReal.ofReal (K * (ε / (β ^ (1 + ε) * (1 + ε)))) ≤ ENNReal.ofReal (1 / 2) :=
          ENNReal.ofReal_le_ofReal hsmall
      _ = 2⁻¹ := by
          rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  refine le_two_mul_of_le_add_mul hIfin hhalf ?_
  calc I ≤ C0 * ENNReal.ofReal (l ^ ε / ε) +
        ENNReal.ofReal K * ∫⁻ x, ENNReal.ofReal (f₂ x ^ (ε + 1) / (ε + 1)) ∂μ := hC
    _ ≤ C0 * ENNReal.ofReal (l ^ ε / ε) +
        ENNReal.ofReal K * (ENNReal.ofReal (ε / (β ^ (1 + ε) * (1 + ε))) * I) :=
        add_le_add le_rfl (mul_le_mul' le_rfl hD)
    _ = C0 * ENNReal.ofReal (l ^ ε / ε) +
        ENNReal.ofReal K * ENNReal.ofReal (ε / (β ^ (1 + ε) * (1 + ε))) * I := by rw [mul_assoc]

/-- **Gehring's lemma in level-set form.** Let `v ≥ 0` be measurable with `∫ v dμ < ∞`, and
suppose that for some `K ≥ 0`, `0 < β ≤ 1` and `λ₀ ≥ 0`,
`∫_{v > t} v dμ ≤ K t μ{v > β t}` for all `t ≥ λ₀`. If `ε > 0` satisfies
`K ε β^{-(1+ε)}/(1+ε) ≤ 1/2`, then `∫ v^{1+ε} dμ ≤ 2 λ₀^ε ∫ v dμ`. The truncated estimate
`lintegral_truncation_le_of_levelSet` passes to the limit `N → ∞` by monotone convergence. -/
theorem lintegral_rpow_le_of_levelSet (μ : Measure α) {v : α → ℝ} (hv : Measurable v)
    (hv0 : ∀ x, 0 ≤ v x) (hfin : ∫⁻ x, ENNReal.ofReal (v x) ∂μ ≠ ⊤) {K β l ε : ℝ}
    (hK : 0 ≤ K) (hβ : 0 < β) (hβ1 : β ≤ 1) (hl : 0 ≤ l) (hε : 0 < ε)
    (hsmall : K * (ε / (β ^ (1 + ε) * (1 + ε))) ≤ 1 / 2)
    (hlevel : ∀ t, l ≤ t → ∫⁻ x in {x | t < v x}, ENNReal.ofReal (v x) ∂μ ≤
      ENNReal.ofReal (K * t) * μ {x | β * t < v x}) :
    ∫⁻ x, ENNReal.ofReal (v x ^ (1 + ε)) ∂μ ≤
      2 * ENNReal.ofReal (l ^ ε) * ∫⁻ x, ENNReal.ofReal (v x) ∂μ := by
  set V : α → ℝ≥0∞ := fun x => ENNReal.ofReal (v x) with hVdef
  have hV : Measurable V := hv.ennreal_ofReal
  have hmono : Monotone fun (N : ℕ) (x : α) => ENNReal.ofReal (min (v x) N ^ ε / ε) := by
    intro N N' h x
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hε.le)
    exact Real.rpow_le_rpow (le_min (hv0 x) N.cast_nonneg)
      (min_le_min le_rfl (by exact_mod_cast h)) hε.le
  have hsup : ∀ x, ENNReal.ofReal (v x ^ ε / ε) =
      ⨆ N : ℕ, ENNReal.ofReal (min (v x) N ^ ε / ε) := by
    intro x
    refine le_antisymm ?_ (iSup_le fun N => ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow (le_min (hv0 x) N.cast_nonneg)
        (min_le_left _ _) hε.le) hε.le))
    refine le_iSup_of_le ⌈v x⌉₊ (le_of_eq ?_)
    rw [min_eq_left (Nat.le_ceil _)]
  have hlim : ∫⁻ x, ENNReal.ofReal (v x ^ ε / ε) ∂(μ.withDensity V) ≤
      2 * ((∫⁻ x, V x ∂μ) * ENNReal.ofReal (l ^ ε / ε)) := by
    simp_rw [hsup]
    rw [lintegral_iSup (fun N => (((hv.min measurable_const).pow_const ε).div_const
      ε).ennreal_ofReal) hmono]
    exact iSup_le fun N =>
      lintegral_truncation_le_of_levelSet μ hv hv0 hfin hK hβ hβ1 hl hε hsmall hlevel N
  rw [lintegral_withDensity_eq_lintegral_mul _ hV
    (((hv.pow_const ε).div_const ε).ennreal_ofReal)] at hlim
  have hconv : ∫⁻ x, ENNReal.ofReal (v x ^ (1 + ε)) ∂μ =
      ENNReal.ofReal ε * ∫⁻ x, (V * fun x => ENNReal.ofReal (v x ^ ε / ε)) x ∂μ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply, hVdef]
    rw [← ENNReal.ofReal_mul (hv0 x), ← ENNReal.ofReal_mul hε.le]
    congr 1
    rw [Real.rpow_add' (hv0 x) (by linarith), Real.rpow_one]
    field_simp
  rw [hconv]
  calc ENNReal.ofReal ε * ∫⁻ x, (V * fun x => ENNReal.ofReal (v x ^ ε / ε)) x ∂μ
      ≤ ENNReal.ofReal ε * (2 * ((∫⁻ x, V x ∂μ) * ENNReal.ofReal (l ^ ε / ε))) :=
        mul_le_mul' le_rfl hlim
    _ = 2 * (ENNReal.ofReal ε * ENNReal.ofReal (l ^ ε / ε)) * ∫⁻ x, V x ∂μ := by ring
    _ = 2 * ENNReal.ofReal (l ^ ε) * ∫⁻ x, V x ∂μ := by
        rw [← ENNReal.ofReal_mul hε.le, mul_div_cancel₀ _ hε.ne']

end Gehring

/-! ## The level-set estimate in a dyadic cube -/

section OneParameter

variable {n : ℕ}

/-- **Density bound from the `A_p` condition.** Let `v > 0` and suppose the cube `Q` satisfies
`⟨v⟩_Q ⟨v^{-1/(p-1)}⟩_Q^{p-1} ≤ A`. If `0 < t ≤ ⟨v⟩_Q`, then the set where
`v > t/(2^{p-1} A)` fills at least half of `Q`. Indeed, on `E = {x ∈ Q : v(x) ≤ b}`,
`b = t/(2^{p-1}A)`, one has `v^{-1/(p-1)} ≥ b^{-1/(p-1)}`, so
`A ≥ t (|E|/|Q|)^{p-1} b^{-1} = 2^{p-1} A (|E|/|Q|)^{p-1}` and `|E| ≤ |Q|/2`. -/
theorem volume_le_two_mul_volume_inter_of_cubeAp (Q : BoxIntegral.Box (Fin n))
    {v : (Fin n → ℝ) → ℝ} (hv : Measurable v) (hv0 : ∀ x, 0 < v x) {p A : ℝ} (hp : 1 < p)
    (hA : 0 < A)
    (hQ : cubeAverage volume Q (fun x => ENNReal.ofReal (v x)) *
      cubeAverage volume Q (fun x => ENNReal.ofReal (v x ^ (-(p - 1)⁻¹))) ^ (p - 1) ≤
        ENNReal.ofReal A)
    {t : ℝ} (ht : 0 < t)
    (htQ : ENNReal.ofReal t ≤ cubeAverage volume Q (fun x => ENNReal.ofReal (v x))) :
    volume (Q : Set (Fin n → ℝ)) ≤
      2 * volume ((Q : Set (Fin n → ℝ)) ∩ {x | t / (2 ^ (p - 1) * A) < v x}) := by
  have hp1 : 0 < p - 1 := by linarith
  have h2p : 0 < (2 : ℝ) ^ (p - 1) := Real.rpow_pos_of_pos two_pos _
  set b := t / (2 ^ (p - 1) * A) with hb
  have hb0 : 0 < b := div_pos ht (mul_pos h2p hA)
  set E := (Q : Set (Fin n → ℝ)) ∩ {x | v x ≤ b} with hE
  set F := (Q : Set (Fin n → ℝ)) ∩ {x | b < v x} with hF
  have hQ0 := volume_box_ne_zero Q
  have hQt := volume_box_ne_top Q
  have hEm : MeasurableSet E := (measurableSet_box Q).inter (measurableSet_le hv measurable_const)
  -- the average of `v^{-1/(p-1)}` is at least `(|E|/|Q|) b^{-1/(p-1)}`
  have h1 : volume E / volume (Q : Set (Fin n → ℝ)) * ENNReal.ofReal (b ^ (-(p - 1)⁻¹)) ≤
      cubeAverage volume Q (fun x => ENNReal.ofReal (v x ^ (-(p - 1)⁻¹))) := by
    unfold cubeAverage
    have hint : ENNReal.ofReal (b ^ (-(p - 1)⁻¹)) * volume E ≤
        ∫⁻ y in (Q : Set (Fin n → ℝ)), ENNReal.ofReal (v y ^ (-(p - 1)⁻¹)) :=
      calc ENNReal.ofReal (b ^ (-(p - 1)⁻¹)) * volume E
          = ∫⁻ _y in E, ENNReal.ofReal (b ^ (-(p - 1)⁻¹)) := (setLIntegral_const E _).symm
        _ ≤ ∫⁻ y in E, ENNReal.ofReal (v y ^ (-(p - 1)⁻¹)) :=
            setLIntegral_mono' hEm fun y hy => ENNReal.ofReal_le_ofReal
              (Real.rpow_le_rpow_of_nonpos (hv0 y) hy.2 (neg_nonpos.2 (inv_nonneg.2 hp1.le)))
        _ ≤ _ := lintegral_mono_set Set.inter_subset_left
    calc volume E / volume (Q : Set (Fin n → ℝ)) * ENNReal.ofReal (b ^ (-(p - 1)⁻¹))
        = ENNReal.ofReal (b ^ (-(p - 1)⁻¹)) * volume E / volume (Q : Set (Fin n → ℝ)) := by
          simp only [div_eq_mul_inv]
          ring
      _ ≤ _ := ENNReal.div_le_div_right hint _
  -- hence `t (|E|/|Q|)^{p-1} b⁻¹ ≤ A`
  have h2 : ENNReal.ofReal t * ((volume E / volume (Q : Set (Fin n → ℝ))) ^ (p - 1) *
      ENNReal.ofReal b⁻¹) ≤ ENNReal.ofReal A := by
    have hc : (ENNReal.ofReal (b ^ (-(p - 1)⁻¹))) ^ (p - 1) = ENNReal.ofReal b⁻¹ := by
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hb0.le _) hp1.le, ← Real.rpow_mul hb0.le,
        neg_mul, inv_mul_cancel₀ hp1.ne', Real.rpow_neg_one]
    calc ENNReal.ofReal t * ((volume E / volume (Q : Set (Fin n → ℝ))) ^ (p - 1) *
          ENNReal.ofReal b⁻¹)
        = ENNReal.ofReal t * (volume E / volume (Q : Set (Fin n → ℝ)) *
            ENNReal.ofReal (b ^ (-(p - 1)⁻¹))) ^ (p - 1) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp1.le, hc]
      _ ≤ cubeAverage volume Q (fun x => ENNReal.ofReal (v x)) *
          cubeAverage volume Q (fun x => ENNReal.ofReal (v x ^ (-(p - 1)⁻¹))) ^ (p - 1) :=
          mul_le_mul' htQ (ENNReal.rpow_le_rpow h1 hp1.le)
      _ ≤ _ := hQ
  have hcoef : ENNReal.ofReal t * ENNReal.ofReal b⁻¹ = ENNReal.ofReal (2 ^ (p - 1) * A) := by
    rw [← ENNReal.ofReal_mul ht.le]
    congr 1
    rw [hb]
    field_simp
  have h3 : volume E / volume (Q : Set (Fin n → ℝ)) ≤ 2⁻¹ := by
    by_contra hlt
    have hlt' := ENNReal.rpow_lt_rpow (not_le.1 hlt) hp1
    have h2inv : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    have key : (2⁻¹ : ℝ≥0∞) ^ (p - 1) * ENNReal.ofReal (2 ^ (p - 1) * A) = ENNReal.ofReal A := by
      rw [h2inv, ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp1.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _), Real.inv_rpow (by norm_num)]
      congr 1
      field_simp
    have hne0 : ENNReal.ofReal (2 ^ (p - 1) * A) ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]
      exact mul_pos h2p hA
    have hlt2 : ENNReal.ofReal A < (volume E / volume (Q : Set (Fin n → ℝ))) ^ (p - 1) *
        ENNReal.ofReal (2 ^ (p - 1) * A) := by
      calc ENNReal.ofReal A = ENNReal.ofReal (2 ^ (p - 1) * A) * (2⁻¹ : ℝ≥0∞) ^ (p - 1) := by
            rw [← key, mul_comm]
        _ < ENNReal.ofReal (2 ^ (p - 1) * A) *
            (volume E / volume (Q : Set (Fin n → ℝ))) ^ (p - 1) :=
            ENNReal.mul_lt_mul_right hne0 ENNReal.ofReal_ne_top hlt'
        _ = _ := mul_comm _ _
    have hle : (volume E / volume (Q : Set (Fin n → ℝ))) ^ (p - 1) *
        ENNReal.ofReal (2 ^ (p - 1) * A) ≤ ENNReal.ofReal A := by
      calc (volume E / volume (Q : Set (Fin n → ℝ))) ^ (p - 1) *
            ENNReal.ofReal (2 ^ (p - 1) * A)
          = ENNReal.ofReal t * ((volume E / volume (Q : Set (Fin n → ℝ))) ^ (p - 1) *
            ENNReal.ofReal b⁻¹) := by
            rw [← hcoef]
            ring
        _ ≤ _ := h2
    exact absurd (lt_of_lt_of_le hlt2 hle) (lt_irrefl _)
  have hEle : volume E ≤ volume (Q : Set (Fin n → ℝ)) / 2 := by
    rw [ENNReal.div_le_iff hQ0 hQt] at h3
    rw [ENNReal.div_eq_inv_mul]
    exact h3
  have hcover : volume (Q : Set (Fin n → ℝ)) ≤ volume E + volume F := by
    refine le_trans (measure_mono ?_) (measure_union_le E F)
    intro x hx
    by_cases h : v x ≤ b
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, not_le.1 h⟩
  have hhalf : volume (Q : Set (Fin n → ℝ)) / 2 ≤ volume F := by
    have hQ2 : volume (Q : Set (Fin n → ℝ)) / 2 ≠ ⊤ := ENNReal.div_ne_top hQt two_ne_zero
    refine (ENNReal.add_le_add_iff_left hQ2).1 ?_
    rw [ENNReal.add_halves]
    exact hcover.trans (add_le_add hEle le_rfl)
  calc volume (Q : Set (Fin n → ℝ)) = 2 * (volume (Q : Set (Fin n → ℝ)) / 2) :=
        (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
    _ ≤ 2 * volume F := mul_le_mul' le_rfl hhalf

/-- A cube of the grid at scale `k` has volume `(2^k)^n`. -/
theorem volume_cube_eq (D : CubeGrid n) {k : ℤ} {Q : BoxIntegral.Box (Fin n)}
    (hQ : Q ∈ D.cubes k) : volume (Q : Set (Fin n → ℝ)) = ENNReal.ofReal (2 ^ k) ^ n := by
  rw [BoxIntegral.Box.coe_eq_pi, Real.volume_pi_Ioc]
  simp only [D.side_length k Q hQ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Calderón–Zygmund level-set estimate in a dyadic cube.** Let `P` be a cube of the grid
`D`, `v ≥ 0` with `∫_P v < ∞`, and suppose each grid cube `Q ⊆ P` with `t ≤ ⟨v⟩_Q` is at least
half filled by `{v > β t}`. Then, for `t > 0` with `⟨v⟩_P ≤ t`,
`∫_{P ∩ {v > t}} v ≤ 2^{n+1} t |P ∩ {v > β t}|`.
Proof: let `T` be the maximal grid cubes `Q ⊆ P` with `⟨v⟩_Q > t`; they are disjoint, and by
Lebesgue's differentiation theorem (`ae_tendsto_cubeAverage`) they cover `P ∩ {v > t}` up to
a null set. Each `Q ∈ T` is strictly smaller than `P`, so its parent `Q̂ ⊆ P` has
`⟨v⟩_{Q̂} ≤ t`, and `∫_Q v ≤ ∫_{Q̂} v ≤ 2^n t |Q| ≤ 2^{n+1} t |Q ∩ {v > β t}|`. -/
theorem setLIntegral_levelSet_le (D : CubeGrid n) {k₀ : ℤ} {P : BoxIntegral.Box (Fin n)}
    (hP : P ∈ D.cubes k₀) {v : (Fin n → ℝ) → ℝ} (hv : Measurable v)
    (hPfin : ∫⁻ x in (P : Set (Fin n → ℝ)), ENNReal.ofReal (v x) ≠ ⊤) {β : ℝ}
    (hdens : ∀ (k : ℤ) (Q : BoxIntegral.Box (Fin n)), Q ∈ D.cubes k →
      (Q : Set (Fin n → ℝ)) ⊆ P → ∀ t : ℝ, 0 < t →
      ENNReal.ofReal t ≤ cubeAverage volume Q (fun x => ENNReal.ofReal (v x)) →
      volume (Q : Set (Fin n → ℝ)) ≤ 2 * volume ((Q : Set (Fin n → ℝ)) ∩ {x | β * t < v x}))
    {t : ℝ} (ht : 0 < t)
    (hPt : cubeAverage volume P (fun x => ENNReal.ofReal (v x)) ≤ ENNReal.ofReal t) :
    ∫⁻ x in {x | t < v x} ∩ (P : Set (Fin n → ℝ)), ENNReal.ofReal (v x) ≤
      ENNReal.ofReal (2 ^ (n + 1) * t) *
        volume ({x | β * t < v x} ∩ (P : Set (Fin n → ℝ))) := by
  classical
  set V : (Fin n → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal (v x) with hVdef
  have hV : Measurable V := hv.ennreal_ofReal
  -- the maximal grid cubes inside `P` with average above `t`
  set T : Set (BoxIntegral.Box (Fin n)) := {Q | ∃ k ≤ k₀, Q ∈ D.cubes k ∧
    (Q : Set (Fin n → ℝ)) ⊆ P ∧ ENNReal.ofReal t < cubeAverage volume Q V ∧
    ∀ l, k < l → l ≤ k₀ → ∀ Q' ∈ D.cubes l, (Q : Set (Fin n → ℝ)) ⊆ Q' →
      cubeAverage volume Q' V ≤ ENNReal.ofReal t} with hT
  have hcount : T.Countable := (CubeGrid.countable_iUnion_cubes D).mono fun Q hQ => by
    obtain ⟨k, -, hk, -⟩ := hQ
    exact Set.mem_iUnion.2 ⟨k, hk⟩
  have hdisj : T.PairwiseDisjoint (fun Q => (Q : Set (Fin n → ℝ))) := by
    intro Q₁ h₁ Q₂ h₂ hne
    obtain ⟨k₁, hk₁N, hQ₁, -, ht₁, hmax₁⟩ := h₁
    obtain ⟨k₂, hk₂N, hQ₂, -, ht₂, hmax₂⟩ := h₂
    rw [Function.onFun, Set.disjoint_iff_inter_eq_empty]
    by_contra hne'
    have hint := Set.nonempty_iff_ne_empty.2 hne'
    rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
    · have hsub := CubeGrid.subset_of_le D hQ₁ hQ₂ hlt.le hint
      exact absurd (hmax₁ k₂ hlt hk₂N Q₂ hQ₂ hsub) (not_le.2 ht₂)
    · subst heq
      exact hne (CubeGrid.eq_of_mem_of_nonempty D hQ₁ hQ₂ hint)
    · have hsub := CubeGrid.subset_of_le D hQ₂ hQ₁ hgt.le (by rwa [Set.inter_comm])
      exact absurd (hmax₂ k₁ hgt hk₁N Q₁ hQ₁ hsub) (not_le.2 ht₁)
  have hmeas : ∀ Q ∈ T, MeasurableSet (Q : Set (Fin n → ℝ)) := fun Q _ => measurableSet_box Q
  -- the cubes of `T` cover `P ∩ {v > t}` up to a null set
  have hcov : ∀ᵐ x, x ∈ {x | t < v x} ∩ (P : Set (Fin n → ℝ)) →
      x ∈ ⋃ Q ∈ T, (Q : Set (Fin n → ℝ)) := by
    set u := (P : Set (Fin n → ℝ)).indicator V with hudef
    have hu : Measurable u := hV.indicator (measurableSet_box P)
    have hufin : ∀ Q ∈ D.cubes 0, ∫⁻ y in (Q : Set (Fin n → ℝ)), u y ≠ ⊤ := fun Q _ =>
      ne_top_of_le_ne_top hPfin (by
        calc ∫⁻ y in (Q : Set (Fin n → ℝ)), u y ≤ ∫⁻ y, u y := setLIntegral_le_lintegral _ _
          _ = ∫⁻ y in (P : Set (Fin n → ℝ)), V y := lintegral_indicator (measurableSet_box P) _)
    filter_upwards [ae_tendsto_cubeAverage D hu hufin] with x hx hxS
    obtain ⟨hxt, hxP⟩ := hxS
    have hxt' : t < v x := hxt
    choose Qj hQj hxQj using fun j : ℕ => D.covers (-(j : ℤ)) x
    have hlim := hx Qj hQj hxQj
    have hux : u x = ENNReal.ofReal (v x) := by
      rw [hudef, Set.indicator_of_mem hxP]
    have hlt : ENNReal.ofReal t < u x := by
      rw [hux]
      exact (ENNReal.ofReal_lt_ofReal_iff (ht.trans hxt')).2 hxt'
    obtain ⟨j, hj1, hj2⟩ := ((hlim.eventually (lt_mem_nhds hlt)).and
      (Filter.eventually_ge_atTop (-k₀).toNat)).exists
    have hjk : -(j : ℤ) ≤ k₀ := by
      have := Int.self_le_toNat (-k₀)
      omega
    have hQjP : (Qj j : Set (Fin n → ℝ)) ⊆ P :=
      CubeGrid.subset_of_le D (hQj j) hP hjk ⟨x, hxQj j, hxP⟩
    have havg : cubeAverage volume (Qj j) u = cubeAverage volume (Qj j) V := by
      unfold cubeAverage
      rw [hudef, lintegral_indicator (measurableSet_box P),
        Measure.restrict_restrict (measurableSet_box P), Set.inter_eq_right.2 hQjP]
    obtain ⟨k, ⟨hk0, Q, hQ, hxQ, hQP, htQ⟩, hmax⟩ := Int.exists_greatest_of_bdd
      (P := fun k => k ≤ k₀ ∧ ∃ Q ∈ D.cubes k, x ∈ (Q : Set (Fin n → ℝ)) ∧
        (Q : Set (Fin n → ℝ)) ⊆ P ∧ ENNReal.ofReal t < cubeAverage volume Q V)
      ⟨k₀, fun z hz => hz.1⟩ ⟨-(j : ℤ), hjk, Qj j, hQj j, hxQj j, hQjP, by rw [← havg]; exact hj1⟩
    refine Set.mem_biUnion ⟨k, hk0, hQ, hQP, htQ, fun l hkl hlk0 Q' hQ' hsub => ?_⟩ hxQ
    by_contra hlt'
    have hQ'P : (Q' : Set (Fin n → ℝ)) ⊆ P :=
      CubeGrid.subset_of_le D hQ' hP hlk0 ⟨x, hsub hxQ, hxP⟩
    exact absurd (hmax l ⟨hlk0, Q', hQ', hsub hxQ, hQ'P, lt_of_not_ge hlt'⟩) (not_le.2 hkl)
  -- each cube of `T` has a parent inside `P` with average at most `t`
  have hpar : ∀ Q ∈ T, ∫⁻ y in (Q : Set (Fin n → ℝ)), V y ≤
      2 ^ n * ENNReal.ofReal t * volume (Q : Set (Fin n → ℝ)) := by
    rintro Q ⟨k, hk0, hQ, hQP, htQ, hmaxQ⟩
    have hpt : Q.upper ∈ (Q : Set (Fin n → ℝ)) :=
      (BoxIntegral.Box.mem_coe _).2 (BoxIntegral.Box.upper_mem _)
    have hkl : k < k₀ := by
      rcases lt_or_eq_of_le hk0 with h | h
      · exact h
      · exfalso
        subst h
        have hQeq : Q = P := CubeGrid.eq_of_mem_of_nonempty D hQ hP ⟨_, hpt, hQP hpt⟩
        subst hQeq
        exact absurd (lt_of_lt_of_le htQ hPt) (lt_irrefl _)
    obtain ⟨Q', hQ', hQ'pt⟩ := D.covers (k + 1) Q.upper
    have hsub : (Q : Set (Fin n → ℝ)) ⊆ Q' :=
      CubeGrid.subset_of_le D hQ hQ' (by omega) ⟨_, hpt, hQ'pt⟩
    have hle := hmaxQ (k + 1) (by omega) (by omega) Q' hQ' hsub
    calc ∫⁻ y in (Q : Set (Fin n → ℝ)), V y ≤ ∫⁻ y in (Q' : Set (Fin n → ℝ)), V y :=
          lintegral_mono_set hsub
      _ ≤ ENNReal.ofReal t * volume (Q' : Set (Fin n → ℝ)) :=
          (ENNReal.div_le_iff (volume_box_ne_zero _) (volume_box_ne_top _)).1 hle
      _ = 2 ^ n * ENNReal.ofReal t * volume (Q : Set (Fin n → ℝ)) := by
          rw [volume_cube_eq D hQ', volume_cube_eq D hQ, zpow_add_one₀ two_ne_zero,
            ENNReal.ofReal_mul (by positivity), mul_pow, ENNReal.ofReal_ofNat]
          ring
  -- each cube of `T` is half filled by `{v > β t}`
  have hhalfQ : ∀ Q ∈ T, volume (Q : Set (Fin n → ℝ)) ≤
      2 * volume ({x | β * t < v x} ∩ (Q : Set (Fin n → ℝ))) := by
    rintro Q ⟨k, -, hQ, hQP, htQ, -⟩
    rw [Set.inter_comm]
    exact hdens k Q hQ hQP t ht htQ.le
  have hmS : MeasurableSet ({x | t < v x} ∩ (P : Set (Fin n → ℝ))) :=
    (measurableSet_lt measurable_const hv).inter (measurableSet_box P)
  have hmL : MeasurableSet {x | β * t < v x} := measurableSet_lt measurable_const hv
  have hdisj2 : T.PairwiseDisjoint fun Q => {x | β * t < v x} ∩ (Q : Set (Fin n → ℝ)) :=
    fun Q hQ Q' hQ' hne =>
      Disjoint.mono Set.inter_subset_right Set.inter_subset_right (hdisj hQ hQ' hne)
  have hconst : ENNReal.ofReal (2 ^ (n + 1) * t) = 2 ^ n * ENNReal.ofReal t * 2 := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat, pow_succ]
    ring
  calc ∫⁻ x in {x | t < v x} ∩ (P : Set (Fin n → ℝ)), ENNReal.ofReal (v x)
      = (volume.withDensity V) ({x | t < v x} ∩ (P : Set (Fin n → ℝ))) :=
        (withDensity_apply _ hmS).symm
    _ ≤ (volume.withDensity V) (⋃ Q ∈ T, (Q : Set (Fin n → ℝ))) :=
        measure_mono_ae ((withDensity_absolutelyContinuous _ _).ae_le (hcov.mono fun x hx => hx))
    _ = ∑' Q : T, ∫⁻ y in (Q : Set (Fin n → ℝ)), V y := by
        have hmU : MeasurableSet (⋃ Q ∈ T, (Q : Set (Fin n → ℝ))) :=
          MeasurableSet.biUnion hcount hmeas
        rw [withDensity_apply _ hmU, lintegral_biUnion hcount hmeas hdisj]
    _ ≤ ∑' Q : T, 2 ^ n * ENNReal.ofReal t *
          (2 * volume ({x | β * t < v x} ∩ (Q : Set (Fin n → ℝ)))) :=
        tsum_le_tsum fun Q => (hpar Q Q.2).trans (mul_le_mul' le_rfl (hhalfQ Q Q.2))
    _ = ENNReal.ofReal (2 ^ (n + 1) * t) *
          ∑' Q : T, volume ({x | β * t < v x} ∩ (Q : Set (Fin n → ℝ))) := by
        rw [← ENNReal.tsum_mul_left, hconst]
        congr 1
        funext Q
        ring
    _ = ENNReal.ofReal (2 ^ (n + 1) * t) *
          volume (⋃ Q ∈ T, {x | β * t < v x} ∩ (Q : Set (Fin n → ℝ))) := by
        rw [measure_biUnion hcount hdisj2 fun Q _ => hmL.inter (measurableSet_box Q)]
    _ ≤ ENNReal.ofReal (2 ^ (n + 1) * t) *
          volume ({x | β * t < v x} ∩ (P : Set (Fin n → ℝ))) := by
        refine mul_le_mul' le_rfl (measure_mono (Set.iUnion₂_subset fun Q hQ => ?_))
        obtain ⟨k, -, -, hQP, -⟩ := hQ
        exact Set.inter_subset_inter_right _ hQP

/-- The density ratio `β = (2^{p-1} max(A, 1))⁻¹ ∈ (0, 1]` of the one-parameter argument. -/
@[expose] noncomputable def reverseHolderRatio (p A : ℝ) : ℝ := (2 ^ (p - 1) * max A 1)⁻¹

/-- The reverse Hölder exponent `ε = β² / 2^{n+2}` in dimension `n`, with
`β = reverseHolderRatio p A`. -/
@[expose] noncomputable def reverseHolderExponent (n : ℕ) (p A : ℝ) : ℝ :=
  reverseHolderRatio p A ^ 2 / (2 * 2 ^ (n + 1))

theorem reverseHolderRatio_pos {p : ℝ} (A : ℝ) : 0 < reverseHolderRatio p A :=
  inv_pos.2 (mul_pos (Real.rpow_pos_of_pos two_pos _) (lt_of_lt_of_le one_pos (le_max_right _ _)))

theorem reverseHolderRatio_le_one {p : ℝ} (hp : 1 ≤ p) (A : ℝ) : reverseHolderRatio p A ≤ 1 := by
  unfold reverseHolderRatio
  refine inv_le_one_of_one_le₀ ?_
  have h1 : 1 ≤ (2 : ℝ) ^ (p - 1) := Real.one_le_rpow (by norm_num) (by linarith)
  have h2 : 1 ≤ max A 1 := le_max_right _ _
  nlinarith

theorem reverseHolderExponent_pos (n : ℕ) {p : ℝ} (A : ℝ) : 0 < reverseHolderExponent n p A := by
  unfold reverseHolderExponent
  have := reverseHolderRatio_pos (p := p) A
  positivity

theorem reverseHolderExponent_le_one (n : ℕ) {p : ℝ} (hp : 1 ≤ p) (A : ℝ) :
    reverseHolderExponent n p A ≤ 1 := by
  unfold reverseHolderExponent
  have h0 := reverseHolderRatio_pos (p := p) A
  have h1 := reverseHolderRatio_le_one hp A
  have hb : reverseHolderRatio p A ^ 2 ≤ 1 := pow_le_one₀ h0.le h1
  have hK : (1 : ℝ) ≤ 2 * 2 ^ (n + 1) := by
    have : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ (by norm_num)
    linarith
  rw [div_le_one (by positivity)]
  linarith

/-- The exponent decreases with the dimension. -/
theorem reverseHolderExponent_anti {n N : ℕ} (h : n ≤ N) (p A : ℝ) :
    reverseHolderExponent N p A ≤ reverseHolderExponent n p A := by
  unfold reverseHolderExponent
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  have : (2 : ℝ) ^ (n + 1) ≤ 2 ^ (N + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

/-- The smallness condition of Gehring's lemma for the one-parameter constants
`K = 2^{n+1}`, `β = reverseHolderRatio p A` and every `0 < ε ≤ reverseHolderExponent n p A`. -/
theorem reverseHolderExponent_small (n : ℕ) {p : ℝ} (hp : 1 ≤ p) (A : ℝ) {ε : ℝ} (hε0 : 0 < ε)
    (hεn : ε ≤ reverseHolderExponent n p A) :
    (2 : ℝ) ^ (n + 1) * (ε / (reverseHolderRatio p A ^ (1 + ε) * (1 + ε))) ≤ 1 / 2 := by
  set β := reverseHolderRatio p A with hβdef
  have hβ0 : 0 < β := reverseHolderRatio_pos A
  have hβ1 : β ≤ 1 := reverseHolderRatio_le_one hp A
  have hε1 : ε ≤ 1 := hεn.trans (reverseHolderExponent_le_one n hp A)
  have hpow : β ^ 2 ≤ β ^ (1 + ε) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hβ0 hβ1 (by linarith)
  have hden : β ^ 2 ≤ β ^ (1 + ε) * (1 + ε) := by
    have := Real.rpow_nonneg hβ0.le (1 + ε)
    nlinarith
  have hK : (0 : ℝ) < 2 ^ (n + 1) := by positivity
  calc (2 : ℝ) ^ (n + 1) * (ε / (β ^ (1 + ε) * (1 + ε)))
      ≤ 2 ^ (n + 1) * (ε / β ^ 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hε0.le (by positivity) hden) hK.le
    _ ≤ 2 ^ (n + 1) * (reverseHolderExponent n p A / β ^ 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hεn (by positivity)) hK.le
    _ = 1 / 2 := by
        rw [reverseHolderExponent, ← hβdef]
        field_simp

/-- **Reverse Hölder inequality in a dyadic cube** (Coifman–Fefferman). Let `P` be a cube of
the grid `D` in `ℝⁿ` and `v > 0` measurable with
`⟨v⟩_Q ⟨v^{-1/(p-1)}⟩_Q^{p-1} ≤ A` for every grid cube `Q ⊆ P`, where `p > 1`. Then
`⟨v^{1+ε}⟩_P ≤ 2 ⟨v⟩_P^{1+ε}` for every `0 < ε ≤ reverseHolderExponent n p A`; this bound
depends only on `n, p, A`. The density bound `volume_le_two_mul_volume_inter_of_cubeAp` gives
the Calderón–Zygmund level-set estimate `setLIntegral_levelSet_le` for all `t ≥ ⟨v⟩_P`, and
Gehring's lemma `lintegral_rpow_le_of_levelSet` concludes. -/
theorem cubeAverage_rpow_le_of_gridAp (D : CubeGrid n) {k₀ : ℤ} {P : BoxIntegral.Box (Fin n)}
    (hP : P ∈ D.cubes k₀) {v : (Fin n → ℝ) → ℝ} (hv : Measurable v) (hv0 : ∀ x, 0 < v x)
    {p A : ℝ} (hp : 1 < p)
    (hAp : ∀ (k : ℤ) (Q : BoxIntegral.Box (Fin n)), Q ∈ D.cubes k →
      (Q : Set (Fin n → ℝ)) ⊆ P →
      cubeAverage volume Q (fun x => ENNReal.ofReal (v x)) *
        cubeAverage volume Q (fun x => ENNReal.ofReal (v x ^ (-(p - 1)⁻¹))) ^ (p - 1) ≤
          ENNReal.ofReal A)
    {ε : ℝ} (hε0 : 0 < ε) (hεn : ε ≤ reverseHolderExponent n p A) :
    cubeAverage volume P (fun x => ENNReal.ofReal (v x ^ (1 + ε))) ≤
      2 * cubeAverage volume P (fun x => ENNReal.ofReal (v x)) ^ (1 + ε) := by
  set V : (Fin n → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal (v x) with hVdef
  set σ : (Fin n → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal (v x ^ (-(p - 1)⁻¹)) with hσdef
  set A' := max A 1 with hA'def
  set β := reverseHolderRatio p A with hβdef
  have hp1 : 0 < p - 1 := by linarith
  have hA'0 : 0 < A' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hβ0 : 0 < β := reverseHolderRatio_pos A
  have hβ1 : β ≤ 1 := reverseHolderRatio_le_one hp.le A
  have hP0 := volume_box_ne_zero P
  have hPt := volume_box_ne_top P
  -- positivity and finiteness of the averages over `P`
  have hpos : ∀ {G : (Fin n → ℝ) → ℝ≥0∞}, Measurable G → (∀ z, G z ≠ 0) →
      cubeAverage volume P G ≠ 0 := by
    intro G hG hG0
    refine (ENNReal.div_pos_iff.2 ⟨((setLIntegral_pos_iff hG).2 ?_).ne', hPt⟩).ne'
    rw [Set.inter_eq_right.2 (fun z _ => hG0 z)]
    exact pos_iff_ne_zero.2 hP0
  have hV : Measurable V := hv.ennreal_ofReal
  have hσ : Measurable σ := (hv.pow_const _).ennreal_ofReal
  have hV0 : cubeAverage volume P V ≠ 0 :=
    hpos hV fun z => (ENNReal.ofReal_pos.2 (hv0 z)).ne'
  have hσ0 : cubeAverage volume P σ ≠ 0 :=
    hpos hσ fun z => (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (hv0 z) _)).ne'
  have hAP := hAp k₀ P hP subset_rfl
  have hVfin : cubeAverage volume P V ≠ ⊤ := by
    intro htop
    have hσp : cubeAverage volume P σ ^ (p - 1) ≠ 0 := by
      rw [Ne, ENNReal.rpow_eq_zero_iff]
      rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact hσ0 h
      · linarith
    rw [htop, ENNReal.top_mul hσp] at hAP
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hAP)
  have hPfin : ∫⁻ x in (P : Set (Fin n → ℝ)), V x ≠ ⊤ := by
    intro htop
    apply hVfin
    unfold cubeAverage
    rw [htop, ENNReal.top_div_of_ne_top hPt]
  set l := (cubeAverage volume P V).toReal with hldef
  have hl0 : 0 < l := ENNReal.toReal_pos hV0 hVfin
  have hlV : ENNReal.ofReal l = cubeAverage volume P V := ENNReal.ofReal_toReal hVfin
  -- the density property of all grid cubes inside `P`
  have hdens : ∀ (k : ℤ) (Q : BoxIntegral.Box (Fin n)), Q ∈ D.cubes k →
      (Q : Set (Fin n → ℝ)) ⊆ P → ∀ t : ℝ, 0 < t →
      ENNReal.ofReal t ≤ cubeAverage volume Q V →
      volume (Q : Set (Fin n → ℝ)) ≤ 2 * volume ((Q : Set (Fin n → ℝ)) ∩ {x | β * t < v x}) := by
    intro k Q hQ hQP t ht htQ
    have hb : β * t = t / (2 ^ (p - 1) * A') := by
      rw [hβdef, reverseHolderRatio, div_eq_inv_mul]
    rw [hb]
    exact volume_le_two_mul_volume_inter_of_cubeAp Q hv hv0 hp hA'0
      ((hAp k Q hQ hQP).trans (ENNReal.ofReal_le_ofReal (le_max_left A 1))) ht htQ
  -- the level-set hypothesis of Gehring's lemma for `μ = volume` on `P`
  have hlevel : ∀ t, l ≤ t →
      ∫⁻ x in {x | t < v x}, ENNReal.ofReal (v x) ∂(volume.restrict (P : Set (Fin n → ℝ))) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (n + 1) * t) *
          (volume.restrict (P : Set (Fin n → ℝ))) {x | β * t < v x} := by
    intro t hlt
    rw [Measure.restrict_restrict (measurableSet_lt measurable_const hv),
      Measure.restrict_apply (measurableSet_lt measurable_const hv)]
    refine setLIntegral_levelSet_le D hP hv hPfin hdens (hl0.trans_le hlt) ?_
    rw [← hlV]
    exact ENNReal.ofReal_le_ofReal hlt
  have hG := lintegral_rpow_le_of_levelSet (volume.restrict (P : Set (Fin n → ℝ))) hv
    (fun x => (hv0 x).le) hPfin (by positivity) hβ0 hβ1 hl0.le hε0
    (reverseHolderExponent_small n hp.le A hε0 hεn) hlevel
  -- divide by `|P|`
  unfold cubeAverage
  calc (∫⁻ y in (P : Set (Fin n → ℝ)), ENNReal.ofReal (v y ^ (1 + ε))) /
        volume (P : Set (Fin n → ℝ))
      ≤ (2 * ENNReal.ofReal (l ^ ε) * ∫⁻ x in (P : Set (Fin n → ℝ)), V x) /
          volume (P : Set (Fin n → ℝ)) := ENNReal.div_le_div_right hG _
    _ = 2 * (cubeAverage volume P V ^ ε * cubeAverage volume P V) := by
        rw [mul_div_assoc, ← ENNReal.ofReal_rpow_of_nonneg hl0.le hε0.le, hlV, mul_assoc]
        rfl
    _ = 2 * ((∫⁻ y in (P : Set (Fin n → ℝ)), V y) / volume (P : Set (Fin n → ℝ))) ^ (1 + ε) := by
        rw [add_comm 1 ε]
        change _ = 2 * cubeAverage volume P V ^ (ε + 1)
        rw [ENNReal.rpow_add _ _ hV0 hVfin, ENNReal.rpow_one]

end OneParameter

/-! ## Jensen's inequality for negative powers -/

section Jensen

variable {α : Type*} [MeasurableSpace α]

/-- The tangent-line inequality for `y ↦ y^{-q}` at `m`:
`(1+q) m^{-q} ≤ x^{-q} + q m^{-q} (x/m)` for `x, m, q > 0`. It is the weighted arithmetic–
geometric mean inequality for the weights `1/(1+q)`, `q/(1+q)` and the numbers
`(x/m)^{-q}`, `x/m`, whose weighted geometric mean is `1`. -/
theorem one_add_mul_rpow_neg_le {x m q : ℝ} (hx : 0 < x) (hm : 0 < m) (hq : 0 < q) :
    (1 + q) * m ^ (-q) ≤ x ^ (-q) + q * m ^ (-q) * (x / m) := by
  set y := x / m with hy
  have hy0 : 0 < y := div_pos hx hm
  have hq1 : 0 < 1 + q := by linarith
  have hamgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 / (1 + q)) (w₂ := q / (1 + q))
    (p₁ := y ^ (-q)) (p₂ := y) (by positivity) (by positivity)
    (Real.rpow_nonneg hy0.le _) hy0.le (by field_simp)
  have hone : (y ^ (-q)) ^ (1 / (1 + q)) * y ^ (q / (1 + q)) = 1 := by
    rw [← Real.rpow_mul hy0.le, ← Real.rpow_add hy0]
    have : -q * (1 / (1 + q)) + q / (1 + q) = 0 := by field_simp; ring
    rw [this, Real.rpow_zero]
  rw [hone] at hamgm
  have hmq : 0 < m ^ (-q) := Real.rpow_pos_of_pos hm _
  have hxy : x ^ (-q) = m ^ (-q) * y ^ (-q) := by
    rw [hy, Real.div_rpow hx.le hm.le]
    field_simp
  rw [hxy]
  have h2 : (1 + q) ≤ y ^ (-q) + q * y := by
    have := mul_le_mul_of_nonneg_left hamgm hq1.le
    calc 1 + q = (1 + q) * 1 := (mul_one _).symm
      _ ≤ (1 + q) * (1 / (1 + q) * y ^ (-q) + q / (1 + q) * y) := this
      _ = y ^ (-q) + q * y := by field_simp
  nlinarith

/-- **Jensen's inequality for `y ↦ y^{-q}`.** If `g > 0` and `∫_S g = m μ(S)` with
`0 < m` and `0 < μ(S) < ∞`, then `m^{-q} μ(S) ≤ ∫_S g^{-q}`. Integrate
`one_add_mul_rpow_neg_le` over `S` and cancel the finite term `q m^{-q} μ(S)`. -/
theorem rpow_neg_mul_le_setLIntegral (μ : Measure α) {S : Set α} (hSt : μ S ≠ ⊤) {g : α → ℝ}
    (hg : Measurable g) (hg0 : ∀ x, 0 < g x) {q m : ℝ} (hq : 0 < q) (hm : 0 < m)
    (hmS : ∫⁻ x in S, ENNReal.ofReal (g x) ∂μ = ENNReal.ofReal m * μ S) :
    ENNReal.ofReal (m ^ (-q)) * μ S ≤ ∫⁻ x in S, ENNReal.ofReal (g x ^ (-q)) ∂μ := by
  have hmq : 0 ≤ m ^ (-q) := Real.rpow_nonneg hm.le _
  have hc : 0 ≤ q * m ^ (-q) / m := by positivity
  have hpt : ∀ x, ENNReal.ofReal ((1 + q) * m ^ (-q)) ≤
      ENNReal.ofReal (g x ^ (-q)) + ENNReal.ofReal (q * m ^ (-q) / m) * ENNReal.ofReal (g x) := by
    intro x
    rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_add (Real.rpow_nonneg (hg0 x).le _)
      (mul_nonneg hc (hg0 x).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := one_add_mul_rpow_neg_le (hg0 x) hm hq
    calc (1 + q) * m ^ (-q) ≤ g x ^ (-q) + q * m ^ (-q) * (g x / m) := this
      _ = g x ^ (-q) + q * m ^ (-q) / m * g x := by ring
  have hint := lintegral_mono (μ := μ.restrict S) hpt
  rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    lintegral_add_right _ ((hg.ennreal_ofReal).const_mul _), lintegral_const_mul _ hg.ennreal_ofReal,
    hmS] at hint
  have hsplit : ENNReal.ofReal ((1 + q) * m ^ (-q)) * μ S =
      ENNReal.ofReal (m ^ (-q)) * μ S + ENNReal.ofReal (q * m ^ (-q)) * μ S := by
    rw [← add_mul, ← ENNReal.ofReal_add hmq (by positivity)]
    congr 2
    ring
  have hlast : ENNReal.ofReal (q * m ^ (-q) / m) * (ENNReal.ofReal m * μ S) =
      ENNReal.ofReal (q * m ^ (-q)) * μ S := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul hc, div_mul_cancel₀ _ hm.ne']
  rw [hsplit, hlast] at hint
  have hfin : ENNReal.ofReal (q * m ^ (-q)) * μ S ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSt
  exact (ENNReal.add_le_add_iff_right hfin).1 hint

end Jensen

/-! ## Products of grid cubes: induction over the coordinate blocks -/

section Product

/-- The average over `R' × I` is the average over `I` of the slice averages over `R'`. -/
theorem measureAverage_snoc_eq_cubeAverage {n : ℕ} {d : Fin (n + 1) → ℕ}
    (R' : Rectangle (fun i : Fin n => d i.castSucc)) (I : BoxIntegral.Box (Fin (d (Fin.last n))))
    {F : Point d → ℝ≥0∞} (hF : Measurable F) :
    measureAverage volume (Fin.snoc (α := fun i => BoxIntegral.Box (Fin (d i))) R' I) F =
      cubeAverage volume I (fun t => measureAverage volume R' (fun x => F (appendLastPoint x t))) := by
  rw [measureAverage_snoc R' I hF]
  unfold cubeAverage measureAverage
  simp only [div_eq_mul_inv]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (volume_rectangle_ne_zero R'))]
  ring

/-- Over a single point (no coordinate blocks) the reverse Hölder inequality is an identity. -/
theorem measureAverage_rpow_le_zero {e : Fin 0 → ℕ} {w : Point e → ℝ} (hw0 : ∀ x, 0 < w x)
    (ε : ℝ) (R : Rectangle e) :
    measureAverage volume R (fun x => ENNReal.ofReal (w x ^ (1 + ε))) ≤
      2 ^ 0 * measureAverage volume R (fun x => ENNReal.ofReal (w x)) ^ (1 + ε) := by
  have h0 : ∑ i : Fin 0, e i = 0 := Finset.sum_of_isEmpty _
  have : IsEmpty (Fin (∑ i : Fin 0, e i)) := by rw [h0]; infer_instance
  have hpt : ∀ x y : Point e, y = x := fun x y => funext fun k => (IsEmpty.false k).elim
  have hR0 := volume_rectangle_ne_zero R
  have hRt := volume_rectangle_ne_top R
  obtain ⟨x₀⟩ : Nonempty (Point e) := ⟨fun k => (IsEmpty.false k).elim⟩
  have havg : ∀ F : Point e → ℝ≥0∞, measureAverage volume R F = F x₀ := by
    intro F
    unfold measureAverage
    rw [show (fun y => F y) = fun _ => F x₀ from funext fun y => by rw [hpt x₀ y],
      setLIntegral_const, ENNReal.mul_div_cancel_right hR0 hRt]
  rw [havg, havg, pow_zero, one_mul, ENNReal.ofReal_rpow_of_pos (hw0 x₀)]

/-- **Reverse Hölder inequality for products of grid cubes.** Fix `s > 1`, `A`, a dimension
bound `N` and `0 < ε ≤ reverseHolderExponent N s A`. Let `w > 0` be measurable on
`ℝ^{d₁} × ⋯ × ℝ^{d_m}`, `d_i ≤ N`, with `[w]_{A_s, 𝒟} ≤ A` over the grid rectangles `𝒟` of
grids `D`. Then `⟨w^{1+ε}⟩_R ≤ 2^m ⟨w⟩_R^{1+ε}` for every `R ∈ 𝒟`.
Induction on `m` (García-Cuerva–Rubio de Francia, Ch. IV, for the iteration): write
`R = R' × I`. For almost every `t` the slice `w(·, t)` satisfies `[w(·,t)]_{A_s, 𝒟'} ≤ A`
(`ae_gridCharacteristic_slice_le`), so by induction
`⟨w^{1+ε}⟩_R = ⟨⟨w(·,t)^{1+ε}⟩_{R'}⟩_I ≤ 2^{m-1} ⟨U^{1+ε}⟩_I`, `U(t) = ⟨w(·,t)⟩_{R'}`.
Jensen's inequality (`rpow_neg_mul_le_setLIntegral`) gives
`⟨U^{-1/(s-1)}⟩_J ≤ ⟨w^{-1/(s-1)}⟩_{R' × J}`, so `U` satisfies the one-parameter `A_s`
condition on the grid cubes `J ⊆ I`, and the one-parameter inequality
`cubeAverage_rpow_le_of_gridAp` gives `⟨U^{1+ε}⟩_I ≤ 2 ⟨U⟩_I^{1+ε} = 2 ⟨w⟩_R^{1+ε}`. -/
theorem measureAverage_rpow_le_of_gridCharacteristic {s A : ℝ} (hs : 1 < s) (N : ℕ) {ε : ℝ}
    (hε0 : 0 < ε) (hεN : ε ≤ reverseHolderExponent N s A) :
    ∀ (m : ℕ) (e : Fin m → ℕ), (∀ i, e i ≤ N) → ∀ (D : ∀ i, CubeGrid (e i))
      (w : Point e → ℝ), Measurable w → (∀ x, 0 < w x) →
      gridCharacteristic D s (fun x => ENNReal.ofReal (w x)) ≤ ENNReal.ofReal A →
      ∀ R ∈ gridRectangles D,
        measureAverage volume R (fun x => ENNReal.ofReal (w x ^ (1 + ε))) ≤
          2 ^ m * measureAverage volume R (fun x => ENNReal.ofReal (w x)) ^ (1 + ε) := by
  intro m
  induction m with
  | zero =>
    intro e _ D w _ hw0 _ R _
    exact measureAverage_rpow_le_zero hw0 ε R
  | succ n ih =>
    intro e he D w hw hw0 hA R hR
    have hs1 : 0 < s - 1 := by linarith
    set q := (s - 1)⁻¹ with hqdef
    have hq : 0 < q := inv_pos.2 hs1
    set W : Point e → ℝ≥0∞ := fun x => ENNReal.ofReal (w x) with hWdef
    have hW : Measurable W := hw.ennreal_ofReal
    have hW0 : ∀ z, W z ≠ 0 := fun z => (ENNReal.ofReal_pos.2 (hw0 z)).ne'
    have hWt : ∀ z, W z ≠ ⊤ := fun z => ENNReal.ofReal_ne_top
    set R' := initialProjection R with hR'def
    set I := R (Fin.last n) with hIdef
    have hRsnoc : Fin.snoc (α := fun i => BoxIntegral.Box (Fin (e i))) R' I = R :=
      Fin.snoc_init_self R
    have hR' : R' ∈ gridRectangles fun i : Fin n => D i.castSucc := fun i => hR i.castSucc
    obtain ⟨k₀, hI⟩ := hR (Fin.last n)
    have hR'0 := volume_rectangle_ne_zero R'
    have hR't := volume_rectangle_ne_top R'
    have happ : ∀ t, Measurable fun x : Point (fun i : Fin n => e i.castSucc) =>
        appendLastPoint x t :=
      fun t => measurable_appendLastPoint.comp (measurable_id.prodMk measurable_const)
    -- slice averages over `R'`
    have hmeasR' : ∀ {G : Point e → ℝ≥0∞}, Measurable G →
        Measurable fun t => measureAverage volume R' (fun x => G (appendLastPoint x t)) :=
      fun hG => ((hG.comp measurable_appendLastPoint).lintegral_prod_left').div_const _
    set U : (Fin (e (Fin.last n)) → ℝ) → ℝ≥0∞ :=
      fun t => measureAverage volume R' (fun x => W (appendLastPoint x t)) with hUdef
    have hU : Measurable U := hmeasR' hW
    have hU0 : ∀ t, U t ≠ 0 := by
      intro t
      have hG : Measurable fun x => W (appendLastPoint x t) := hW.comp (happ t)
      refine (ENNReal.div_pos_iff.2 ⟨((setLIntegral_pos_iff hG).2 ?_).ne', hR't⟩).ne'
      rw [Set.inter_eq_right.2 (fun z _ => hW0 _)]
      exact pos_iff_ne_zero.2 hR'0
    -- finiteness of `⟨w⟩_{R' × J}` for grid cubes `J`
    have hpos : ∀ {G : Point e → ℝ≥0∞}, Measurable G → (∀ z, G z ≠ 0) → ∀ S : Rectangle e,
        measureAverage volume S G ≠ 0 := by
      intro G hG hG0 S
      refine (ENNReal.div_pos_iff.2 ⟨((setLIntegral_pos_iff hG).2 ?_).ne',
        volume_rectangle_ne_top S⟩).ne'
      rw [Set.inter_eq_right.2 (fun z _ => hG0 z)]
      exact pos_iff_ne_zero.2 (volume_rectangle_ne_zero S)
    have hσ : Measurable fun z => W z ^ (-q) := hW.pow_const _
    have hσ0 : ∀ z, W z ^ (-q) ≠ 0 := fun z => by
      simp [ENNReal.rpow_eq_zero_iff, hW0 z, hWt z]
    have hbound : ∀ S ∈ gridRectangles D, measureAverage volume S W *
        measureAverage volume S (fun z => W z ^ (-q)) ^ (s - 1) ≤ ENNReal.ofReal A :=
      fun S hS => le_trans (le_iSup₂_of_le S hS le_rfl) hA
    have hWfin : ∀ S ∈ gridRectangles D, measureAverage volume S W ≠ ⊤ := by
      intro S hS htop
      have h := hbound S hS
      have hne : measureAverage volume S (fun z => W z ^ (-q)) ^ (s - 1) ≠ 0 := by
        rw [Ne, ENNReal.rpow_eq_zero_iff]
        rintro (⟨h0, -⟩ | ⟨-, h0⟩)
        · exact hpos hσ hσ0 S h0
        · linarith
      rw [htop, ENNReal.top_mul hne] at h
      exact ENNReal.ofReal_ne_top (top_le_iff.1 h)
    -- `U` is finite almost everywhere on `I`
    have hUI : ∫⁻ t in (I : Set (Fin (e (Fin.last n)) → ℝ)), U t ≠ ⊤ := by
      intro htop
      apply hWfin R hR
      rw [← hRsnoc, measureAverage_snoc_eq_cubeAverage R' I hW]
      unfold cubeAverage
      rw [htop, ENNReal.top_div_of_ne_top (volume_box_ne_top I)]
    have hUfin : ∀ᵐ t, t ∈ (I : Set (Fin (e (Fin.last n)) → ℝ)) → U t ≠ ⊤ := by
      have := ae_lt_top' hU.aemeasurable hUI
      rw [ae_restrict_iff' (measurableSet_box I)] at this
      filter_upwards [this] with t ht htI using (ht htI).ne
    -- a positive real representative of `U`
    set v : (Fin (e (Fin.last n)) → ℝ) → ℝ := fun t => if U t = ⊤ then 1 else (U t).toReal
      with hvdef
    have hv : Measurable v :=
      Measurable.ite (hU (measurableSet_singleton ⊤)) measurable_const hU.ennreal_toReal
    have hv0 : ∀ t, 0 < v t := by
      intro t
      by_cases h : U t = ⊤
      · simp [hvdef, h]
      · simp only [hvdef, h, ite_false]
        exact ENNReal.toReal_pos (hU0 t) h
    have hvU : ∀ t, U t ≠ ⊤ → ENNReal.ofReal (v t) = U t := by
      intro t h
      simp only [hvdef, h, ite_false]
      exact ENNReal.ofReal_toReal h
    -- averages of functions of `v` over subcubes of `I`
    have hcongr : ∀ (J : BoxIntegral.Box (Fin (e (Fin.last n)))),
        (J : Set (Fin (e (Fin.last n)) → ℝ)) ⊆ I → ∀ {F G : (Fin (e (Fin.last n)) → ℝ) → ℝ≥0∞},
        (∀ t, U t ≠ ⊤ → F t = G t) → cubeAverage volume J F = cubeAverage volume J G := by
      intro J hJI F G hFG
      unfold cubeAverage
      congr 1
      refine setLIntegral_congr_fun_ae (measurableSet_box J) ?_
      filter_upwards [hUfin] with t ht htJ using hFG t (ht (hJI htJ))
    -- the one-parameter `A_s` condition for `v` on grid cubes inside `I`
    have hAp : ∀ (k : ℤ) (J : BoxIntegral.Box (Fin (e (Fin.last n)))),
        J ∈ (D (Fin.last n)).cubes k → (J : Set (Fin (e (Fin.last n)) → ℝ)) ⊆ I →
        cubeAverage volume J (fun t => ENNReal.ofReal (v t)) *
          cubeAverage volume J (fun t => ENNReal.ofReal (v t ^ (-(s - 1)⁻¹))) ^ (s - 1) ≤
            ENNReal.ofReal A := by
      intro k J hJ hJI
      have hRJ := snoc_mem_gridRectangles D hR' hJ
      have h1 : cubeAverage volume J (fun t => ENNReal.ofReal (v t)) =
          measureAverage volume (Fin.snoc (α := fun i => BoxIntegral.Box (Fin (e i))) R' J) W := by
        rw [measureAverage_snoc_eq_cubeAverage R' J hW]
        exact hcongr J hJI fun t ht => hvU t ht
      have h2 : cubeAverage volume J (fun t => ENNReal.ofReal (v t ^ (-(s - 1)⁻¹))) ≤
          measureAverage volume (Fin.snoc (α := fun i => BoxIntegral.Box (Fin (e i))) R' J)
            (fun z => W z ^ (-q)) := by
        rw [measureAverage_snoc_eq_cubeAverage R' J hσ]
        unfold cubeAverage
        refine ENNReal.div_le_div_right (setLIntegral_mono_ae' (measurableSet_box J) ?_) _
        filter_upwards [hUfin] with t ht htJ
        have hUt := ht (hJI htJ)
        have hg : Measurable fun x => w (appendLastPoint x t) := hw.comp (happ t)
        have hmS : ∫⁻ x in rectangle R', ENNReal.ofReal (w (appendLastPoint x t)) =
            ENNReal.ofReal (v t) * volume (rectangle R') := by
          rw [hvU t hUt, hUdef]
          exact (ENNReal.div_mul_cancel hR'0 hR't).symm
        have hJen := rpow_neg_mul_le_setLIntegral volume hR't hg (fun x => hw0 _) hq (hv0 t) hmS
        unfold measureAverage
        rw [ENNReal.le_div_iff_mul_le (Or.inl hR'0) (Or.inl hR't)]
        calc ENNReal.ofReal (v t ^ (-(s - 1)⁻¹)) * volume (rectangle R')
            ≤ ∫⁻ x in rectangle R', ENNReal.ofReal (w (appendLastPoint x t) ^ (-q)) := hJen
          _ = ∫⁻ x in rectangle R', W (appendLastPoint x t) ^ (-q) := by
              refine lintegral_congr fun x => ?_
              rw [hWdef, ENNReal.ofReal_rpow_of_pos (hw0 _)]
      rw [h1]
      calc measureAverage volume (Fin.snoc (α := fun i => BoxIntegral.Box (Fin (e i))) R' J) W *
            cubeAverage volume J (fun t => ENNReal.ofReal (v t ^ (-(s - 1)⁻¹))) ^ (s - 1)
          ≤ measureAverage volume (Fin.snoc (α := fun i => BoxIntegral.Box (Fin (e i))) R' J) W *
            measureAverage volume (Fin.snoc (α := fun i => BoxIntegral.Box (Fin (e i))) R' J)
              (fun z => W z ^ (-q)) ^ (s - 1) :=
            mul_le_mul' le_rfl (ENNReal.rpow_le_rpow h2 hs1.le)
        _ ≤ _ := hbound _ hRJ
    -- the one-parameter reverse Hölder inequality for `v` on `I`
    have hεe : ε ≤ reverseHolderExponent (e (Fin.last n)) s A :=
      hεN.trans (reverseHolderExponent_anti (he _) s A)
    have hRH1 := cubeAverage_rpow_le_of_gridAp (D (Fin.last n)) hI hv hv0 hs hAp hε0 hεe
    have hUp : cubeAverage volume I (fun t => U t ^ (1 + ε)) ≤
        2 * measureAverage volume R W ^ (1 + ε) := by
      have e1 : cubeAverage volume I (fun t => U t ^ (1 + ε)) =
          cubeAverage volume I (fun t => ENNReal.ofReal (v t ^ (1 + ε))) :=
        hcongr I subset_rfl fun t ht => by
          rw [← hvU t ht, ENNReal.ofReal_rpow_of_pos (hv0 t)]
      have e2 : cubeAverage volume I (fun t => ENNReal.ofReal (v t)) =
          measureAverage volume R W := by
        rw [← hRsnoc, measureAverage_snoc_eq_cubeAverage R' I hW]
        exact hcongr I subset_rfl fun t ht => hvU t ht
      rw [e1, ← e2]
      exact hRH1
    -- the induction hypothesis on the slices `w(·, t)`
    have hslice := ae_gridCharacteristic_slice_le D hW hW0 hWt hs hA
    have hIH : ∀ᵐ t, measureAverage volume R'
        (fun x => ENNReal.ofReal (w (appendLastPoint x t) ^ (1 + ε))) ≤
          2 ^ n * U t ^ (1 + ε) := by
      filter_upwards [hslice] with t ht
      exact ih (fun i : Fin n => e i.castSucc) (fun i => he _) (fun i : Fin n => D i.castSucc)
        (fun x => w (appendLastPoint x t)) (hw.comp (happ t)) (fun x => hw0 _) ht R' hR'
    have hFp : Measurable fun z => ENNReal.ofReal (w z ^ (1 + ε)) :=
      (hw.pow_const _).ennreal_ofReal
    rw [← hRsnoc, measureAverage_snoc_eq_cubeAverage R' I hFp, hRsnoc]
    calc cubeAverage volume I (fun t => measureAverage volume R'
          (fun x => ENNReal.ofReal (w (appendLastPoint x t) ^ (1 + ε))))
        ≤ cubeAverage volume I (fun t => 2 ^ n * U t ^ (1 + ε)) := by
          unfold cubeAverage
          exact ENNReal.div_le_div_right (lintegral_mono_ae (ae_restrict_of_ae hIH)) _
      _ = 2 ^ n * cubeAverage volume I (fun t => U t ^ (1 + ε)) := by
          unfold cubeAverage
          rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), mul_div_assoc]
      _ ≤ 2 ^ n * (2 * measureAverage volume R W ^ (1 + ε)) := mul_le_mul' le_rfl hUp
      _ = 2 ^ (n + 1) * measureAverage volume R W ^ (1 + ε) := by
          rw [pow_succ, mul_assoc]

end Product

/-! ## The standard dyadic grid -/

section StandardGrid

variable {n : ℕ}

/-- The standard dyadic cube `∏ⱼ (2^k zⱼ, 2^k (zⱼ + 1)]`. -/
@[expose] noncomputable def standardCube (k : ℤ) (z : Fin n → ℤ) : BoxIntegral.Box (Fin n) where
  lower j := 2 ^ k * z j
  upper j := 2 ^ k * (z j + 1)
  lower_lt_upper j := mul_lt_mul_of_pos_left (by linarith) (zpow_pos two_pos k)

theorem mem_standardCube_iff {k : ℤ} {z : Fin n → ℤ} {x : Fin n → ℝ} :
    x ∈ (standardCube k z : Set (Fin n → ℝ)) ↔
      ∀ j, 2 ^ k * (z j : ℝ) < x j ∧ x j ≤ 2 ^ k * ((z j : ℝ) + 1) := by
  rw [BoxIntegral.Box.mem_coe, BoxIntegral.Box.mem_def]
  rfl

/-- Two standard cubes of scales `k ≤ l` are disjoint or nested. -/
theorem standardCube_disjoint_or_subset {k l : ℤ} (hkl : k ≤ l) (z z' : Fin n → ℤ) :
    Disjoint (standardCube k z : Set (Fin n → ℝ)) (standardCube l z' : Set (Fin n → ℝ)) ∨
      (standardCube k z : Set (Fin n → ℝ)) ⊆ (standardCube l z' : Set (Fin n → ℝ)) := by
  set M : ℤ := 2 ^ (l - k).toNat with hMdef
  have hk : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  have hM : (2 : ℝ) ^ l = 2 ^ k * (M : ℝ) := by
    have hN : ((M : ℤ) : ℝ) = (2 : ℝ) ^ ((l - k).toNat) := by
      rw [hMdef, Int.cast_pow, Int.cast_ofNat]
    rw [hN, ← zpow_natCast, ← zpow_add₀ two_ne_zero, Int.toNat_of_nonneg (sub_nonneg.2 hkl)]
    congr 1
    ring
  by_cases h : ∀ j, z' j * M ≤ z j ∧ z j < (z' j + 1) * M
  · right
    intro x hx
    rw [mem_standardCube_iff] at hx ⊢
    intro j
    obtain ⟨h1, h2⟩ := h j
    have h1' : (z' j : ℝ) * M ≤ z j := by exact_mod_cast h1
    have h2' : (z j : ℝ) + 1 ≤ (z' j + 1) * M := by exact_mod_cast h2
    obtain ⟨hx1, hx2⟩ := hx j
    rw [hM]
    constructor
    · calc 2 ^ k * (M : ℝ) * z' j = 2 ^ k * (z' j * M) := by ring
        _ ≤ 2 ^ k * z j := mul_le_mul_of_nonneg_left h1' hk.le
        _ < x j := hx1
    · calc x j ≤ 2 ^ k * ((z j : ℝ) + 1) := hx2
        _ ≤ 2 ^ k * ((z' j + 1) * M) := mul_le_mul_of_nonneg_left h2' hk.le
        _ = 2 ^ k * (M : ℝ) * ((z' j : ℝ) + 1) := by ring
  · left
    push Not at h
    obtain ⟨j, hj⟩ := h
    rw [Set.disjoint_left]
    intro x hx hx'
    rw [mem_standardCube_iff] at hx hx'
    obtain ⟨hx1, hx2⟩ := hx j
    obtain ⟨hy1, hy2⟩ := hx' j
    rw [hM] at hy1 hy2
    by_cases h1 : z' j * M ≤ z j
    · have h2 : (z' j + 1) * M ≤ z j := hj h1
      have h2' : ((z' j : ℝ) + 1) * M ≤ z j := by exact_mod_cast h2
      have : 2 ^ k * (M : ℝ) * ((z' j : ℝ) + 1) ≤ 2 ^ k * z j := by
        calc 2 ^ k * (M : ℝ) * ((z' j : ℝ) + 1) = 2 ^ k * (((z' j : ℝ) + 1) * M) := by ring
          _ ≤ 2 ^ k * z j := mul_le_mul_of_nonneg_left h2' hk.le
      linarith
    · have h2 : z j + 1 ≤ z' j * M := by omega
      have h2' : (z j : ℝ) + 1 ≤ z' j * M := by exact_mod_cast h2
      have : 2 ^ k * ((z j : ℝ) + 1) ≤ 2 ^ k * (M : ℝ) * z' j := by
        calc 2 ^ k * ((z j : ℝ) + 1) ≤ 2 ^ k * (z' j * M) :=
              mul_le_mul_of_nonneg_left h2' hk.le
          _ = 2 ^ k * (M : ℝ) * z' j := by ring
      linarith

/-- The standard dyadic grid of `ℝⁿ`: at scale `k`, the cubes `∏ⱼ (2^k zⱼ, 2^k (zⱼ + 1)]`,
`z ∈ ℤⁿ`. -/
@[expose] noncomputable def standardGrid (n : ℕ) : CubeGrid n where
  cubes k := Set.range (standardCube k)
  side_length := by
    rintro k Q ⟨z, rfl⟩ j
    simp only [standardCube]
    ring
  pairwise_disjoint := by
    rintro k Q ⟨z, rfl⟩ Q' ⟨z', rfl⟩ hne
    have hz : z ≠ z' := fun h => hne (by rw [h])
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hz
    show Disjoint (standardCube k z : Set (Fin n → ℝ)) (standardCube k z' : Set (Fin n → ℝ))
    rw [Set.disjoint_left]
    intro x hx hx'
    rw [mem_standardCube_iff] at hx hx'
    obtain ⟨hx1, hx2⟩ := hx j
    obtain ⟨hy1, hy2⟩ := hx' j
    have hk : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
    have h1 : (z j : ℝ) < z' j + 1 := by
      have : 2 ^ k * (z j : ℝ) < 2 ^ k * ((z' j : ℝ) + 1) := by linarith
      exact lt_of_mul_lt_mul_left this hk.le
    have h2 : (z' j : ℝ) < z j + 1 := by
      have : 2 ^ k * (z' j : ℝ) < 2 ^ k * ((z j : ℝ) + 1) := by linarith
      exact lt_of_mul_lt_mul_left this hk.le
    have h1' : z j < z' j + 1 := by exact_mod_cast h1
    have h2' : z' j < z j + 1 := by exact_mod_cast h2
    exact hj (by omega)
  covers := by
    intro k x
    have hk : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
    refine ⟨standardCube k fun j => ⌈x j / 2 ^ k⌉ - 1, ⟨_, rfl⟩, ?_⟩
    rw [← BoxIntegral.Box.mem_coe, mem_standardCube_iff]
    intro j
    have h1 := Int.ceil_lt_add_one (x j / 2 ^ k)
    have h2 := Int.le_ceil (x j / 2 ^ k)
    push_cast
    constructor
    · rw [← lt_div_iff₀' hk]
      linarith
    · rw [← div_le_iff₀' hk]
      linarith
  nested := by
    rintro k l Q R ⟨z, rfl⟩ ⟨z', rfl⟩
    rcases le_total k l with hkl | hlk
    · rcases standardCube_disjoint_or_subset hkl z z' with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases standardCube_disjoint_or_subset hlk z' z with h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr h)

end StandardGrid

/-! ## Affine rescaling of a product of cubes -/

section Affine

variable {m : ℕ} {d : Fin m → ℕ}

/-- The scale of the coordinate `k = (i, j)` for the affine map sending the unit cubes to the
factors of `R`: the side length `(R i).upper j - (R i).lower j`. -/
@[expose] noncomputable def affineScale (R : Rectangle d) (k : Fin (∑ i, d i)) : ℝ :=
  (R (finSigmaFinEquiv.symm k).1).upper (finSigmaFinEquiv.symm k).2 -
    (R (finSigmaFinEquiv.symm k).1).lower (finSigmaFinEquiv.symm k).2

/-- The translation part: the lower corner of `R`. -/
@[expose] noncomputable def affineShift (R : Rectangle d) (k : Fin (∑ i, d i)) : ℝ :=
  (R (finSigmaFinEquiv.symm k).1).lower (finSigmaFinEquiv.symm k).2

/-- The coordinatewise affine map `y ↦ a + c y` sending `∏ (0, 1]` onto the rectangle `R`,
where `a` is the lower corner of `R` and `c` its side lengths. -/
@[expose] noncomputable def affineMap (R : Rectangle d) (y : Point d) : Point d :=
  fun k => affineShift R k + affineScale R k * y k

/-- The image `a + c S` of a rectangle `S` under `affineMap R`. -/
@[expose] noncomputable def affineRect (R S : Rectangle d) : Rectangle d := fun i =>
  { lower := fun j => (R i).lower j + ((R i).upper j - (R i).lower j) * (S i).lower j
    upper := fun j => (R i).lower j + ((R i).upper j - (R i).lower j) * (S i).upper j
    lower_lt_upper := fun j => by
      have h1 := (R i).lower_lt_upper j
      have h2 := (S i).lower_lt_upper j
      nlinarith }

theorem affineScale_pos (R : Rectangle d) (k : Fin (∑ i, d i)) : 0 < affineScale R k := by
  unfold affineScale
  linarith [(R (finSigmaFinEquiv.symm k).1).lower_lt_upper (finSigmaFinEquiv.symm k).2]

theorem affineMap_apply (R : Rectangle d) (y : Point d) (i : Fin m) (j : Fin (d i)) :
    affineMap R y (finSigmaFinEquiv ⟨i, j⟩) =
      (R i).lower j + ((R i).upper j - (R i).lower j) * y (finSigmaFinEquiv ⟨i, j⟩) := by
  have h : finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨i, j⟩ : (i : Fin m) × Fin (d i))) =
      ⟨i, j⟩ := Equiv.symm_apply_apply _ _
  simp only [affineMap, affineShift, affineScale]
  rw [h]

/-- `affineMap R ⁻¹ (a + c S) = S`. -/
theorem affineMap_preimage_rectangle (R S : Rectangle d) :
    affineMap R ⁻¹' rectangle (affineRect R S) = rectangle S := by
  ext y
  simp only [Set.mem_preimage, rectangle, Set.mem_ofPred_eq, affineMap_apply, affineRect]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  have hc : 0 < (R i).upper j - (R i).lower j := by linarith [(R i).lower_lt_upper j]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨lt_of_mul_lt_mul_left (by linarith) hc.le, le_of_mul_le_mul_left (by linarith) hc⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by nlinarith, by nlinarith⟩

/-- The image of a product of cubes is a product of cubes. -/
theorem affineRect_mem_cubeRectangles {R S : Rectangle d} (hR : R ∈ cubeRectangles d)
    (hS : S ∈ cubeRectangles d) : affineRect R S ∈ cubeRectangles d := by
  intro i j j'
  simp only [affineRect]
  have h1 := hR i j j'
  have h2 := hS i j j'
  calc (R i).lower j + ((R i).upper j - (R i).lower j) * (S i).upper j -
        ((R i).lower j + ((R i).upper j - (R i).lower j) * (S i).lower j)
      = ((R i).upper j - (R i).lower j) * ((S i).upper j - (S i).lower j) := by ring
    _ = ((R i).upper j' - (R i).lower j') * ((S i).upper j' - (S i).lower j') := by
        rw [h1, h2]
    _ = _ := by ring

theorem measurable_affineMap (R : Rectangle d) : Measurable (affineMap R) :=
  (continuous_pi fun k => continuous_const.add (continuous_const.mul (continuous_apply k))).measurable

/-- Lebesgue measure transforms under `affineMap R` by a constant factor:
`(affineMap R)_* volume = K volume` with `0 < K < ∞` (`K = (∏ c_k)⁻¹`). -/
theorem exists_map_affineMap_volume (R : Rectangle d) :
    ∃ K : ℝ≥0∞, K ≠ 0 ∧ K ≠ ⊤ ∧ Measure.map (affineMap R) volume = K • volume := by
  set L : Point d →ₗ[ℝ] Point d := Matrix.toLin' (Matrix.diagonal (affineScale R)) with hLdef
  have hL : ∀ y, L y = fun k => affineScale R k * y k := by
    intro y
    funext k
    simp [hLdef, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  have hdet : LinearMap.det L ≠ 0 := by
    rw [hLdef, LinearMap.det_toLin', Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun k _ => (affineScale_pos R k).ne'
  have hcomp : affineMap R = (fun y => affineShift R + y) ∘ L := by
    funext y k
    simp [affineMap, hL]
  have hLm : Measurable L := L.continuous_of_finiteDimensional.measurable
  refine ⟨ENNReal.ofReal |(LinearMap.det L)⁻¹|, ?_, ENNReal.ofReal_ne_top, ?_⟩
  · rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact abs_pos.2 (inv_ne_zero hdet)
  · rw [hcomp, ← Measure.map_map (measurable_const_add _) hLm,
      Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet, Measure.map_smul,
      map_add_left_eq_self]
    exact (measurable_const_add _).aemeasurable

/-- **Averages under affine rescaling.** `⟨F ∘ φ⟩_S = ⟨F⟩_{φ(S)}` for `φ = affineMap R`. -/
theorem measureAverage_comp_affineMap (R S : Rectangle d) {F : Point d → ℝ≥0∞}
    (hF : Measurable F) :
    measureAverage volume S (fun y => F (affineMap R y)) =
      measureAverage volume (affineRect R S) F := by
  obtain ⟨K, hK0, hKt, hmap⟩ := exists_map_affineMap_volume R
  have hX := measurableSet_rectangle (affineRect R S)
  have hφ := measurable_affineMap R
  unfold measureAverage
  rw [← affineMap_preimage_rectangle R S, ← setLIntegral_map hX hF hφ,
    ← Measure.map_apply hφ hX, hmap, Measure.restrict_smul, lintegral_smul_measure,
    smul_apply, smul_eq_mul]
  exact ENNReal.mul_div_mul_left _ _ hK0 hKt

/-- An average depends only on the underlying set of the rectangle. -/
theorem measureAverage_congr_rectangle {μ : Measure (Point d)} {S S' : Rectangle d}
    (h : rectangle S = rectangle S') (F : Point d → ℝ≥0∞) :
    measureAverage μ S F = measureAverage μ S' F := by
  unfold measureAverage
  rw [h]

/-- The image of the unit cubes `∏ (0, 1]` (the standard cubes of scale `0` at the origin) is
`R`. -/
theorem rectangle_affineRect_unit (R : Rectangle d) :
    rectangle (affineRect R fun _ => standardCube 0 0) = rectangle R := by
  ext x
  simp only [rectangle, Set.mem_ofPred_eq, affineRect, standardCube]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  simp

end Affine

/-! ## The rectangular reverse Hölder estimate -/

/-- **Reverse Hölder inequality for rectangular `A_s` weights** (`RectangularReverseHolderPrinciple`;
Coifman–Fefferman, iterated over the coordinate blocks as in García-Cuerva–Rubio de Francia,
Ch. IV). For `s > 1` and `A`, put `N = d₁ + ⋯ + d_m` and
`ε = reverseHolderExponent N s A = β²/2^{N+2}`, `β = (2^{s-1} max(A, 1))⁻¹`. Then every weight
with `[w]_{A_s} ≤ A` satisfies `⟨w^{1+ε}⟩_R^{1/(1+ε)} ≤ 2^m ⟨w⟩_R` for every product of cubes
`R`. Proof: pass to a measurable positive representative, pull `w` back by the affine map
sending the unit cubes onto `R` (which preserves averages over products of cubes, so the
pulled-back weight has characteristic at most `A` on the standard dyadic grids), and apply
`measureAverage_rpow_le_of_gridCharacteristic` to the unit cubes. -/
theorem rectangularReverseHolderPrinciple {m : ℕ} (d : Fin m → ℕ) : RectangularReverseHolderPrinciple d := by
  intro _ s hs A
  set N := ∑ i, d i with hNdef
  set ε := reverseHolderExponent N s A with hεdef
  have hε0 : 0 < ε := reverseHolderExponent_pos N A
  refine ⟨ε, 2 ^ m, hε0, fun w hw hA R hR => ?_⟩
  obtain ⟨w', hw'm, hw'0, hw'e⟩ := hw.exists_measurable_pos_ae_eq
  rw [← rectangularCharacteristic_congr_ae s hw'e] at hA
  -- replace `w` by `w'`
  have hcongr : ∀ p : ℝ, measureAverage volume R (fun x => ENNReal.ofReal (w x ^ p)) =
      measureAverage volume R (fun x => ENNReal.ofReal (w' x ^ p)) := by
    intro p
    unfold measureAverage
    congr 1
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hw'e] with x hx
    rw [hx]
  have hcongr1 : measureAverage volume R (fun x => ENNReal.ofReal (w x)) =
      measureAverage volume R (fun x => ENNReal.ofReal (w' x)) := by
    have := hcongr 1
    simp only [Real.rpow_one] at this
    exact this
  rw [hcongr (1 + ε), hcongr1]
  -- the pulled-back weight
  set u : Point d → ℝ := fun y => w' (affineMap R y) with hudef
  have hu : Measurable u := hw'm.comp (measurable_affineMap R)
  have hu0 : ∀ y, 0 < u y := fun y => hw'0 _
  set D : ∀ i, CubeGrid (d i) := fun i => standardGrid (d i) with hDdef
  have hchar : gridCharacteristic D s (fun x => ENNReal.ofReal (u x)) ≤ ENNReal.ofReal A := by
    refine iSup₂_le fun S hS => ?_
    have hS' := gridRectangles_subset_cubeRectangles D hS
    have hpow : (fun x => ENNReal.ofReal (u x) ^ (-(s - 1)⁻¹)) =
        fun y => ENNReal.ofReal (w' (affineMap R y) ^ (-(s - 1)⁻¹)) :=
      funext fun x => ENNReal.ofReal_rpow_of_pos (hu0 x)
    rw [hpow, measureAverage_comp_affineMap R S (F := fun x => ENNReal.ofReal (w' x))
        hw'm.ennreal_ofReal,
      measureAverage_comp_affineMap R S (F := fun x => ENNReal.ofReal (w' x ^ (-(s - 1)⁻¹)))
        (hw'm.pow_const _).ennreal_ofReal]
    exact le_trans (le_iSup₂_of_le (affineRect R S) (affineRect_mem_cubeRectangles hR hS')
      le_rfl) hA
  have hunit : (fun _ => standardCube 0 0 : Rectangle d) ∈ gridRectangles D :=
    fun _ => ⟨0, 0, rfl⟩
  have hdim : ∀ i, d i ≤ N := fun i =>
    Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hRH := measureAverage_rpow_le_of_gridCharacteristic hs N hε0 le_rfl m d hdim D u hu hu0
    hchar _ hunit
  rw [measureAverage_comp_affineMap R _ (F := fun x => ENNReal.ofReal (w' x ^ (1 + ε)))
      ((hw'm.pow_const _).ennreal_ofReal),
    measureAverage_comp_affineMap R _ (F := fun x => ENNReal.ofReal (w' x))
      hw'm.ennreal_ofReal,
    measureAverage_congr_rectangle (rectangle_affineRect_unit R),
    measureAverage_congr_rectangle (rectangle_affineRect_unit R)] at hRH
  -- take the `(1+ε)`-th root
  set Y := measureAverage volume R (fun x => ENNReal.ofReal (w' x)) with hYdef
  have hp : 0 < 1 + ε := by linarith
  have h2m : ENNReal.ofReal ((2 : ℝ) ^ m) = 2 ^ m := by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  rw [h2m]
  calc measureAverage volume R (fun x => ENNReal.ofReal (w' x ^ (1 + ε))) ^ (1 / (1 + ε))
      ≤ (2 ^ m * Y ^ (1 + ε)) ^ (1 / (1 + ε)) := ENNReal.rpow_le_rpow hRH (by positivity)
    _ = (2 ^ m) ^ (1 + ε)⁻¹ * Y := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div,
          ENNReal.rpow_rpow_inv hp.ne']
    _ ≤ 2 ^ m * Y := by
        refine mul_le_mul' ?_ le_rfl
        calc ((2 : ℝ≥0∞) ^ m) ^ (1 + ε)⁻¹ ≤ ((2 : ℝ≥0∞) ^ m) ^ (1 : ℝ) :=
              ENNReal.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
                (inv_le_one_of_one_le₀ (by linarith))
          _ = 2 ^ m := ENNReal.rpow_one _

end Zygmund.Weighted
