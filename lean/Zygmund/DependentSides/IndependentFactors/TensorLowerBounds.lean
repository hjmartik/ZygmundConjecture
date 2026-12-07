module

public import Zygmund.DependentSides.IndependentFactors.Dilations
public import Zygmund.Continuous.FreeScaleLower
public import Zygmund.Continuous.SoriaEmbedding.SoriaFiniteEmbedding

/-!
# The tensor test for two uncoupled dependent sides (the example with two dependent sides sharing one free side, lower bounds)

Let `φ, ψ` be maps such that for every `0 < x < z < y < 1` there are `s ∈ [x, 2x]` and
`t ∈ [1/x, 6/x]` with `φ(s,t) = y` and `ψ(s,t) = z` (the completion quoted from Soria's
Proposition 6). For a family `𝓡` of open products of cubes containing
the rectangles with sides `(s, t, φ(s,t), ψ(s,t), u)` (five factors) or `(s, t, φ(s,t), ψ(s,t))`
(four factors), the tensor argument tests on the free factors `1, 3, 4, 5`
(resp. `1, 3, 4`), with an auxiliary cube in factor `2`:

* move factor `2` to the last position (`sigmaFive`, `sigmaFour`, `normLowerBound_of_perm`);
* for a finite dyadic family `𝓕` in the free factors, dilate the first three free factors so
  that `0 < x < z < y < 1` on all of `𝓕`, which preserves its operator norm
  (`soria_finite_dilation_embedding`, `lpBound_of_lpBound_dilateRect`);
* for `J ∈ 𝓕` and `v ∈ ½Q`, the rectangle `int J × (open cube of side 1/x centred at v)` lies in
  the concentric rectangle `R̃` with sides `(s, y, z, [u,] t)`, which belongs to the permuted
  family, and `|R̃| / |R| ≤ 2^{d₁} 6^{d₂}`; hence
  `M_𝓡(g ⊗ 1_Q) ≥ 2^{-d₁} 6^{-d₂} (M_𝓕 g) ⊗ 1_{½Q}` almost everywhere
  (`tensor_domination_open_loss`, where `½Q` is the concentric half `Q₀` of `Q`);
* taking norms and the supremum over `𝓕` gives `‖M_𝓡‖ ≳ (p')^4` (resp. `(p')^3`)
  (`normLowerBound_of_dilated_tensor_dominations`, with `exhaustion_by_finite` and
  `strongMaximal_lower` of the lower bound from the free sides).

The file also proves that the maximal function of any family of open rectangles is Borel
measurable (`measurable_setAverageMaximal_openRectangle`): it is a supremum of the lower
semicontinuous functions `c_R 1_{int R}`.
-/

open BoxIntegral MeasureTheory Set
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.HalfOpen.Uncoupled

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification
  Zygmund.DyadicFamilies.Continuous Zygmund.DyadicFamilies.Slicing

noncomputable section

/-! ## Measurability of maximal functions of open rectangles -/

section Measurability

variable {m : ℕ} {d : Fin m → ℕ}

/-- An open rectangle is an open set: a finite intersection of open half-spaces. -/
theorem openRectangle_isOpen (R : Rectangle d) : IsOpen (openRectangle R) := by
  have h : openRectangle R = ⋂ i, ⋂ j, {x : Point d |
      (R i).lower j < x (finSigmaFinEquiv (n := d) ⟨i, j⟩) ∧
        x (finSigmaFinEquiv (n := d) ⟨i, j⟩) < (R i).upper j} := by
    ext x
    simp [openRectangle]
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (isOpen_lt continuous_const (continuous_apply _)).inter
      (isOpen_lt (continuous_apply _) continuous_const)

/-- For every measure `μ`, family `G` and function `f`, the maximal function
`M_{G,μ} f = sup_{R ∈ G} c_R 1_{int R}`, with `c_R = ⟨|f|⟩^μ_{int R}`, is lower
semicontinuous and hence Borel measurable. -/
theorem measurable_setAverageMaximal_openRectangle (μ : Measure (Point d))
    (G : Set (Rectangle d)) (f : Point d → ℝ) :
    Measurable (setAverageMaximal μ openRectangle G f) := by
  have h : setAverageMaximal μ openRectangle G f = fun x => ⨆ R ∈ G,
      (openRectangle R).indicator
        (fun _ => (∫⁻ y in openRectangle R, ENNReal.ofReal |f y| ∂μ) / μ (openRectangle R)) x := by
    funext x
    unfold setAverageMaximal
    refine iSup_congr fun R => iSup_congr fun _ => ?_
    by_cases hx : x ∈ openRectangle R
    · rw [Set.indicator_of_mem hx, iSup_pos hx]
    · rw [Set.indicator_of_notMem hx, iSup_neg hx, bot_eq_zero]
  rw [h]
  exact (lowerSemicontinuous_iSup fun R => lowerSemicontinuous_iSup fun _ =>
    (openRectangle_isOpen R).lowerSemicontinuous_indicator zero_le).measurable

end Measurability

/-! ## Volumes of products of cubes -/

section Volumes

variable {m : ℕ} {e : Fin m → ℕ}

/-- A product of open cubes with side tuple `w` has measure `∏ᵢ wᵢ^{eᵢ}`. -/
theorem volume_openRectangle_of_hasSides {R : Rectangle e} {w : Fin m → ℝ}
    (h : HasSides R w) : volume (openRectangle R) = ∏ i, ENNReal.ofReal (w i) ^ e i := by
  rw [openRectangle_eq_blockProd, volume_blockProd fun i => measurableSet_box_Ioo _]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [volume_box_Ioo]
  simp only [h i, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- A product of open cubes all of side `t ≥ 0` has measure `t^{e₁ + ⋯ + e_m}`. -/
theorem volume_openRectangle_of_hasSides_const {R : Rectangle e} {t : ℝ} (ht : 0 ≤ t)
    (h : HasSides R fun _ => t) : volume (openRectangle R) = ENNReal.ofReal (t ^ ∑ j, e j) := by
  rw [volume_openRectangle_of_hasSides h, Finset.prod_pow_eq_pow_sum, ENNReal.ofReal_pow ht]

/-- A product of closed-open cubes all of side `t ≥ 0` has measure `t^{e₁ + ⋯ + e_m}`. -/
theorem volume_rectangle_of_hasSides_const {R : Rectangle e} {t : ℝ} (ht : 0 ≤ t)
    (h : HasSides R fun _ => t) : volume (rectangle R) = ENNReal.ofReal (t ^ ∑ j, e j) := by
  have h' : ∀ i (j : Fin (e i)), (R i).upper j - (R i).lower j = t := fun i j => h i j
  rw [volume_rectangle_eq]
  simp only [h', Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.prod_pow_eq_pow_sum, ENNReal.ofReal_pow ht]

end Volumes

/-- `‖c F‖_p = c ‖F‖_p` for a nonnegative function `F` and a constant `c ∈ [0, ∞]`. -/
theorem eLpNorm_const_mul_ennreal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : α → ℝ≥0∞} (hF : AEMeasurable F μ) (c : ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    eLpNorm (fun x => c * F x) (ENNReal.ofReal p) μ = c * eLpNorm F (ENNReal.ofReal p) μ := by
  have hP0 : ENNReal.ofReal p ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact hp
  have hPr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hP0 ENNReal.ofReal_ne_top
      (hF.const_mul c).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hP0 ENNReal.ofReal_ne_top hF.aestronglyMeasurable, hPr]
  simp only [eNorm_eq_self]
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  rw [lintegral_const_mul'' _ (hF.pow_const p),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / p), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one]

/-! ## Tensor domination with a loss and comparison of norms -/

section Loss

variable {k n : ℕ} {d : Fin (k + n) → ℕ}

/-- `‖G(x') 1_A(y)‖_p = ‖G‖_p |A|^{1/p}` for nonnegative `G`, in the splitting `x = (x', y)`
of `ℝ^d = ℝ^{d'} × ℝ^{d''}`. -/
theorem eLpNorm_splitPoint_mul_indicator {G : Point (firstDims d) → ℝ≥0∞}
    (hG : AEMeasurable G volume) {A : Set (Point (lastDims d))} (hA : MeasurableSet A) {p : ℝ}
    (hp : 0 < p) :
    eLpNorm (fun x => G (splitPoint d x).1 * A.indicator (fun _ => (1 : ℝ≥0∞)) (splitPoint d x).2)
        (ENNReal.ofReal p) volume =
      eLpNorm G (ENNReal.ofReal p) volume * volume A ^ (1 / p) := by
  have hP0 : ENNReal.ofReal p ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact hp
  have hPr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hprod : AEMeasurable (fun w : Point (firstDims d) × Point (lastDims d) =>
      G w.1 * A.indicator (fun _ => (1 : ℝ≥0∞)) w.2) volume := by
    rw [Measure.volume_eq_prod]
    exact (hG.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      ((measurable_const.indicator hA).comp measurable_snd).aemeasurable
  have hT : AEMeasurable (fun x => G (splitPoint d x).1 *
      A.indicator (fun _ => (1 : ℝ≥0∞)) (splitPoint d x).2) volume :=
    hprod.comp_quasiMeasurePreserving (measurePreserving_splitPoint d).quasiMeasurePreserving
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hP0 ENNReal.ofReal_ne_top hT.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hP0 ENNReal.ofReal_ne_top hG.aestronglyMeasurable, hPr]
  simp only [eNorm_eq_self]
  have hind : ∀ z, (A.indicator (fun _ => (1 : ℝ≥0∞)) z) ^ p = A.indicator (fun _ => 1) z := by
    intro z
    by_cases hz : z ∈ A <;> simp [hz, ENNReal.zero_rpow_of_pos hp]
  have h1 : ∫⁻ x, (G (splitPoint d x).1 *
        A.indicator (fun _ => (1 : ℝ≥0∞)) (splitPoint d x).2) ^ p =
      ∫⁻ w : Point (firstDims d) × Point (lastDims d),
        G w.1 ^ p * A.indicator (fun _ => 1) w.2 := by
    rw [← (measurePreserving_splitPoint d).lintegral_comp_emb
      (splitPoint d).measurableEmbedding]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, hind]
  rw [h1, Measure.volume_eq_prod,
    lintegral_prod_mul (hG.pow_const p) (measurable_const.indicator hA).aemeasurable,
    lintegral_indicator_const hA, one_mul,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / p)]

/-- **Tensor domination with a loss** for two dependent sides sharing one free side.
Let `𝓕` be a finite family of rectangles of `ℝ^{d'}`, and let `Q₀, Q`
be rectangles of `ℝ^{d''}` such that every point within distance `L/4` (in each coordinate) of
`Q₀` lies in `Q`. Suppose each `I' ∈ 𝓕` lies in a rectangle `Ĩ'` and has radii `r ≤ t` with
`2r ≤ L`, such that `Ĩ' × C ∈ G` for every product `C` of cubes of side `t`, and
`κ |Ĩ'| t^{|d''|} ≤ |I'| r^{|d''|}`. For `v ∈ Q₀` the open rectangle
`int I' × (cubes of side r centred at v)` lies in `ℝ^{d'} × Q` and in the concentric member
`Ĩ' × (cubes of side t centred at v)` of `G`, so
`M_G(g ⊗ 1_Q)(x', v) ≥ κ M_𝓕 g(x') 1_{Q₀}(v)` for almost every `(x', v)`; the exceptional set is
the union of the boundaries of the members of `𝓕`. -/
theorem tensor_domination_open_loss {G : Set (Rectangle d)}
    {F : Set (Rectangle (firstDims d))} (hF : F.Finite) {Q Q₀ : Rectangle (lastDims d)} {L : ℝ}
    (hQ₀ : ∀ y ∈ rectangle Q₀, ∀ z : Point (lastDims d),
      (∀ j l, |z (finSigmaFinEquiv ⟨j, l⟩) - y (finSigmaFinEquiv ⟨j, l⟩)| ≤ L / 4) →
        z ∈ rectangle Q)
    {κ : ℝ} (hκ : 0 < κ)
    (hcomp : ∀ R' ∈ F, ∃ (R'' : Rectangle (firstDims d)) (r t : ℝ), 0 < r ∧ r ≤ t ∧ 2 * r ≤ L ∧
      openRectangle R' ⊆ openRectangle R'' ∧
      ENNReal.ofReal κ * (volume (openRectangle R'') * ENNReal.ofReal (t ^ ∑ j, lastDims d j)) ≤
        volume (openRectangle R') * ENNReal.ofReal (r ^ ∑ j, lastDims d j) ∧
      ∀ C : Rectangle (lastDims d), HasSides C (fun _ => t) → joinRect d R'' C ∈ G)
    {g : Point (firstDims d) → ℝ} (hg : AEMeasurable g volume) :
    ∀ᵐ x ∂volume, ENNReal.ofReal κ * (setAverageMaximal volume rectangle F g (splitPoint d x).1 *
        (rectangle Q₀).indicator (fun _ => 1) (splitPoint d x).2) ≤
      setAverageMaximal volume openRectangle G
        (tensor d g ((rectangle Q).indicator fun _ => 1)) x := by
  -- The boundaries of the members of `𝓕` form a null set `N'`, and so does `N' × ℝ^{d''}`.
  obtain ⟨N', hN'⟩ : ∃ N' : Set (Point (firstDims d)),
      N' = ⋃ R' ∈ F, rectangle R' \ openRectangle R' := ⟨_, rfl⟩
  have hN'0 : volume N' = 0 := by
    rw [hN']
    exact (measure_biUnion_null_iff hF.countable).2 fun R' _ =>
      (ae_eq_set.1 (openRectangle_ae_eq R')).2
  have hae : ∀ᵐ x ∂(volume : Measure (Point d)), (splitPoint d x).1 ∉ N' := by
    rw [ae_iff]
    have hset : {x : Point d | ¬(splitPoint d x).1 ∉ N'} =
        splitPoint d ⁻¹' (N' ×ˢ Set.univ) := by
      ext x
      simp
    rw [hset, volume_splitPoint_preimage, hN'0, zero_mul]
  filter_upwards [hae] with x hx
  by_cases hy : (splitPoint d x).2 ∈ rectangle Q₀
  swap
  · rw [Set.indicator_of_notMem hy, mul_zero, mul_zero]
    exact zero_le
  rw [Set.indicator_of_mem hy, mul_one]
  -- It suffices to compare with each average in `M_𝓕 g(x')`.
  have key : ∀ R' ∈ F, (splitPoint d x).1 ∈ rectangle R' →
      ENNReal.ofReal κ * ((∫⁻ z in rectangle R', ENNReal.ofReal |g z|) / volume (rectangle R')) ≤
        setAverageMaximal volume openRectangle G
          (tensor d g ((rectangle Q).indicator fun _ => 1)) x := by
    intro R' hR' hxR'
    have hxo : (splitPoint d x).1 ∈ openRectangle R' := by
      by_contra h
      exact hx (hN' ▸ Set.mem_biUnion hR' ⟨hxR', h⟩)
    obtain ⟨R'', r, t, hr, hrt, hrL, hsub, hvol, hmem⟩ := hcomp R' hR'
    have ht : 0 < t := hr.trans_le hrt
    set y := (splitPoint d x).2 with hydef
    -- The cubes `C` of side `r` and `C'` of side `t` centred at the blocks of `y`.
    obtain ⟨C, hCl, hCu⟩ : ∃ C : Rectangle (lastDims d),
        (∀ j l, (C j).lower l = y (finSigmaFinEquiv ⟨j, l⟩) - r / 2) ∧
          ∀ j l, (C j).upper l = y (finSigmaFinEquiv ⟨j, l⟩) + r / 2 :=
      ⟨fun j => ⟨fun l => y (finSigmaFinEquiv ⟨j, l⟩) - r / 2,
        fun l => y (finSigmaFinEquiv ⟨j, l⟩) + r / 2, fun l => by linarith⟩,
        fun _ _ => rfl, fun _ _ => rfl⟩
    obtain ⟨C', hC'l, hC'u⟩ : ∃ C' : Rectangle (lastDims d),
        (∀ j l, (C' j).lower l = y (finSigmaFinEquiv ⟨j, l⟩) - t / 2) ∧
          ∀ j l, (C' j).upper l = y (finSigmaFinEquiv ⟨j, l⟩) + t / 2 :=
      ⟨fun j => ⟨fun l => y (finSigmaFinEquiv ⟨j, l⟩) - t / 2,
        fun l => y (finSigmaFinEquiv ⟨j, l⟩) + t / 2, fun l => by linarith⟩,
        fun _ _ => rfl, fun _ _ => rfl⟩
    have hCs : HasSides C (fun _ => r) := fun j l => by
      simp only [hCl, hCu]
      ring
    have hC's : HasSides C' (fun _ => t) := fun j l => by
      simp only [hC'l, hC'u]
      ring
    -- `C` lies in `Q`, since `y ∈ Q₀` and `r/2 ≤ L/4`, and in `C'`, since `r ≤ t`.
    have hCQ : openRectangle C ⊆ rectangle Q := by
      intro z hz
      refine hQ₀ y hy z fun j l => ?_
      have h1 := hz j l
      rw [hCl, hCu] at h1
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2]
    have hCC' : openRectangle C ⊆ openRectangle C' := by
      intro z hz j l
      have h1 := hz j l
      rw [hCl, hCu] at h1
      rw [hC'l, hC'u]
      constructor <;> linarith [h1.1, h1.2]
    have hyC' : y ∈ openRectangle C' := by
      intro j l
      rw [hC'l, hC'u]
      constructor <;> linarith
    have hxR : x ∈ openRectangle (joinRect d R'' C') := by
      rw [openRectangle_joinRect]
      exact ⟨hsub hxo, hyC'⟩
    refine le_trans ?_ (le_setAverageMaximal (hmem C' hC's) hxR)
    -- The average over `R'` is the average of `|g ⊗ 1_Q|` over `int R' × C`.
    have hav := average_tensor_indicator (d := d) (A' := openRectangle R')
      (volume_openRectangle_ne_zero C) (volume_openRectangle_ne_top C)
      (measurableSet_rectangle Q) hCQ hg
    rw [average_openRectangle] at hav
    rw [← hav, openRectangle_joinRect, volume_splitPoint_preimage, volume_splitPoint_preimage,
      volume_openRectangle_of_hasSides_const hr.le hCs,
      volume_openRectangle_of_hasSides_const ht.le hC's]
    have hK0 : ENNReal.ofReal κ ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]
      exact hκ
    calc ENNReal.ofReal κ * ((∫⁻ z in splitPoint d ⁻¹' (openRectangle R' ×ˢ openRectangle C),
            ENNReal.ofReal |tensor d g ((rectangle Q).indicator fun _ => 1) z|) /
          (volume (openRectangle R') * ENNReal.ofReal (r ^ ∑ j, lastDims d j)))
        ≤ ENNReal.ofReal κ * ((∫⁻ z in splitPoint d ⁻¹' (openRectangle R' ×ˢ openRectangle C),
            ENNReal.ofReal |tensor d g ((rectangle Q).indicator fun _ => 1) z|) /
          (ENNReal.ofReal κ * (volume (openRectangle R'') *
            ENNReal.ofReal (t ^ ∑ j, lastDims d j)))) :=
          mul_le_mul' le_rfl (ENNReal.div_le_div_left hvol _)
      _ = (∫⁻ z in splitPoint d ⁻¹' (openRectangle R' ×ˢ openRectangle C),
            ENNReal.ofReal |tensor d g ((rectangle Q).indicator fun _ => 1) z|) /
          (volume (openRectangle R'') * ENNReal.ofReal (t ^ ∑ j, lastDims d j)) := by
          rw [← mul_div_assoc, ENNReal.mul_div_mul_left _ _ hK0 ENNReal.ofReal_ne_top]
      _ ≤ (∫⁻ z in splitPoint d ⁻¹' (openRectangle R'' ×ˢ openRectangle C'),
            ENNReal.ofReal |tensor d g ((rectangle Q).indicator fun _ => 1) z|) /
          (volume (openRectangle R'') * ENNReal.ofReal (t ^ ∑ j, lastDims d j)) :=
          ENNReal.div_le_div_right (lintegral_mono_set
            (Set.preimage_mono (Set.prod_mono hsub hCC'))) _
  calc ENNReal.ofReal κ * setAverageMaximal volume rectangle F g (splitPoint d x).1
      = ⨆ R' ∈ F, ⨆ (_ : (splitPoint d x).1 ∈ rectangle R'), ENNReal.ofReal κ *
          ((∫⁻ z in rectangle R', ENNReal.ofReal |g z|) / volume (rectangle R')) := by
        simp only [setAverageMaximal, ENNReal.mul_iSup]
    _ ≤ _ := iSup₂_le fun R' hR' => iSup_le fun hxR' => key R' hR' hxR'

/-- **Comparison of operator norms with a loss** (the norm step in the proof of
the example with two dependent sides sharing one free side; the model is step (ii) of the lower bound from the free sides). If
`M_G(g ⊗ 1_Q) ≥ κ M_𝓕 g ⊗ 1_{Q₀}` almost everywhere for every measurable `g`, and
`|Q| = 2^{|d''|} |Q₀|`, then every bound `‖M_G f‖_p ≤ B ‖f‖_p` on `L^p(ℝ^d)` gives
`‖M_𝓕 g‖_p ≤ κ⁻¹ 2^{|d''|/p} B ‖g‖_p` on `L^p(ℝ^{d'})`. -/
theorem tensor_norm_comparison_of_loss {S : Rectangle d → Set (Point d)} {G : Set (Rectangle d)}
    {F : Set (Rectangle (firstDims d))} (hF : F.Finite) (Q Q₀ : Rectangle (lastDims d))
    (hQQ₀ : volume (rectangle Q) =
      ENNReal.ofReal ((2 : ℝ) ^ ∑ j, lastDims d j) * volume (rectangle Q₀))
    {κ : ℝ} (hκ : 0 < κ)
    (hdom : ∀ g : Point (firstDims d) → ℝ, AEMeasurable g volume → ∀ᵐ x ∂volume,
      ENNReal.ofReal κ * (setAverageMaximal volume rectangle F g (splitPoint d x).1 *
          (rectangle Q₀).indicator (fun _ => 1) (splitPoint d x).2) ≤
        setAverageMaximal volume S G (tensor d g ((rectangle Q).indicator fun _ => 1)) x)
    {p B : ℝ} (hp : 1 < p)
    (hB : ∀ f : Point d → ℝ, MemLp f (ENNReal.ofReal p) volume →
      eLpNorm (setAverageMaximal volume S G f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal p) volume)
    (g : Point (firstDims d) → ℝ) (hg : MemLp g (ENNReal.ofReal p) volume) :
    eLpNorm (setAverageMaximal volume rectangle F g) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (κ⁻¹ * ((2 : ℝ) ^ (((∑ j, lastDims d j : ℕ) : ℝ) / p) * B)) *
        eLpNorm g (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  have hMg : Measurable (setAverageMaximal volume rectangle F g) :=
    measurable_setAverageMaximal measurableSet_rectangle hF.countable g
  have hV0 := Continuous.volume_rectangle_ne_zero Q₀
  have hVtop := Continuous.volume_rectangle_ne_top Q₀
  have hV1 : volume (rectangle Q₀) ^ (1 / p) ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.2 hV0) hVtop).ne'
  have hV2 : volume (rectangle Q₀) ^ (1 / p) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hVtop
  have hK0 : ENNReal.ofReal κ ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact hκ
  -- `‖g ⊗ 1_Q‖_p = ‖g‖_p |Q|^{1/p}`, so `g ⊗ 1_Q ∈ L^p`.
  have hT := eLpNorm_tensor_indicator_real hg.aestronglyMeasurable (measurableSet_rectangle Q) hp0
  have hTmem : MemLp (tensor d g ((rectangle Q).indicator fun _ => 1)) (ENNReal.ofReal p)
      volume := by
    rw [memLp_iff, hT]
    exact ENNReal.mul_lt_top (memLp_iff.1 hg)
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) (Continuous.volume_rectangle_ne_top Q))
  -- `κ ‖M_𝓕 g‖_p |Q₀|^{1/p} = ‖κ M_𝓕 g ⊗ 1_{Q₀}‖_p ≤ ‖M_G(g ⊗ 1_Q)‖_p`.
  have hPmeas : Measurable (fun x : Point d => setAverageMaximal volume rectangle F g
      (splitPoint d x).1 * (rectangle Q₀).indicator (fun _ => (1 : ℝ≥0∞)) (splitPoint d x).2) :=
    ((hMg.comp measurable_fst).mul ((measurable_const.indicator
      (measurableSet_rectangle Q₀)).comp measurable_snd)).comp (splitPoint d).measurable
  have hL : ENNReal.ofReal κ *
        (eLpNorm (setAverageMaximal volume rectangle F g) (ENNReal.ofReal p) volume *
          volume (rectangle Q₀) ^ (1 / p)) ≤
      eLpNorm (setAverageMaximal volume S G (tensor d g ((rectangle Q).indicator fun _ => 1)))
        (ENNReal.ofReal p) volume := by
    rw [← eLpNorm_splitPoint_mul_indicator hMg.aemeasurable (measurableSet_rectangle Q₀) hp0,
      ← eLpNorm_const_mul_ennreal hPmeas.aemeasurable (ENNReal.ofReal κ) hp0]
    refine eLpNorm_mono_eNorm_ae ?_ ?_
    · exact (measurable_const.mul hPmeas).aestronglyMeasurable
    · filter_upwards [hdom g hg.aestronglyMeasurable.aemeasurable] with x hx
      simpa only [eNorm_eq_self] using hx
  -- `|Q|^{1/p} = 2^{|d''|/p} |Q₀|^{1/p}`.
  have hQV : volume (rectangle Q) ^ (1 / p) =
      ENNReal.ofReal ((2 : ℝ) ^ (((∑ j, lastDims d j : ℕ) : ℝ) / p)) *
        volume (rectangle Q₀) ^ (1 / p) := by
    rw [hQQ₀, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    congr 3
    ring
  have hchain := hL.trans (hB _ hTmem)
  rw [hT, hQV] at hchain
  refine (ENNReal.mul_le_mul_iff_left hV1 hV2).1 ?_
  calc eLpNorm (setAverageMaximal volume rectangle F g) (ENNReal.ofReal p) volume *
        volume (rectangle Q₀) ^ (1 / p)
      = (ENNReal.ofReal κ)⁻¹ * (ENNReal.ofReal κ *
          (eLpNorm (setAverageMaximal volume rectangle F g) (ENNReal.ofReal p) volume *
            volume (rectangle Q₀) ^ (1 / p))) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hK0 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal κ)⁻¹ * (ENNReal.ofReal B * (eLpNorm g (ENNReal.ofReal p) volume *
          (ENNReal.ofReal ((2 : ℝ) ^ (((∑ j, lastDims d j : ℕ) : ℝ) / p)) *
            volume (rectangle Q₀) ^ (1 / p)))) := mul_le_mul' le_rfl hchain
    _ = ENNReal.ofReal (κ⁻¹ * ((2 : ℝ) ^ (((∑ j, lastDims d j : ℕ) : ℝ) / p) * B)) *
          eLpNorm g (ENNReal.ofReal p) volume * volume (rectangle Q₀) ^ (1 / p) := by
        rw [ENNReal.ofReal_mul (inv_nonneg.2 hκ.le), ENNReal.ofReal_inv_of_pos hκ,
          ENNReal.ofReal_mul (by positivity)]
        ring

/-- **Norms and the supremum over `𝓕`, with dilations and a loss**. Suppose
that for every finite family `𝓕` of the first `k` grids there are block dilations `δ_λ` and
rectangles `Q₀, Q` with `|Q| = 2^{|d''|} |Q₀|` such that
`M_G(g ⊗ 1_Q) ≥ κ M_{δ_λ 𝓕} g ⊗ 1_{Q₀}` almost everywhere. Since `‖M_{δ_λ 𝓕}‖ = ‖M_𝓕‖`
(`lpBound_of_lpBound_dilateRect`), a lower bound `c` for the full `k`-parameter grid gives the
lower bound `κ 2^{-|d''|} c` for `M_G`. -/
theorem normLowerBound_of_dilated_tensor_dominations {S : Rectangle d → Set (Point d)}
    {G : Set (Rectangle d)} (D' : ∀ i, CubeGrid (firstDims d i)) {p c κ : ℝ} (hp : 1 < p)
    (hc : 0 ≤ c) (hκ : 0 < κ)
    (hfull : NormLowerBound volume rectangle (gridRectangles D') p c)
    (hdom : ∀ F ⊆ gridRectangles D', F.Finite → ∃ (lam : Fin k → ℝ) (hlam : ∀ i, 0 < lam i)
      (Q Q₀ : Rectangle (lastDims d)),
      volume (rectangle Q) =
        ENNReal.ofReal ((2 : ℝ) ^ ∑ j, lastDims d j) * volume (rectangle Q₀) ∧
      ∀ g : Point (firstDims d) → ℝ, AEMeasurable g volume → ∀ᵐ x ∂volume,
        ENNReal.ofReal κ * (setAverageMaximal volume rectangle (dilateRect lam hlam '' F) g
            (splitPoint d x).1 * (rectangle Q₀).indicator (fun _ => 1) (splitPoint d x).2) ≤
          setAverageMaximal volume S G (tensor d g ((rectangle Q).indicator fun _ => 1)) x) :
    NormLowerBound volume S G p (κ * (((2 : ℝ) ^ ∑ j, lastDims d j)⁻¹ * c)) := by
  intro B hB
  have hp0 : 0 < p := by linarith
  have hcmp : c ≤ κ⁻¹ * ((2 : ℝ) ^ (((∑ j, lastDims d j : ℕ) : ℝ) / p) * B) :=
    hfull _ (exhaustion_by_finite D' hp0 fun F hFsub hFfin g hg => by
      obtain ⟨lam, hlam, Q, Q₀, hQQ₀, hQ⟩ := hdom F hFsub hFfin
      exact lpBound_of_lpBound_dilateRect lam hlam
        (fun f hf => tensor_norm_comparison_of_loss (hFfin.image _) Q Q₀ hQQ₀ hκ hQ hp hB f hf)
        g hg)
  have h2 : (2 : ℝ) ^ (((∑ j, lastDims d j : ℕ) : ℝ) / p) ≤ (2 : ℝ) ^ ∑ j, lastDims d j := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (div_le_self (Nat.cast_nonneg _) hp.le)
  have hpos : 0 < (2 : ℝ) ^ (((∑ j, lastDims d j : ℕ) : ℝ) / p) := by positivity
  have h1 : κ * c ≤ (2 : ℝ) ^ (((∑ j, lastDims d j : ℕ) : ℝ) / p) * B := by
    calc κ * c ≤ κ * (κ⁻¹ * ((2 : ℝ) ^ (((∑ j, lastDims d j : ℕ) : ℝ) / p) * B)) :=
          mul_le_mul_of_nonneg_left hcmp hκ.le
      _ = (2 : ℝ) ^ (((∑ j, lastDims d j : ℕ) : ℝ) / p) * B := by field_simp
  calc κ * (((2 : ℝ) ^ ∑ j, lastDims d j)⁻¹ * c)
      = ((2 : ℝ) ^ ∑ j, lastDims d j)⁻¹ * (κ * c) := by ring
    _ ≤ ((2 : ℝ) ^ (((∑ j, lastDims d j : ℕ) : ℝ) / p))⁻¹ * (κ * c) :=
        mul_le_mul_of_nonneg_right (inv_anti₀ hpos h2) (mul_nonneg hκ.le hc)
    _ ≤ ((2 : ℝ) ^ (((∑ j, lastDims d j : ℕ) : ℝ) / p))⁻¹ *
          ((2 : ℝ) ^ (((∑ j, lastDims d j : ℕ) : ℝ) / p) * B) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = B := by field_simp

end Loss

/-! ## The tensor test for the uncoupled completion -/

section Core

/-- **Tensor domination for the uncoupled completion**, with factor `2` written last.
Let `ℝ^d` have `k` free factors followed by one
auxiliary factor `d''`, and let `i₀, i₁, i₂` be three distinct free factors. Suppose `φ, ψ` have
the completion of Soria's Proposition 6, and that `S` contains, for every positive side tuple
`w` of the free factors with `φ(s,t) = w_{i₁}` and `ψ(s,t) = w_{i₂}`, the tuple obtained by
replacing `w_{i₀}` by `s` and appending `t`. Then for every finite family `𝓕` of the first `k`
dyadic grids there are dilations `δ_λ` and cubes `Q₀ ⊆ Q` with `|Q| = 2^{|d''|} |Q₀|` and
`M_{𝓡(S)}(g ⊗ 1_Q) ≥ 2^{-d_{i₀}} 6^{-|d''|} M_{δ_λ 𝓕} g ⊗ 1_{Q₀}` almost everywhere.

`soria_finite_dilation_embedding` dilates the factors `i₀, i₁, i₂` by `(A, B, C)` so that the
sides `(x, y, z)` of every member of `δ𝓕` satisfy `0 < x < z < y < 1`, and supplies
`s ∈ [x, 2x]`, `t ∈ [1/x, 6/x]` with `φ(s,t) = y`, `ψ(s,t) = z`,
`s^{d_{i₀}} t^{|d''|} ≤ 2^{d_{i₀}} 6^{|d''|} x^{d_{i₀}} x^{-|d''|}`, and a common side
`L ≥ 2/x`. For `J ∈ δ𝓕`, the concentric enlargement `J̃` of `J` in factor `i₀` to side `s`,
completed by a cube of side `t`, has side tuple in `S`, and
`|J̃| t^{|d''|} ≤ 2^{d_{i₀}} 6^{|d''|} |J| x^{-|d''|}`; `tensor_domination_open_loss` applies
with `r = 1/x`, `Q = (-L/2, L/2]^{d''}` and `Q₀ = (-L/4, L/4]^{d''}`. -/
theorem uncoupled_tensor_dominations {k : ℕ} (d : Fin (k + 1) → ℕ) (i₀ i₁ i₂ : Fin k)
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) {S : Set (Fin (k + 1) → ℝ)}
    {φ ψ : ℝ → ℝ → ℝ}
    (hscales : ∀ {x y z : ℝ}, 0 < x → x < z → z < y → y < 1 →
      ∃ s ∈ Set.Icc x (2 * x), ∃ t ∈ Set.Icc (1 / x) (6 / x), φ s t = y ∧ ψ s t = z)
    (hS : ∀ (w : Fin k → ℝ) (s t : ℝ), (∀ i, 0 < w i) → 0 < s → 0 < t → φ s t = w i₁ →
      ψ s t = w i₂ → ∃ v ∈ S, (∀ i, v (Fin.castAdd 1 i) = Function.update w i₀ s i) ∧
        v (Fin.natAdd k 0) = t) :
    ∀ F ⊆ gridRectangles (d := firstDims d) (fun _ => Endpoint.shiftedGrid fun _ => 0),
      F.Finite → ∃ (lam : Fin k → ℝ) (hlam : ∀ i, 0 < lam i) (Q Q₀ : Rectangle (lastDims d)),
      volume (rectangle Q) =
        ENNReal.ofReal ((2 : ℝ) ^ ∑ j, lastDims d j) * volume (rectangle Q₀) ∧
      ∀ g : Point (firstDims d) → ℝ, AEMeasurable g volume → ∀ᵐ x ∂volume,
        ENNReal.ofReal ((2 : ℝ) ^ firstDims d i₀ * 6 ^ (∑ j, lastDims d j))⁻¹ *
          (setAverageMaximal volume rectangle (dilateRect lam hlam '' F) g
            (splitPoint d x).1 * (rectangle Q₀).indicator (fun _ => 1) (splitPoint d x).2) ≤
          setAverageMaximal volume openRectangle (scaleRectangles S)
            (tensor d g ((rectangle Q).indicator fun _ => 1)) x := by
  have hκ : 0 < ((2 : ℝ) ^ firstDims d i₀ * 6 ^ (∑ j, lastDims d j))⁻¹ := by positivity
  intro F hFsub hFfin
  -- The side lengths `w(I')` of the members of `𝓕`.
  have hside : ∀ R' ∈ F, ∃ w : Fin k → ℝ, (∀ i, 0 < w i) ∧ HasSides R' w := by
    intro R' hR'
    choose a ha using hFsub hR'
    exact ⟨fun i => (2 : ℝ) ^ a i, fun i => by positivity,
      fun i l => (Endpoint.shiftedGrid fun _ => 0).side_length _ _ (ha i) l⟩
  choose! w hwpos hw using hside
  -- The common dilations `(A, B, C)`, completions and cube side `L` of the finite embedding.
  obtain ⟨A, hA, B, hB, C, hC, L, hL, hemb⟩ :=
    Zygmund.DyadicFamilies.SoriaEmbedding.soria_finite_dilation_embedding hFfin.toFinset
      (fun R' => w R' i₀) (fun R' => w R' i₁) (fun R' => w R' i₂)
      (fun R' hR' => ⟨hwpos R' (hFfin.mem_toFinset.1 hR') i₀,
        hwpos R' (hFfin.mem_toFinset.1 hR') i₁, hwpos R' (hFfin.mem_toFinset.1 hR') i₂⟩)
      φ ψ hscales (firstDims d i₀) (∑ j, lastDims d j)
  obtain ⟨lam, hlam0, hlam1, hlam2, hlam⟩ : ∃ lam : Fin k → ℝ, lam i₀ = A ∧ lam i₁ = B ∧
      lam i₂ = C ∧ ∀ i, 0 < lam i := by
    refine ⟨fun i => if i = i₀ then A else if i = i₁ then B else if i = i₂ then C else 1,
      by simp, by simp [h01.symm], by simp [h02.symm, h12.symm], fun i => ?_⟩
    dsimp only
    split_ifs
    exacts [hA, hB, hC, one_pos]
  -- `Q = (-L/2, L/2]^{d''}` and `Q₀ = (-L/4, L/4]^{d''}`.
  obtain ⟨Q, hQl, hQu⟩ : ∃ Q : Rectangle (lastDims d),
      (∀ j l, (Q j).lower l = -(L / 2)) ∧ ∀ j l, (Q j).upper l = L / 2 :=
    ⟨fun _ => ⟨fun _ => -(L / 2), fun _ => L / 2, fun _ => by linarith⟩,
      fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨Q₀, hQ₀l, hQ₀u⟩ : ∃ Q₀ : Rectangle (lastDims d),
      (∀ j l, (Q₀ j).lower l = -(L / 4)) ∧ ∀ j l, (Q₀ j).upper l = L / 4 :=
    ⟨fun _ => ⟨fun _ => -(L / 4), fun _ => L / 4, fun _ => by linarith⟩,
      fun _ _ => rfl, fun _ _ => rfl⟩
  refine ⟨lam, hlam, Q, Q₀, ?_, fun g hg => ?_⟩
  · rw [volume_rectangle_of_hasSides_const (t := L) hL.le (fun j l => by
        simp only [hQl, hQu]
        ring),
      volume_rectangle_of_hasSides_const (t := L / 2) (by positivity) (fun j l => by
        simp only [hQ₀l, hQ₀u]
        ring),
      ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    congr 2
    ring
  refine tensor_domination_open_loss (hFfin.image _) (L := L) ?_ hκ ?_ hg
  · -- Points within `L/4` of `Q₀` lie in `Q`.
    intro y hy z hz j l
    have h1 := hy j l
    have h2 := hz j l
    rw [hQ₀l, hQ₀u] at h1
    rw [hQl, hQu]
    rw [abs_le] at h2
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  rintro J ⟨R', hR', rfl⟩
  have hE := hemb R' (hFfin.mem_toFinset.2 hR')
  dsimp only at hE
  obtain ⟨hx0, -, -, -, ⟨s, hs, t, ht, hφ, hψ, hvol⟩, hLx, -⟩ := hE
  have hs0 : 0 < s := hx0.trans_le hs.1
  have ht0 : 0 < t := (one_div_pos.2 hx0).trans_le ht.1
  -- The dilated member `J = δ_λ I'` has sides `λᵢ wᵢ(I')`.
  have hJ : HasSides (dilateRect lam hlam R') (fun i => lam i * w R' i) :=
    hasSides_dilateRect lam hlam (hw R' hR')
  -- Its concentric enlargement `J̃` in factor `i₀` to the cube of side `s`.
  obtain ⟨Jt, hJt0, hJtne⟩ : ∃ Jt : Rectangle (firstDims d),
      (∀ l, (Jt i₀).lower l = ((dilateRect lam hlam R' i₀).lower l +
          (dilateRect lam hlam R' i₀).upper l) / 2 - s / 2 ∧
        (Jt i₀).upper l = ((dilateRect lam hlam R' i₀).lower l +
          (dilateRect lam hlam R' i₀).upper l) / 2 + s / 2) ∧
      ∀ i, i ≠ i₀ → Jt i = dilateRect lam hlam R' i :=
    ⟨Function.update (dilateRect lam hlam R') i₀
        ⟨fun l => ((dilateRect lam hlam R' i₀).lower l +
            (dilateRect lam hlam R' i₀).upper l) / 2 - s / 2,
          fun l => ((dilateRect lam hlam R' i₀).lower l +
            (dilateRect lam hlam R' i₀).upper l) / 2 + s / 2, fun l => by linarith⟩,
      fun l => by simp, fun i hi => by simp [hi]⟩
  have hJts : HasSides Jt (Function.update (fun i => lam i * w R' i) i₀ s) := by
    intro i l
    rcases eq_or_ne i i₀ with rfl | hi
    · rw [(hJt0 l).1, (hJt0 l).2, Function.update_self]
      ring
    · rw [hJtne i hi, Function.update_of_ne hi]
      exact hJ i l
  refine ⟨Jt, 1 / (A * w R' i₀), t, one_div_pos.2 hx0, ht.1, by rw [mul_one_div]; exact hLx,
    ?_, ?_, ?_⟩
  · -- `int J ⊆ int J̃`, since `s ≥ x`.
    intro z hz i l
    have h1 := hz i l
    rcases eq_or_ne i i₀ with rfl | hi
    · rw [(hJt0 l).1, (hJt0 l).2]
      have h2 := hJ i l
      have h3 := hs.1
      simp only [hlam0] at h2
      constructor <;> linarith [h1.1, h1.2]
    · rw [hJtne i hi]
      exact h1
  · -- `κ |J̃| t^{|d''|} ≤ |J| x^{-|d''|}`.
    rw [volume_openRectangle_of_hasSides hJ, volume_openRectangle_of_hasSides hJts,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ (fun i => ENNReal.ofReal (lam i * w R' i) ^ firstDims d i)
        (Finset.mem_univ i₀),
      Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)],
      Function.update_self, hlam0]
    generalize ∏ i ∈ Finset.univ.erase i₀, ENNReal.ofReal (lam i * w R' i) ^ firstDims d i = P
    have hreal : ((2 : ℝ) ^ firstDims d i₀ * 6 ^ (∑ j, lastDims d j))⁻¹ *
        (s ^ firstDims d i₀ * t ^ ∑ j, lastDims d j) ≤
          (A * w R' i₀) ^ firstDims d i₀ * (1 / (A * w R' i₀)) ^ ∑ j, lastDims d j := by
      rw [inv_mul_le_iff₀ (by positivity)]
      exact hvol
    calc ENNReal.ofReal ((2 : ℝ) ^ firstDims d i₀ * 6 ^ (∑ j, lastDims d j))⁻¹ *
          (ENNReal.ofReal s ^ firstDims d i₀ * P * ENNReal.ofReal (t ^ ∑ j, lastDims d j))
        = ENNReal.ofReal (((2 : ℝ) ^ firstDims d i₀ * 6 ^ (∑ j, lastDims d j))⁻¹ *
            (s ^ firstDims d i₀ * t ^ ∑ j, lastDims d j)) * P := by
          rw [ENNReal.ofReal_mul hκ.le, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_pow hs0.le]
          ring
      _ ≤ ENNReal.ofReal ((A * w R' i₀) ^ firstDims d i₀ *
            (1 / (A * w R' i₀)) ^ ∑ j, lastDims d j) * P :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hreal) le_rfl
      _ = ENNReal.ofReal (A * w R' i₀) ^ firstDims d i₀ * P *
            ENNReal.ofReal ((1 / (A * w R' i₀)) ^ ∑ j, lastDims d j) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hx0.le]
          ring
  · -- `J̃ × C ∈ 𝓡(S)` for every product `C` of cubes of side `t`.
    intro C' hC'
    obtain ⟨v, hvS, hv1, hv2⟩ := hS (fun i => lam i * w R' i) s t
      (fun i => mul_pos (hlam i) (hwpos R' hR' i)) hs0 ht0
      (by simp only [hlam1]; exact hφ) (by simp only [hlam2]; exact hψ)
    refine ⟨v, hvS, fun i => ?_⟩
    refine Fin.addCases (fun i l => ?_) (fun j l => ?_) i
    · rw [joinRect_castAdd, hv1 i]
      exact hJts i l
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      rw [joinRect_natAdd, hv2]
      exact hC' 0 l

/-- **The tensor test in permuted coordinates, `1 < p ≤ 2`**. Under the
hypotheses of `uncoupled_tensor_dominations`, `‖M_{𝓡(S)}‖_{L^p → L^p} ≥ c (p')^k` for
`1 < p ≤ 2`, with `c = 2^{-d_{i₀}} 6^{-|d''|} 2^{-|d''|} c₀` depending only on `d`, where `c₀`
is the constant of the `k`-parameter strong maximal operator (`strongMaximal_lower`). -/
theorem normLower_uncoupled_core {k : ℕ} (d : Fin (k + 1) → ℕ) (hd : ∀ i, 0 < d i)
    (i₀ i₁ i₂ : Fin k) (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : Set (Fin (k + 1) → ℝ)) (φ ψ : ℝ → ℝ → ℝ),
      (∀ {x y z : ℝ}, 0 < x → x < z → z < y → y < 1 →
        ∃ s ∈ Set.Icc x (2 * x), ∃ t ∈ Set.Icc (1 / x) (6 / x), φ s t = y ∧ ψ s t = z) →
      (∀ (w : Fin k → ℝ) (s t : ℝ), (∀ i, 0 < w i) → 0 < s → 0 < t → φ s t = w i₁ →
        ψ s t = w i₂ → ∃ v ∈ S, (∀ i, v (Fin.castAdd 1 i) = Function.update w i₀ s i) ∧
          v (Fin.natAdd k 0) = t) →
      ∀ p : ℝ, 1 < p → p ≤ 2 →
        NormLowerBound volume openRectangle (scaleRectangles (d := d) S) p
          (c * (p / (p - 1)) ^ k) := by
  obtain ⟨c₀, hc₀, hfull⟩ := strongMaximal_lower (firstDims d) (fun i => hd _) (Fin.pos i₀)
  have hκ : 0 < ((2 : ℝ) ^ firstDims d i₀ * 6 ^ (∑ j, lastDims d j))⁻¹ := by positivity
  refine ⟨((2 : ℝ) ^ firstDims d i₀ * 6 ^ (∑ j, lastDims d j))⁻¹ *
    (((2 : ℝ) ^ ∑ j, lastDims d j)⁻¹ * c₀), by positivity, ?_⟩
  intro S φ ψ hscales hS p hp1 hp2
  have h := normLowerBound_of_dilated_tensor_dominations (S := openRectangle)
    (G := scaleRectangles S) (fun i => Endpoint.shiftedGrid fun _ => 0) hp1
    (by positivity) hκ (hfull (fun i => Endpoint.shiftedGrid fun _ => 0) p hp1 hp2)
    (uncoupled_tensor_dominations d i₀ i₁ i₂ h01 h02 h12 hscales hS)
  convert h using 1
  ring

/-- **Testing on one grid rectangle** (last paragraph of the proof of the lower bound from the free sides). For every product grid and `p > 1`, the maximal operator of the full grid has
`L^p` norm at least `1`, since `M 1_R ≥ 1_R` for a grid rectangle `R`.
-/
theorem gridRectangles_normLowerBound_one {k : ℕ} {e : Fin k → ℕ} (D : ∀ i, CubeGrid (e i))
    {p : ℝ} (hp : 1 < p) : NormLowerBound volume rectangle (gridRectangles D) p 1 := by
  intro B hB
  choose Q hQ _ using fun i => (D i).covers 0 0
  have hR : Q ∈ gridRectangles D := fun i => ⟨0, hQ i⟩
  have hp0 : 0 < p := by linarith
  have hRm := measurableSet_rectangle Q
  have hf : MemLp ((rectangle Q).indicator fun _ => (1 : ℝ)) (ENNReal.ofReal p) volume :=
    memLp_indicator_const _ hRm.nullMeasurableSet 1
      (Or.inr (Continuous.volume_rectangle_ne_top Q))
  have hind : ∀ x, ‖(rectangle Q).indicator (fun _ => (1 : ℝ)) x‖ₑ ^ p =
      (rectangle Q).indicator (fun _ => (1 : ℝ≥0∞)) x := by
    intro x
    by_cases hx : x ∈ rectangle Q <;> simp [hx, ENNReal.zero_rpow_of_pos hp0]
  have hint : ∫⁻ x, ‖(rectangle Q).indicator (fun _ => (1 : ℝ)) x‖ₑ ^ p =
      volume (rectangle Q) := by
    simp_rw [hind]
    rw [lintegral_indicator_const hRm, one_mul]
  -- The average of `1_R` over `R` is `1`.
  have havg : (∫⁻ y in rectangle Q, ENNReal.ofReal |(rectangle Q).indicator (fun _ => (1 : ℝ)) y|) /
      volume (rectangle Q) = 1 := by
    have h1 : ∀ y, ENNReal.ofReal |(rectangle Q).indicator (fun _ => (1 : ℝ)) y| =
        (rectangle Q).indicator (fun _ => (1 : ℝ≥0∞)) y := by
      intro y
      by_cases hy : y ∈ rectangle Q <;> simp [hy]
    simp_rw [h1]
    rw [lintegral_indicator_const hRm, one_mul, Measure.restrict_apply hRm, Set.inter_self,
      ENNReal.div_self (Continuous.volume_rectangle_ne_zero Q)
        (Continuous.volume_rectangle_ne_top Q)]
  have hlow : ENNReal.ofReal 1 * ∫⁻ x, ‖(rectangle Q).indicator (fun _ => (1 : ℝ)) x‖ₑ ^ p ≤
      ∫⁻ x, setAverageMaximal volume rectangle (gridRectangles D)
        ((rectangle Q).indicator fun _ => (1 : ℝ)) x ^ p := by
    rw [ENNReal.ofReal_one, one_mul]
    refine lintegral_mono fun x => ?_
    rw [hind]
    by_cases hx : x ∈ rectangle Q
    · rw [Set.indicator_of_mem hx]
      have hM := le_setAverageMaximal (μ := volume) (S := rectangle)
        (f := (rectangle Q).indicator fun _ => (1 : ℝ)) hR hx
      rw [havg] at hM
      calc (1 : ℝ≥0∞) = 1 ^ p := (ENNReal.one_rpow p).symm
        _ ≤ _ := ENNReal.rpow_le_rpow hM hp0.le
    · rw [Set.indicator_of_notMem hx]
      exact zero_le
  have h := rpow_le_of_lintegral_le hp one_pos hf.aestronglyMeasurable
    (by rw [hint]; exact Continuous.volume_rectangle_ne_zero Q)
    (by rw [hint]; exact Continuous.volume_rectangle_ne_top Q) hlow (hB _ hf)
  rwa [Real.one_rpow] at h

/-- **The tensor test in permuted coordinates, all `1 < p < ∞`** (the proof of the lower bound from the free sides). For `p > 2` the full grid is replaced by
testing on one grid rectangle (`gridRectangles_normLowerBound_one`), and `(p')^k ≤ 2^k`.
-/
theorem normLower_uncoupled_core_all {k : ℕ} (d : Fin (k + 1) → ℕ) (hd : ∀ i, 0 < d i)
    (i₀ i₁ i₂ : Fin k) (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : Set (Fin (k + 1) → ℝ)) (φ ψ : ℝ → ℝ → ℝ),
      (∀ {x y z : ℝ}, 0 < x → x < z → z < y → y < 1 →
        ∃ s ∈ Set.Icc x (2 * x), ∃ t ∈ Set.Icc (1 / x) (6 / x), φ s t = y ∧ ψ s t = z) →
      (∀ (w : Fin k → ℝ) (s t : ℝ), (∀ i, 0 < w i) → 0 < s → 0 < t → φ s t = w i₁ →
        ψ s t = w i₂ → ∃ v ∈ S, (∀ i, v (Fin.castAdd 1 i) = Function.update w i₀ s i) ∧
          v (Fin.natAdd k 0) = t) →
      ∀ p : ℝ, 1 < p →
        NormLowerBound volume openRectangle (scaleRectangles (d := d) S) p
          (c * (p / (p - 1)) ^ k) := by
  obtain ⟨c₁, hc₁, h₁⟩ := normLower_uncoupled_core d hd i₀ i₁ i₂ h01 h02 h12
  have hκ : 0 < ((2 : ℝ) ^ firstDims d i₀ * 6 ^ (∑ j, lastDims d j))⁻¹ := by positivity
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℝ, c₂ = ((2 : ℝ) ^ firstDims d i₀ * 6 ^ (∑ j, lastDims d j))⁻¹ *
      (((2 : ℝ) ^ ∑ j, lastDims d j)⁻¹ * 1) / 2 ^ k := ⟨_, rfl⟩
  have hc₂pos : 0 < c₂ := by
    rw [hc₂]
    positivity
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂pos, ?_⟩
  intro S φ ψ hscales hS p hp1
  have hq0 : 0 ≤ (p / (p - 1)) ^ k := pow_nonneg (div_nonneg (by linarith) (by linarith)) k
  rcases le_or_gt p 2 with hp2 | hp2
  · intro B hB
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hq0)
      (h₁ S φ ψ hscales hS p hp1 hp2 B hB)
  · intro B hB
    have h := normLowerBound_of_dilated_tensor_dominations (S := openRectangle)
      (G := scaleRectangles S) (fun i => Endpoint.shiftedGrid fun _ => 0) hp1 zero_le_one hκ
      (gridRectangles_normLowerBound_one _ hp1)
      (uncoupled_tensor_dominations d i₀ i₁ i₂ h01 h02 h12 hscales hS) B hB
    have hq : p / (p - 1) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    calc min c₁ c₂ * (p / (p - 1)) ^ k ≤ c₂ * 2 ^ k :=
          mul_le_mul (min_le_right _ _)
            (pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) hq k) hq0 hc₂pos.le
      _ = ((2 : ℝ) ^ firstDims d i₀ * 6 ^ (∑ j, lastDims d j))⁻¹ *
          (((2 : ℝ) ^ ∑ j, lastDims d j)⁻¹ * 1) := by
          rw [hc₂]
          field_simp
      _ ≤ B := h

end Core

/-! ## Four and five factors -/

/-- The block permutation listing the five factors in the order `1, 3, 4, 5, 2`:
`(s ∘ σ) = (s₁, s₃, s₄, s₅, s₂)`. -/
def sigmaFive : Equiv.Perm (Fin 5) where
  toFun := ![0, 2, 3, 4, 1]
  invFun := ![0, 4, 1, 2, 3]
  left_inv := by
    intro i
    fin_cases i <;> rfl
  right_inv := by
    intro i
    fin_cases i <;> rfl

/-- The block permutation listing the four factors in the order `1, 3, 4, 2`:
`(s ∘ σ) = (s₁, s₃, s₄, s₂)`. -/
def sigmaFour : Equiv.Perm (Fin 4) where
  toFun := ![0, 2, 3, 1]
  invFun := ![0, 3, 1, 2]
  left_inv := by
    intro i
    fin_cases i <;> rfl
  right_inv := by
    intro i
    fin_cases i <;> rfl

/-- In the order `1, 3, 4, 5, 2`, the tuple `(s, t, φ(s,t), ψ(s,t), u)` is
`(s, φ(s,t), ψ(s,t), u, t)`: replacing the first free side by `s` and appending `t`. -/
theorem perm_completion_five {S : Set (Fin 5 → ℝ)} {φ ψ : ℝ → ℝ → ℝ}
    (hS : ∀ s t u : ℝ, 0 < s → 0 < t → 0 < u → ![s, t, φ s t, ψ s t, u] ∈ S)
    (w : Fin 4 → ℝ) (s t : ℝ) (hw : ∀ i, 0 < w i) (hs : 0 < s) (ht : 0 < t)
    (hφ : φ s t = w 1) (hψ : ψ s t = w 2) :
    ∃ v ∈ (fun s => s ∘ sigmaFive) '' S,
      (∀ i, v (Fin.castAdd 1 i) = Function.update w 0 s i) ∧ v (Fin.natAdd 4 (0 : Fin 1)) = t := by
  refine ⟨![s, t, φ s t, ψ s t, w 3] ∘ sigmaFive, ⟨_, hS s t (w 3) hs ht (hw 3), rfl⟩,
    fun i => ?_, rfl⟩
  fin_cases i
  · rfl
  · exact hφ
  · exact hψ
  · rfl

/-- In the order `1, 3, 4, 2`, the tuple `(s, t, φ(s,t), ψ(s,t))` is `(s, φ(s,t), ψ(s,t), t)`:
replacing the first free side by `s` and appending `t`. -/
theorem perm_completion_four {S : Set (Fin 4 → ℝ)} {φ ψ : ℝ → ℝ → ℝ}
    (hS : ∀ s t : ℝ, 0 < s → 0 < t → ![s, t, φ s t, ψ s t] ∈ S)
    (w : Fin 3 → ℝ) (s t : ℝ) (_hw : ∀ i, 0 < w i) (hs : 0 < s) (ht : 0 < t)
    (hφ : φ s t = w 1) (hψ : ψ s t = w 2) :
    ∃ v ∈ (fun s => s ∘ sigmaFour) '' S,
      (∀ i, v (Fin.castAdd 1 i) = Function.update w 0 s i) ∧ v (Fin.natAdd 3 (0 : Fin 1)) = t := by
  refine ⟨![s, t, φ s t, ψ s t] ∘ sigmaFour, ⟨_, hS s t hs ht, rfl⟩, fun i => ?_, rfl⟩
  fin_cases i
  · rfl
  · exact hφ
  · exact hψ

/-- **Five factors** (the example with two dependent sides sharing one free side, lower bound for `𝓡⁺`). If `φ, ψ`
have the completion of Soria's Proposition 6 and `S` contains every tuple
`(s, t, φ(s,t), ψ(s,t), u)` with `s, t, u > 0`, then for Lebesgue measure
`‖M_{𝓡(S)}‖_{L^p → L^p} ≥ c (p')^4` for `1 < p ≤ 2`, with `c > 0` depending only on `d`.
The free factors are `1, 3, 4, 5`; factor `2` carries the auxiliary cube. -/
theorem normLower_five_of_completion (d : Fin 5 → ℕ) (hd : ∀ i, 0 < d i) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : Set (Fin 5 → ℝ)) (φ ψ : ℝ → ℝ → ℝ),
      (∀ {x y z : ℝ}, 0 < x → x < z → z < y → y < 1 →
        ∃ s ∈ Set.Icc x (2 * x), ∃ t ∈ Set.Icc (1 / x) (6 / x), φ s t = y ∧ ψ s t = z) →
      (∀ s t u : ℝ, 0 < s → 0 < t → 0 < u → ![s, t, φ s t, ψ s t, u] ∈ S) →
      ∀ p : ℝ, 1 < p → p ≤ 2 →
        NormLowerBound volume openRectangle (scaleRectangles (d := d) S) p
          (c * (p / (p - 1)) ^ 4) := by
  obtain ⟨c, hc, h⟩ := normLower_uncoupled_core (k := 4) (fun i => d (sigmaFive i))
    (fun i => hd _) 0 1 2 (by decide) (by decide) (by decide)
  refine ⟨c, hc, fun S φ ψ hscales hS p hp1 hp2 => normLowerBound_of_perm sigmaFive ?_⟩
  rw [image_permRect_scaleRectangles]
  exact h _ φ ψ hscales (perm_completion_five hS) p hp1 hp2

/-- **Five factors, all `1 < p < ∞`**: the bound of `normLower_five_of_completion` for every
`p > 1` (the range of the strong bound with power growth in p′). -/
theorem normLower_five_of_completion_all (d : Fin 5 → ℕ) (hd : ∀ i, 0 < d i) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : Set (Fin 5 → ℝ)) (φ ψ : ℝ → ℝ → ℝ),
      (∀ {x y z : ℝ}, 0 < x → x < z → z < y → y < 1 →
        ∃ s ∈ Set.Icc x (2 * x), ∃ t ∈ Set.Icc (1 / x) (6 / x), φ s t = y ∧ ψ s t = z) →
      (∀ s t u : ℝ, 0 < s → 0 < t → 0 < u → ![s, t, φ s t, ψ s t, u] ∈ S) →
      ∀ p : ℝ, 1 < p →
        NormLowerBound volume openRectangle (scaleRectangles (d := d) S) p
          (c * (p / (p - 1)) ^ 4) := by
  obtain ⟨c, hc, h⟩ := normLower_uncoupled_core_all (k := 4) (fun i => d (sigmaFive i))
    (fun i => hd _) 0 1 2 (by decide) (by decide) (by decide)
  refine ⟨c, hc, fun S φ ψ hscales hS p hp1 => normLowerBound_of_perm sigmaFive ?_⟩
  rw [image_permRect_scaleRectangles]
  exact h _ φ ψ hscales (perm_completion_five hS) p hp1

/-- **Four factors** (the example with two dependent sides sharing one free side, lower bound for `𝓡(S)`). If `φ, ψ` have
the completion of Soria's Proposition 6 and `S` contains every tuple `(s, t, φ(s,t), ψ(s,t))`
with `s, t > 0`, then for Lebesgue measure `‖M_{𝓡(S)}‖_{L^p → L^p} ≥ c (p')^3` for
`1 < p ≤ 2`, with `c > 0` depending only on `d`. The free factors are `1, 3, 4`; factor `2`
carries the auxiliary cube. -/
theorem normLower_four_of_completion (d : Fin 4 → ℕ) (hd : ∀ i, 0 < d i) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : Set (Fin 4 → ℝ)) (φ ψ : ℝ → ℝ → ℝ),
      (∀ {x y z : ℝ}, 0 < x → x < z → z < y → y < 1 →
        ∃ s ∈ Set.Icc x (2 * x), ∃ t ∈ Set.Icc (1 / x) (6 / x), φ s t = y ∧ ψ s t = z) →
      (∀ s t : ℝ, 0 < s → 0 < t → ![s, t, φ s t, ψ s t] ∈ S) →
      ∀ p : ℝ, 1 < p → p ≤ 2 →
        NormLowerBound volume openRectangle (scaleRectangles (d := d) S) p
          (c * (p / (p - 1)) ^ 3) := by
  obtain ⟨c, hc, h⟩ := normLower_uncoupled_core (k := 3) (fun i => d (sigmaFour i))
    (fun i => hd _) 0 1 2 (by decide) (by decide) (by decide)
  refine ⟨c, hc, fun S φ ψ hscales hS p hp1 hp2 => normLowerBound_of_perm sigmaFour ?_⟩
  rw [image_permRect_scaleRectangles]
  exact h _ φ ψ hscales (perm_completion_four hS) p hp1 hp2

/-- **Four factors, all `1 < p < ∞`**: the bound of `normLower_four_of_completion` for every
`p > 1` (the range of the strong bound with power growth in p′). -/
theorem normLower_four_of_completion_all (d : Fin 4 → ℕ) (hd : ∀ i, 0 < d i) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : Set (Fin 4 → ℝ)) (φ ψ : ℝ → ℝ → ℝ),
      (∀ {x y z : ℝ}, 0 < x → x < z → z < y → y < 1 →
        ∃ s ∈ Set.Icc x (2 * x), ∃ t ∈ Set.Icc (1 / x) (6 / x), φ s t = y ∧ ψ s t = z) →
      (∀ s t : ℝ, 0 < s → 0 < t → ![s, t, φ s t, ψ s t] ∈ S) →
      ∀ p : ℝ, 1 < p →
        NormLowerBound volume openRectangle (scaleRectangles (d := d) S) p
          (c * (p / (p - 1)) ^ 3) := by
  obtain ⟨c, hc, h⟩ := normLower_uncoupled_core_all (k := 3) (fun i => d (sigmaFour i))
    (fun i => hd _) 0 1 2 (by decide) (by decide) (by decide)
  refine ⟨c, hc, fun S φ ψ hscales hS p hp1 => normLowerBound_of_perm sigmaFour ?_⟩
  rw [image_permRect_scaleRectangles]
  exact h _ φ ψ hscales (perm_completion_four hS) p hp1

end

end Zygmund.DyadicFamilies.HalfOpen.Uncoupled
