module

public import Zygmund.Counting.FiniteFamilies.Maximal
public import Zygmund.DyadicFamilies.Estimates.Tail
public import Zygmund.Weights.SetDensity

/-!
# Local overlap for arbitrary subfamilies of a grid

The local overlap estimate for an arbitrary subfamily `𝒢 ⊆ ℰ`.

For finite families, `localOverlap_for_finiteFamilies` gives the local overlap bound. The case of small
mutual overlap is `LabelCounting.sum_densityFamily_le_widthCount`. In the sparse case
the upper rectangular weight density bound gives Lebesgue pieces
`|E_I| ≥ η_μ |I|`, the Lebesgue `q = 2` duality estimate with `‖M_𝒟‖_{2→2}` orders
`𝒢_K(E)` as in the order by total labels with `D_μ = η_μ⁻² ‖M_𝒟‖²_{2→2}`, and with
`n = ⌈D_μ/ρ_μ⌉` Chebyshev's inequality in Lebesgue measure gives `|U_{I_a}| ≤ ρ_μ |I_a|`.

As at the start of the proof, monotone convergence in the sum over `I` reduces
the general case to finite families: every finite `ℱ ⊆ 𝒢_K(E)` is a finite subfamily of `𝒢`
with `ℱ_K(E) = ℱ`, it inherits small mutual overlap or `1/2`-sparseness from `𝒢`, and the
finite estimate bounds `∑_{I ∈ ℱ} μ(E ∩ I)` with the same constants.
-/

open MeasureTheory
open scoped ENNReal Classical

@[expose] public section

namespace Zygmund.DyadicFamilies.HalfOpen

open Zygmund.RectangleGeometry Zygmund.Weighted Zygmund.DyadicFamilies.LabelCounting

noncomputable section

variable {m : ℕ}

/-- A finite family contained in `𝒢_K(E)` is its own density subfamily. -/
theorem densityFamily_eq_self {d : Fin m → ℕ} {μ : Measure (Point d)} {S : Set (Point d)}
    {K : ℝ} {G : Set (Rectangle d)} {F : Finset (Rectangle d)}
    (hF : (F : Set (Rectangle d)) ⊆ densitySubfamily μ S K G) :
    densityFamily μ S K F = F :=
  Finset.filter_true_of_mem fun _ hI => (hF hI).2

/-! ## Lebesgue pieces and the order by total labels

For a family that is `1/2`-sparse with respect to `μ = w dx`, the upper comparison of
the rectangular weight density inequalities, `μ(E)/μ(R) ≤ C (|E|/|R|)^δ` with `δ = ε/(1+ε)`, makes each sparse piece
large in Lebesgue measure: `1/2 ≤ C (|E_I|/|I|)^δ` gives `|E_I| ≥ η_μ |I|` with
`η_μ = (2C)^{-1/δ}`. Every subfamily `ℋ` inherits these disjoint pieces, and the Lebesgue
`q = 2` duality estimate of the passage from strong L^p to sparse overlap, with `L = ‖M_ℋ‖_{L² → L²}`, gives
`∑_{J ∈ ℋ} ∫_J h_ℋ dx = ‖h_ℋ‖₂² ≤ η_μ⁻² L² |sh ℋ| ≤ η_μ⁻² L² ∑_{J ∈ ℋ} |J|`. Hence some
`J ∈ ℋ` has `∑_{J' ∈ ℋ ∖ {J}} |J ∩ J'| ≤ η_μ⁻² L² |J|`; choosing it first and repeating
orders the family. With `n ≥ D_μ/ρ`, Chebyshev's inequality in Lebesgue measure then bounds
`|I ∩ {h_ℋ ≥ n}|` by `ρ |I|`. -/

section LebesgueOrdering

variable {d : Fin m → ℕ}

/-- If `1/2 ≤ C a^δ` with `C, δ > 0` and `a ≥ 0`, then `(2C)^{-1/δ} ≤ a`. -/
theorem rpow_neg_le_of_half_le_mul {C δ a : ℝ} (hC : 0 < C) (hδ : 0 < δ) (ha : 0 ≤ a)
    (h : 1 / 2 ≤ C * a ^ δ) : (2 * C) ^ (-(1 / δ)) ≤ a := by
  have h1 : (2 * C)⁻¹ ≤ a ^ δ := by
    rw [show (2 * C)⁻¹ = (1 / 2) / C by field_simp, div_le_iff₀' hC]
    exact h
  calc (2 * C) ^ (-(1 / δ)) = ((2 * C)⁻¹) ^ (1 / δ) := by
        rw [Real.rpow_neg (by positivity), Real.inv_rpow (by positivity)]
    _ ≤ (a ^ δ) ^ (1 / δ) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
    _ = a := by rw [one_div, Real.rpow_rpow_inv ha hδ.ne']

/-- **Lebesgue pieces of a sparse family**. If `𝒢` is `1/2`-sparse with
respect to `μ = w dx` and every `R ∈ 𝒢` satisfies the reverse Hölder inequality
`⟨w^{1+ε}⟩_R^{1/(1+ε)} ≤ C ⟨w⟩_R`, then `𝒢` is `(2C)^{-(1+ε)/ε}`-sparse for Lebesgue measure.
The measurable pieces have full `μ`-measure in their original sets. -/
theorem volumeSparse_of_measureSparse {w : Point d → ℝ} (hw : IsWeight w) {ε C : ℝ}
    (hε : 0 < ε) (hC : 0 < C) {G : Set (Rectangle d)}
    (hRH : ∀ R ∈ G, measureAverage volume R (fun x => ENNReal.ofReal (w x ^ (1 + ε))) ^
        (1 / (1 + ε)) ≤ ENNReal.ofReal C * measureAverage volume R (fun x => ENNReal.ofReal (w x)))
    (hsp : MeasureSparse (weightedMeasure w) (1 / 2) G) :
    MeasureSparse volume ((2 * C) ^ (-((1 + ε) / ε))) G := by
  classical
  obtain ⟨E, hE, hdisj⟩ := hsp
  set μ := weightedMeasure w with hμ
  set F : Rectangle d → Set (Point d) := fun R =>
    if h : NullMeasurableSet (E R) μ then Classical.choose h.exists_measurable_subset_ae_eq
    else ∅ with hFdef
  have hF : ∀ R ∈ G, F R ⊆ E R ∧ MeasurableSet (F R) ∧ μ (F R) = μ (E R) := by
    intro R hR
    have h := (hE R hR).1
    obtain ⟨hsub, hmeas, hae⟩ := Classical.choose_spec h.exists_measurable_subset_ae_eq
    simp only [hFdef, h, ↓reduceDIte]
    exact ⟨hsub, hmeas, measure_congr hae⟩
  refine ⟨F, fun R hR => ?_, fun R hR S hS hRS => (hdisj hR hS hRS).mono (hF R hR).1 (hF S hS).1⟩
  obtain ⟨hFE, hFm, hFμ⟩ := hF R hR
  have hFR : F R ⊆ rectangle R := hFE.trans (hE R hR).2.1
  refine ⟨hFm.nullMeasurableSet, hFR, ?_⟩
  have hδ : 0 < ε / (1 + ε) := div_pos hε (by linarith)
  have hμ0 := weightedMeasure_rectangle_ne_zero hw R
  have hμt := weightedMeasure_rectangle_ne_top hw.2 R
  have hV0 := volume_rectangle_ne_zero R
  have hVt := volume_rectangle_ne_top R
  -- `1/2 ≤ μ(F)/μ(R) ≤ C (|F|/|R|)^δ`.
  have hhalf : ENNReal.ofReal (1 / 2) ≤ μ (F R) / μ (rectangle R) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hμ0) (Or.inl hμt), hFμ]
    exact (hE R hR).2.2
  have hup := hhalf.trans (weightedMeasure_div_le_of_reverseHolder hw hε (hRH R hR) hFm hFR)
  set x := volume (F R) / volume (rectangle R) with hx
  have hxt : x ≠ ⊤ := ENNReal.div_ne_top (measure_ne_top_of_subset hFR hVt) hV0
  have hxeq : x = ENNReal.ofReal x.toReal := (ENNReal.ofReal_toReal hxt).symm
  rw [hxeq, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hδ.le,
    ← ENNReal.ofReal_mul hC.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hup
  have hη := rpow_neg_le_of_half_le_mul hC hδ ENNReal.toReal_nonneg hup
  rw [one_div_div] at hη
  calc ENNReal.ofReal ((2 * C) ^ (-((1 + ε) / ε))) * volume (rectangle R)
      ≤ ENNReal.ofReal x.toReal * volume (rectangle R) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal hη) le_rfl
    _ = volume (F R) := by rw [← hxeq, hx, ENNReal.div_mul_cancel hV0 hVt]

/-- **The `q = 2` duality estimate** for an `η`-sparse countable family with
`‖M_{𝒢,μ}‖_{L²(μ)} ≤ L`: `∫ h_𝒢² dμ ≤ η⁻² L² μ(sh 𝒢)`. -/
theorem lintegral_overlap_sq_le_of_sparse {μ : Measure (Point d)} {G : Set (Rectangle d)}
    (hG : G.Countable) {eta L : ℝ} (heta : 0 < eta) (hL : 0 < L)
    (hsp : MeasureSparse μ eta G) (hmax : MaximalBound μ G 2 L) (hS : μ (shadow G) ≠ ⊤) :
    ∫⁻ x, overlap G x * overlap G x ∂μ ≤
      ENNReal.ofReal (eta⁻¹ ^ 2 * L ^ 2) * μ (shadow G) := by
  rcases eq_or_ne (μ (shadow G)) 0 with hS0 | hS0
  · have h0 : overlap G =ᵐ[μ] 0 :=
      ae_iff.2 (measure_mono_null (setOf_overlap_ne_zero_subset G) hS0)
    have h00 : (fun x => overlap G x * overlap G x) =ᵐ[μ] 0 := by
      filter_upwards [h0] with x hx
      simp [hx]
    rw [lintegral_congr_ae h00]
    simp
  have hmax' : MaximalBound μ G (2 / (2 - 1)) L := by norm_num; exact hmax
  have h := eLpNorm_overlap_le_of_maximalBound_conj hG hL heta hsp (by norm_num) hmax' hS0 hS
  rw [eLpNorm_ofReal_eq_lintegral (measurable_overlap hG).aemeasurable (by norm_num)] at h
  have hsq : ∫⁻ x, overlap G x * overlap G x ∂μ = ∫⁻ x, overlap G x ^ (2 : ℝ) ∂μ := by
    refine lintegral_congr fun x => ?_
    rw [ENNReal.rpow_two, pow_two]
  rw [hsq]
  have h2 := ENNReal.rpow_le_rpow h (show (0 : ℝ) ≤ 2 by norm_num)
  rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at h2
  refine h2.trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 heta.le) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg hL.le (by norm_num)]
  rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [Real.rpow_two, Real.rpow_two]

/-- **One step in the ordering by total labels**. In a nonempty finite `ℋ` that is
`η`-sparse for Lebesgue measure with `‖M_ℋ‖_{L² → L²} ≤ L`, some `J ∈ ℋ` has
`∑_{J' ∈ ℋ ∖ {J}} |J ∩ J'| ≤ η⁻² L² |J|`. -/
theorem exists_sum_inter_le_of_volumeSparse {eta L : ℝ} (heta : 0 < eta) (hL : 0 < L)
    (H : Finset (Rectangle d)) (hne : H.Nonempty)
    (hsp : MeasureSparse volume eta (H : Set (Rectangle d)))
    (hmax : MaximalBound volume (H : Set (Rectangle d)) 2 L) :
    ∃ J ∈ H, ∑ J' ∈ H.erase J, volume (rectangle J ∩ rectangle J') ≤
      ENNReal.ofReal (eta⁻¹ ^ 2 * L ^ 2) * volume (rectangle J) := by
  have hsh : volume (shadow (H : Set (Rectangle d))) ≤ ∑ J ∈ H, volume (rectangle J) := by
    rw [shadow_eq_biUnion]
    exact measure_biUnion_finset_le H _
  have hShfin : volume (shadow (H : Set (Rectangle d))) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun J _ => volume_rectangle_ne_top J) hsh
  have h := (lintegral_overlap_sq_le_of_sparse H.countable_toSet heta hL hsp hmax hShfin).trans
    (mul_le_mul' le_rfl hsh)
  rw [lintegral_overlap_sq_eq, Finset.mul_sum] at h
  obtain ⟨J, hJ, hJle⟩ : ∃ J ∈ H, ∑ J' ∈ H, volume (rectangle J ∩ rectangle J') ≤
      ENNReal.ofReal (eta⁻¹ ^ 2 * L ^ 2) * volume (rectangle J) := by
    by_contra hcon
    simp only [not_exists, not_and, not_le] at hcon
    exact absurd h (not_le.2 (ENNReal.sum_lt_sum_of_nonempty hne hcon))
  exact ⟨J, hJ, (Finset.sum_le_sum_of_subset (Finset.erase_subset J H)).trans hJle⟩

/-- **Chebyshev in Lebesgue measure**. If `∑_{J ∈ ℋ} |I ∩ J| ≤ D |I|` and
`D ≤ n ρ` with `n ≥ 1`, then `|I ∩ {h_ℋ ≥ n}| ≤ ρ |I|`. -/
theorem volume_multipleSet_le_of_sum (I : Rectangle d) (H : Finset (Rectangle d)) {n : ℕ}
    (hn : 1 ≤ n) {Dμ ρ : ℝ} (hnρ : Dμ ≤ n * ρ)
    (hsum : ∑ J ∈ H, volume (rectangle I ∩ rectangle J) ≤
      ENNReal.ofReal Dμ * volume (rectangle I)) :
    volume (multipleSet I H n) ≤ ENNReal.ofReal ρ * volume (rectangle I) := by
  have hcheb := (natCast_mul_measure_multipleSet_le volume I H n).trans hsum
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hle : (n : ℝ≥0∞) * volume (multipleSet I H n) ≤
      (n : ℝ≥0∞) * (ENNReal.ofReal ρ * volume (rectangle I)) := by
    refine hcheb.trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hnρ) le_rfl
  exact (ENNReal.mul_le_mul_iff_right hn0 (ENNReal.natCast_ne_top n)).1 hle

end LebesgueOrdering

/-! ## The sparse case of the local overlap estimate

For a family `𝒢` whose Lebesgue pieces satisfy `|E_I| ≥ η |I|`, with
`‖M_𝒟‖_{L² → L²} ≤ L` for Lebesgue measure, order `𝒢_K(E) = {I_1, …, I_L}` by
the order by total labels with `D_μ = η⁻² L²`, take for `I_a` the later rectangles
`ℋ_{I_a} = {I_b : b > a}` and an integer `n ≥ D_μ/ρ_μ`. Chebyshev's inequality in Lebesgue
measure gives `|U_{I_a}| ≤ ρ_μ |I_a|`, so the domination estimate for comparable labels
applies, and at a fixed point each label vector occurs at most `n` times among the retained
rectangles. -/

section SparseCase

variable {d : Fin m → ℕ}

/-- **The local overlap estimate, the sparse case**, for a measurable density
`μ = w dx`. Suppose that `𝒢` is `η`-sparse for Lebesgue measure, that
`‖M_𝒟 f‖_{L²} ≤ L ‖f‖_{L²}` for Lebesgue measure, and that `n ≥ 1` satisfies
`η⁻² L² ≤ n ρ`. Then `∑_{I ∈ 𝒢_K} μ(S ∩ I) ≤ 4n N_ℰ(T) μ(S)` with
`T = ⌊C_μ (K + 1)⌋`. -/
theorem sum_densityFamily_le_distinctCount_lebesgue (hSA : SignedAverage d) (hm : 2 ≤ m)
    (hd : ∀ i, 0 < d i) {s : ℝ} (hs : 1 < s) {A : ℝ} (hA : 0 < A) {B₀ δ : ℝ} (hB₀ : 1 ≤ B₀)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hsmall : (m : ℝ) * Real.sqrt B₀ * Real.exp (1 / 2) * ρ ^ (δ / (2 * m)) ≤ 1 / 4)
    {w : Point d → ℝ} (hwm : Measurable w) (hw : IsWeight w)
    (hchar : rectangularCharacteristic s w ≤ ENNReal.ofReal A) (D : ∀ i, CubeGrid (d i))
    (hUC : ∀ i, ∀ᵐ x ∂(volume : Measure (Point d)),
      UpperComparison (fibreMeasure w i x) (D i) B₀ δ)
    {eta L : ℝ} (heta : 0 < eta) (hL : 0 < L)
    (hmax : MaximalBound volume (gridRectangles D) 2 L)
    {E : Set (Rectangle d)} (hE : E ⊆ gridRectangles D) (G : Finset (Rectangle d))
    (hGE : (G : Set (Rectangle d)) ⊆ E) {S : Set (Point d)} (hS : MeasurableSet S)
    (hSf : weightedMeasure w S < ⊤) {K : ℝ} (hK : 0 ≤ K)
    (hsp : MeasureSparse volume eta (G : Set (Rectangle d)))
    {n : ℕ} (hn : 1 ≤ n) (hnρ : eta⁻¹ ^ 2 * L ^ 2 ≤ n * ρ) :
    ∑ I ∈ densityFamily (weightedMeasure w) S K G, weightedMeasure w (S ∩ rectangle I) ≤
      ENNReal.ofReal (4 * n) * (distinctCount E ⌊budgetConst d s A * (K + 1)⌋₊ : ℝ≥0∞) *
        weightedMeasure w S := by
  set μ := weightedMeasure w with hμ
  set GK := densityFamily μ S K G with hGKdef
  set c := budgetConst d s A with hc
  have hc0 : 0 ≤ c := budgetConst_nonneg d s hA
  have hcK : 0 ≤ c * (K + 1) := by positivity
  have hGKG : GK ⊆ G := Finset.filter_subset _ _
  have hgridGK : ∀ J ∈ GK, J ∈ gridRectangles D := fun J hJ =>
    hE (hGE (Finset.mem_coe.2 (hGKG hJ)))
  -- Ordering by total labels in Lebesgue measure, `D_μ = η⁻² L²`: every nonempty
  -- `ℋ ⊆ 𝒢_K` inherits the Lebesgue pieces, and the `q = 2` duality estimate gives a member
  -- `J` with `∑_{J' ∈ ℋ ∖ {J}} |J ∩ J'| ≤ D_μ |J|`.
  obtain ⟨σ, -, hσ⟩ := exists_rank (fun (H' : Finset (Rectangle d)) J =>
      ∑ J' ∈ H'.erase J, volume (rectangle J ∩ rectangle J') ≤
        ENNReal.ofReal (eta⁻¹ ^ 2 * L ^ 2) * volume (rectangle J)) GK
    fun H' hH' hne => exists_sum_inter_le_of_volumeSparse heta hL H' hne
      (MeasureSparse.mono hsp fun J hJ => Finset.mem_coe.2 (hGKG (hH' hJ)))
      (MaximalBound.mono (fun J hJ => hgridGK J (hH' hJ)) H'.countable_toSet hmax)
  set later : Rectangle d → Finset (Rectangle d) := fun I =>
    (GK.filter fun J => σ I ≤ σ J).erase I with hlater
  have hlaterGK : ∀ I, later I ⊆ GK := fun I =>
    (Finset.erase_subset _ _).trans (Finset.filter_subset _ _)
  have hfour : ∀ I ∈ GK, μ (S ∩ rectangle I) ≤ 4 * μ (goodSet w D S I (later I) n c K) := by
    intro I hI
    have hIgrid := hgridGK I hI
    have hdensI := (Finset.mem_filter.1 hI).2
    have hfinI : μ (S ∩ rectangle I) ≠ ⊤ :=
      ne_top_of_le_ne_top hSf.ne (measure_mono Set.inter_subset_left)
    -- The common budget for the labels.
    have hbud : μ (budgetBad w D S I c K) ≤ μ (S ∩ rectangle I) / 2 :=
      weightedMeasure_budget_le hSA hd hs hA hwm hw hchar D hIgrid hS hK hdensI
    -- Chebyshev in Lebesgue measure: `|U_I| ≤ n⁻¹ ∑_{J ∈ ℋ_I} |I ∩ J| ≤ ρ |I|`.
    have hU := volume_multipleSet_le_of_sum I (later I) hn hnρ (hσ I hI)
    -- The inequalities for comparable labels.
    have hdom := weightedMeasure_dominatedSet_le (by omega) hd hw D hB₀ hδ hδ1 hUC hIgrid hS
      (later I) (fun J hJ => hgridGK J (hlaterGK I hJ)) n hρ0 hU
    have hdom' : μ (dominatedSet w D S I (later I) n) ≤ μ (S ∩ rectangle I) / 4 := by
      refine hdom.trans ?_
      rw [← ofReal_quarter_mul]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal hsmall) le_rfl
    exact weightedMeasure_le_four_mul_goodSet hfinI hbud hdom'
  have hmeasY : ∀ I, MeasurableSet (goodSet w D S I (later I) n c K) := fun I =>
    measurableSet_goodSet hwm D hS I _ n c K
  -- At a fixed point each label vector occurs at most `n` times.
  have hcount : ∀ x, (GK.filter fun I => x ∈ goodSet w D S I (later I) n c K).card ≤
      n * distinctCount E ⌊c * (K + 1)⌋₊ := by
    intro x
    set Hx := GK.filter fun I => x ∈ goodSet w D S I (later I) n c K with hHx
    have hmemY : ∀ I ∈ Hx, x ∈ goodSet w D S I (later I) n c K := fun I hI =>
      (Finset.mem_filter.1 hI).2
    have hgood : ∀ I ∈ Hx, x ∈ rectangle I ∧
        ∑ i, labelTau w D S i x I ≤ ENNReal.ofReal (c * (K + 1)) := fun I hI =>
      ⟨(hmemY I hI).1.2, not_lt.1 fun h => (hmemY I hI).2 (Or.inl ⟨(hmemY I hI).1, h⟩)⟩
    have hfinτ : ∀ I ∈ Hx, ∀ i, labelTau w D S i x I ≠ ⊤ := fun I hI i =>
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        ((Finset.single_le_sum (f := fun j => labelTau w D S j x I) (fun _ _ => zero_le)
          (Finset.mem_univ i)).trans (hgood I hI).2)
    obtain ⟨r, hadm, hval⟩ := exists_admissibleLabels (H := Hx)
      (fun I hI => hGE (Finset.mem_coe.2 (hGKG (Finset.mem_filter.1 hI).1))) hcK x hgood
    have hfib : ∀ v ∈ Hx.image (labelVector r),
        (Hx.filter fun I => labelVector r I = v).card ≤ n := by
      intro v hv
      obtain ⟨I₁, hI₁, rfl⟩ := Finset.mem_image.1 hv
      set F := Hx.filter fun I => labelVector r I = labelVector r I₁ with hF
      -- The least `a` with `I_a ∈ 𝒢_x` and `r^x(I_a) = v`.
      obtain ⟨I₀, hI₀F, hmin⟩ := F.exists_min_image σ ⟨I₁, Finset.mem_filter.2 ⟨hI₁, rfl⟩⟩
      obtain ⟨hI₀Hx, hI₀v⟩ := Finset.mem_filter.1 hI₀F
      have hsub : F.erase I₀ ⊆ (later I₀).filter fun J => x ∈ rectangle J ∧
          ∀ i, labelFloor w D S i x I₀ ≤ labelFloor w D S i x J := by
        intro J hJ
        obtain ⟨hne, hJF⟩ := Finset.mem_erase.1 hJ
        obtain ⟨hJHx, hJv⟩ := Finset.mem_filter.1 hJF
        refine Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hne, Finset.mem_filter.2
          ⟨(Finset.mem_filter.1 hJHx).1, hmin J hJF⟩⟩, (hgood J hJHx).1, fun i => ?_⟩
        rw [← hval I₀ hI₀Hx i, ← hval J hJHx i]
        have h := congrFun (hJv.trans hI₀v.symm) i
        exact le_of_eq (congrArg Fin.val h.symm)
      -- `x ∉ X_{I_a}`.
      have hlt : ((later I₀).filter fun J => x ∈ rectangle J ∧
          ∀ i, labelFloor w D S i x I₀ ≤ labelFloor w D S i x J).card < n := by
        by_contra hge
        exact (hmemY I₀ hI₀Hx).2 (Or.inr ⟨(hmemY I₀ hI₀Hx).1, hfinτ I₀ hI₀Hx, not_lt.1 hge⟩)
      have h1 := (Finset.card_le_card hsub).trans_lt hlt
      have h2 := Finset.card_erase_add_one hI₀F
      omega
    calc Hx.card ≤ n * (Hx.image (labelVector r)).card := Finset.card_le_mul_card_image Hx n hfib
      _ ≤ n * distinctCount E ⌊c * (K + 1)⌋₊ :=
          Nat.mul_le_mul_left _ (card_labelImage_le_distinctCount hadm)
  have hpt : ∀ x, ∑ I ∈ GK, (goodSet w D S I (later I) n c K).indicator
      (fun _ => (1 : ℝ≥0∞)) x ≤
      S.indicator (fun _ => ((n * distinctCount E ⌊c * (K + 1)⌋₊ : ℕ) : ℝ≥0∞)) x := by
    intro x
    rw [sum_indicator_eq_card]
    by_cases hxS : x ∈ S
    · rw [Set.indicator_of_mem hxS]
      exact_mod_cast hcount x
    · have h0 : GK.filter (fun I => x ∈ goodSet w D S I (later I) n c K) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun I _ hx => hxS hx.1.1
      rw [h0, Finset.card_empty, Nat.cast_zero]
      exact zero_le
  -- Integrate the pointwise count.
  calc ∑ I ∈ GK, μ (S ∩ rectangle I)
      ≤ ∑ I ∈ GK, 4 * μ (goodSet w D S I (later I) n c K) := Finset.sum_le_sum hfour
    _ = 4 * ∫⁻ x, ∑ I ∈ GK, (goodSet w D S I (later I) n c K).indicator
          (fun _ => (1 : ℝ≥0∞)) x ∂μ := by
        rw [← Finset.mul_sum, lintegral_finsetSum' _ fun I _ =>
          (measurable_const.indicator (hmeasY I)).aemeasurable]
        congr 1
        exact Finset.sum_congr rfl fun I _ => (lintegral_indicator_one (hmeasY I)).symm
    _ ≤ 4 * ∫⁻ x, S.indicator
          (fun _ => ((n * distinctCount E ⌊c * (K + 1)⌋₊ : ℕ) : ℝ≥0∞)) x ∂μ :=
        mul_le_mul' le_rfl (lintegral_mono hpt)
    _ = ENNReal.ofReal (4 * n) * (distinctCount E ⌊c * (K + 1)⌋₊ : ℝ≥0∞) * μ S := by
        rw [lintegral_indicator_const hS, ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_natCast]
        push_cast
        norm_num
        ring

end SparseCase

/-! ## The constants of the local overlap estimate

The conditional density estimates give `B₀, δ`, and `ρ_μ` is fixed by
the signed small-overlap condition, `m √(e B₀) ρ_μ^{δ/(2m)} ≤ 1/4`. In the sparse case the reverse Hölder
inequality gives the upper comparison of the rectangular weight density inequalities with exponent `ε/(1+ε)` and
the Lebesgue pieces `|E_I| ≥ η_μ |I|`, `η_μ = (2C)^{-(1+ε)/ε}`; the product of one-parameter dyadic maximal bounds at
`p = 2` gives `‖M_𝒟‖_{2→2} ≤ 2^m`, so `D_μ = η_μ⁻² 2^{2m}` and `n = ⌈D_μ/ρ_μ⌉`. All of these
depend only on `m, d, s, A`. -/

/-- **Local overlap** (the local overlap estimate), with the sparse case proved through the Lebesgue
pieces and the Lebesgue ordering the order by total labels. -/
theorem localOverlap_for_finiteFamilies (d : Fin m → ℕ) : LocalOverlap d := by
  intro hm hd s hs A
  set A' := max A 1 with hA'
  have hA'0 : 0 < A' := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨B₀, δ, hB₀, hδ, hδ1, hCD⟩ := conditionalDensity d hd s hs A' hA'0
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  -- the signed small-overlap condition.
  obtain ⟨ρ, hρ0, hρhalf, hsmall⟩ := exists_signedRho (κ := (m : ℝ) * Real.sqrt B₀ *
    Real.exp (1 / 2)) (mul_pos (mul_pos hm0 (Real.sqrt_pos.2 (by linarith))) (Real.exp_pos _))
    hδ hm0
  -- The upper comparison of the rectangular weight density inequalities, through the reverse Hölder inequality.
  obtain ⟨ε, CRH, hε, hRH⟩ := Zygmund.Weighted.rectangularReverseHolderPrinciple d hd s hs A'
  set C' := max CRH 1 with hC'
  have hC'0 : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set eta := (2 * C') ^ (-((1 + ε) / ε)) with heta
  have heta0 : 0 < eta := Real.rpow_pos_of_pos (mul_pos two_pos hC'0) _
  -- `‖M_𝒟‖_{2→2} ≤ (2/(2-1))^m` for Lebesgue measure (the product of one-parameter dyadic maximal bounds).
  set L : ℝ := (2 / (2 - 1)) ^ m with hL
  have hL0 : 0 < L := pow_pos (by norm_num) m
  -- `D_μ = η_μ⁻² L²` and `n = ⌈D_μ/ρ_μ⌉`.
  set Dμ := eta⁻¹ ^ 2 * L ^ 2 with hDμ
  have hDμ0 : 0 < Dμ := mul_pos (pow_pos (inv_pos.2 heta0) 2) (pow_pos hL0 2)
  set n := ⌈Dμ / ρ⌉₊ with hn
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (div_pos hDμ0 hρ0)).ne'
  have hnρ : Dμ ≤ n * ρ := by
    have h1 : Dμ / ρ ≤ n := Nat.le_ceil _
    rwa [div_le_iff₀ hρ0] at h1
  refine ⟨ρ, hρ0, hρhalf, budgetConst d s A', 4 * n, ?_⟩
  intro w hw hchar D E hE G hGE S hS hSf K hK
  have hcharA : rectangularCharacteristic s w ≤ ENNReal.ofReal A' :=
    hchar.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  -- A measurable representative.
  obtain ⟨w', hw'm, hw'0, hw'e⟩ := Zygmund.Weighted.IsWeight.exists_measurable_pos_ae_eq hw
  have hw' : IsWeight w' := ⟨hw'0, (locallyIntegrable_iff).2 fun Kc hKc =>
    Integrable.congr (hw.2.integrableOn_isCompact hKc) (ae_restrict_of_ae hw'e.symm)⟩
  have hchar' : rectangularCharacteristic s w' ≤ ENNReal.ofReal A' := by
    rwa [Zygmund.Weighted.rectangularCharacteristic_congr_ae s hw'e]
  have hμ : weightedMeasure w = weightedMeasure w' :=
    Zygmund.Weighted.weightedMeasure_congr_ae hw'e.symm
  have hUC : ∀ i, ∀ᵐ x ∂(volume : Measure (Point d)),
      UpperComparison (fibreMeasure w' i x) (D i) B₀ δ := fun i =>
    (hCD w' hw' hchar' D i).mono fun x hx => hx.2
  rw [hμ] at hSf ⊢
  constructor
  · intro hov
    refine (sum_densityFamily_le_widthCount (signedAverage d) hm hd hs hA'0 hB₀ hδ hδ1 hρ0.le
      hsmall hw'm hw' hchar' D hUC hE G hGE hS hSf hK hov).trans ?_
    refine mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) le_rfl
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  · intro hsp
    -- The Lebesgue pieces `|E_I| ≥ η_μ |I|`.
    have hvsp : MeasureSparse volume eta (G : Set (Rectangle d)) :=
      volumeSparse_of_measureSparse hw' hε hC'0 (fun R hR =>
        (hRH w' hw' hchar' R (gridRectangles_subset_cubeRectangles D (hE (hGE hR)))).trans
          (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl)) hsp
    exact sum_densityFamily_le_distinctCount_lebesgue (signedAverage d) hm hd hs hA'0 hB₀ hδ
      hδ1 hρ0.le hsmall hw'm hw' hchar' D hUC heta0 hL0
      (maximalBound_volume_gridRectangles (by omega) hd D (by norm_num)) hE G hGE hS hSf hK hvsp
      hn1 hnρ

/-! ## Arbitrary subfamilies -/

/-- **Local overlap** (the local overlap estimate) for arbitrary subfamilies `𝒢 ⊆ ℰ ⊆ 𝒟`. -/
theorem countableLocalOverlap (d : Fin m → ℕ) : CountableLocalOverlap d := by
  intro hm hd s hs A
  obtain ⟨ρ, hρ0, hρ12, Cμ, C, h⟩ := localOverlap_for_finiteFamilies d hm hd s hs A
  refine ⟨ρ, hρ0, hρ12, Cμ, C, fun w hw hchar D E hE G hGE S hS hSfin K hK => ?_⟩
  have hsub : ∀ F : Finset (Rectangle d),
      (F : Set (Rectangle d)) ⊆ densitySubfamily (weightedMeasure w) S K G →
      (F : Set (Rectangle d)) ⊆ G := fun F hF => hF.trans fun _ hI => hI.1
  constructor
  · intro hov
    refine tsum_subtype_le_of_finset _ (fun I => weightedMeasure w (S ∩ rectangle I))
      fun F hF => ?_
    have h' := (h w hw hchar D E hE F ((hsub F hF).trans hGE) S hS hSfin K hK).1
      (smallOverlap_mono hov (hsub F hF))
    rwa [densityFamily_eq_self hF] at h'
  · intro hsp
    refine tsum_subtype_le_of_finset _ (fun I => weightedMeasure w (S ∩ rectangle I))
      fun F hF => ?_
    have h' := (h w hw hchar D E hE F ((hsub F hF).trans hGE) S hS hSfin K hK).2
      (measureSparse_mono hsp (hsub F hF))
    rwa [densityFamily_eq_self hF] at h'

/-- **The labels of a single dyadic rectangle**. Take Lebesgue measure
(`w = 1`), `E = J` a grid rectangle and `x ∈ J ⊆ I`. On the `i`th fibre the variance
vanishes on subcubes of `Jⁱ`, and on each of the `log₂(ℓ(Iⁱ)/ℓ(Jⁱ))` strict ancestors of `Jⁱ`
inside `Iⁱ` it equals `2^{dᵢ} - 1`; hence
`τᵢ^x(Iⁱ) = (2^{dᵢ} - 1) log₂(ℓ(Iⁱ)/ℓ(Jⁱ))`. Cubes of `D i` at scale `k` have side `2^k`, so
the logarithm is `k_I - k_J`. -/
def SingleRectangleLabels (d : Fin m → ℕ) : Prop :=
  (∀ i, 0 < d i) → ∀ (D : ∀ i, CubeGrid (d i)) (J I : Rectangle d),
    rectangle J ⊆ rectangle I → ∀ x ∈ rectangle J, ∀ (i : Fin m) (kJ kI : ℤ),
    J i ∈ (D i).cubes kJ → I i ∈ (D i).cubes kI →
      ∑' p : cubesBetween (D i) (block x i) (I i),
          relativeVariance (fibreMeasure (fun _ => (1 : ℝ)) i x) (D i) p.1.1 p.1.2
            (fibreSet (rectangle J) i x) =
        ENNReal.ofReal (((2 : ℝ) ^ d i - 1) * ((kI - kJ : ℤ) : ℝ))

/-! ## The labels of a single dyadic rectangle

For Lebesgue measure and `F = Q` a grid cube of scale `l`, the relative variance
`b_P(Q)` of a grid cube `P ∋ y` with `y ∈ Q` is computed as follows.

* If `P ⊆ Q`, the set `Q` fills `P` and each child, all densities equal `1` and the variance
  vanishes.
* If `Q ⊊ P` (so `P` has scale `k > l`), then `Q` lies in exactly one child `C` of `P` and is
  disjoint from the others. The density ratio is `a_C/a_P = |P|/|C| = 2^n` on `C` and `0` on the
  other children, so the variance identity
  `∑_{J ∈ ch(P)} |Q ∩ J|²/|J| = (|Q ∩ P|²/|P|) (1 + b_P(Q))` gives
  `1 + b_P(Q) = |P|/|C| = 2^n`. -/

section SingleRectangle

open BoxIntegral

variable {n : ℕ}

/-- Lebesgue measure has the density `1`. -/
theorem isDensityMeasure_volume : IsDensityMeasure (volume : Measure (Fin n → ℝ)) :=
  ⟨fun _ => 1, fun _ => one_pos, locallyIntegrable_const 1, by
    simp only [ENNReal.ofReal_one]
    exact withDensity_one.symm⟩

/-- For `w = 1` every fibre measure is Lebesgue measure. -/
theorem fibreMeasure_one {d : Fin m → ℕ} (i : Fin m) (x : Point d) :
    fibreMeasure (fun _ => (1 : ℝ)) i x = volume := by
  simp only [fibreMeasure, ENNReal.ofReal_one]
  exact withDensity_one

/-- If `P ⊆ F`, every density of `F` on `P` and its children is `1`, so `b^ν_P(F) = 0`. -/
theorem relativeVariance_eq_zero_of_subset {ν : Measure (Fin n → ℝ)} (hν : IsDensityMeasure ν)
    (D : CubeGrid n) (k : ℤ) {P : Box (Fin n)} {F : Set (Fin n → ℝ)}
    (hPF : (P : Set (Fin n → ℝ)) ⊆ F) : relativeVariance ν D k P F = 0 := by
  have hone : ∀ X : Box (Fin n), (X : Set (Fin n → ℝ)) ⊆ F → cubeAverage ν F X = 1 :=
    fun X hX => by
      rw [LabelCounting.cubeAverage, Set.inter_eq_right.2 hX,
        ENNReal.div_self (hν.box_pos X).ne' (hν.box_ne_top X)]
  unfold relativeVariance
  split_ifs with h0
  · rfl
  · have hterm : ∀ J : children D k P, ν J * ENNReal.ofReal
        (((cubeAverage ν F J).toReal - (cubeAverage ν F P).toReal) ^ 2) = 0 := fun J => by
      rw [hone J.1 (J.2.2.trans hPF), hone P hPF]
      simp
    rw [(tsum_congr hterm).trans tsum_zero, ENNReal.zero_div]

/-- **The variance on a strict ancestor.** For Lebesgue measure, a grid cube `Q` of scale `l`
and a grid cube `P ⊇ Q` of scale `k > l`, `b_P(Q) = 2^n - 1`. -/
theorem relativeVariance_volume_of_ssubset (D : CubeGrid n) {k l : ℤ} {P Q : Box (Fin n)}
    (hP : P ∈ D.cubes k) (hQ : Q ∈ D.cubes l) (hlk : l < k)
    (hQP : (Q : Set (Fin n → ℝ)) ⊆ P) :
    relativeVariance volume D k P Q = ENNReal.ofReal (2 ^ n - 1) := by
  have hν := isDensityMeasure_volume (n := n)
  have hQu : Q.upper ∈ (Q : Set (Fin n → ℝ)) := (Box.mem_coe _).2 Q.upper_mem
  -- The child `C` of `P` containing `Q`.
  obtain ⟨C, hC, hyC⟩ := D.covers (k - 1) Q.upper
  have hQC : (Q : Set (Fin n → ℝ)) ⊆ C :=
    Zygmund.Weighted.CubeGrid.subset_of_le D hQ hC (by omega) ⟨Q.upper, hQu, hyC⟩
  have hCP : (C : Set (Fin n → ℝ)) ⊆ P :=
    Zygmund.Weighted.CubeGrid.subset_of_le D hC hP (by omega) ⟨Q.upper, hyC, hQP hQu⟩
  have hmem : ∀ J, J ∈ (Prepartition.splitCenter P).boxes ↔ J ∈ children D k P := fun J => by
    rw [children_eq_boxes D hP]
    exact Finset.mem_coe.symm
  have hCch : C ∈ (Prepartition.splitCenter P).boxes :=
    (hmem C).2 (show C ∈ D.cubes (k - 1) ∧ (C : Set (Fin n → ℝ)) ⊆ P from ⟨hC, hCP⟩)
  have hQP' : (Q : Set (Fin n → ℝ)) ∩ P = Q := Set.inter_eq_left.2 hQP
  have hpos : 0 < volume ((Q : Set (Fin n → ℝ)) ∩ P) := by
    rw [hQP']
    exact hν.box_pos Q
  have h := sum_children_sq_eq hν D hP (measurableSet_box_coe Q) hpos
  -- Only the child `C` meets `Q`.
  have hsum : ∑ J ∈ (Prepartition.splitCenter P).boxes,
      (volume ((Q : Set (Fin n → ℝ)) ∩ J)).toReal ^ 2 / (volume (J : Set (Fin n → ℝ))).toReal =
      (volume (Q : Set (Fin n → ℝ))).toReal ^ 2 / (volume (C : Set (Fin n → ℝ))).toReal := by
    rw [Finset.sum_eq_single C]
    · rw [Set.inter_eq_left.2 hQC]
    · intro J hJ hJC
      have hJ' : J ∈ D.cubes (k - 1) := ((hmem J).1 hJ).1
      have hdisj : Disjoint (Q : Set (Fin n → ℝ)) J :=
        ((D.pairwise_disjoint (k - 1) hJ' hC hJC).mono_right hQC).symm
      rw [Set.disjoint_iff_inter_eq_empty.1 hdisj, measure_empty]
      simp
    · intro h'
      exact absurd hCch h'
  rw [hsum, hQP'] at h
  -- The volumes: `|P| = 2^n |C|`.
  have hvol : ∀ {j : ℤ} {X : Box (Fin n)}, X ∈ D.cubes j →
      (volume (X : Set (Fin n → ℝ))).toReal = ((2 : ℝ) ^ j) ^ n := fun hX => by
    rw [Zygmund.Weighted.volume_cube_eq D hX, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (zpow_nonneg (by norm_num) _)]
  have h2k : (2 : ℝ) ^ k = 2 * 2 ^ (k - 1) := by
    rw [zpow_sub_one₀ two_ne_zero]
    ring
  have hPC : (volume (P : Set (Fin n → ℝ))).toReal =
      2 ^ n * (volume (C : Set (Fin n → ℝ))).toReal := by
    rw [hvol hP, hvol hC, h2k, mul_pow]
  have hC0 : 0 < (volume (C : Set (Fin n → ℝ))).toReal :=
    ENNReal.toReal_pos (hν.box_pos C).ne' (hν.box_ne_top C)
  have hQ0 : 0 < (volume (Q : Set (Fin n → ℝ))).toReal :=
    ENNReal.toReal_pos (hν.box_pos Q).ne' (hν.box_ne_top Q)
  rw [hPC] at h
  set b := (relativeVariance volume D k P (Q : Set (Fin n → ℝ))).toReal with hb
  set X := (volume (Q : Set (Fin n → ℝ))).toReal ^ 2 /
    (2 ^ n * (volume (C : Set (Fin n → ℝ))).toReal) with hX
  have hX0 : X ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 hQ0.ne') (mul_ne_zero (pow_ne_zero n two_ne_zero) hC0.ne')
  have hlhs : (volume (Q : Set (Fin n → ℝ))).toReal ^ 2 / (volume (C : Set (Fin n → ℝ))).toReal =
      X * 2 ^ n := by
    rw [hX]
    field_simp [hC0.ne']
  rw [hlhs] at h
  have h1b : 1 + b = 2 ^ n := (mul_left_cancel₀ hX0 h).symm
  rw [← ENNReal.ofReal_toReal (relativeVariance_ne_top hν D hP _), ← hb]
  congr 1
  linarith

/-- **The labels of a single dyadic rectangle**. For `x ∈ J ⊆ I`, each grid
cube `P` with `xᵢ ∈ P ⊆ Iⁱ` either lies in `Jⁱ`, where the variance vanishes, or is one of
the `k_I - k_J` strict ancestors of `Jⁱ` inside `Iⁱ`, one at each scale in `(k_J, k_I]`, where
it equals `2^{dᵢ} - 1`. -/
theorem singleRectangleLabels (d : Fin m → ℕ) : SingleRectangleLabels d := by
  intro hd D J I hJI x hxJ i kJ kI hJk hIk
  have hfib : fibreSet (rectangle J) i x = (J i : Set (Fin (d i) → ℝ)) := by
    ext z
    exact updateBlock_mem_rectangle_iff hxJ i z
  rw [hfib, fibreMeasure_one]
  have hyJ : block x i ∈ (J i : Set (Fin (d i) → ℝ)) := mem_rectangle_iff_block.1 hxJ i
  have hyI : block x i ∈ (I i : Set (Fin (d i) → ℝ)) :=
    Zygmund.Weighted.rectangle_subset_rectangle_iff.1 hJI i hyJ
  set c := ENNReal.ofReal ((2 : ℝ) ^ d i - 1) with hc
  -- Each term is `2^{dᵢ} - 1` on a strict ancestor of `Jⁱ` and `0` on a subcube of `Jⁱ`.
  have hterm : ∀ p : cubesBetween (D i) (block x i) (I i),
      relativeVariance volume (D i) p.1.1 p.1.2 (J i : Set (Fin (d i) → ℝ)) =
        (Set.Ioc kJ kI).indicator (fun _ => c) p.1.1 := by
    rintro ⟨⟨k, P⟩, hP, hyP, hPI⟩
    dsimp only
    rcases le_or_gt k kJ with hk | hk
    · have hk' : k ∉ Set.Ioc kJ kI := fun h => by
        rw [Set.mem_Ioc] at h
        omega
      rw [Set.indicator_of_notMem hk']
      exact relativeVariance_eq_zero_of_subset isDensityMeasure_volume (D i) k
        (Zygmund.Weighted.CubeGrid.subset_of_le (D i) hP hJk hk ⟨_, hyP, hyJ⟩)
    · have hkI : k ≤ kI := by
        by_contra hlt
        have hIP := Zygmund.Weighted.CubeGrid.subset_of_le (D i) hIk hP (by omega)
          ⟨_, hyI, hyP⟩
        have heq : P = I i := Box.injective_coe (subset_antisymm hPI hIP)
        have := Zygmund.Weighted.CubeGrid.scale_unique (D i) (hd i) hP (heq ▸ hIk)
        omega
      rw [Set.indicator_of_mem (Set.mem_Ioc.2 ⟨hk, hkI⟩)]
      exact relativeVariance_volume_of_ssubset (D i) hP hJk hk
        (Zygmund.Weighted.CubeGrid.subset_of_le (D i) hJk hP hk.le ⟨_, hyJ, hyP⟩)
  rw [tsum_congr hterm]
  -- There is exactly one grid cube through `xᵢ` at each scale.
  have hinj : Function.Injective
      (fun p : cubesBetween (D i) (block x i) (I i) => p.1.1) := by
    rintro ⟨⟨k, P⟩, hP, hyP, hPI⟩ ⟨⟨k', P'⟩, hP', hyP', hP'I⟩ (h : k = k')
    subst h
    have := Zygmund.Weighted.CubeGrid.eq_of_mem_of_nonempty (D i) hP hP' ⟨_, hyP, hyP'⟩
    subst this
    rfl
  have hsupp : Function.support ((Set.Ioc kJ kI).indicator (fun _ => c)) ⊆
      Set.range (fun p : cubesBetween (D i) (block x i) (I i) => p.1.1) := by
    intro k hk
    have hk' : k ∈ Set.Ioc kJ kI := by
      by_contra h
      exact hk (Set.indicator_of_notMem h _)
    obtain ⟨P, hP, hyP⟩ := (D i).covers k (block x i)
    exact ⟨⟨(k, P), hP, hyP, Zygmund.Weighted.CubeGrid.subset_of_le (D i) hP hIk hk'.2
      ⟨_, hyP, hyI⟩⟩, rfl⟩
  have hre := Function.Injective.tsum_eq hinj hsupp
  have hfin : ∑' k : ℤ, (Set.Ioc kJ kI).indicator (fun _ => c) k =
      ∑ _k ∈ Finset.Ioc kJ kI, c := by
    rw [tsum_eq_sum (s := Finset.Ioc kJ kI)]
    · exact Finset.sum_congr rfl fun k hk => Set.indicator_of_mem (by simpa using hk) _
    · intro k hk
      exact Set.indicator_of_notMem (by simpa using hk) _
  rw [hre, hfin, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
  -- `#(k_J, k_I] = k_I - k_J`.
  have h2 : (0 : ℝ) ≤ 2 ^ d i - 1 := by
    have : (1 : ℝ) ≤ 2 ^ d i := one_le_pow₀ (by norm_num)
    linarith
  rcases le_or_gt kJ kI with hle | hlt
  · have hcast : (((kI - kJ).toNat : ℕ) : ℝ) = ((kI - kJ : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega)
    rw [mul_comm, hc, ENNReal.ofReal_mul h2, ← ENNReal.ofReal_natCast, hcast]
  · rw [Int.toNat_of_nonpos (by omega), Nat.cast_zero, zero_mul, eq_comm]
    refine ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos h2 ?_)
    have : (kI - kJ : ℤ) ≤ 0 := by omega
    exact_mod_cast this

end SingleRectangle

end

end Zygmund.DyadicFamilies.HalfOpen
