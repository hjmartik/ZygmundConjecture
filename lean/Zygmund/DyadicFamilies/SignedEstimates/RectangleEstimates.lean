module

public import Zygmund.DyadicFamilies.SignedEstimates.RectangleCounts
public import Zygmund.DyadicFamilies.SignedEstimates.NestedMaximal
public import Zygmund.Counting.FiniteFamilies.FixedFamily

/-!
# The dyadic signed endpoint, maximal estimates and sparse overlap

## Two measure-theoretic steps

Sparse overlap estimates for an arbitrary (countable) family follow from those for its
finite subfamilies: the overlap `h_𝒢` is the increasing supremum of the overlaps of the
finite subfamilies, and monotone convergence passes moment bounds to `𝒢`. Moments of order
`1 ≤ q < 2` follow from the second moment by Hölder's inequality on the shadow, where the
overlap is supported.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.Signed

open Zygmund.RectangleGeometry Zygmund.Weighted LabelCounting

variable {m : ℕ} {d : Fin m → ℕ}

/-- **Monotone convergence for moments of the overlap.** If every finite subfamily `F ⊆ 𝒢`
satisfies `∫ (c h_F)^q dμ ≤ K μ(sh F)`, then so does the countable family `𝒢`. -/
theorem lintegral_mul_overlap_rpow_le_of_finite {μ : Measure (Point d)}
    {G : Set (Rectangle d)} (hG : G.Countable) {q : ℝ} (hq0 : 0 < q) (c K : ℝ≥0∞)
    (h : ∀ F : Finset (Rectangle d), (↑F : Set (Rectangle d)) ⊆ G →
      ∫⁻ x, (c * overlap (↑F : Set (Rectangle d)) x) ^ q ∂μ ≤
        K * μ (shadow (↑F : Set (Rectangle d)))) :
    ∫⁻ x, (c * overlap G x) ^ q ∂μ ≤ K * μ (shadow G) := by
  have := hG.to_subtype
  set F : Finset G → Finset (Rectangle d) :=
    fun s => s.map (Function.Embedding.subtype (· ∈ G)) with hF
  have hFG : ∀ s, (↑(F s) : Set (Rectangle d)) ⊆ G := by
    intro s R hR
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hR
    exact a.2
  have hpow : ∀ x, (c * overlap G x) ^ q =
      ⨆ s, (c * overlap (↑(F s) : Set (Rectangle d)) x) ^ q := by
    intro x
    rw [Zygmund.Endpoint.overlap_eq_iSup G x, ENNReal.mul_iSup,
      ← ENNReal.orderIsoRpow_apply q hq0, OrderIso.map_iSup]
    simp only [ENNReal.orderIsoRpow_apply]
    rfl
  have hmono : Monotone fun s x => (c * overlap (↑(F s) : Set (Rectangle d)) x) ^ q := by
    intro s t hst x
    refine ENNReal.rpow_le_rpow (mul_le_mul' le_rfl ?_) hq0.le
    rw [Zygmund.Endpoint.overlap_finset, Zygmund.Endpoint.overlap_finset]
    exact Finset.sum_le_sum_of_subset (Finset.map_subset_map.mpr hst)
  calc ∫⁻ x, (c * overlap G x) ^ q ∂μ
      = ⨆ s, ∫⁻ x, (c * overlap (↑(F s) : Set (Rectangle d)) x) ^ q ∂μ := by
        rw [lintegral_congr hpow]
        exact lintegral_iSup_directed (fun s =>
          (((Zygmund.Endpoint.measurable_overlap_finset _).const_mul c).pow_const
            _).aemeasurable) hmono.directed_le
    _ ≤ K * μ (shadow G) := iSup_le fun s => (h (F s) (hFG s)).trans
        (mul_le_mul' le_rfl (measure_mono (Zygmund.Endpoint.shadow_mono (hFG s))))

/-- **Hölder's inequality on a set.** If `H` vanishes off a measurable set `U` and
`‖H‖_{L²(μ)} ≤ K μ(U)^{1/2}`, then `‖H‖_{L^q(μ)} ≤ K μ(U)^{1/q}` for `1 ≤ q ≤ 2`. -/
theorem eLpNorm_le_of_eLpNorm_two_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {H : α → ℝ≥0∞} (hH : AEMeasurable H μ) {U : Set α} (hzero : ∀ x ∉ U, H x = 0)
    {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) {K : ℝ≥0∞}
    (h2 : eLpNorm H 2 μ ≤ K * μ U ^ (1 / 2 : ℝ)) :
    eLpNorm H (ENNReal.ofReal q) μ ≤ K * μ U ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  have hsupp : Function.support H ⊆ U := fun x hx => by
    by_contra hxU
    exact hx (hzero x hxU)
  rw [← eLpNorm_restrict_eq_of_support_subset hH.aestronglyMeasurable hsupp] at h2 ⊢
  have hle : ENNReal.ofReal q ≤ 2 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal hq2
  have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hle
    (hH.restrict (s := U)).aestronglyMeasurable
  rw [Measure.restrict_apply_univ, ENNReal.toReal_ofReal hq0.le,
    show (2 : ℝ≥0∞).toReal = 2 by norm_num] at hcmp
  have hexp : (1 / q : ℝ) = 1 / 2 + (1 / q - 1 / 2) := by ring
  have hnn : (0 : ℝ) ≤ 1 / q - 1 / 2 := by
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le hq0 hq2
  calc eLpNorm H (ENNReal.ofReal q) (μ.restrict U)
      ≤ eLpNorm H 2 (μ.restrict U) * μ U ^ (1 / q - 1 / 2) := hcmp
    _ ≤ K * μ U ^ (1 / 2 : ℝ) * μ U ^ (1 / q - 1 / 2) := mul_le_mul' h2 le_rfl
    _ = K * μ U ^ (1 / q) := by
        rw [mul_assoc]
        conv_rhs => rw [hexp, ENNReal.rpow_add_of_nonneg (1 / 2) (1 / q - 1 / 2)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) hnn]

/-- For measurable `H ≥ 0` and `q > 0`, `‖H‖_{L^q(μ)} = (∫ H^q dμ)^{1/q}`. -/
theorem eLpNorm_eq_lintegral_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {H : α → ℝ≥0∞} (hH : AEMeasurable H μ) {q : ℝ} (hq : 0 < q) :
    eLpNorm H (ENNReal.ofReal q) μ = (∫⁻ x, H x ^ q ∂μ) ^ (1 / q) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hq) ENNReal.ofReal_ne_top
    hH.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le]
  simp only [eNorm_eq_self]

/-- `X^{1/q} ≤ K U^{1/q}` exactly when `X ≤ K^q U`. -/
theorem rpow_one_div_le_mul_iff {X K U : ℝ≥0∞} {q : ℝ} (hq : 0 < q) :
    X ^ (1 / q) ≤ K * U ^ (1 / q) ↔ X ≤ K ^ q * U := by
  have hKU : (K ^ q * U) ^ (1 / q) = K * U ^ (1 / q) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hq.ne', ENNReal.rpow_one]
  rw [← hKU]
  exact ENNReal.rpow_le_rpow_iff (by positivity)

/-- **Monotone convergence for moments of the overlap**, in norm form. -/
theorem eLpNorm_mul_overlap_le_of_finite {μ : Measure (Point d)} {G : Set (Rectangle d)}
    (hG : G.Countable) {q : ℝ} (hq0 : 0 < q) (c K : ℝ≥0∞)
    (h : ∀ F : Finset (Rectangle d), (↑F : Set (Rectangle d)) ⊆ G →
      eLpNorm (fun x => c * overlap (↑F : Set (Rectangle d)) x) (ENNReal.ofReal q) μ ≤
        K * μ (shadow (↑F : Set (Rectangle d))) ^ (1 / q)) :
    eLpNorm (fun x => c * overlap G x) (ENNReal.ofReal q) μ ≤ K * μ (shadow G) ^ (1 / q) := by
  rw [eLpNorm_eq_lintegral_rpow
    ((Zygmund.Endpoint.measurable_overlap hG).const_mul c).aemeasurable hq0,
    rpow_one_div_le_mul_iff hq0]
  refine lintegral_mul_overlap_rpow_le_of_finite hG hq0 c (K ^ q) fun F hF => ?_
  have hF' := h F hF
  rwa [eLpNorm_eq_lintegral_rpow
    ((Zygmund.Endpoint.measurable_overlap_finset F).const_mul c).aemeasurable hq0,
    rpow_one_div_le_mul_iff hq0] at hF'

/-- A moment bound for `c H` with `0 < c < ∞` gives one for `H` with the factor `c⁻¹`. -/
theorem eLpNorm_le_of_const_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {H : α → ℝ≥0∞} (hH : AEMeasurable H μ) {q : ℝ} (hq : 0 < q) {c K U : ℝ≥0∞}
    (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (h : eLpNorm (fun x => c * H x) (ENNReal.ofReal q) μ ≤ K * U ^ (1 / q)) :
    eLpNorm H (ENNReal.ofReal q) μ ≤ c⁻¹ * K * U ^ (1 / q) := by
  rw [eLpNorm_eq_lintegral_rpow (hH.const_mul c) hq, rpow_one_div_le_mul_iff hq] at h
  rw [eLpNorm_eq_lintegral_rpow hH hq, rpow_one_div_le_mul_iff hq]
  have hmul : ∫⁻ x, (c * H x) ^ q ∂μ = c ^ q * ∫⁻ x, H x ^ q ∂μ := by
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le hct)]
    exact lintegral_congr fun x => ENNReal.mul_rpow_of_nonneg _ _ hq.le
  rw [hmul] at h
  have hcq0 : c ^ q ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hc0) hct).ne'
  have hcqt : c ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq.le hct
  calc ∫⁻ x, H x ^ q ∂μ = (c ^ q)⁻¹ * (c ^ q * ∫⁻ x, H x ^ q ∂μ) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hcq0 hcqt, one_mul]
    _ ≤ (c ^ q)⁻¹ * (K ^ q * U) := mul_le_mul' le_rfl h
    _ = (c⁻¹ * K) ^ q * U := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.inv_rpow, mul_assoc]

/-- A norm inequality persists when its constant increases. -/
theorem strongBound_mono {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)}
    {E : Set (Rectangle d)} {p B B' : ℝ} (h : FixedFamily.StrongBound μ S E p B)
    (hB : B ≤ B') : FixedFamily.StrongBound μ S E p B' :=
  fun f hf => (h f hf).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hB) le_rfl)

/-! ## Weighted measures -/

/-- `w dx` with locally integrable `w` is locally finite. -/
theorem isLocallyFiniteMeasure_weightedMeasure_of {w : Point d → ℝ}
    (hw : LocallyIntegrable w volume) : IsLocallyFiniteMeasure (weightedMeasure w) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨U, hU, hint⟩ := hw x
  refine ⟨U, hU, ?_⟩
  rw [weightedMeasure, withDensity_apply']
  exact hint.lintegral_lt_top

/-- Rectangles have finite `w dx` measure. -/
theorem weightedMeasure_rectangle_ne_top_of {w : Point d → ℝ} (hw : LocallyIntegrable w volume)
    (R : Rectangle d) : weightedMeasure w (rectangle R) ≠ ⊤ := by
  have := isLocallyFiniteMeasure_weightedMeasure_of hw
  exact ((measure_mono (FixedFamily.rectangle_subset_Icc R)).trans_lt
    isCompact_Icc.measure_lt_top).ne

/-! ## The dyadic signed estimate -/

/-- **The dyadic signed estimate** (the dyadic endpoint under weak incomparability with mixed signs). By the weak incomparability with mixed signs,
`W_ℰ(T) ≤ (2T + 1)^{m-2} ≤ 2^{m-2} (T + 1)^{m-2}`, and the width part of
the counting principle for geometric maximal operators (`labelCountEndpoint`) gives the endpoint estimate with logarithmic power
`m - 2`. The weight `w` is the everywhere-positive representative required by `IsWeight`. -/
theorem signedDyadic (d : Fin m → ℕ) : SignedDyadic d := by
  intro hm hd s hs A
  have hα : (0 : ℝ) ≤ (m : ℝ) - 2 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  obtain ⟨C, hC⟩ := labelCountEndpoint d (by omega) hd s hs A ((2 : ℝ) ^ (m - 2))
    ((m : ℝ) - 2) hα
  refine ⟨C, fun w hw hchar D E P hE hP f hf lam hlam =>
    hC w hw hchar D E hE (fun T => ?_) f hf lam hlam⟩
  have hcast : (m : ℝ) - 2 = ((m - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ m)]
    norm_num
  rw [hcast, Real.rpow_natCast]
  calc (widthCount E T : ℝ) ≤ (((2 * T + 1) ^ (m - 2) : ℕ) : ℝ) := by
        exact_mod_cast signedWidthCount d D E P hE hP T
    _ = (2 * (T : ℝ) + 1) ^ (m - 2) := by push_cast; ring
    _ ≤ (2 * ((T : ℝ) + 1)) ^ (m - 2) := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = 2 ^ (m - 2) * ((T : ℝ) + 1) ^ (m - 2) := mul_pow _ _ _

/-- The signed endpoint estimate for every `m ≥ 2`, as a fixed-family endpoint estimate with
logarithmic power `m - 2` for the `(lower, upper]` rectangles: for `m ≥ 3` this is
the dyadic endpoint under weak incomparability with mixed signs, and for `m = 2` the weak `(1,1)` estimate of nested families. -/
theorem signed_endpointEstimate (d : Fin m → ℕ) (hm : 2 ≤ m) (hd : ∀ i, 0 < d i) (s : ℝ)
    (hs : 1 < s) (A : ℝ) :
    ∃ C₀ : ℝ, ∀ w : Point d → ℝ, IsWeight w →
      rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, CubeGrid (d i)) (G : Set (Rectangle d)) (P : Finset (Fin m)),
      G ⊆ gridRectangles D → SignedWeaklyIncomparable G P →
        FixedFamily.EndpointEstimate (weightedMeasure w) rectangle G ((m : ℝ) - 2) C₀ := by
  rcases Nat.lt_or_ge m 3 with h3 | h3
  · obtain rfl : m = 2 := by omega
    refine ⟨1, fun w _ _ D G P hGD hP => ?_⟩
    have h0 : ((2 : ℕ) : ℝ) - 2 = 0 := by norm_num
    rw [h0]
    exact signedNestedWeak_rectangle hGD hP _
  · obtain ⟨C, hC⟩ := signedDyadic d h3 hd s hs A
    exact ⟨C, fun w hw hchar D G P hGD hP f hf lam hlam =>
      hC w hw hchar D G P hGD hP f hf lam hlam⟩

/-! ## Small mutual overlap -/

/-- With `T = ⌊c (K + 1)⌋`, `(2T + 1)^n ≤ (2 max(c, 0) + 1)^n (K + 1)^n` for `K ≥ 0`. -/
theorem floor_two_mul_add_one_pow_le {c K : ℝ} (hK : 0 ≤ K) (n : ℕ) :
    ((2 * ⌊c * (K + 1)⌋₊ + 1 : ℕ) : ℝ) ^ n ≤ (2 * max c 0 + 1) ^ n * (K + 1) ^ n := by
  have hK1 : (1 : ℝ) ≤ K + 1 := by linarith
  have hT : (⌊c * (K + 1)⌋₊ : ℝ) ≤ max c 0 * (K + 1) := by
    rcases le_or_gt 0 (c * (K + 1)) with hx | hx
    · exact (Nat.floor_le hx).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
    · rw [Nat.floor_of_nonpos hx.le, Nat.cast_zero]
      exact mul_nonneg (le_max_right _ _) (by linarith)
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ n
  push_cast
  nlinarith [le_max_right c 0]

/-- **Small mutual overlap** (the sparse overlap for mixed signs). For `m ≥ 3` take `ρ_μ` from the width
case of the local overlap estimate (`localOverlapWidth`). With `T = ⌊C_μ(K + 1)⌋`,
the weak incomparability with mixed signs bounds `W(T) ≤ (2T + 1)^{m-2} ≲ (K + 1)^{m-2}`, so the local overlap bound
holds with power `σ = m - 2`, and the label tail bound (`labelTail`) gives the tail and the
exponential integrability with power `1/(m - 2)`. -/
theorem signedOverlap (d : Fin m → ℕ) : SignedOverlap d := by
  intro hm hd s hs A
  obtain ⟨ρ, hρ0, hρ12, Cμ, C₁, hloc⟩ := localOverlapWidth d (by omega) hd s hs A
  have hσ0 : (0 : ℝ) < (m : ℝ) - 2 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hcast : (m : ℝ) - 2 = ((m - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ m)]
    norm_num
  set B₁ : ℝ := max C₁ 0 * (2 * max Cμ 0 + 1) ^ (m - 2) with hB₁
  obtain ⟨a, c, C, ha, hc, hT⟩ :=
    labelTail d (by omega) hd s hs A ρ B₁ ((m : ℝ) - 2) hρ0 (by linarith) hσ0.le
  refine ⟨ρ, hρ0, hρ12, a, c, C, ha, hc, fun w hw hchar D G P hGD hP hov => ?_⟩
  refine (hT w hw hchar D G hGD (Or.inl hov) fun S hS hSf K hK => ?_).1 hσ0
  refine (hloc w hw hchar D (G : Set (Rectangle d)) hGD G subset_rfl S hS hSf K hK hov).trans
    (mul_le_mul' ?_ le_rfl)
  have hW := signedWidthCount d D (G : Set (Rectangle d)) P hGD hP ⌊Cμ * (K + 1)⌋₊
  have hWr : (widthCount (G : Set (Rectangle d)) ⌊Cμ * (K + 1)⌋₊ : ℝ) ≤
      (2 * max Cμ 0 + 1) ^ (m - 2) * (K + 1) ^ (m - 2) := by
    calc (widthCount (G : Set (Rectangle d)) ⌊Cμ * (K + 1)⌋₊ : ℝ)
        ≤ (((2 * ⌊Cμ * (K + 1)⌋₊ + 1) ^ (m - 2) : ℕ) : ℝ) := by exact_mod_cast hW
      _ = ((2 * ⌊Cμ * (K + 1)⌋₊ + 1 : ℕ) : ℝ) ^ (m - 2) := Nat.cast_pow _ _
      _ ≤ _ := floor_two_mul_add_one_pow_le hK (m - 2)
  calc ENNReal.ofReal C₁ * (widthCount (G : Set (Rectangle d)) ⌊Cμ * (K + 1)⌋₊ : ℝ≥0∞)
      ≤ ENNReal.ofReal (max C₁ 0) *
          ENNReal.ofReal (widthCount (G : Set (Rectangle d)) ⌊Cμ * (K + 1)⌋₊ : ℝ) := by
        rw [ENNReal.ofReal_natCast]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl
    _ = ENNReal.ofReal (max C₁ 0 *
          (widthCount (G : Set (Rectangle d)) ⌊Cμ * (K + 1)⌋₊ : ℝ)) :=
        (ENNReal.ofReal_mul (le_max_right _ _)).symm
    _ ≤ ENNReal.ofReal (B₁ * (K + 1) ^ ((m : ℝ) - 2)) := by
        apply ENNReal.ofReal_le_ofReal
        rw [hB₁, hcast, Real.rpow_natCast, mul_assoc]
        exact mul_le_mul_of_nonneg_left hWr (le_max_right _ _)

/-! ## Maximal estimates and sparse overlap -/

/-- **Maximal estimates and sparse overlap** (the maximal and sparse overlap estimates for signed families). The signed
endpoint (the dyadic endpoint under weak incomparability with mixed signs, or the weak `(1,1)` estimate when `m = 2`) and
the passage from the endpoint to strong L^p give `‖M_{𝒢,μ}‖_{L^p(μ)} ≤ B (p')^{m-1}` for `1 < p ≤ 2`;
the strong estimate with power growth in p′ extends this to `p > 2`. The passage from strong L^p to sparse overlap gives the moments
`‖η h_F‖_q ≤ B q^{m-1} μ(sh F)^{1/q}`, `q ≥ 2`, for the finite subfamilies `F`, and monotone
convergence passes them to `𝒢`. Hölder's inequality on the shadow gives `1 ≤ q < 2`, and the
moments give the exponential estimate as in the passage from strong L^p to sparse overlap. The weight `w` is the
everywhere-positive representative required by `IsWeight`. -/
theorem signedMaximalOverlap (d : Fin m → ℕ) : SignedMaximalOverlap d := by
  intro hm hd s hs A
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  set β : ℝ := (m : ℝ) - 1 with hβdef
  have hβ : 0 < β := by rw [hβdef]; linarith
  have hα : (0 : ℝ) ≤ (m : ℝ) - 2 := by linarith
  obtain ⟨C₀, hC₀⟩ := signed_endpointEstimate d hm hd s hs A
  obtain ⟨C₁, hC₁⟩ := FixedFamily.fixedEndpointStrong ((m : ℝ) - 2) C₀ hα
  set B : ℝ := max C₁ 1 with hBdef
  have hB1 : 1 ≤ B := le_max_right _ _
  obtain ⟨c, hc, Ce, hCe⟩ := FixedFamily.exists_lintegral_exp_le_of_eLpNorm_le hβ B
  set C : ℝ := max (B * 2 ^ β) (max Ce 1) with hCdef
  have h2β : 1 ≤ (2 : ℝ) ^ β := Real.one_le_rpow (by norm_num) hβ.le
  have hBC : B * 2 ^ β ≤ C := le_max_left _ _
  have hC1 : 1 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hCeC : Ce ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hBC' : B ≤ C := le_trans (le_mul_of_one_le_right (by linarith) h2β) hBC
  refine ⟨c, C, hc, fun w hw hchar D G P hGD hP => ?_⟩
  have hloc := isLocallyFiniteMeasure_weightedMeasure_of hw.2
  have hfin : ∀ R ∈ G, MeasurableSet (rectangle R) ∧ weightedMeasure w (rectangle R) ≠ ⊤ :=
    fun R _ => ⟨Zygmund.Endpoint.measurableSet_rectangle R,
      weightedMeasure_rectangle_ne_top_of hw.2 R⟩
  have hGc : G.Countable := (gridRectangles_countable D).mono hGD
  have hexh : FixedFamily.FiniteExhaustion (weightedMeasure w) rectangle G :=
    FixedFamily.finiteExhaustion_of_countable hGc
  have hstrong₁ := hC₁ m d (weightedMeasure w) rectangle G hloc hfin hexh
    (hC₀ w hw hchar D G P hGD hP)
  have hαβ : (m : ℝ) - 2 + 1 = β := by rw [hβdef]; ring
  rw [hαβ] at hstrong₁
  have hstrong : FixedFamily.StrongEstimate (weightedMeasure w) rectangle G β B :=
    fun p hp1 hp2 => strongBound_mono (hstrong₁ p hp1 hp2)
      (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (div_pos (by linarith) (by linarith)).le _))
  refine ⟨fun p hp => ?_, fun eta heta heta1 hsp => ?_⟩
  · -- The strong estimate for `1 < p < ∞`.
    show FixedFamily.StrongBound (weightedMeasure w) rectangle G p (C * (p / (p - 1)) ^ β)
    have hp' : 1 ≤ p / (p - 1) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    have hpβ : 1 ≤ (p / (p - 1)) ^ β := Real.one_le_rpow hp' hβ.le
    rcases le_or_gt p 2 with hp2 | hp2
    · exact strongBound_mono (hstrong p hp hp2) (mul_le_mul_of_nonneg_right hBC' (by linarith))
    · have h2 := hstrong 2 one_lt_two le_rfl
      have h22 : (2 : ℝ) / (2 - 1) = 2 := by norm_num
      rw [h22] at h2
      have hA1 : 1 ≤ B * 2 ^ β := one_le_mul_of_one_le_of_one_le hB1 h2β
      have hpow := (FixedFamily.fixedPower m d (weightedMeasure w) rectangle G p (B * 2 ^ β)
        hp2 (by linarith)).2 h2
      refine strongBound_mono hpow ?_
      calc (B * 2 ^ β) ^ (2 / p) ≤ (B * 2 ^ β) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hA1 (by rw [div_le_one (by linarith)]; linarith)
        _ = B * 2 ^ β := Real.rpow_one _
        _ ≤ C := hBC
        _ ≤ C * (p / (p - 1)) ^ β := le_mul_of_one_le_right (by linarith) hpβ
  · -- Sparse moments and exponential integrability.
    have hmom := FixedFamily.fixedStrongOverlap β B hβ m d (weightedMeasure w) rectangle G hloc
      hfin hexh hstrong eta heta heta1
    have hG2 : ∀ q : ℝ, 2 ≤ q →
        eLpNorm (fun x => ENNReal.ofReal eta * overlap G x) (ENNReal.ofReal q)
            (weightedMeasure w) ≤
          ENNReal.ofReal (B * q ^ β) * weightedMeasure w (shadow G) ^ (1 / q) := by
      intro q hq
      refine eLpNorm_mul_overlap_le_of_finite hGc (by linarith) _ _ fun F hF => ?_
      obtain ⟨E', hE', hdisj⟩ := hsp
      exact hmom (↑F) hF F.finite_toSet ⟨E', fun R hR => hE' R (hF hR), hdisj.mono hF⟩ q hq
    have hηc0 : ENNReal.ofReal eta ≠ 0 := by simpa using heta
    have hmeas : Measurable (overlap G) := Zygmund.Endpoint.measurable_overlap hGc
    have hH : ∀ q : ℝ, 2 ≤ q → eLpNorm (overlap G) (ENNReal.ofReal q) (weightedMeasure w) ≤
        ENNReal.ofReal (eta⁻¹ * (B * q ^ β)) * weightedMeasure w (shadow G) ^ (1 / q) := by
      intro q hq
      have h := eLpNorm_le_of_const_mul hmeas.aemeasurable (by linarith) hηc0
        ENNReal.ofReal_ne_top (hG2 q hq)
      rwa [← ENNReal.ofReal_inv_of_pos heta, ← ENNReal.ofReal_mul (inv_nonneg.2 heta.le)] at h
    refine ⟨fun q hq1 => ?_, ?_⟩
    · have hqβ : 1 ≤ q ^ β := Real.one_le_rpow hq1 hβ.le
      rcases le_or_gt 2 q with hq2 | hq2
      · refine (hH q hq2).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
        rw [show eta⁻¹ * (B * q ^ β) = B * (eta⁻¹ * q ^ β) by ring,
          show C * eta⁻¹ * q ^ β = C * (eta⁻¹ * q ^ β) by ring]
        exact mul_le_mul_of_nonneg_right hBC' (by positivity)
      · have h2 := hH 2 le_rfl
        rw [show ENNReal.ofReal 2 = 2 by norm_num] at h2
        refine (eLpNorm_le_of_eLpNorm_two_le hmeas.aemeasurable
          (fun x hx => FixedFamily.setOverlap_eq_zero_of_notMem hx) hq1 hq2.le h2).trans
          (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
        calc eta⁻¹ * (B * 2 ^ β) = (B * 2 ^ β) * eta⁻¹ := by ring
          _ ≤ C * eta⁻¹ := mul_le_mul_of_nonneg_right hBC (by positivity)
          _ ≤ C * eta⁻¹ * q ^ β := le_mul_of_one_le_right (by positivity) hqβ
    · by_cases htop : weightedMeasure w (shadow G) = ⊤
      · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by linarith)).ne']
        exact le_top
      · have huniv : (weightedMeasure w).restrict (shadow G) Set.univ =
            weightedMeasure w (shadow G) := Measure.restrict_apply_univ _
        have h := hCe ((weightedMeasure w).restrict (shadow G))
          (fun x => ENNReal.ofReal eta * overlap G x) (by rw [huniv]; exact htop)
          (hmeas.const_mul _).aemeasurable (fun q hq => by
            rw [huniv]
            exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hG2 q hq))
        rw [huniv] at h
        exact h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hCeC) le_rfl)

end Zygmund.DyadicFamilies.Signed
