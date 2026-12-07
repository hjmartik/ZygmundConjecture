module

public import Zygmund.Continuous.PrescribedCover
public import Zygmund.Endpoint.PrescribedCover
public import Zygmund.Endpoint.ContinuousDomination
public import Zygmund.Endpoint.YoungOrlicz
public import Zygmund.Endpoint.SliceLowerDensity
public import Zygmund.ChangeOfMeasure.EndpointWeights

/-!
# Comparison with dyadic families

Let `S ⊆ (0, ∞)^m` and let `𝓡(S)` be the open products of cubes with side-length tuple in `S`.
This file proves the transfer of dyadic maximal estimates and the transfers following it.

* the rule for rounding side lengths: `4s ≤ 2^{n(s)} < 8s` for `n(s) = ⌈log₂ s⌉ + 2`.
* the dyadic covering at a prescribed scale: every cube of side `s` lies in a cube of side `2^{n(s)}` of one of the
  `3^{dᵢ}` shifted grids. Applied in each factor, every `R ∈ 𝓡(S)` lies in some
  `I ∈ 𝓔^τ(S)` with `R ⊆ I ⊆ 16R` and `ℓ(I^i) < 8 ℓ(R^i)`.
* Since the rounding rule is nondecreasing, a strict containment between intersecting cubes of
  `𝓔^τ(S)` in coordinate `i` forces a strict inequality between the `i`th entries of any tuples of
  `S` from which they are rounded.
* It suffices to show `μ(I) ≤ K μ(R)`, since then `⟨|f|⟩_R^μ ≤ K ⟨|f|⟩_I^μ`.
  - Under the doubling hypothesis on `𝓡(S)`, translates of `R` stay in `𝓡(S)`, and
    `R + h ⊆ 2R` for `|hⁱ|_∞ ≤ ℓ(Rⁱ)/2`. Iterating along translates, `μ(16R) ≲_{d,D} μ(R)`.
  - For a rectangular `A_s` density, the first inequality of the rectangular weight density inequalities with
    `R ⊆ I` and `|I| < 8^d |R|` gives `μ(I) ≤ 8^{ds} [ϱ]_{A_s} μ(R)`.
* For the endpoint, take the union of the dyadic level sets at `λ/K` and use
  `log(e + Ku) ≤ (1 + log K) log(e + u)` for `K ≥ 1`. For the strong estimate take `L^p(μ)`
  norms in domination by the shifted-grid maximal operators.

The rectangles of `𝓡(S)` are open (`openRectangle R = interior (rectangle R)`), and those of
`𝓔^τ(S)` are `[lower, upper)` products.
-/

open BoxIntegral MeasureTheory Set
open scoped ENNReal

public section

namespace Zygmund.DyadicFamilies.Continuous

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification Zygmund.Weighted
  Zygmund.Endpoint

/-! ## The rounding rule, the prescribed cover and the order of rounded scales -/

/-- The rule for rounding side lengths. -/
theorem roundingBounds : RoundingBounds := fun _ hs =>
  ⟨four_mul_le_zpow_rounding hs, zpow_rounding_lt_eight_mul hs⟩

/-- The dyadic covering at a prescribed scale. -/
theorem prescribedCover : Zygmund.Endpoint.Specification.PrescribedCover :=
  Zygmund.Endpoint.prescribedCover

/-- The sentence after the rounded side lengths: since `n` is nondecreasing, a strict containment
`Iⁱ ⊊ Jⁱ` forces `s_i < t_i`. Otherwise `n(t_i) ≤ n(s_i)`, and the cubes `Jⁱ` of scale `n(t_i)`
and `Iⁱ` of scale `n(s_i)` of the same shifted grid are disjoint or `Jⁱ ⊆ Iⁱ`; both contradict
`Iⁱ ⊊ Jⁱ`. -/
theorem roundedStrictOrder : RoundedStrictOrder := by
  intro m d tau I J s t hs ht hI hJ _ i hIJ
  by_contra hst
  have hk : rounding (t i) ≤ rounding (s i) := rounding_mono (ht i) (not_lt.1 hst)
  rcases (shiftedCubes_disjoint_or_subset hk (hJ i) (hI i)).2 with h | h
  · have hx : (I i).lower ∈ cubeIco (I i) := fun j => ⟨le_rfl, (I i).lower_lt_upper j⟩
    exact Set.disjoint_left.1 h (hIJ.subset hx) hx
  · exact hIJ.not_subset h

/-! ## Open rectangles and the families `𝓡(S)` -/

section Geometry

variable {m : ℕ} {d : Fin m → ℕ}

/-- The open rectangle is the interior of the right-closed product. -/
theorem openRectangle_eq_interior (R : Rectangle d) :
    openRectangle R = interior (rectangle R) := by
  ext x
  rw [mem_interior_rectangle_iff]
  simp only [openRectangle, mem_ofPred_eq, abs_sub_lt_iff]
  constructor
  · intro h i j
    have := h i j
    constructor <;> linarith [this.1, this.2]
  · intro h i j
    have := h i j
    constructor <;> linarith [this.1, this.2]

/-- The `[lower, upper)` rectangle is the coordinate product of the intervals `[lower, upper)`. -/
theorem rectangleIco_eq_pi (R : Rectangle d) :
    rectangleIco R = univ.pi fun k => Ico (lowerCoord R k) (upperCoord R k) := by
  ext x
  simp only [rectangleIco, mem_ofPred_eq, mem_pi, mem_univ, true_implies, mem_Ico,
    lowerCoord, upperCoord]
  constructor
  · intro h k
    simpa using h (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2
  · intro h i j
    have := h (finSigmaFinEquiv ⟨i, j⟩)
    rw [Equiv.symm_apply_apply] at this
    exact this

/-- The two boundary conventions differ by a Lebesgue null set. -/
theorem rectangleIco_ae_eq_rectangle (R : Rectangle d) :
    rectangleIco R =ᵐ[volume] rectangle R := by
  rw [rectangleIco_eq_pi, rectangle_eq_pi]
  exact (Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ => volume)).trans
    (Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ => volume)).symm

/-- Translates of rectangles of `𝓡(S)` belong to `𝓡(S)`: the side lengths are unchanged. -/
theorem translateRectangle_mem_scaleRectangles {S : Set (Fin m → ℝ)} {R : Rectangle d}
    (hR : R ∈ scaleRectangles S) (h : ∀ i, Fin (d i) → ℝ) :
    translateRectangle R h ∈ scaleRectangles S := by
  obtain ⟨s, hs, hRs⟩ := hR
  exact ⟨s, hs, fun i j => by rw [translateRectangle_side, hRs i j]⟩

/-- The rounded cover in the proof of the transfer of dyadic maximal estimates: applying the dyadic covering at a prescribed scale
in each factor, every `R ∈ 𝓡(S)` lies strictly inside, coordinate by coordinate, some
`I ∈ 𝓔^τ(S)`, and `ℓ(Iⁱ) = 2^{n(ℓ(Rⁱ))} < 8 ℓ(Rⁱ)`. -/
theorem exists_roundedFamily_cover {S : Set (Fin m → ℝ)} (hS : ∀ s ∈ S, ∀ i, 0 < s i)
    {R : Rectangle d} (hR : R ∈ scaleRectangles S) :
    ∃ tau : ∀ i, Fin (d i) → Fin 3, ∃ I ∈ roundedFamily tau S, ∀ i j,
      ((I i).lower j < (R i).lower j ∧ (R i).upper j < (I i).upper j) ∧
        (I i).upper j - (I i).lower j < 8 * ((R i).upper j - (R i).lower j) := by
  obtain ⟨s, hsS, hRs⟩ := hR
  have hcov : ∀ i, ∃ tau : Fin (d i) → Fin 3, ∃ P ∈ shiftedCubes tau (rounding (s i)),
      ∀ j, P.lower j < (R i).lower j ∧ (R i).upper j < P.upper j := fun i =>
    (Zygmund.Endpoint.prescribedCover (d i)).2 (R i) (s i) (hRs i)
  choose tau I hI hIR using hcov
  refine ⟨tau, I, ⟨s, hsS, hI⟩, fun i j => ⟨hIR i j, ?_⟩⟩
  rw [shiftedCubes_upper (hI i) j, add_sub_cancel_left, hRs i j]
  exact zpow_rounding_lt_eight_mul (hS s hsS i)

/-- Every member of `𝓔^τ(S)` is a product of cubes. -/
theorem isCubeProduct_of_mem_roundedFamily {tau : ∀ i, Fin (d i) → Fin 3}
    {S : Set (Fin m → ℝ)} {I : Rectangle d} (hI : I ∈ roundedFamily tau S) :
    IsCubeProduct I := by
  obtain ⟨s, -, hs⟩ := hI
  intro i j j'
  rw [shiftedCubes_upper (hs i) j, shiftedCubes_upper (hs i) j']
  ring

/-- Volume comparison: if `ℓ(Iⁱ) < 8 ℓ(Rⁱ)` in every scalar coordinate, then
`|I| ≤ 8^d |R|` for the open rectangle `R`, where `d = d₁ + ⋯ + d_m`. -/
theorem volume_rectangle_le_of_side_lt {R I : Rectangle d}
    (h : ∀ i j, (I i).upper j - (I i).lower j < 8 * ((R i).upper j - (R i).lower j)) :
    volume (rectangle I) ≤ 8 ^ (∑ i, d i) * volume (interior (rectangle R)) := by
  rw [volume_rectangle, interior_rectangle, Real.volume_pi_Ioo]
  calc ∏ k, ENNReal.ofReal (upperCoord I k - lowerCoord I k)
      ≤ ∏ k : Fin (∑ i, d i), 8 * ENNReal.ofReal (upperCoord R k - lowerCoord R k) := by
        refine Finset.prod_le_prod fun k _ => ?_
        calc ENNReal.ofReal (upperCoord I k - lowerCoord I k)
            ≤ ENNReal.ofReal (8 * (upperCoord R k - lowerCoord R k)) :=
              ENNReal.ofReal_le_ofReal (h _ _).le
          _ = 8 * ENNReal.ofReal (upperCoord R k - lowerCoord R k) := by
              rw [ENNReal.ofReal_mul (by norm_num)]
              norm_num
    _ = 8 ^ (∑ i, d i) * ∏ k, ENNReal.ofReal (upperCoord R k - lowerCoord R k) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end Geometry

/-! ## Averages over nested sets -/

/-- Averages over nested sets: if `A ⊆ B` and `μ(B) ≤ K μ(A)` with `K < ∞`, then
`(∫_A g dμ)/μ(A) ≤ K (∫_B g dμ)/μ(B)` for `g ≥ 0`. An average over a null set is zero. -/
theorem setAverage_le_mul_setAverage_of_ne_top {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {A B : Set X} (hAB : A ⊆ B) {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hμ : μ B ≤ K * μ A) (g : X → ℝ≥0∞) :
    (∫⁻ y in A, g y ∂μ) / μ A ≤ K * ((∫⁻ y in B, g y ∂μ) / μ B) := by
  rcases eq_or_ne (μ A) 0 with hA | hA
  · rw [Measure.restrict_zero_set hA, lintegral_zero_measure, ENNReal.zero_div]
    exact zero_le
  have hK0 : K ≠ 0 := by
    rintro rfl
    rw [zero_mul, nonpos_iff_eq_zero] at hμ
    exact hA (measure_mono_null hAB hμ)
  have hinv : (μ A)⁻¹ ≤ K * (μ B)⁻¹ := by
    have h1 : (K * μ A)⁻¹ ≤ (μ B)⁻¹ := ENNReal.inv_le_inv.2 hμ
    rw [ENNReal.mul_inv (Or.inl hK0) (Or.inl hK)] at h1
    calc (μ A)⁻¹ = K * (K⁻¹ * (μ A)⁻¹) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hK0 hK, one_mul]
      _ ≤ K * (μ B)⁻¹ := by gcongr
  calc (∫⁻ y in A, g y ∂μ) / μ A ≤ (∫⁻ y in B, g y ∂μ) / μ A :=
        ENNReal.div_le_div_right (lintegral_mono_set hAB) _
    _ = (∫⁻ y in B, g y ∂μ) * (μ A)⁻¹ := div_eq_mul_inv _ _
    _ ≤ (∫⁻ y in B, g y ∂μ) * (K * (μ B)⁻¹) := by gcongr
    _ = K * ((∫⁻ y in B, g y ∂μ) / μ B) := by rw [div_eq_mul_inv]; ring

/-! ## Pointwise domination by the shifted-grid maximal operators -/

section Domination

variable {m : ℕ} {d : Fin m → ℕ}

/-- Domination by the shifted-grid maximal operators from the cover: if `μ(I) ≤ K μ(R)` whenever `I ∈ 𝓔^τ(S)` is a
rounded cover of `R ∈ 𝓡(S)` as in `exists_roundedFamily_cover`, then
`M_{𝓡(S),μ} f ≤ K max_τ M_{𝓔^τ(S),μ} f`. -/
theorem setAverageMaximal_scale_le_of_cover (μ : Measure (Point d)) {S : Set (Fin m → ℝ)}
    (hS : ∀ s ∈ S, ∀ i, 0 < s i) {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hI : ∀ R ∈ scaleRectangles S, ∀ tau : ∀ i, Fin (d i) → Fin 3, ∀ I ∈ roundedFamily tau S,
      (∀ i j, ((I i).lower j < (R i).lower j ∧ (R i).upper j < (I i).upper j) ∧
        (I i).upper j - (I i).lower j < 8 * ((R i).upper j - (R i).lower j)) →
      μ (rectangleIco I) ≤ K * μ (interior (rectangle R)))
    (f : Point d → ℝ) (x : Point d) :
    setAverageMaximal μ openRectangle (scaleRectangles S) f x ≤
      K * ⨆ tau : ∀ i, Fin (d i) → Fin 3,
        setAverageMaximal μ rectangleIco (roundedFamily tau S) f x := by
  refine iSup₂_le fun R hR => iSup_le fun hx => ?_
  rw [openRectangle_eq_interior] at hx ⊢
  obtain ⟨tau, I, hIm, hRI⟩ := exists_roundedFamily_cover hS hR
  have hsub : interior (rectangle R) ⊆ rectangleIco I :=
    interior_rectangle_subset_rectangleIco fun i j => (hRI i j).1
  calc (∫⁻ y in interior (rectangle R), ENNReal.ofReal |f y| ∂μ) / μ (interior (rectangle R))
      ≤ K * ((∫⁻ y in rectangleIco I, ENNReal.ofReal |f y| ∂μ) / μ (rectangleIco I)) :=
        setAverage_le_mul_setAverage_of_ne_top μ hsub hK (hI R hR tau I hIm hRI) _
    _ ≤ K * ⨆ tau : ∀ i, Fin (d i) → Fin 3,
        setAverageMaximal μ rectangleIco (roundedFamily tau S) f x := by
        gcongr
        refine le_iSup_of_le tau ?_
        exact le_iSup₂_of_le I hIm (le_iSup_of_le (hsub hx) le_rfl)

end Domination

/-! ## Doubling on `𝓡(S)` controls fixed dilates -/

section Doubling

variable {m : ℕ} {d : Fin m → ℕ} {μ : Measure (Point d)} {Dc : ℝ} {G : Set (Rectangle d)}

/-- The family doubling condition in terms of the interiors of the `(lower, upper]` rectangles. -/
theorem familyDoubling_iff :
    FamilyDoubling μ Dc G ↔
      ∀ R ∈ G, μ (concentricDilate 2 R) ≤ ENNReal.ofReal Dc * μ (interior (rectangle R)) := by
  simp only [FamilyDoubling, openRectangle_eq_interior]

/-- The chain along translates: if `G` is closed under translation and doubling on `G`, then for
`R ∈ G` and `|h i j| ≤ ℓ(Rⁱ)/2`, `μ(R + kh) ≤ D μ(R + (k-1)h) ≤ ⋯ ≤ D^k μ(R)`. Each step applies
the doubling hypothesis to the translate `R + (k-1)h ∈ G`, whose dilate `2(R + (k-1)h)` contains
`R + kh`. -/
theorem measure_translate_nsmul_le_of_translate_mem
    (hG : ∀ R ∈ G, ∀ h, translateRectangle R h ∈ G)
    (hD : ∀ R ∈ G, μ (concentricDilate 2 R) ≤ ENNReal.ofReal Dc * μ (interior (rectangle R)))
    {R : Rectangle d} (hR : R ∈ G) (h : ∀ i, Fin (d i) → ℝ)
    (hh : ∀ i j, |h i j| ≤ ((R i).upper j - (R i).lower j) / 2) (k : ℕ) :
    μ (interior (rectangle (translateRectangle R (k • h)))) ≤
      ENNReal.ofReal Dc ^ k * μ (interior (rectangle R)) := by
  induction k with
  | zero => simp [translateRectangle_zero]
  | succ k ih =>
    have hk : translateRectangle R ((k + 1) • h) =
        translateRectangle (translateRectangle R (k • h)) h := by
      rw [translateRectangle_translateRectangle, succ_nsmul]
    have hsub : interior (rectangle (translateRectangle R ((k + 1) • h))) ⊆
        concentricDilate 2 (translateRectangle R (k • h)) := by
      rw [hk]
      exact interior_translateRectangle_subset_concentricDilate_two _ h
        (fun i j => by rw [translateRectangle_side]; exact hh i j)
    calc μ (interior (rectangle (translateRectangle R ((k + 1) • h))))
        ≤ μ (concentricDilate 2 (translateRectangle R (k • h))) := measure_mono hsub
      _ ≤ ENNReal.ofReal Dc * μ (interior (rectangle (translateRectangle R (k • h)))) :=
          hD _ (hG R hR _)
      _ ≤ ENNReal.ofReal Dc * (ENNReal.ofReal Dc ^ k * μ (interior (rectangle R))) := by
          gcongr
      _ = ENNReal.ofReal Dc ^ (k + 1) * μ (interior (rectangle R)) := by ring

/-- Fixed dilates for a translation-closed family: for `N ≥ 1` and `R ∈ G`,
`μ(NR) ≤ (2N + 1)^{∑ dᵢ} max(D, 1)^N μ(R)`. The dilate is covered by the open translates
`R + N h_a` with `|h_a^i|_∞ ≤ ℓ(Rⁱ)/2`, and each has measure at most `D^N μ(R)`. -/
theorem measure_concentricDilate_le_of_translate_mem
    (hG : ∀ R ∈ G, ∀ h, translateRectangle R h ∈ G)
    (hD : ∀ R ∈ G, μ (concentricDilate 2 R) ≤ ENNReal.ofReal Dc * μ (interior (rectangle R)))
    {R : Rectangle d} (hR : R ∈ G) {N : ℕ} (hN : N ≠ 0) :
    μ (concentricDilate N R) ≤
      ENNReal.ofReal ((Fintype.card (∀ i, Fin (d i) → Fin (2 * N + 1)) : ℝ) *
        max Dc 1 ^ N) * μ (interior (rectangle R)) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have htr : ∀ a : (∀ i, Fin (d i) → Fin (2 * N + 1)),
      μ (interior (rectangle (translateRectangle R (latticeOffset R N a)))) ≤
        ENNReal.ofReal Dc ^ N * μ (interior (rectangle R)) := by
    intro a
    set h : ∀ i, Fin (d i) → ℝ := fun i j => latticeOffset R N a i j / N with hh
    have he : latticeOffset R N a = N • h := by
      funext i j
      simp only [hh, Pi.smul_apply, nsmul_eq_mul]
      field_simp
    have hbound : ∀ i j, |h i j| ≤ ((R i).upper j - (R i).lower j) / 2 := by
      intro i j
      simp only [hh, abs_div, abs_of_pos hN']
      rw [div_le_iff₀ hN', mul_comm]
      exact abs_latticeOffset_le R N a i j
    rw [he]
    exact measure_translate_nsmul_le_of_translate_mem hG hD hR h hbound N
  calc μ (concentricDilate N R)
      ≤ μ (⋃ a : (∀ i, Fin (d i) → Fin (2 * N + 1)),
          interior (rectangle (translateRectangle R (latticeOffset R N a)))) :=
        measure_mono (concentricDilate_subset_iUnion_translate R N)
    _ ≤ ∑ a : (∀ i, Fin (d i) → Fin (2 * N + 1)),
          μ (interior (rectangle (translateRectangle R (latticeOffset R N a)))) :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _a : (∀ i, Fin (d i) → Fin (2 * N + 1)),
          ENNReal.ofReal Dc ^ N * μ (interior (rectangle R)) :=
        Finset.sum_le_sum fun a _ => htr a
    _ = (Fintype.card (∀ i, Fin (d i) → Fin (2 * N + 1)) : ℝ≥0∞) *
          (ENNReal.ofReal Dc ^ N * μ (interior (rectangle R))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (Fintype.card (∀ i, Fin (d i) → Fin (2 * N + 1)) : ℝ≥0∞) *
          (ENNReal.ofReal (max Dc 1) ^ N * μ (interior (rectangle R))) := by
        gcongr
        exact le_max_left _ _
    _ = ENNReal.ofReal ((Fintype.card (∀ i, Fin (d i) → Fin (2 * N + 1)) : ℝ) *
          max Dc 1 ^ N) * μ (interior (rectangle R)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          ENNReal.ofReal_pow (le_max_of_le_right zero_le_one), mul_assoc]

/-- The doubling bound for fixed dilates on `𝓡(S)`: for every `N ≥ 1` there is `K ≥ 1`, depending
only on `N`, the dimensions and `D`, with `μ(NR) ≤ K μ(R)` for all `R ∈ 𝓡(S)`, for every `S` and
every measure doubling on `𝓡(S)` with constant `D`. -/
theorem exists_measure_concentricDilate_le_scale (d : Fin m → ℕ) {N : ℕ} (hN : N ≠ 0)
    (Dc : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (S : Set (Fin m → ℝ)) (μ : Measure (Point d)),
      FamilyDoubling μ Dc (scaleRectangles S) →
      ∀ R ∈ scaleRectangles S,
        μ (concentricDilate N R) ≤ ENNReal.ofReal K * μ (interior (rectangle R)) := by
  refine ⟨(Fintype.card (∀ i, Fin (d i) → Fin (2 * N + 1)) : ℝ) * max Dc 1 ^ N, ?_,
    fun S μ hD R hR => measure_concentricDilate_le_of_translate_mem
      (fun R hR h => translateRectangle_mem_scaleRectangles hR h) (familyDoubling_iff.1 hD)
      hR hN⟩
  have hcard : (1 : ℝ) ≤ (Fintype.card (∀ i, Fin (d i) → Fin (2 * N + 1)) : ℝ) :=
    Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨fun _ _ => 0⟩)
  exact one_le_mul_of_one_le_of_one_le hcard (one_le_pow₀ (le_max_right _ _))

end Doubling

/-! ## The transfer of dyadic maximal estimates, doubling case -/

section ComparisonDoubling

variable {m : ℕ} {d : Fin m → ℕ}

/-- Domination by the shifted-grid maximal operators under `μ(16R) ≤ K μ(R)` on `𝓡(S)`: then `R ⊆ I ⊆ 16R` for the
rounded cover `I`, so `μ(I) ≤ K μ(R)`. -/
theorem setAverageMaximal_scale_le_of_dilate (μ : Measure (Point d)) {S : Set (Fin m → ℝ)}
    (hS : ∀ s ∈ S, ∀ i, 0 < s i) {K : ℝ}
    (hK : ∀ R ∈ scaleRectangles S,
      μ (concentricDilate 16 R) ≤ ENNReal.ofReal K * μ (interior (rectangle R)))
    (f : Point d → ℝ) (x : Point d) :
    setAverageMaximal μ openRectangle (scaleRectangles S) f x ≤
      ENNReal.ofReal K * ⨆ tau : ∀ i, Fin (d i) → Fin 3,
        setAverageMaximal μ rectangleIco (roundedFamily tau S) f x :=
  setAverageMaximal_scale_le_of_cover μ hS ENNReal.ofReal_ne_top
    (fun R hR _ _ _ hRI =>
      (measure_mono (rectangleIco_subset_concentricDilate_sixteen hRI)).trans (hK R hR)) f x

/-- The constant `K ≥ 1` of domination by the shifted-grid maximal operators in the doubling case, depending only on the
dimensions and the doubling constant. -/
theorem exists_continuousDomination_constant (d : Fin m → ℕ) (Dc : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (S : Set (Fin m → ℝ)), (∀ s ∈ S, ∀ i, 0 < s i) →
      ∀ (μ : Measure (Point d)), FamilyDoubling μ Dc (scaleRectangles S) →
      ∀ (f : Point d → ℝ) (x : Point d),
        setAverageMaximal μ openRectangle (scaleRectangles S) f x ≤
          ENNReal.ofReal K * ⨆ tau : ∀ i, Fin (d i) → Fin 3,
            setAverageMaximal μ rectangleIco (roundedFamily tau S) f x := by
  obtain ⟨K, hK1, hK⟩ := exists_measure_concentricDilate_le_scale d (N := 16) (by norm_num) Dc
  refine ⟨K, hK1, fun S hS μ hD f x => setAverageMaximal_scale_le_of_dilate μ hS
    (fun R hR => ?_) f x⟩
  have h := hK S μ hD R hR
  rwa [show ((16 : ℕ) : ℝ) = 16 by norm_num] at h

end ComparisonDoubling

/-- The transfer of dyadic maximal estimates, doubling case (domination by the shifted-grid maximal operators). -/
theorem continuousComparison : ContinuousComparison := by
  intro m d _ Dc
  obtain ⟨K, -, hK⟩ := exists_continuousDomination_constant d Dc
  exact ⟨K, fun S hS μ _ hD f x => hK S hS μ hD f x⟩

/-! ## The transfer of dyadic maximal estimates, rectangular `A_s` case -/

section ComparisonAp

variable {m : ℕ} {d : Fin m → ℕ}

/-- A weighted measure `ϱ dx` with locally integrable `ϱ` is locally finite. -/
theorem isLocallyFiniteMeasure_weightedMeasure {w : Point d → ℝ}
    (hw : LocallyIntegrable w volume) : IsLocallyFiniteMeasure (weightedMeasure w) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨U, hU, hint⟩ := hw x
  refine ⟨U, hU, ?_⟩
  rw [weightedMeasure, withDensity_apply']
  exact hint.lintegral_lt_top

/-- Rectangles have finite `ϱ dx` measure. -/
theorem weightedMeasure_rectangle_ne_top {w : Point d → ℝ} (hw : LocallyIntegrable w volume)
    (R : Rectangle d) : weightedMeasure w (rectangle R) ≠ ∞ := by
  have := isLocallyFiniteMeasure_weightedMeasure hw
  have hK : IsCompact (univ.pi fun k => Icc (lowerCoord R k) (upperCoord R k)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : rectangle R ⊆ univ.pi fun k => Icc (lowerCoord R k) (upperCoord R k) := by
    rw [rectangle_eq_pi]
    exact pi_mono fun _ _ => Ioc_subset_Icc_self
  exact ((measure_mono hsub).trans_lt hK.measure_lt_top).ne

/-- `ϱ dx` does not distinguish the two boundary conventions. -/
theorem weightedMeasure_rectangleIco (w : Point d → ℝ) (R : Rectangle d) :
    weightedMeasure w (rectangleIco R) = weightedMeasure w (rectangle R) := by
  rw [weightedMeasure, withDensity_apply', withDensity_apply']
  exact setLIntegral_congr (rectangleIco_ae_eq_rectangle R)

/-- The rectangular characteristic is at least one: Hölder's inequality on the unit cube
`Q = (0, 1]^d` gives `1 = |Q|^s ≤ ϱ(Q) (∫_Q ϱ^{-1/(s-1)})^{s-1}`. -/
theorem one_le_rectangularCharacteristic {s : ℝ} (hs : 1 < s) {w : Point d → ℝ}
    (hw0 : ∀ x, 0 < w x) (hwm : AEMeasurable w volume) :
    1 ≤ rectangularCharacteristic s w := by
  let Q : Rectangle d := fun _ => ⟨fun _ => 0, fun _ => 1, fun _ => zero_lt_one⟩
  have hQ : Q ∈ cubeRectangles d := fun _ _ _ => rfl
  have hvol : volume (rectangle Q) = 1 := by
    rw [volume_rectangle]
    simp [upperCoord, lowerCoord, Q]
  have hH := volume_rpow_le_setLIntegral_mul hs hw0 hwm (rectangle Q)
  rw [hvol, ENNReal.one_rpow] at hH
  refine hH.trans (le_trans (le_of_eq ?_) (le_iSup₂_of_le Q hQ le_rfl))
  simp only [measureAverage, hvol, div_one]

/-- The comparison `μ(I) ≤ 8^{ds} [ϱ]_{A_s} μ(R)` from the first inequality of
the rectangular weight density inequalities, applied to `E = R ⊆ I` with `|R|/|I| > 8^{-d}`, where `I` is a product of
cubes with `R ⊆ I` and `ℓ(Iⁱ) < 8 ℓ(Rⁱ)`. -/
theorem weightedMeasure_rectangleIco_le {s : ℝ} {w : Point d → ℝ} (hw : RectangularAp s w)
    {R I : Rectangle d} (hIc : IsCubeProduct I)
    (hRI : ∀ i j, ((I i).lower j < (R i).lower j ∧ (R i).upper j < (I i).upper j) ∧
        (I i).upper j - (I i).lower j < 8 * ((R i).upper j - (R i).lower j)) :
    weightedMeasure w (rectangleIco I) ≤
      ENNReal.ofReal ((8 : ℝ) ^ (((∑ i, d i : ℕ) : ℝ) * s)) * rectangularCharacteristic s w *
        weightedMeasure w (interior (rectangle R)) := by
  obtain ⟨hs, ⟨hw0, hwli⟩, hctop⟩ := hw
  have hs0 : 0 < s := zero_lt_one.trans hs
  set c := rectangularCharacteristic s w with hc
  set A := c.toReal with hA
  have hcA : c = ENNReal.ofReal A := (ENNReal.ofReal_toReal hctop.ne).symm
  have hc1 : 1 ≤ c :=
    one_le_rectangularCharacteristic hs hw0 hwli.aestronglyMeasurable.aemeasurable
  have hA1 : 1 ≤ A := by
    rw [hcA] at hc1
    exact ENNReal.one_le_ofReal.1 hc1
  have hA0 : 0 < A := by linarith
  have hAp : ApBound s A w := apBound_iff_characteristic.2 hcA.le
  have hLD := lowerDensity_of_apBound hs hw0 hwli hAp
  -- `E = R`, an open subset of `I`
  set E := interior (rectangle R) with hE
  have hEI : E ⊆ rectangle I := by
    intro x hx
    rw [hE, mem_interior_rectangle_iff] at hx
    intro i j
    have h1 := hx i j
    have h2 := (hRI i j).1
    rw [abs_lt] at h1
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hEm : NullMeasurableSet E volume := isOpen_interior.measurableSet.nullMeasurableSet
  have hld := hLD I hIc E hEI hEm
  -- `|E|/|I| ≥ 8^{-d}`, hence `(|E|/|I|)^s ≥ 8^{-ds}`
  set D : ℕ := ∑ i, d i with hD
  set y : ℝ≥0∞ := ENNReal.ofReal ((8 : ℝ) ^ ((D : ℝ) * s)) with hy
  have hy0 : y ≠ 0 := (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (by norm_num) _)).ne'
  have hytop : y ≠ ∞ := ENNReal.ofReal_ne_top
  have hvol : volume (rectangle I) ≤ 8 ^ D * volume E :=
    volume_rectangle_le_of_side_lt fun i j => (hRI i j).2
  have hI0 : volume (rectangle I) ≠ 0 := (volume_rectangle_pos I).ne'
  have hItop : volume (rectangle I) ≠ ∞ := volume_rectangle_ne_top I
  have h8 : ((8 : ℝ≥0∞) ^ D)⁻¹ ≤ volume E / volume (rectangle I) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hI0) (Or.inl hItop)]
    have h80 : (8 : ℝ≥0∞) ^ D ≠ 0 := pow_ne_zero _ (by norm_num)
    have h8t : (8 : ℝ≥0∞) ^ D ≠ ∞ := ENNReal.pow_ne_top (by norm_num)
    calc ((8 : ℝ≥0∞) ^ D)⁻¹ * volume (rectangle I)
        ≤ ((8 : ℝ≥0∞) ^ D)⁻¹ * (8 ^ D * volume E) := by gcongr
      _ = volume E := by rw [← mul_assoc, ENNReal.inv_mul_cancel h80 h8t, one_mul]
  have hy8 : y = ((8 : ℝ≥0∞) ^ D) ^ s := by
    rw [hy, show ((8 : ℝ≥0∞) ^ D) = ENNReal.ofReal ((8 : ℝ) ^ D) by
        rw [ENNReal.ofReal_pow (by norm_num)]; norm_num,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hs0.le, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
  have hratio : y⁻¹ ≤ (volume E / volume (rectangle I)) ^ s := by
    rw [hy8, ← ENNReal.inv_rpow]
    exact ENNReal.rpow_le_rpow h8 hs0.le
  -- conclude with `μ = ϱ dx`
  rw [weightedMeasure_rectangleIco]
  set ν := weightedMeasure w with hν
  change ENNReal.ofReal A⁻¹ * (volume E / volume (rectangle I)) ^ s ≤ ν E / ν (rectangle I)
    at hld
  rcases eq_or_ne (ν (rectangle I)) 0 with h0 | h0
  · rw [h0]
    exact zero_le
  have hνtop : ν (rectangle I) ≠ ∞ := weightedMeasure_rectangle_ne_top hwli I
  have h1 : ENNReal.ofReal A⁻¹ * y⁻¹ ≤ ν E / ν (rectangle I) :=
    (mul_le_mul_of_nonneg_left hratio zero_le).trans hld
  rw [ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl hνtop)] at h1
  have hAA : ENNReal.ofReal A * ENNReal.ofReal A⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hA0.le, mul_inv_cancel₀ hA0.ne', ENNReal.ofReal_one]
  have hyy : y * y⁻¹ = 1 := ENNReal.mul_inv_cancel hy0 hytop
  calc ν (rectangle I) = (y * y⁻¹) * (ENNReal.ofReal A * ENNReal.ofReal A⁻¹) * ν (rectangle I) := by
        rw [hyy, hAA, one_mul, one_mul]
    _ = (y * ENNReal.ofReal A) * (ENNReal.ofReal A⁻¹ * y⁻¹ * ν (rectangle I)) := by ring
    _ ≤ (y * ENNReal.ofReal A) * ν E := by gcongr
    _ = y * c * ν E := by rw [hcA]

end ComparisonAp

/-- The transfer of dyadic maximal estimates, rectangular `A_s` case, with `K = 8^{ds} [ϱ]_{A_s}`. -/
theorem continuousComparisonAp : ContinuousComparisonAp := by
  intro m d _ s w hw S hS f x
  exact setAverageMaximal_scale_le_of_cover _ hS
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw.2.2.ne)
    (fun R _ _ I hI hRI =>
      weightedMeasure_rectangleIco_le hw (isCubeProduct_of_mem_roundedFamily hI) hRI) f x

/-! ## Transfer of endpoint and strong estimates -/

section Transfer

/-- The dilation bound for the Orlicz function with a real power `α ≥ 0`:
`Ku [log(e + Ku)]^α ≤ K (1 + log K)^α u [log(e + u)]^α` for `K ≥ 1` and `u ≥ 0`, from
`log(e + Ku) ≤ (1 + log K) log(e + u)`. -/
theorem logOrliczReal_mul_le {α K u : ℝ} (hα : 0 ≤ α) (hK : 1 ≤ K) (hu : 0 ≤ u) :
    logOrliczReal α (K * u) ≤ K * (1 + Real.log K) ^ α * logOrliczReal α u := by
  unfold logOrliczReal
  have hKu : 0 ≤ K * u := mul_nonneg (by linarith) hu
  have h0 : 0 ≤ Real.log (Real.exp 1 + K * u) :=
    zero_le_one.trans (one_le_log_exp_one_add hKu)
  have hlogK : 0 ≤ 1 + Real.log K := by linarith [Real.log_nonneg hK]
  have hL : 0 ≤ Real.log (Real.exp 1 + u) := zero_le_one.trans (one_le_log_exp_one_add hu)
  calc K * u * Real.log (Real.exp 1 + K * u) ^ α
      ≤ K * u * ((1 + Real.log K) * Real.log (Real.exp 1 + u)) ^ α :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h0 (log_exp_one_add_mul_le hK hu) hα) hKu
    _ = K * (1 + Real.log K) ^ α * (u * Real.log (Real.exp 1 + u) ^ α) := by
        rw [Real.mul_rpow hlogK hL]
        ring

variable {m : ℕ} {d : Fin m → ℕ}

/-- The endpoint transfer: if `M_{G,μ} f ≤ K max_τ M_{F_τ,μ} f` for finitely many families `F_τ`
with `K ≥ 1`, and each `F_τ` satisfies the endpoint with power `α ≥ 0` and constant `C`, then
`G` satisfies it with constant `#τ · max(C, 0) · K (1 + log K)^α`. The level set of `M_{G,μ} f`
at `λ` lies in the union of the level sets of `M_{F_τ,μ} f` at `λ/K`. -/
theorem endpointBound_of_domination {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)}
    {G : Set (Rectangle d)} {ι : Type*} [Fintype ι] {F : ι → Set (Rectangle d)} {K α C : ℝ}
    (hK : 1 ≤ K) (hα : 0 ≤ α)
    (hdom : ∀ f x, setAverageMaximal μ S G f x ≤
      ENNReal.ofReal K * ⨆ τ, setAverageMaximal μ rectangleIco (F τ) f x)
    (hF : ∀ τ, EndpointBound μ rectangleIco (F τ) α C) :
    EndpointBound μ S G α ((Fintype.card ι : ℝ) * max C 0 * (K * (1 + Real.log K) ^ α)) := by
  intro f hf lam hlam
  have hK0 : 0 < K := by linarith
  have hL0 : 0 ≤ K * (1 + Real.log K) ^ α :=
    mul_nonneg hK0.le (Real.rpow_nonneg (by linarith [Real.log_nonneg hK]) _)
  have hpt : ∀ x, ENNReal.ofReal (logOrliczReal α (|f x| / (lam / K))) ≤
      ENNReal.ofReal (K * (1 + Real.log K) ^ α) *
        ENNReal.ofReal (logOrliczReal α (|f x| / lam)) := by
    intro x
    rw [← ENNReal.ofReal_mul hL0]
    apply ENNReal.ofReal_le_ofReal
    have e : |f x| / (lam / K) = K * (|f x| / lam) := by field_simp
    rw [e]
    exact logOrliczReal_mul_le hα hK (div_nonneg (abs_nonneg _) hlam.le)
  have hint : ∫⁻ x, ENNReal.ofReal (logOrliczReal α (|f x| / (lam / K))) ∂μ ≤
      ENNReal.ofReal (K * (1 + Real.log K) ^ α) *
        ∫⁻ x, ENNReal.ofReal (logOrliczReal α (|f x| / lam)) ∂μ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono hpt
  have hsub : {x | ENNReal.ofReal lam < setAverageMaximal μ S G f x} ⊆
      ⋃ τ, {x | ENNReal.ofReal (lam / K) < setAverageMaximal μ rectangleIco (F τ) f x} := by
    intro x hx
    have h1 := (show ENNReal.ofReal lam < setAverageMaximal μ S G f x from hx).trans_le
      (hdom f x)
    have h2 : ENNReal.ofReal (lam / K) < ⨆ τ, setAverageMaximal μ rectangleIco (F τ) f x := by
      rw [ENNReal.ofReal_div_of_pos hK0, ENNReal.div_lt_iff
        (Or.inl (ENNReal.ofReal_pos.2 hK0).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      exact h1
    obtain ⟨τ, hτ⟩ := lt_iSup_iff.1 h2
    exact mem_iUnion.2 ⟨τ, hτ⟩
  calc μ {x | ENNReal.ofReal lam < setAverageMaximal μ S G f x}
      ≤ μ (⋃ τ, {x | ENNReal.ofReal (lam / K) <
          setAverageMaximal μ rectangleIco (F τ) f x}) := measure_mono hsub
    _ ≤ ∑ τ, μ {x | ENNReal.ofReal (lam / K) <
          setAverageMaximal μ rectangleIco (F τ) f x} := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _τ : ι, ENNReal.ofReal (max C 0) *
          (ENNReal.ofReal (K * (1 + Real.log K) ^ α) *
            ∫⁻ x, ENNReal.ofReal (logOrliczReal α (|f x| / lam)) ∂μ) := by
        refine Finset.sum_le_sum fun τ _ => ?_
        calc _ ≤ ENNReal.ofReal C *
              ∫⁻ x, ENNReal.ofReal (logOrliczReal α (|f x| / (lam / K))) ∂μ :=
              hF τ f hf (lam / K) (div_pos hlam hK0)
          _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) hint
    _ = ENNReal.ofReal ((Fintype.card ι : ℝ) * max C 0 * (K * (1 + Real.log K) ^ α)) *
          ∫⁻ x, ENNReal.ofReal (logOrliczReal α (|f x| / lam)) ∂μ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)),
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        ring

/-- Monotonicity of `L^p` norms of functions with values in `[0, ∞]`, for a measurable smaller
function. (A function that is not almost everywhere strongly measurable has norm `∞`.) -/
theorem eLpNorm_le_eLpNorm_of_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ≥0∞} (hf : AEStronglyMeasurable f μ) (h : ∀ x, f x ≤ g x) {p : ℝ}
    (hp : 0 < p) :
    eLpNorm f (ENNReal.ofReal p) μ ≤ eLpNorm g (ENNReal.ofReal p) μ := by
  by_cases hg : AEStronglyMeasurable g μ
  · have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hf,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hg]
    simp only [eNorm_eq_self, ENNReal.toReal_ofReal hp.le]
    gcongr with x
    exact h x
  · rw [eLpNorm_of_not_aestronglyMeasurable hg]
    exact le_top

/-- `L^p` norms of functions with values in `[0, ∞]` under a finite factor. -/
theorem eLpNorm_const_mul_le_ennreal {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {c : ℝ≥0∞} (hc : c ≠ ∞) (g : X → ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    eLpNorm (fun x => c * g x) (ENNReal.ofReal p) μ ≤ c * eLpNorm g (ENNReal.ofReal p) μ := by
  by_cases hg : AEStronglyMeasurable g μ
  · have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
    have hcg : AEStronglyMeasurable (fun x => c * g x) μ :=
      (hg.aemeasurable.const_mul c).aestronglyMeasurable
    refine le_of_eq ?_
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hcg,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hg]
    simp only [eNorm_eq_self, ENNReal.toReal_ofReal hp.le]
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le hc),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hp.ne', ENNReal.rpow_one]
  · rcases eq_or_ne c 0 with rfl | hc0
    · simp
    · rw [eLpNorm_of_not_aestronglyMeasurable hg, ENNReal.mul_top hc0]
      exact le_top

/-- The maximal function of a family of open rectangles is lower semicontinuous: it is the
supremum of the functions `⟨|f|⟩_R^μ 1_R` with `R` open. -/
theorem lowerSemicontinuous_setAverageMaximal_openRectangle (μ : Measure (Point d))
    (G : Set (Rectangle d)) (f : Point d → ℝ) :
    LowerSemicontinuous (setAverageMaximal μ openRectangle G f) := by
  have key : ∀ (R : Rectangle d) (x : Point d),
      (⨆ (_ : x ∈ openRectangle R),
        (∫⁻ y in openRectangle R, ENNReal.ofReal |f y| ∂μ) / μ (openRectangle R)) =
      (openRectangle R).indicator (fun _ =>
        (∫⁻ y in openRectangle R, ENNReal.ofReal |f y| ∂μ) / μ (openRectangle R)) x := by
    intro R x
    by_cases hx : x ∈ openRectangle R <;> simp [hx]
  show LowerSemicontinuous fun x => ⨆ R ∈ G, ⨆ (_ : x ∈ openRectangle R),
    (∫⁻ y in openRectangle R, ENNReal.ofReal |f y| ∂μ) / μ (openRectangle R)
  simp_rw [key]
  refine lowerSemicontinuous_biSup fun R _ => ?_
  refine IsOpen.lowerSemicontinuous_indicator ?_ zero_le
  rw [openRectangle_eq_interior]
  exact isOpen_interior

/-- The maximal function of a family of open rectangles is measurable. -/
theorem aestronglyMeasurable_setAverageMaximal_openRectangle (μ : Measure (Point d))
    (G : Set (Rectangle d)) (f : Point d → ℝ) :
    AEStronglyMeasurable (setAverageMaximal μ openRectangle G f) μ :=
  (lowerSemicontinuous_setAverageMaximal_openRectangle μ G f).measurable.aestronglyMeasurable

/-- The strong transfer: under the same domination with `K ≥ 0`, if each `F_τ` satisfies the
strong estimate with power `β` and constant `C`, then `G` satisfies it with constant
`K · #τ · max(C, 0)`. Take `L^p(μ)` norms in `M_{G,μ} f ≤ K ∑_τ M_{F_τ,μ} f`. -/
theorem strongBound_of_domination {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)}
    {G : Set (Rectangle d)} {ι : Type*} [Fintype ι] {F : ι → Set (Rectangle d)} {K β C : ℝ}
    (hK : 0 ≤ K) (hmeas : ∀ f, AEStronglyMeasurable (setAverageMaximal μ S G f) μ)
    (hdom : ∀ f x, setAverageMaximal μ S G f x ≤
      ENNReal.ofReal K * ⨆ τ, setAverageMaximal μ rectangleIco (F τ) f x)
    (hF : ∀ τ, StrongBound μ rectangleIco (F τ) β C) :
    StrongBound μ S G β (K * Fintype.card ι * max C 0) := by
  intro p hp1 hp2 f hf
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp1.le
  set q : ℝ := (p / (p - 1)) ^ β with hq
  have hq0 : 0 ≤ q := Real.rpow_nonneg (div_nonneg hp0.le (sub_pos.2 hp1).le) _
  set g : ι → Point d → ℝ≥0∞ := fun τ => setAverageMaximal μ rectangleIco (F τ) f with hg
  have hpt : ∀ x, setAverageMaximal μ S G f x ≤
      (∑ τ, fun y => ENNReal.ofReal K * g τ y) x := by
    intro x
    rw [Finset.sum_apply, ← Finset.mul_sum]
    refine (hdom f x).trans (mul_le_mul_of_nonneg_left (iSup_le fun τ => ?_) zero_le)
    exact Finset.single_le_sum (f := fun τ => g τ x) (fun _ _ => zero_le)
      (Finset.mem_univ τ)
  have hτ : ∀ τ, eLpNorm (fun y => ENNReal.ofReal K * g τ y) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal K * (ENNReal.ofReal (max C 0 * q) * eLpNorm f (ENNReal.ofReal p) μ) := by
    intro τ
    refine (eLpNorm_const_mul_le_ennreal ENNReal.ofReal_ne_top _ hp0).trans ?_
    gcongr
    refine (hF τ p hp1 hp2 f hf).trans ?_
    gcongr
    exact le_max_left _ _
  calc eLpNorm (setAverageMaximal μ S G f) (ENNReal.ofReal p) μ
      ≤ eLpNorm (∑ τ, fun y => ENNReal.ofReal K * g τ y) (ENNReal.ofReal p) μ :=
        eLpNorm_le_eLpNorm_of_le (hmeas f) hpt hp0
    _ ≤ ∑ τ, eLpNorm (fun y => ENNReal.ofReal K * g τ y) (ENNReal.ofReal p) μ :=
        eLpNorm_sum_le hp
    _ ≤ ∑ _τ : ι, ENNReal.ofReal K *
          (ENNReal.ofReal (max C 0 * q) * eLpNorm f (ENNReal.ofReal p) μ) :=
        Finset.sum_le_sum fun τ _ => hτ τ
    _ = ENNReal.ofReal (K * Fintype.card ι * max C 0 * q) * eLpNorm f (ENNReal.ofReal p) μ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hK (Nat.cast_nonneg _)) (le_max_right _ _)),
          ENNReal.ofReal_mul (mul_nonneg hK (Nat.cast_nonneg _)), ENNReal.ofReal_mul hK,
          ENNReal.ofReal_natCast, ENNReal.ofReal_mul (le_max_right _ _)]
        ring

/-- A larger constant preserves the endpoint estimate. -/
theorem EndpointBound.mono_const {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)}
    {G : Set (Rectangle d)} {α C C' : ℝ} (h : EndpointBound μ S G α C) (hC : C ≤ C') :
    EndpointBound μ S G α C' := fun f hf lam hlam =>
  (h f hf lam hlam).trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hC) zero_le)

/-- A larger constant preserves the strong estimate. -/
theorem StrongBound.mono_const {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)}
    {G : Set (Rectangle d)} {β C C' : ℝ} (h : StrongBound μ S G β C) (hC : C ≤ C') :
    StrongBound μ S G β C' := by
  intro p hp1 hp2 f hf
  refine (h p hp1 hp2 f hf).trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
  exact mul_le_mul_of_nonneg_right hC
    (Real.rpow_nonneg (div_nonneg (zero_le_one.trans hp1.le) (sub_pos.2 hp1).le) _)

end Transfer

/-- The endpoint transfer after the transfer of dyadic maximal estimates, doubling case. -/
theorem continuousEndpointTransfer : ContinuousEndpointTransfer := by
  intro m d _ Dc α C hα
  obtain ⟨K, hK1, hK⟩ := exists_continuousDomination_constant d Dc
  exact ⟨_, fun S hS μ _ hD hF =>
    endpointBound_of_domination hK1 hα (hK S hS μ hD) hF⟩

/-- The strong transfer after the transfer of dyadic maximal estimates, doubling case. -/
theorem continuousStrongTransfer : ContinuousStrongTransfer := by
  intro m d _ Dc β C
  obtain ⟨K, hK1, hK⟩ := exists_continuousDomination_constant d Dc
  exact ⟨_, fun S hS μ _ hD hF =>
    strongBound_of_domination (zero_le_one.trans hK1)
      (aestronglyMeasurable_setAverageMaximal_openRectangle μ _) (hK S hS μ hD) hF⟩

/-- Both transfers with the `A_s` comparison, with `K = max(1, 8^{ds} A)`. -/
theorem continuousTransferAp : ContinuousTransferAp := by
  intro m d _ s A α β C hs hα
  set K : ℝ := max 1 ((8 : ℝ) ^ (((∑ i, d i : ℕ) : ℝ) * s) * A) with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  set n : ℝ := (Fintype.card (∀ i, Fin (d i) → Fin 3) : ℝ) with hn
  refine ⟨max (n * max C 0 * (K * (1 + Real.log K) ^ α)) (K * n * max C 0),
    fun w hw hA S hS => ?_⟩
  have hAp : RectangularAp s w := ⟨hs, hw, hA.trans_lt ENNReal.ofReal_lt_top⟩
  have hdom : ∀ f x, setAverageMaximal (weightedMeasure w) openRectangle (scaleRectangles S) f x ≤
      ENNReal.ofReal K * ⨆ tau : ∀ i, Fin (d i) → Fin 3,
        setAverageMaximal (weightedMeasure w) rectangleIco (roundedFamily tau S) f x := by
    intro f x
    refine (continuousComparisonAp m d ‹_› s w hAp S hS f x).trans ?_
    gcongr
    calc ENNReal.ofReal ((8 : ℝ) ^ (((∑ i, d i : ℕ) : ℝ) * s)) * rectangularCharacteristic s w
        ≤ ENNReal.ofReal ((8 : ℝ) ^ (((∑ i, d i : ℕ) : ℝ) * s)) * ENNReal.ofReal A := by gcongr
      _ = ENNReal.ofReal ((8 : ℝ) ^ (((∑ i, d i : ℕ) : ℝ) * s) * A) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal K := ENNReal.ofReal_le_ofReal (le_max_right _ _)
  exact ⟨fun hF => (endpointBound_of_domination hK1 hα hdom hF).mono_const (le_max_left _ _),
    fun hF => (strongBound_of_domination (zero_le_one.trans hK1)
      (aestronglyMeasurable_setAverageMaximal_openRectangle _ _) hdom hF).mono_const
      (le_max_right _ _)⟩

/-! ## Identifications with the Endpoint and Weighted specifications

The statements of this section reuse the averages and weights of the dyadic slicing endpoint
specification (`Endpoint.Specification`) and of the change-of-measure specification
(`Weighted`), and add real powers. The lemmas below connect the two formulations of the same
objects.

* The maximal function over `(lower, upper]` rectangles is the weighted
  `M_{G,μ}` (`setAverageMaximal_rectangle_eq_measureMaximal`), and the strong estimate over
  such rectangles is the weighted norm inequality for `1 < p ≤ 2`.
* For a natural power the real Orlicz function is `u [log(e + u)]^k`, and the endpoint with
  power `m - 2 = n - 1` is the dyadic slicing `L log^{m-2} L` endpoint.
* The rectangular `A_s` bound of dyadic slicing and the bound on the weighted characteristic
  `[w]_{A_s} ≤ A` are identified by `Endpoint.apBound_iff_characteristic`. The lemma
  `isCubeProduct_iff_mem_cubeRectangles` identifies their families of test rectangles.
* At `j = m`, `sliceApBoundAt_last_iff` identifies the complementary-slice condition used in the dyadic estimate; the remaining factors
  `(last n).succAbove k` and `k.castSucc` are identified by `Fin.succAbove_last`.
* The doubling hypothesis on open rectangles is the dyadic slicing doubling hypothesis on the
  interiors of the `(lower, upper]` rectangles (`familyDoubling_iff` above). -/

section Identifications

variable {m : ℕ} {d : Fin m → ℕ}

/-- The maximal function over the `(lower, upper]` rectangles `R ∈ G` with `μ`-averages, in the
endpoint notation `setAverageMaximal μ rectangle G` and in the weighted notation
`measureMaximal μ G`, is the same function `M_{G,μ}`. -/
theorem setAverageMaximal_rectangle_eq_measureMaximal (μ : Measure (Point d))
    (G : Set (Rectangle d)) (f : Point d → ℝ) :
    setAverageMaximal μ rectangle G f = Weighted.measureMaximal μ G f :=
  rfl

/-- For `(lower, upper]` rectangles, the strong bound with power growth in p′ with power `β` and constant `C` is the
weighted norm inequality `‖M_{G,μ} f‖_{L^p(μ)} ≤ C (p')^β ‖f‖_{L^p(μ)}` for every
`1 < p ≤ 2`. -/
theorem strongBound_rectangle_iff_maximalBound (μ : Measure (Point d))
    (G : Set (Rectangle d)) (β C : ℝ) :
    StrongBound μ rectangle G β C ↔
      ∀ p : ℝ, 1 < p → p ≤ 2 → Weighted.MaximalBound μ G p (C * (p / (p - 1)) ^ β) :=
  Iff.rfl

/-- The products of cubes of the dyadic slicing statements (`IsCubeProduct`) are the members of the
family `cubeRectangles d`. -/
theorem isCubeProduct_iff_mem_cubeRectangles (R : Rectangle d) :
    IsCubeProduct R ↔ R ∈ Weighted.cubeRectangles d :=
  Iff.rfl

/-- For a natural power `k`, the Orlicz function `u [log(e + u)]^k` with the real power of this
section is the dyadic slicing Orlicz function with the natural power. -/
theorem logOrliczReal_natCast (k : ℕ) (u : ℝ) :
    logOrliczReal (k : ℝ) u = logOrlicz k u := by
  simp only [logOrliczReal, logOrlicz, Real.rpow_natCast]

/-- For `m = n + 1` factors with `n ≥ 1`, the logarithmic endpoint inequality with the real power `m - 2 = n - 1`
is the dyadic slicing `L log^{m-2} L` endpoint, with the same constant, measure,
boundary convention and family. -/
theorem endpointBound_iff_logEndpointBound {n : ℕ} {d : Fin (n + 1) → ℕ} (hn : 1 ≤ n)
    (μ : Measure (Point d)) (S : Rectangle d → Set (Point d)) (G : Set (Rectangle d)) (C : ℝ) :
    EndpointBound μ S G ((n : ℝ) - 1) C ↔ LogEndpointBound μ S G C := by
  have h : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hn, Nat.cast_one]
  simp only [EndpointBound, LogEndpointBound, h, logOrliczReal_natCast]

/-- The rectangular `A_s` bound is unchanged when the factor dimensions `d₁ = d₂` are identified
and the scalar coordinates are relabelled accordingly. -/
theorem apBound_reindex {n : ℕ} {d₁ d₂ : Fin n → ℕ} (h : d₁ = d₂)
    (hsum : ∑ i, d₁ i = ∑ i, d₂ i) {s A : ℝ} (v : Point d₁ → ℝ) :
    ApBound s A v ↔ ApBound s A (fun x : Point d₂ => v fun q => x (Fin.cast hsum q)) := by
  subst h
  exact Iff.rfl

/-- Evaluating a transported function on `Fin a` at a point of `Fin b`, for `a = b`. -/
theorem cast_fun_fin_apply {a b : ℕ} (hab : a = b) (e : (Fin a → ℝ) = (Fin b → ℝ))
    (g : Fin a → ℝ) (l : Fin b) : cast e g l = g (Fin.cast hab.symm l) := by
  subst hab
  rfl

/-- Inserting the block `t` in the last factor is appending it: the point `insertBlock (last n) x t`
of the slice formulation of this section is the point `(x, t) = appendLastPoint x t` of the
dyadic slicing slice formulation, after the identification `(last n).succAbove k = k` of the
remaining factors. -/
theorem insertBlock_last {n : ℕ} {d : Fin (n + 1) → ℕ}
    (hsum : ∑ k : Fin n, d ((Fin.last n).succAbove k) = ∑ k : Fin n, d k.castSucc)
    (x : Point (fun k : Fin n => d k.castSucc)) (t : Fin (d (Fin.last n)) → ℝ) :
    insertBlock (Fin.last n) (fun q => x (Fin.cast hsum q)) t = appendLastPoint x t := by
  funext q
  obtain ⟨⟨i, l⟩, rfl⟩ := finSigmaFinEquiv.surjective q
  unfold insertBlock
  rw [Equiv.symm_apply_apply]
  induction i using Fin.lastCases with
  | last =>
    -- the coordinate `(m, l)` of `(x, t)` is `t l`
    have e : Fin.cast (Fin.sum_univ_castSucc d) (finSigmaFinEquiv (n := d) ⟨Fin.last n, l⟩) =
        Fin.natAdd (∑ i : Fin n, d i.castSucc) l := by
      ext
      simp only [Fin.val_cast, Fin.val_natAdd, finSigmaFinEquiv_apply]
      rfl
    rw [Fin.insertNth_apply_same, appendLastPoint, e, Fin.addCases_right]
  | cast k =>
    -- the coordinate `(k, l)` of `(x, t)`, for a factor `k < m`, is the coordinate `(k, l)` of `x`
    have e : Fin.cast (Fin.sum_univ_castSucc d) (finSigmaFinEquiv (n := d) ⟨k.castSucc, l⟩) =
        Fin.castAdd (d (Fin.last n))
          (finSigmaFinEquiv (n := fun i : Fin n => d i.castSucc) ⟨k, l⟩) := by
      ext
      simp only [Fin.val_cast, Fin.val_castAdd, finSigmaFinEquiv_apply]
      rfl
    rw [Fin.insertNth_last, Fin.snoc_castSucc, appendLastPoint, e, Fin.addCases_left,
      cast_fun_fin_apply (congrArg d (Fin.succAbove_last_apply k))]
    refine congrArg x (Fin.ext ?_)
    simp [finSigmaFinEquiv_apply, Fin.succAbove_last]

/-- At the last factor, the two slice weight conditions both require
`[ϱ(·, t)]_{A_s} ≤ A` in the first `m - 1` factors for almost every `t`. -/
theorem sliceApBoundAt_last_iff {n : ℕ} {d : Fin (n + 1) → ℕ} {s A : ℝ} {w : Point d → ℝ} :
    SliceApBoundAt (Fin.last n) s A w ↔ SliceApBound s A w := by
  have h : (fun k : Fin n => d ((Fin.last n).succAbove k)) = fun k => d k.castSucc := by
    funext k
    rw [Fin.succAbove_last_apply]
  have hsum : ∑ k : Fin n, d ((Fin.last n).succAbove k) = ∑ k : Fin n, d k.castSucc := by
    simp only [Fin.succAbove_last]
  unfold SliceApBoundAt SliceApBound
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun t => ?_)
  refine (apBound_reindex h hsum _).trans ?_
  simp only [insertBlock_last]

end Identifications

/-! ## Incompatible strong powers

A strong estimate with power `β` and a lower bound `c (p')^k` for all `1 < p ≤ 2` with `β < k`
cannot hold together: testing at `p' = t` gives `c t^k ≤ C t^β`, and `t^{k-β} → ∞`. This is
the reduction from the strong lower bound to the endpoint and sparse powers. -/

/-- If `M_{G,μ}` satisfies the strong estimate with power `β` and has `L^p(μ)` norm at least
`c (p')^k` for every `1 < p ≤ 2`, with `c > 0`, then `k ≤ β`. -/
theorem le_of_strongBound_of_normLowerBound {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)} {G : Set (Rectangle d)}
    {β C c k : ℝ} (hc : 0 < c) (hS : StrongBound μ S G β C)
    (hL : ∀ p : ℝ, 1 < p → p ≤ 2 → NormLowerBound μ S G p (c * (p / (p - 1)) ^ k)) :
    k ≤ β := by
  by_contra hβk'
  have hβk : β < k := not_le.mp hβk'
  -- Testing at `p = t/(t-1)`, so that `p' = t`.
  have key : ∀ t : ℝ, 2 ≤ t → c * t ^ k ≤ C * t ^ β := by
    intro t ht
    have ht1 : 0 < t - 1 := by linarith
    have hp1 : 1 < t / (t - 1) := by rw [lt_div_iff₀ ht1]; linarith
    have hp2 : t / (t - 1) ≤ 2 := by rw [div_le_iff₀ ht1]; linarith
    have hpp : t / (t - 1) / (t / (t - 1) - 1) = t := by
      have : t / (t - 1) - 1 = 1 / (t - 1) := by field_simp; ring
      rw [this]; field_simp
    have h := hL (t / (t - 1)) hp1 hp2 (C * (t / (t - 1) / (t / (t - 1) - 1)) ^ β)
      (fun f hf => hS _ hp1 hp2 f hf.aestronglyMeasurable.aemeasurable)
    rwa [hpp] at h
  have hpos : 0 < k - β := by linarith
  have hlim : Filter.Tendsto (fun t : ℝ => c * t ^ (k - β)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hpos).const_mul_atTop hc
  obtain ⟨t, ht⟩ := ((hlim.eventually_gt_atTop C).and (Filter.eventually_ge_atTop 2)).exists
  have ht0 : 0 < t := by linarith [ht.2]
  have htβ : 0 < t ^ β := Real.rpow_pos_of_pos ht0 β
  have h1 := key t ht.2
  have h2 : c * t ^ k = c * t ^ (k - β) * t ^ β := by
    rw [mul_assoc, ← Real.rpow_add ht0]; ring_nf
  rw [h2] at h1
  have h3 : c * t ^ (k - β) ≤ C := le_of_mul_le_mul_right h1 htβ
  linarith [ht.1]

/-- Homogeneity of the `L^q` norm of a `[0, ∞]`-valued function under a finite constant:
`‖c f‖_{L^q(μ)} = c ‖f‖_{L^q(μ)}` for `0 < q < ∞`. -/
theorem eLpNorm_const_mul_ennreal {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {c : ℝ≥0∞} (hc : c ≠ ⊤) {f : X → ℝ≥0∞} (hf : AEMeasurable f μ) {q : ℝ} (hq : 0 < q) :
    eLpNorm (fun x => c * f x) (ENNReal.ofReal q) μ = c * eLpNorm f (ENNReal.ofReal q) μ := by
  have h0 : ENNReal.ofReal q ≠ 0 := by simpa using hq
  have htop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h0 htop (hf.const_mul c).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal h0 htop hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq.le]
  simp only [eNorm_eq_self]
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le hc),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hq.ne', ENNReal.rpow_one]

/-- The sharpness argument for a family `G` of open rectangles with Lebesgue
measure. Suppose `M_G` is bounded on `L²` and has `L^p` norm at least `c₀ (p')^k` for
`1 < p ≤ 2`. Then no exponential power `1/γ` with `γ < k` holds on all finite `1/2`-sparse
subfamilies. By the equivalence between overlap moments and exponential integrability, such an estimate gives
`‖h_H‖_q ≲ q^γ |sh H|^{1/q}`. Sparse-to-strong duality then gives the strong power `γ`,
which contradicts the lower bound. -/
theorem not_exponentialOverlap_of_normLowerBound {m : ℕ} {d : Fin m → ℕ}
    {G : Set (Rectangle d)} {k γ c C K c₀ : ℝ} (hγ : 0 < γ) (hγk : γ < k) (hc : 0 < c)
    (hc₀ : 0 < c₀) (hEM : OpenExponentialOverlapImpliesMoments d) (hOS : OpenOverlapImpliesStrong d)
    (hL2 : ∀ f : Point d → ℝ, AEMeasurable f volume →
      eLpNorm (setAverageMaximal volume openRectangle G f) 2 volume ≤
        ENNReal.ofReal K * eLpNorm f 2 volume)
    (hlow : ∀ p : ℝ, 1 < p → p ≤ 2 →
      NormLowerBound volume openRectangle G p (c₀ * (p / (p - 1)) ^ k)) :
    ¬ ∀ H ⊆ G, H.Finite → OpenSparse volume (1 / 2) H →
      ExponentialOverlap volume H γ c C (1 / 2) := by
  intro hexp
  obtain ⟨B, hB⟩ := hEM γ c C hγ hc
  obtain ⟨C', hC'⟩ := hOS γ (2 * B) K hγ
  -- The moments of `h_H` itself, from those of `h_H / 2`.
  have hmom : ∀ H ⊆ G, H.Finite → OpenSparse volume (1 / 2) H → ∀ q : ℝ, 2 ≤ q →
      eLpNorm (openOverlap H) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal (2 * B * q ^ γ) * volume (openShadow H) ^ (1 / q) := by
    intro H hH hfin hsp q hq
    have h1 := hB volume inferInstance H hfin (1 / 2) (by norm_num) (by norm_num)
      (hexp H hH hfin hsp) q hq
    have hhalf : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
    have hmeas : Measurable (openOverlap H) := by
      have : Countable H := hfin.countable.to_subtype
      exact Measurable.tsum fun R => measurable_const.indicator
        (by rw [openRectangle_eq_interior]; exact isOpen_interior.measurableSet)
    have hscale := eLpNorm_const_mul_ennreal (μ := volume) (c := 2⁻¹) (by simp)
      hmeas.aemeasurable (lt_of_lt_of_le two_pos hq)
    rw [hhalf, hscale] at h1
    calc eLpNorm (openOverlap H) (ENNReal.ofReal q) volume
        = 2 * (2⁻¹ * eLpNorm (openOverlap H) (ENNReal.ofReal q) volume) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      _ ≤ 2 * (ENNReal.ofReal (B * q ^ γ) * volume (openShadow H) ^ (1 / q)) := by
          gcongr
      _ = ENNReal.ofReal (2 * B * q ^ γ) * volume (openShadow H) ^ (1 / q) := by
          rw [show (2 : ℝ) * B * q ^ γ = 2 * (B * q ^ γ) by ring,
            ENNReal.ofReal_mul (p := 2) (by norm_num), ENNReal.ofReal_ofNat, mul_assoc]
  have hstrong := hC' volume inferInstance G hL2 hmom
  have := le_of_strongBound_of_normLowerBound hc₀ hstrong hlow
  linarith

end Zygmund.DyadicFamilies.Continuous
