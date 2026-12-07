module

public import Zygmund.FixedFamily.ProductFactors.DyadicLower
public import Zygmund.FixedFamily.OptimalExponents
public import Zygmund.Continuous.GridTransport
public import Zygmund.FixedFamily.Implications.LowerWitnesses

/-!
# Adjoining an independent dyadic factor: full equivalence and power transfers

Proves both directions of the estimates after adjoining an independent side from `TensorUpper` and `DyadicLower`, records the weighted strong estimate for all
`1 < p < ∞` and the half-open boundary convention `rectangleIco`, and establishes the exact
identities for admissible power sets and optimal exponents (`FixedFamily.endpointPowers`,
`FixedFamily.strongPowers`, `FixedFamily.exponentialPowers`) across an independent dyadic factor:

* `endpointPowers volume rectangle (E' × 𝒟^m) = strongPowers volume rectangle E'`
  (including `β = 0`), hence `sInf (endpointPowers (E' × 𝒟^m)) = sInf (strongPowers E')`;
* for `β ≥ 0`, `β + 1 ∈ strongPowers (E' × 𝒟^m) ↔ β ∈ strongPowers E'`, and when `E'` is
  nonempty, `strongPowers (E' × 𝒟^m) = (· + 1) '' strongPowers E'` and
  `sInf (strongPowers (E' × 𝒟^m)) = sInf (strongPowers E') + 1`;
* when `E'` is nonempty and has some strong power,
  `exponentialPowers (E' × 𝒟^m) = strongPowers (E' × 𝒟^m)`.

Also provides reusable lower-bound and sharpness-transfer theorems (`normLowerBound_productFamily_allGridCubes`,
`not_endpointEstimate_of_normLowerBound`, `sharp_strongPowers_of_bounds`,
`sharp_endpointPowers_of_bounds`) for the continuous and monomial applications.

-/

open BoxIntegral MeasureTheory Set
open scoped ENNReal BigOperators

namespace Zygmund.DyadicFamilies.HalfOpen.Factors.Powers

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification
  Zygmund.DyadicFamilies.HalfOpen.Factors.TensorUpper
  Zygmund.DyadicFamilies.HalfOpen.Factors.DyadicLower

/-! ## Endpoint powers and weighted strong bounds after adjoining an independent side -/

/-- The constant density `1` is a weight and satisfies the uniform rectangular weight condition on complementary slices in every
distinguished coordinate `j` with `A = 1` for every `s > 1`. -/
public theorem sliceCoordinateWeight_const_one {n : ℕ} {d : Fin (n + 1) → ℕ}
    (j : Fin (n + 1)) {s : ℝ} (hs : 1 < s) :
    Weighted.IsWeight (fun _ : Point d => (1 : ℝ)) ∧
      Slicing.SliceCoordinateWeight j s 1 (fun _ : Point d => (1 : ℝ)) := by
  let _ := hs
  refine ⟨⟨fun _ => zero_lt_one, locallyIntegrable_const (1 : ℝ)⟩, ?_⟩
  refine Filter.Eventually.of_forall fun _ => ?_
  rw [ENNReal.ofReal_one]
  unfold Weighted.rectangularCharacteristic
  refine iSup₂_le fun R _ => ?_
  simp only [Real.one_rpow, ENNReal.ofReal_one]
  unfold Weighted.measureAverage
  rw [setLIntegral_one]
  rcases eq_or_ne (volume (rectangle R)) 0 with h0 | h0
  · rw [h0, ENNReal.zero_div, zero_mul]
    exact zero_le
  · have htop : volume (rectangle R) ≠ ⊤ := by
      have h1 : Weighted.weightedMeasure (fun _ : Point (fun i : Fin n => d (j.succAbove i)) =>
          (1 : ℝ)) = volume := by
        rw [Weighted.weightedMeasure]
        simp only [ENNReal.ofReal_one]
        exact withDensity_one
      rw [← h1]
      exact Weighted.weightedMeasure_rectangle_ne_top (locallyIntegrable_const (1 : ℝ)) R
    rw [ENNReal.div_self h0 htop, ENNReal.one_rpow, mul_one]

/-- Extending a strong estimate `‖M_{E,μ}‖_{p → p} ≤ B (p')^γ` (`1 < p ≤ 2`, `γ ≥ 0`) to all
`1 < p < ∞` via the strong estimate with power growth in p′ (`FixedFamily.fixedPower`). -/
public theorem strongBound_all_p_of_strongEstimate {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)}
    {γ B : ℝ} (hγ : 0 ≤ γ) (hstrong : FixedFamily.StrongEstimate μ S E γ B) :
    ∀ p : ℝ, 1 < p →
      FixedFamily.StrongBound μ S E p (max (B * 2 ^ γ) 1 * (p / (p - 1)) ^ γ) := by
  intro p hp1
  set A : ℝ := max (B * 2 ^ γ) 1 with hA_def
  have hA1 : 1 ≤ A := le_max_right _ _
  have hA0 : 0 ≤ A := le_trans zero_le_one hA1
  have h2γ : (1 : ℝ) ≤ 2 ^ γ := Real.one_le_rpow one_le_two hγ
  have hBA : B ≤ A := by
    rcases le_or_gt B 0 with hB0 | hBpos
    · exact hB0.trans hA0
    · calc B = B * 1 := (mul_one B).symm
        _ ≤ B * 2 ^ γ := mul_le_mul_of_nonneg_left h2γ hBpos.le
        _ ≤ A := le_max_left _ _
  by_cases hp2 : p ≤ 2
  · intro f hf
    refine (hstrong p hp1 hp2 f hf).trans ?_
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    exact mul_le_mul_of_nonneg_right hBA
      (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) γ)
  · push Not at hp2
    have h2 : FixedFamily.StrongBound μ S E 2 A := by
      intro f hf
      have h2' := hstrong 2 (by norm_num) le_rfl f hf
      rw [show (2 : ℝ) / (2 - 1) = 2 by norm_num] at h2'
      exact h2'.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl)
    have hpow := (FixedFamily.fixedPower m d μ S E p A hp2 hA0).2 h2
    have hinv : 2 / p ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    have hAp : A ^ (2 / p) ≤ A :=
      (Real.rpow_le_rpow_of_exponent_le hA1 hinv).trans_eq (Real.rpow_one A)
    have hq1 : 1 ≤ p / (p - 1) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    have hqγ : 1 ≤ (p / (p - 1)) ^ γ := Real.one_le_rpow hq1 hγ
    intro f hf
    refine (hpow f hf).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    calc A ^ (2 / p) ≤ A := hAp
      _ = A * 1 := (mul_one A).symm
      _ ≤ A * (p / (p - 1)) ^ γ := mul_le_mul_of_nonneg_left hqγ hA0

/-- **Adjoining an independent dyadic factor** (the estimates after adjoining an independent side, both directions,
including `β = 0`), for fixed block dimensions `d` with `m = n + 1 ≥ 2`. -/
public theorem independentFactor_of_dims {n : ℕ} (hn : 1 ≤ n)
    (d : Fin (n + 1) → ℕ) (hd : ∀ i, 0 < d i)
    (s A B β : ℝ) (hs : 1 < s) (hβ : 0 ≤ β) :
    (∃ C : ℝ,
      ∀ (D : ∀ i, CubeGrid (d i))
        (E' : Set (Rectangle (fun i : Fin n => d i.castSucc))),
        E' ⊆ gridRectangles (fun i : Fin n => D i.castSucc) →
        FixedFamily.StrongEstimate volume rectangle E' β B →
        ∀ (w : Point d → ℝ),
          Weighted.IsWeight w →
          Slicing.SliceCoordinateWeight (Fin.last n) s A w →
          FixedFamily.EndpointEstimate (Weighted.weightedMeasure w) rectangle
            (productFamily E' (allGridCubes (D (Fin.last n)))) β C) ∧
    (∀ C : ℝ, ∃ B' : ℝ,
      ∀ (D : ∀ i, CubeGrid (d i))
        (E' : Set (Rectangle (fun i : Fin n => d i.castSucc))),
        E' ⊆ gridRectangles (fun i : Fin n => D i.castSucc) →
        FixedFamily.EndpointEstimate volume rectangle
          (productFamily E' (allGridCubes (D (Fin.last n)))) β C →
        FixedFamily.StrongEstimate volume rectangle E' β B') := by
  exact ⟨independentFactor_endpoint_of_dims hn d hd s A B β hs hβ,
    fun C => independentFactor_converse_of_dims hn d hd β C hβ⟩

/-- **Adjoining an independent dyadic factor** (the estimates after adjoining an independent side, both directions,
including `β = 0`), uniform over all block dimension tuples `d` of a given total dimension
`totalDim`. -/
public theorem independentFactor {n : ℕ} (hn : 1 ≤ n) (totalDim : ℕ)
    (s A B β : ℝ) (hs : 1 < s) (hβ : 0 ≤ β) :
    (∃ C : ℝ,
      ∀ (d : Fin (n + 1) → ℕ), (∀ i, 0 < d i) → ∑ i, d i = totalDim →
        ∀ (D : ∀ i, CubeGrid (d i))
          (E' : Set (Rectangle (fun i : Fin n => d i.castSucc))),
          E' ⊆ gridRectangles (fun i : Fin n => D i.castSucc) →
          FixedFamily.StrongEstimate volume rectangle E' β B →
          ∀ (w : Point d → ℝ),
            Weighted.IsWeight w →
            Slicing.SliceCoordinateWeight (Fin.last n) s A w →
            FixedFamily.EndpointEstimate (Weighted.weightedMeasure w) rectangle
              (productFamily E' (allGridCubes (D (Fin.last n)))) β C) ∧
    (∀ C : ℝ, ∃ B' : ℝ,
      ∀ (d : Fin (n + 1) → ℕ), (∀ i, 0 < d i) → ∑ i, d i = totalDim →
        ∀ (D : ∀ i, CubeGrid (d i))
          (E' : Set (Rectangle (fun i : Fin n => d i.castSucc))),
          E' ⊆ gridRectangles (fun i : Fin n => D i.castSucc) →
          FixedFamily.EndpointEstimate volume rectangle
            (productFamily E' (allGridCubes (D (Fin.last n)))) β C →
          FixedFamily.StrongEstimate volume rectangle E' β B') := by
  exact ⟨independentFactor_endpoint hn totalDim s A B β hs hβ,
    fun C => independentFactor_converse hn totalDim β C hβ⟩

/-- Lebesgue equivalence in the estimates after adjoining an independent side (including `β = 0`): for `m = n + 1 ≥ 2` and
`E' ⊆ 𝒟¹ × ⋯ × 𝒟^{m-1}`, the product family `E' × 𝒟^m` has Lebesgue endpoint power `β ≥ 0` if
and only if `E'` has Lebesgue strong power `β`. -/
public theorem independentFactor_lebesgue_iff {n : ℕ} (hn : 1 ≤ n)
    {d : Fin (n + 1) → ℕ} (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i))
    {E' : Set (Rectangle (fun i : Fin n => d i.castSucc))}
    (hE' : E' ⊆ gridRectangles (fun i : Fin n => D i.castSucc))
    {β : ℝ} (hβ : 0 ≤ β) :
    (∃ C : ℝ, FixedFamily.EndpointEstimate volume rectangle
        (productFamily E' (allGridCubes (D (Fin.last n)))) β C) ↔
      (∃ B : ℝ, FixedFamily.StrongEstimate volume rectangle E' β B) := by
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨B, hB⟩ := independentFactor_converse_of_dims hn d hd β C hβ
    exact ⟨B, hB D E' hE' hC⟩
  · rintro ⟨B, hB⟩
    obtain ⟨C, hC⟩ := independentFactor_endpoint_of_dims hn d hd 2 1 B β (by norm_num) hβ
    obtain ⟨hw, hslice⟩ :=
      sliceCoordinateWeight_const_one (d := d) (Fin.last n) (s := 2) (by norm_num)
    have hvol : Weighted.weightedMeasure (fun _ : Point d => (1 : ℝ)) = volume := by
      rw [Weighted.weightedMeasure]
      simp only [ENNReal.ofReal_one]
      exact withDensity_one
    refine ⟨C, ?_⟩
    have h := hC D E' hE' hB (fun _ => 1) hw hslice
    rwa [hvol] at h

/-- Weighted strong estimate for `E' × 𝒟^m` with power `β + 1` (for `1 < p ≤ 2` and all
`1 < p < ∞`), deduced from the estimates after adjoining an independent side, the passage from the endpoint to strong L^p, and
the strong estimate with power growth in p′. -/
public theorem independentFactor_weightedStrong_of_dims {n : ℕ} (hn : 1 ≤ n)
    (d : Fin (n + 1) → ℕ) (hd : ∀ i, 0 < d i)
    (s A B β : ℝ) (hs : 1 < s) (hβ : 0 ≤ β) :
    ∃ C : ℝ,
      ∀ (D : ∀ i, CubeGrid (d i))
        (E' : Set (Rectangle (fun i : Fin n => d i.castSucc))),
        E' ⊆ gridRectangles (fun i : Fin n => D i.castSucc) →
        FixedFamily.StrongEstimate volume rectangle E' β B →
        ∀ (w : Point d → ℝ),
          Weighted.IsWeight w →
          Slicing.SliceCoordinateWeight (Fin.last n) s A w →
          FixedFamily.StrongEstimate (Weighted.weightedMeasure w) rectangle
            (productFamily E' (allGridCubes (D (Fin.last n)))) (β + 1) C ∧
          ∀ p : ℝ, 1 < p →
            FixedFamily.StrongBound (Weighted.weightedMeasure w) rectangle
              (productFamily E' (allGridCubes (D (Fin.last n)))) p
              (C * (p / (p - 1)) ^ (β + 1)) := by
  obtain ⟨C₀, hC₀⟩ := independentFactor_endpoint_of_dims hn d hd s A B β hs hβ
  obtain ⟨C₁, hC₁⟩ := FixedFamily.fixedEndpointStrong β C₀ hβ
  set C : ℝ := max (C₁ * 2 ^ (β + 1)) 1 with hC_def
  refine ⟨C, fun D E' hE' hstrong w hw hslice => ?_⟩
  have hend := hC₀ D E' hE' hstrong w hw hslice
  have hP_sub : productFamily E' (allGridCubes (D (Fin.last n))) ⊆ gridRectangles D := by
    intro R hR i
    induction i using Fin.lastCases with
    | last => exact hR.2
    | cast i => exact hE' hR.1 i
  have hP_count : (productFamily E' (allGridCubes (D (Fin.last n)))).Countable :=
    (Weighted.gridRectangles_countable D).mono hP_sub
  have hloc_w : IsLocallyFiniteMeasure (Weighted.weightedMeasure w) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨U, hU, hint⟩ := hw.2 x
    obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.1 hU
    refine ⟨V, hVopen.mem_nhds hxV, ?_⟩
    rw [Weighted.weightedMeasure, withDensity_apply _ hVopen.measurableSet]
    exact (hint.mono_set hVU).lintegral_lt_top
  have hst₁ : FixedFamily.StrongEstimate (Weighted.weightedMeasure w) rectangle
      (productFamily E' (allGridCubes (D (Fin.last n)))) (β + 1) C₁ :=
    hC₁ (n + 1) d (Weighted.weightedMeasure w) rectangle
      (productFamily E' (allGridCubes (D (Fin.last n)))) hloc_w
      (fun R _ => ⟨Weighted.measurableSet_rectangle R,
        Weighted.weightedMeasure_rectangle_ne_top hw.2 R⟩)
      (FixedFamily.finiteExhaustion_of_countable hP_count) hend
  have hall := strongBound_all_p_of_strongEstimate (by linarith : 0 ≤ β + 1) hst₁
  exact ⟨fun p hp1 _ => hall p hp1, hall⟩

/-- **Adjoining an independent dyadic factor** (the estimates after adjoining an independent side, both directions,
including `β = 0`) in the half-open boundary convention `rectangleIco`, for fixed block
dimensions `d` with `m = n + 1 ≥ 2`. -/
public theorem independentFactor_rectangleIco_of_dims {n : ℕ} (hn : 1 ≤ n)
    (d : Fin (n + 1) → ℕ) (hd : ∀ i, 0 < d i)
    (s A B β : ℝ) (hs : 1 < s) (hβ : 0 ≤ β) :
    (∃ C : ℝ,
      ∀ (D : ∀ i, CubeGrid (d i))
        (E' : Set (Rectangle (fun i : Fin n => d i.castSucc))),
        E' ⊆ gridRectangles (fun i : Fin n => D i.castSucc) →
        FixedFamily.StrongEstimate volume rectangleIco E' β B →
        ∀ (w : Point d → ℝ),
          Weighted.IsWeight w →
          Slicing.SliceCoordinateWeight (Fin.last n) s A w →
          FixedFamily.EndpointEstimate (Weighted.weightedMeasure w) rectangleIco
            (productFamily E' (allGridCubes (D (Fin.last n)))) β C) ∧
    (∀ C : ℝ, ∃ B' : ℝ,
      ∀ (D : ∀ i, CubeGrid (d i))
        (E' : Set (Rectangle (fun i : Fin n => d i.castSucc))),
        E' ⊆ gridRectangles (fun i : Fin n => D i.castSucc) →
        FixedFamily.EndpointEstimate volume rectangleIco
          (productFamily E' (allGridCubes (D (Fin.last n)))) β C →
        FixedFamily.StrongEstimate volume rectangleIco E' β B') := by
  constructor
  · obtain ⟨C, hC⟩ := independentFactor_endpoint_of_dims hn d hd s A B β hs hβ
    refine ⟨C, fun D E' hE' hstrong w hw hslice => ?_⟩
    have hE'_count : E'.Countable :=
      (Weighted.gridRectangles_countable (fun i : Fin n => D i.castSucc)).mono hE'
    have hP_sub : productFamily E' (allGridCubes (D (Fin.last n))) ⊆ gridRectangles D := by
      intro R hR i
      induction i using Fin.lastCases with
      | last => exact hR.2
      | cast i => exact hE' hR.1 i
    have hP_count : (productFamily E' (allGridCubes (D (Fin.last n)))).Countable :=
      (Weighted.gridRectangles_countable D).mono hP_sub
    have hstrong_rect : FixedFamily.StrongEstimate volume rectangle E' β B :=
      (_root_.Zygmund.DyadicFamilies.Continuous.strongBound_rectangleIco_iff
        Measure.AbsolutelyContinuous.rfl hE'_count).1 hstrong
    have hend_rect := hC D E' hE' hstrong_rect w hw hslice
    exact (_root_.Zygmund.DyadicFamilies.Continuous.endpointBound_rectangleIco_iff
      (_root_.Zygmund.DyadicFamilies.Continuous.weightedMeasure_absolutelyContinuous w) hP_count).2 hend_rect
  · intro C
    obtain ⟨B', hB'⟩ := independentFactor_converse_of_dims hn d hd β C hβ
    refine ⟨B', fun D E' hE' hend => ?_⟩
    have hE'_count : E'.Countable :=
      (Weighted.gridRectangles_countable (fun i : Fin n => D i.castSucc)).mono hE'
    have hP_sub : productFamily E' (allGridCubes (D (Fin.last n))) ⊆ gridRectangles D := by
      intro R hR i
      induction i using Fin.lastCases with
      | last => exact hR.2
      | cast i => exact hE' hR.1 i
    have hP_count : (productFamily E' (allGridCubes (D (Fin.last n)))).Countable :=
      (Weighted.gridRectangles_countable D).mono hP_sub
    have hend_rect : FixedFamily.EndpointEstimate volume rectangle
        (productFamily E' (allGridCubes (D (Fin.last n)))) β C :=
      (_root_.Zygmund.DyadicFamilies.Continuous.endpointBound_rectangleIco_iff
        Measure.AbsolutelyContinuous.rfl hP_count).1 hend
    have hstrong_rect := hB' D E' hE' hend_rect
    exact (_root_.Zygmund.DyadicFamilies.Continuous.strongBound_rectangleIco_iff
      Measure.AbsolutelyContinuous.rfl hE'_count).2 hstrong_rect

/-! ## Admissible power sets and optimal exponents -/

/-- Exact set equality of admissible Lebesgue powers: the endpoint powers of `E' × 𝒟^m` coincide
with the strong powers of `E'` (including `0`). -/
public theorem endpointPowers_productFamily {n : ℕ} (hn : 1 ≤ n)
    {d : Fin (n + 1) → ℕ} (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i))
    {E' : Set (Rectangle (fun i : Fin n => d i.castSucc))}
    (hE' : E' ⊆ gridRectangles (fun i : Fin n => D i.castSucc)) :
    FixedFamily.endpointPowers volume rectangle
        (productFamily E' (allGridCubes (D (Fin.last n)))) =
      FixedFamily.strongPowers volume rectangle E' := by
  ext β
  simp only [FixedFamily.endpointPowers, FixedFamily.strongPowers, mem_ofPred_eq]
  exact and_congr_right fun hβ => independentFactor_lebesgue_iff hn hd D hE' hβ

/-- The optimal Lebesgue endpoint exponent of `E' × 𝒟^m` equals the optimal Lebesgue strong
exponent of `E'`. -/
public theorem sInf_endpointPowers_productFamily {n : ℕ} (hn : 1 ≤ n)
    {d : Fin (n + 1) → ℕ} (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i))
    {E' : Set (Rectangle (fun i : Fin n => d i.castSucc))}
    (hE' : E' ⊆ gridRectangles (fun i : Fin n => D i.castSucc)) :
    sInf (FixedFamily.endpointPowers volume rectangle
        (productFamily E' (allGridCubes (D (Fin.last n))))) =
      sInf (FixedFamily.strongPowers volume rectangle E') := by
  rw [endpointPowers_productFamily hn hd D hE']

/-- Shifted strong-power equivalence: for `β ≥ 0`, `β + 1` is a Lebesgue strong power of
`E' × 𝒟^m` if and only if `β` is a Lebesgue strong power of `E'`. -/
public theorem add_one_mem_strongPowers_productFamily_iff {n : ℕ} (hn : 1 ≤ n)
    {d : Fin (n + 1) → ℕ} (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i))
    {E' : Set (Rectangle (fun i : Fin n => d i.castSucc))}
    (hE' : E' ⊆ gridRectangles (fun i : Fin n => D i.castSucc))
    {β : ℝ} (hβ : 0 ≤ β) :
    β + 1 ∈ FixedFamily.strongPowers volume rectangle
        (productFamily E' (allGridCubes (D (Fin.last n)))) ↔
      β ∈ FixedFamily.strongPowers volume rectangle E' := by
  have hE'_count : E'.Countable :=
    (Weighted.gridRectangles_countable (fun i : Fin n => D i.castSucc)).mono hE'
  have hP_sub : productFamily E' (allGridCubes (D (Fin.last n))) ⊆ gridRectangles D := by
    intro R hR i
    induction i using Fin.lastCases with
    | last => exact hR.2
    | cast i => exact hE' hR.1 i
  have hP_count : (productFamily E' (allGridCubes (D (Fin.last n)))).Countable :=
    (Weighted.gridRectangles_countable D).mono hP_sub
  constructor
  · rintro ⟨-, B, hB⟩
    exact ⟨hβ, (2 : ℝ) ^ (d (Fin.last n) + 3) * B,
      strongEstimate_of_productFamily_strongEstimate (hd (Fin.last n)) hE'_count (D (Fin.last n)) hB⟩
  · intro hmem
    have hend : β ∈ FixedFamily.endpointPowers volume rectangle
        (productFamily E' (allGridCubes (D (Fin.last n)))) := by
      rw [endpointPowers_productFamily hn hd D hE']
      exact hmem
    have hvol_ne_top : ∀ R : Rectangle d, volume (rectangle R) ≠ ⊤ := by
      intro R
      have h1 : Weighted.weightedMeasure (fun _ : Point d => (1 : ℝ)) = volume := by
        rw [Weighted.weightedMeasure]
        simp only [ENNReal.ofReal_one]
        exact withDensity_one
      rw [← h1]
      exact Weighted.weightedMeasure_rectangle_ne_top (locallyIntegrable_const (1 : ℝ)) R
    exact FixedFamily.strongPower_of_endpointPower inferInstance
      (fun R _ => ⟨Weighted.measurableSet_rectangle R, hvol_ne_top R⟩)
      (FixedFamily.finiteExhaustion_of_countable hP_count) hend

/-- When `E'` is nonempty, every admissible Lebesgue strong power of `E' × 𝒟^m` is at least `1`,
because `‖M_{E'}‖_{p → p} ≥ 1` and `‖M_{𝒟^m}‖_{p → p} ≳ p'`. -/
public theorem one_le_of_mem_strongPowers_productFamily {n : ℕ}
    {d : Fin (n + 1) → ℕ} (hd_last : 1 ≤ d (Fin.last n))
    (D_last : CubeGrid (d (Fin.last n)))
    {E' : Set (Rectangle (fun i : Fin n => d i.castSucc))}
    (hE' : E'.Countable) (hE'_ne : E'.Nonempty)
    {γ : ℝ} (hγ : γ ∈ FixedFamily.strongPowers volume rectangle
      (productFamily E' (allGridCubes D_last))) :
    1 ≤ γ := by
  obtain ⟨R', hR'⟩ := hE'_ne
  obtain ⟨-, K, hK⟩ := hγ
  have hR'vol : volume (rectangle R') =
      ∏ i : Fin n, volume (R' i : Set (Fin (d i.castSucc) → ℝ)) := by
    rw [_root_.Zygmund.DyadicFamilies.Continuous.rectangle_eq_blockProd,
      _root_.Zygmund.DyadicFamilies.Continuous.volume_blockProd fun i => Weighted.measurableSet_box (R' i)]
  have hR'0 : volume (rectangle R') ≠ 0 := by
    rw [hR'vol]
    exact Finset.prod_ne_zero_iff.2 fun i _ => _root_.Zygmund.DyadicFamilies.Continuous.volume_box_ne_zero (R' i)
  have hR'top : volume (rectangle R') ≠ ⊤ := by
    rw [hR'vol]
    exact ENNReal.prod_ne_top fun i _ => _root_.Zygmund.DyadicFamilies.Continuous.volume_box_ne_top (R' i)
  have hP_count : (productFamily E' (allGridCubes D_last)).Countable := by
    have hinj : Function.Injective
        (fun R : Rectangle d => (initialProjection R, R (Fin.last n))) := by
      intro R₁ R₂ h12
      funext i
      induction i using Fin.lastCases with
      | last => exact congrArg Prod.snd h12
      | cast i => exact congrFun (congrArg Prod.fst h12) i
    exact (hE'.prod (allGridCubes_countable D_last)).preimage hinj
  have hvol_prod : prodLastMeasure (d := d) volume = volume := by
    rw [prodLastMeasure]
    exact (Endpoint.measurePreserving_appendLastPoint (d := d)).map_eq
  have hbound : ∀ p : ℝ, 1 < p → p ≤ 2 →
      ((2 : ℝ) ^ (d (Fin.last n) + 3))⁻¹ * (p / (p - 1)) ^ (1 : ℝ) ≤
        K * (p / (p - 1)) ^ γ := by
    intro p hp1 hp2
    have hp0 : 0 < p := by linarith
    have hpne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
    set g : Point (fun i : Fin n => d i.castSucc) → ℝ :=
      (rectangle R').indicator fun _ => (1 : ℝ)
    have hg : AEMeasurable g volume :=
      (measurable_const.indicator (Weighted.measurableSet_rectangle R')).aemeasurable
    have hgnorm : eLpNorm g (ENNReal.ofReal p) volume = volume (rectangle R') ^ (1 / p) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
        ENNReal.toReal_ofReal hp0.le]
      congr 1
      have hfun : ∀ x, ‖g x‖ₑ ^ p = (rectangle R').indicator (fun _ => (1 : ℝ≥0∞)) x := by
        intro x
        by_cases hx : x ∈ rectangle R'
        · simp [g, hx]
        · simp [g, hx, ENNReal.zero_rpow_of_pos hp0]
      simp_rw [hfun]
      rw [lintegral_indicator_const (Weighted.measurableSet_rectangle R'), one_mul]
    have hMg : ∀ x ∈ rectangle R', (1 : ℝ≥0∞) ≤ Weighted.measureMaximal volume E' g x := by
      intro x hx
      have havg : Weighted.measureAverage volume R' (fun y => ENNReal.ofReal |g y|) = 1 := by
        unfold Weighted.measureAverage
        rw [setLIntegral_congr_fun (Weighted.measurableSet_rectangle R')
            (g := fun _ => (1 : ℝ≥0∞)) (fun y hy => by simp [g, hy]),
          setLIntegral_const, one_mul, ENNReal.div_self hR'0 hR'top]
      rw [← havg]
      exact Weighted.measureAverage_le_measureMaximal hR' hx g
    have hMnorm : volume (rectangle R') ^ (1 / p) ≤
        eLpNorm (Weighted.measureMaximal volume E' g) (ENNReal.ofReal p) volume := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top
          (Weighted.measurable_measureMaximal volume hE' g).aestronglyMeasurable,
        ENNReal.toReal_ofReal hp0.le]
      simp only [eNorm_eq_self]
      refine ENNReal.rpow_le_rpow ?_ (by positivity)
      calc volume (rectangle R') = ∫⁻ _ in rectangle R', (1 : ℝ≥0∞) ∂volume :=
            (setLIntegral_one _).symm
        _ ≤ ∫⁻ x in rectangle R', Weighted.measureMaximal volume E' g x ^ p ∂volume := by
            refine setLIntegral_mono' (Weighted.measurableSet_rectangle R') fun x hx => ?_
            calc (1 : ℝ≥0∞) = (1 : ℝ≥0∞) ^ p := (ENNReal.one_rpow p).symm
              _ ≤ Weighted.measureMaximal volume E' g x ^ p :=
                  ENNReal.rpow_le_rpow (hMg x hx) hp0.le
        _ ≤ ∫⁻ x, Weighted.measureMaximal volume E' g x ^ p ∂volume := setLIntegral_le_lintegral _ _
    have hpos : volume (rectangle R') ^ (1 / p) ≠ 0 :=
      (ENNReal.rpow_pos (pos_iff_ne_zero.2 hR'0) hR'top).ne'
    have hfin : volume (rectangle R') ^ (1 / p) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) hR'top
    have h1_op : (1 : ℝ≥0∞) ≤ maximalOpNorm volume E' p := by
      calc (1 : ℝ≥0∞) = volume (rectangle R') ^ (1 / p) / volume (rectangle R') ^ (1 / p) :=
            (ENNReal.div_self hpos hfin).symm
        _ ≤ eLpNorm (Weighted.measureMaximal volume E' g) (ENNReal.ofReal p) volume /
              eLpNorm g (ENNReal.ofReal p) volume := by
            rw [hgnorm]
            exact ENNReal.div_le_div_right hMnorm _
        _ ≤ maximalOpNorm volume E' p := le_iSup₂_of_le g hg le_rfl
    have hlow_op : ENNReal.ofReal (((2 : ℝ) ^ (d (Fin.last n) + 3))⁻¹ * (p / (p - 1))) ≤
        maximalOpNorm volume (productFamily E' (allGridCubes D_last)) p := by
      rw [← hvol_prod]
      calc ENNReal.ofReal (((2 : ℝ) ^ (d (Fin.last n) + 3))⁻¹ * (p / (p - 1)))
          = ENNReal.ofReal (((2 : ℝ) ^ (d (Fin.last n) + 3))⁻¹ * (p / (p - 1))) * 1 :=
            (mul_one _).symm
        _ ≤ ENNReal.ofReal (((2 : ℝ) ^ (d (Fin.last n) + 3))⁻¹ * (p / (p - 1))) *
              maximalOpNorm volume E' p := mul_le_mul' le_rfl h1_op
        _ ≤ maximalOpNorm (prodLastMeasure volume) (productFamily E' (allGridCubes D_last)) p :=
            maximalOpNorm_productFamily_allGridCubes_ge hd_last volume hE' D_last hp1 hp2
    have hup_op : maximalOpNorm volume (productFamily E' (allGridCubes D_last)) p ≤
        ENNReal.ofReal (K * (p / (p - 1)) ^ γ) :=
      (maximalBound_iff_maximalOpNorm_le volume hP_count hp1).1 (hK p hp1 hp2)
    have hof := hlow_op.trans hup_op
    rw [Real.rpow_one]
    rcases ENNReal.ofReal_le_ofReal_iff'.1 hof with h | h
    · exact h
    · exfalso
      have hpos_lhs : 0 < ((2 : ℝ) ^ (d (Fin.last n) + 3))⁻¹ * (p / (p - 1)) :=
        mul_pos (by positivity) (div_pos hp0 (by linarith))
      linarith
  by_contra hlt
  push Not at hlt
  exact _root_.Zygmund.DyadicFamilies.EstimateImplications.not_forall_mul_rpow_le (c := ((2 : ℝ) ^ (d (Fin.last n) + 3))⁻¹)
    (by positivity) hlt hbound

/-- Exact set equality of admissible Lebesgue strong powers: for nonempty `E'`, the strong powers
of `E' × 𝒟^m` are the strong powers of `E'` shifted by `+ 1`. -/
public theorem strongPowers_productFamily {n : ℕ} (hn : 1 ≤ n)
    {d : Fin (n + 1) → ℕ} (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i))
    {E' : Set (Rectangle (fun i : Fin n => d i.castSucc))}
    (hE' : E' ⊆ gridRectangles (fun i : Fin n => D i.castSucc))
    (hE'_ne : E'.Nonempty) :
    FixedFamily.strongPowers volume rectangle
        (productFamily E' (allGridCubes (D (Fin.last n)))) =
      (fun β => β + 1) '' FixedFamily.strongPowers volume rectangle E' := by
  have hE'_count : E'.Countable :=
    (Weighted.gridRectangles_countable (fun i : Fin n => D i.castSucc)).mono hE'
  ext γ
  constructor
  · intro hγ
    have h1 : 1 ≤ γ :=
      one_le_of_mem_strongPowers_productFamily (hd (Fin.last n)) (D (Fin.last n)) hE'_count hE'_ne hγ
    refine ⟨γ - 1, ?_, sub_add_cancel γ 1⟩
    rw [← add_one_mem_strongPowers_productFamily_iff hn hd D hE' (sub_nonneg.2 h1),
      sub_add_cancel]
    exact hγ
  · rintro ⟨β, hβ, rfl⟩
    exact (add_one_mem_strongPowers_productFamily_iff hn hd D hE' hβ.1).2 hβ

/-- The optimal Lebesgue strong exponent shifts by `+ 1` across an independent dyadic factor
whenever `E'` is nonempty and has at least one strong power. -/
public theorem sInf_strongPowers_productFamily {n : ℕ} (hn : 1 ≤ n)
    {d : Fin (n + 1) → ℕ} (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i))
    {E' : Set (Rectangle (fun i : Fin n => d i.castSucc))}
    (hE' : E' ⊆ gridRectangles (fun i : Fin n => D i.castSucc))
    (hE'_ne : E'.Nonempty)
    (hstrong_ne : (FixedFamily.strongPowers volume rectangle E').Nonempty) :
    sInf (FixedFamily.strongPowers volume rectangle
        (productFamily E' (allGridCubes (D (Fin.last n))))) =
      sInf (FixedFamily.strongPowers volume rectangle E') + 1 := by
  rw [strongPowers_productFamily hn hd D hE' hE'_ne]
  have hbdd : BddBelow (FixedFamily.strongPowers volume rectangle E') := ⟨0, fun _ h => h.1⟩
  have hbdd' : BddBelow ((fun β => β + 1) '' FixedFamily.strongPowers volume rectangle E') :=
    ⟨1, by rintro _ ⟨β, hβ, rfl⟩; linarith [hβ.1]⟩
  refine le_antisymm ?_ ?_
  · have hle : sInf ((fun β => β + 1) '' FixedFamily.strongPowers volume rectangle E') - 1 ≤
        sInf (FixedFamily.strongPowers volume rectangle E') :=
      le_csInf hstrong_ne fun β hβ => by
        have := csInf_le hbdd' (mem_image_of_mem (fun x => x + 1) hβ)
        linarith
    linarith
  · refine le_csInf (hstrong_ne.image _) ?_
    rintro _ ⟨β, hβ, rfl⟩
    linarith [csInf_le hbdd hβ]

/-- When `E'` is nonempty and has some strong power, the admissible Lebesgue sparse-exponential
powers of `E' × 𝒟^m` coincide with its strong powers (all of which are at least `1 > 0`). -/
public theorem exponentialPowers_productFamily {n : ℕ} (hn : 1 ≤ n)
    {d : Fin (n + 1) → ℕ} (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i))
    {E' : Set (Rectangle (fun i : Fin n => d i.castSucc))}
    (hE' : E' ⊆ gridRectangles (fun i : Fin n => D i.castSucc))
    (hE'_ne : E'.Nonempty)
    (hstrong_ne : (FixedFamily.strongPowers volume rectangle E').Nonempty) :
    FixedFamily.exponentialPowers volume rectangle
        (productFamily E' (allGridCubes (D (Fin.last n)))) =
      FixedFamily.strongPowers volume rectangle
        (productFamily E' (allGridCubes (D (Fin.last n)))) := by
  have hE'_count : E'.Countable :=
    (Weighted.gridRectangles_countable (fun i : Fin n => D i.castSucc)).mono hE'
  have hP_sub : productFamily E' (allGridCubes (D (Fin.last n))) ⊆ gridRectangles D := by
    intro R hR i
    induction i using Fin.lastCases with
    | last => exact hR.2
    | cast i => exact hE' hR.1 i
  have hP_count : (productFamily E' (allGridCubes (D (Fin.last n)))).Countable :=
    (Weighted.gridRectangles_countable D).mono hP_sub
  have hvol_ne_top : ∀ R : Rectangle d, volume (rectangle R) ≠ ⊤ := by
    intro R
    have h1 : Weighted.weightedMeasure (fun _ : Point d => (1 : ℝ)) = volume := by
      rw [Weighted.weightedMeasure]
      simp only [ENNReal.ofReal_one]
      exact withDensity_one
    rw [← h1]
    exact Weighted.weightedMeasure_rectangle_ne_top (locallyIntegrable_const (1 : ℝ)) R
  have hE_data : ∀ R ∈ productFamily E' (allGridCubes (D (Fin.last n))),
      MeasurableSet (rectangle R) ∧ volume (rectangle R) ≠ ⊤ :=
    fun R _ => ⟨Weighted.measurableSet_rectangle R, hvol_ne_top R⟩
  have hX : FixedFamily.FiniteExhaustion volume rectangle
      (productFamily E' (allGridCubes (D (Fin.last n)))) :=
    FixedFamily.finiteExhaustion_of_countable hP_count
  obtain ⟨β₀, hβ₀⟩ := hstrong_ne
  obtain ⟨-, K₀, hK₀⟩ :=
    (add_one_mem_strongPowers_productFamily_iff hn hd D hE' hβ₀.1).2 hβ₀
  have hA : FixedFamily.StrongBound volume rectangle
      (productFamily E' (allGridCubes (D (Fin.last n)))) 2
      (K₀ * (2 / (2 - 1)) ^ (β₀ + 1)) := hK₀ 2 (by norm_num) le_rfl
  ext γ
  constructor
  · exact FixedFamily.strongPower_of_exponentialPower inferInstance hE_data hX hA
  · intro hγ
    have h1 : 1 ≤ γ :=
      one_le_of_mem_strongPowers_productFamily (hd (Fin.last n)) (D (Fin.last n)) hE'_count hE'_ne hγ
    exact FixedFamily.exponentialPower_of_strongPower inferInstance hE_data hX hγ (by linarith)

/-! ## Lower-bound and sharpness transfer -/

/-- Norm lower-bound transfer across an independent dyadic factor: if `‖M_{E'}‖_{p → p} ≥ c > 0`
in `NormLowerBound` form for `1 < p ≤ 2`, then
`‖M_{E' × 𝒟^m}‖_{p → p} ≥ 2^{-(d_m + 3)} p' c`. -/
public theorem normLowerBound_productFamily_allGridCubes {n : ℕ} {d : Fin (n + 1) → ℕ}
    (hd_last : 1 ≤ d (Fin.last n))
    {E' : Set (Rectangle (fun i : Fin n => d i.castSucc))} (hE' : E'.Countable)
    (D_last : CubeGrid (d (Fin.last n))) {p c : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hc : 0 < c)
    (hlow : _root_.Zygmund.DyadicFamilies.Continuous.NormLowerBound volume rectangle E' p c) :
    _root_.Zygmund.DyadicFamilies.Continuous.NormLowerBound volume rectangle
      (productFamily E' (allGridCubes D_last)) p
      (((2 : ℝ) ^ (d (Fin.last n) + 3))⁻¹ * (p / (p - 1)) * c) := by
  intro B hB
  have hp0 : 0 < p := by linarith
  have hpne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hvol_prod : prodLastMeasure (d := d) volume = volume := by
    rw [prodLastMeasure]
    exact (Endpoint.measurePreserving_appendLastPoint (d := d)).map_eq
  have hP_count : (productFamily E' (allGridCubes D_last)).Countable := by
    have hinj : Function.Injective
        (fun R : Rectangle d => (initialProjection R, R (Fin.last n))) := by
      intro R₁ R₂ h12
      funext i
      induction i using Fin.lastCases with
      | last => exact congrArg Prod.snd h12
      | cast i => exact congrFun (congrArg Prod.fst h12) i
    exact (hE'.prod (allGridCubes_countable D_last)).preimage hinj
  rcases le_or_gt B 0 with hB0 | hBpos
  · exfalso
    have hE'_empty : ∀ R' ∈ E', False := by
      intro R' hR'
      obtain ⟨Q, hQ, _⟩ := D_last.covers 0 0
      set R : Rectangle d := appendLastRect R' Q
      have hinit : initialProjection R = R' := by
        funext i
        simp [R, initialProjection, appendLastRect]
      have hR_mem : R ∈ productFamily E' (allGridCubes D_last) := by
        refine ⟨?_, ?_⟩
        · rw [hinit]; exact hR'
        · exact ⟨0, by simpa [R, appendLastRect] using hQ⟩
      have hRvol : volume (rectangle R) = ∏ i : Fin (n + 1), volume (R i : Set (Fin (d i) → ℝ)) := by
        rw [_root_.Zygmund.DyadicFamilies.Continuous.rectangle_eq_blockProd,
          _root_.Zygmund.DyadicFamilies.Continuous.volume_blockProd fun i => Weighted.measurableSet_box (R i)]
      have hR0 : volume (rectangle R) ≠ 0 := by
        rw [hRvol]
        exact Finset.prod_ne_zero_iff.2 fun i _ => _root_.Zygmund.DyadicFamilies.Continuous.volume_box_ne_zero (R i)
      have hRtop : volume (rectangle R) ≠ ⊤ := by
        rw [hRvol]
        exact ENNReal.prod_ne_top fun i _ => _root_.Zygmund.DyadicFamilies.Continuous.volume_box_ne_top (R i)
      set f : Point d → ℝ := (rectangle R).indicator fun _ => (1 : ℝ)
      have hf_meas : Measurable f := measurable_const.indicator (Weighted.measurableSet_rectangle R)
      have hf_norm : eLpNorm f (ENNReal.ofReal p) volume = volume (rectangle R) ^ (1 / p) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top
            hf_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
        congr 1
        have hfun : ∀ x, ‖f x‖ₑ ^ p = (rectangle R).indicator (fun _ => (1 : ℝ≥0∞)) x := by
          intro x
          by_cases hx : x ∈ rectangle R
          · simp [f, hx]
          · simp [f, hx, ENNReal.zero_rpow_of_pos hp0]
        simp_rw [hfun]
        rw [lintegral_indicator_const (Weighted.measurableSet_rectangle R), one_mul]
      have hf_lp : MemLp f (ENNReal.ofReal p) volume :=
        memLp_iff.2 (by
          rw [hf_norm]
          exact (ENNReal.rpow_ne_top_of_nonneg (by positivity) hRtop).lt_top)
      have hMf : ∀ x ∈ rectangle R,
          (1 : ℝ≥0∞) ≤ Weighted.measureMaximal volume (productFamily E' (allGridCubes D_last)) f x := by
        intro x hx
        have havg : Weighted.measureAverage volume R (fun y => ENNReal.ofReal |f y|) = 1 := by
          unfold Weighted.measureAverage
          rw [setLIntegral_congr_fun (Weighted.measurableSet_rectangle R)
              (g := fun _ => (1 : ℝ≥0∞)) (fun y hy => by simp [f, hy]),
            setLIntegral_const, one_mul, ENNReal.div_self hR0 hRtop]
        rw [← havg]
        exact Weighted.measureAverage_le_measureMaximal hR_mem hx f
      have hMnorm : volume (rectangle R) ^ (1 / p) ≤
          eLpNorm (Weighted.measureMaximal volume (productFamily E' (allGridCubes D_last)) f)
            (ENNReal.ofReal p) volume := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top
            (Weighted.measurable_measureMaximal volume hP_count f).aestronglyMeasurable,
          ENNReal.toReal_ofReal hp0.le]
        simp only [eNorm_eq_self]
        refine ENNReal.rpow_le_rpow ?_ (by positivity)
        calc volume (rectangle R) = ∫⁻ _ in rectangle R, (1 : ℝ≥0∞) ∂volume :=
              (setLIntegral_one _).symm
          _ ≤ ∫⁻ x in rectangle R,
                Weighted.measureMaximal volume (productFamily E' (allGridCubes D_last)) f x ^ p ∂volume := by
              refine setLIntegral_mono' (Weighted.measurableSet_rectangle R) fun x hx => ?_
              calc (1 : ℝ≥0∞) = (1 : ℝ≥0∞) ^ p := (ENNReal.one_rpow p).symm
                _ ≤ _ := ENNReal.rpow_le_rpow (hMf x hx) hp0.le
          _ ≤ _ := setLIntegral_le_lintegral _ _
      have hle0 : volume (rectangle R) ^ (1 / p) ≤ 0 := by
        calc volume (rectangle R) ^ (1 / p)
            ≤ eLpNorm (setAverageMaximal volume rectangle (productFamily E' (allGridCubes D_last)) f)
                (ENNReal.ofReal p) volume := hMnorm
          _ ≤ ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal p) volume := hB f hf_lp
          _ = 0 := by rw [ENNReal.ofReal_eq_zero.2 hB0, zero_mul]
      exact (ENNReal.rpow_pos (pos_iff_ne_zero.2 hR0) hRtop).ne' (nonpos_iff_eq_zero.1 hle0)
    have hc0 : c ≤ 0 := hlow 0 fun g _ => by
      have hM0 : setAverageMaximal volume rectangle E' g = 0 := by
        funext x
        unfold setAverageMaximal
        refine le_antisymm (iSup₂_le fun R' hR' => False.elim (hE'_empty R' hR')) bot_le
      rw [hM0, eLpNorm_zero]
      exact zero_le
    linarith
  · have hB_strong : FixedFamily.StrongBound (prodLastMeasure volume) rectangle
        (productFamily E' (allGridCubes D_last)) p B := by
      rw [hvol_prod]
      intro f hf
      rcases eq_or_ne (eLpNorm f (ENNReal.ofReal p) volume) ⊤ with htop | hfin
      · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hBpos).ne']
        exact le_top
      · exact hB f (memLp_iff.2 (lt_top_iff_ne_top.2 hfin))
    have hE'_strong :=
      strongBound_of_productFamily_strongBound hd_last volume hE' D_last hp1 hp2 hB_strong
    have hc_le : c ≤ (2 : ℝ) ^ (d (Fin.last n) + 3) * (B / (p / (p - 1))) :=
      hlow _ fun g hg => hE'_strong g hg.aestronglyMeasurable.aemeasurable
    have hq_pos : 0 < p / (p - 1) := div_pos hp0 (by linarith)
    have hfac_pos : 0 < ((2 : ℝ) ^ (d (Fin.last n) + 3))⁻¹ * (p / (p - 1)) :=
      mul_pos (by positivity) hq_pos
    have hmul := mul_le_mul_of_nonneg_left hc_le hfac_pos.le
    have hrhs : (((2 : ℝ) ^ (d (Fin.last n) + 3))⁻¹ * (p / (p - 1))) *
        ((2 : ℝ) ^ (d (Fin.last n) + 3) * (B / (p / (p - 1)))) = B := by
      have hp0' : (p : ℝ) ≠ 0 := hp0.ne'
      have hp1' : p - 1 ≠ 0 := by linarith
      field_simp
    rwa [hrhs] at hmul

/-- Endpoint sharpness from a Lebesgue norm lower bound (the passage from the endpoint to strong L^p): a family
whose maximal operator satisfies `‖M_E‖_{p → p} ≥ c (p')^k` (`c > 0`, `1 < p ≤ 2`) admits no
Lebesgue endpoint estimate with power `0 ≤ α < k - 1`. -/
public theorem not_endpointEstimate_of_normLowerBound {m : ℕ} {d : Fin m → ℕ}
    {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)}
    (hE : ∀ R ∈ E, MeasurableSet (S R) ∧ volume (S R) ≠ ⊤)
    (hexh : FixedFamily.FiniteExhaustion volume S E)
    {c k α C : ℝ} (hc : 0 < c) (hα0 : 0 ≤ α) (hαk : α + 1 < k)
    (hlow : ∀ p : ℝ, 1 < p → p ≤ 2 →
      _root_.Zygmund.DyadicFamilies.Continuous.NormLowerBound volume S E p (c * (p / (p - 1)) ^ k))
    (hend : FixedFamily.EndpointEstimate volume S E α C) : False := by
  obtain ⟨C', hC'⟩ := FixedFamily.fixedEndpointStrong α C hα0
  have hstrong : FixedFamily.StrongEstimate volume S E (α + 1) C' :=
    hC' m d volume S E inferInstance hE hexh hend
  exact _root_.Zygmund.DyadicFamilies.EstimateImplications.false_of_normLowerBound_of_strongEstimate hc hαk hlow hstrong

/-- Sharp strong power `k` from matching upper strong estimate and `c (p')^k` lower bound. -/
public theorem sharp_strongPowers_of_bounds {m : ℕ} {d : Fin m → ℕ}
    {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)} {k : ℝ} (hk : 0 ≤ k)
    (hup : ∃ K : ℝ, FixedFamily.StrongEstimate volume S E k K)
    (hlow : ∃ c : ℝ, 0 < c ∧ ∀ p : ℝ, 1 < p → p ≤ 2 →
      _root_.Zygmund.DyadicFamilies.Continuous.NormLowerBound volume S E p (c * (p / (p - 1)) ^ k)) :
    k ∈ FixedFamily.strongPowers volume S E ∧
      (∀ β < k, β ∉ FixedFamily.strongPowers volume S E) ∧
      sInf (FixedFamily.strongPowers volume S E) = k := by
  obtain ⟨K, hK⟩ := hup
  obtain ⟨c, hc, hlow⟩ := hlow
  have hk_mem : k ∈ FixedFamily.strongPowers volume S E := ⟨hk, K, hK⟩
  have hnot : ∀ β < k, β ∉ FixedFamily.strongPowers volume S E := by
    rintro β hβk ⟨-, K', hK'⟩
    exact _root_.Zygmund.DyadicFamilies.EstimateImplications.false_of_normLowerBound_of_strongEstimate hc hβk hlow hK'
  refine ⟨hk_mem, hnot, ?_⟩
  have hbdd : BddBelow (FixedFamily.strongPowers volume S E) := ⟨0, fun _ h => h.1⟩
  refine le_antisymm (csInf_le hbdd hk_mem) (le_csInf ⟨k, hk_mem⟩ fun β hβ => ?_)
  by_contra hlt
  push Not at hlt
  exact hnot β hlt hβ

/-- Sharp endpoint power `k - 1` from matching upper endpoint estimate and `c (p')^k` strong
lower bound (the passage from the endpoint to strong L^p). -/
public theorem sharp_endpointPowers_of_bounds {m : ℕ} {d : Fin m → ℕ}
    {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)}
    (hE : ∀ R ∈ E, MeasurableSet (S R) ∧ volume (S R) ≠ ⊤)
    (hexh : FixedFamily.FiniteExhaustion volume S E)
    {k : ℝ} (hk : 1 ≤ k)
    (hup : ∃ C : ℝ, FixedFamily.EndpointEstimate volume S E (k - 1) C)
    (hlow : ∃ c : ℝ, 0 < c ∧ ∀ p : ℝ, 1 < p → p ≤ 2 →
      _root_.Zygmund.DyadicFamilies.Continuous.NormLowerBound volume S E p (c * (p / (p - 1)) ^ k)) :
    k - 1 ∈ FixedFamily.endpointPowers volume S E ∧
      (∀ α < k - 1, α ∉ FixedFamily.endpointPowers volume S E) ∧
      sInf (FixedFamily.endpointPowers volume S E) = k - 1 := by
  obtain ⟨C, hC⟩ := hup
  obtain ⟨c, hc, hlow⟩ := hlow
  have hk_mem : k - 1 ∈ FixedFamily.endpointPowers volume S E := ⟨by linarith, C, hC⟩
  have hnot : ∀ α < k - 1, α ∉ FixedFamily.endpointPowers volume S E := by
    rintro α hαk ⟨hα0, C', hC'⟩
    exact not_endpointEstimate_of_normLowerBound hE hexh hc hα0 (by linarith) hlow hC'
  refine ⟨hk_mem, hnot, ?_⟩
  have hbdd : BddBelow (FixedFamily.endpointPowers volume S E) := ⟨0, fun _ h => h.1⟩
  refine le_antisymm (csInf_le hbdd hk_mem) (le_csInf ⟨k - 1, hk_mem⟩ fun α hα => ?_)
  by_contra hlt
  push Not at hlt
  exact hnot α hlt hα

end Zygmund.DyadicFamilies.HalfOpen.Factors.Powers
