module

public import Zygmund.Slicing.Geometry
public import Zygmund.MaximalEstimates.Dyadic.Overlap
public import Zygmund.Endpoint.FiniteEndpoint
public import Zygmund.Endpoint.SliceLowerDensity
public import Zygmund.ChangeOfMeasure.EndpointWeights
public import Zygmund.ChangeOfMeasure.EndpointRepresentatives
public import Zygmund.Endpoint.SparseOverlap

/-!
# The dyadic slicing estimate

The proof of the weighted dyadic Zygmund endpoint and of the two corollaries of the dyadic slicing argument.
Permuting the blocks (`slicingEndpoint_of_last`, with the transport lemmas of
`Zygmund.Slicing.Geometry`), the singleton sign group is `{m}` or its
complement, and exchanging the two groups gives the signs `({1, …, m-1}, {m})`.

Write `x = (x', t)` with `t` in the last block, `𝒟' = 𝒟¹ × ⋯ × 𝒟^{m-1}` and
`dμ_t = ϱ(·, t) dx'`. For almost every `t` the slice weight is rectangular `A_s`
in the first `m - 1` blocks with `[ϱ(·, t)]_{A_s} ≤ A`.
The estimates for these slice weights, with constants depending only
on the dimensions, `s` and `A`, are

* the lower density bound in the rectangular weight density inequalities, which makes the `1/2`-sparse slices
  `𝓖_t` of the selection `η`-sparse for `μ_t`, `η = 2^{-s} A^{-1}`;
* the weighted strong maximal estimate on `L^s(μ_t)`, which with the slice halo containment
  gives `μ_t(sh 𝓕_t) ≤ C₁ μ_t(sh 𝓖_t)`;
* the sparse overlap estimate in `m - 1` parameters on the weakly
  incomparable slices.

The ordered Córdoba–Fefferman selection supplies the incomparable `𝓖 ⊂ 𝓕`
with sparse slices and the slice halo. The finite argument (comparison of the shadows of the original and selected families,
the pairing inequality on selected rectangles, the exponential overlap estimate for the selected family, Young's inequality with `γ = m - 2`,
absorption and exhaustion by finite testing families) is
`Zygmund.Endpoint.logEndpointBound_of_sliceEstimates`.

The constants of maximal estimates and sparse overlap depend on the block dimensions. There are finitely many
dimension vectors with a given total dimension, so the largest of the resulting constants
depends only on `m`, the total dimension, `s` and `A`.

The dyadic graph estimate assumes `SignedGraph`, which gives the two monotonicity
cases used in the proof. Under the slice weight condition the endpoint gives strong
`L^p` bounds, which imply sparse overlap. The corresponding fixed-family estimates
are `Zygmund.Endpoint.lintegral_maximal_rpow_le`,
`Zygmund.Endpoint.lintegral_overlap_rpow_le` and
`Zygmund.Endpoint.lintegral_exp_le_of_moments_tail`.
-/

open BoxIntegral MeasureTheory Set
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.Slicing

open Zygmund.RectangleGeometry Zygmund.Endpoint Zygmund.Endpoint.Specification

noncomputable section

/-! ## The estimates of maximal estimates and sparse overlap for the slice weights -/

/-- The weighted strong maximal estimate on `L^s(v dx)`, tested on indicators:
`‖M_𝒟 1_E‖_{L^s(ν)}^s ≤ C ν(E)`, with `C` depending only on the dimensions, `s` and `A`. -/
theorem exists_strongMaximalBound_of_weightedFullGridMaximal
    (hmax : Maximal.WeightedFullGridMaximal) {m : ℕ} (d : Fin m → ℕ) (hd : ∀ i, 0 < d i)
    (s A : ℝ) (hs : 1 < s) :
    ∃ C : ℝ, ∀ v : Point d → ℝ, (∀ x, 0 < v x) → LocallyIntegrable v volume →
      ApBound s A v → StrongMaximalBound s C v := by
  obtain ⟨B, hB⟩ := hmax m d hd s hs A
  refine ⟨(max B 1) ^ s, ?_⟩
  intro v hv hloc hAp D E hE
  have hs0 : 0 < s := by linarith
  have hsne : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs0).ne'
  let ν := Weighted.weightedMeasure v
  have hnorm := hB v ⟨hv, hloc⟩ (apBound_iff_characteristic.mp hAp) D
    (E.indicator fun _ => (1 : ℝ)) (measurable_const.indicator hE).aemeasurable
  have hM : Measurable (maximal (gridRectangles D) (E.indicator fun _ => (1 : ℝ))) :=
    Weighted.measurable_maximal (Weighted.gridRectangles_countable D) _
  have hMnorm :
      eLpNorm (maximal (gridRectangles D) (E.indicator fun _ => (1 : ℝ)))
          (ENNReal.ofReal s) ν =
        (∫⁻ x, maximal (gridRectangles D) (E.indicator fun _ => (1 : ℝ)) x ^ s ∂ν) ^
          (1 / s) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hsne ENNReal.ofReal_ne_top
      hM.aestronglyMeasurable, ENNReal.toReal_ofReal hs0.le]
    simp only [eNorm_eq_self]
  have hEnorm : eLpNorm (E.indicator fun _ => (1 : ℝ)) (ENNReal.ofReal s) ν =
      ν E ^ (1 / s) := by
    rw [eLpNorm_indicator_const hE.nullMeasurableSet hsne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hs0.le]
    simp
  change eLpNorm (maximal (gridRectangles D) (E.indicator fun _ => (1 : ℝ)))
      (ENNReal.ofReal s) ν ≤
    ENNReal.ofReal B * eLpNorm (E.indicator fun _ => (1 : ℝ)) (ENNReal.ofReal s) ν at hnorm
  rw [hMnorm, hEnorm] at hnorm
  have hmax' : ENNReal.ofReal B ≤ ENNReal.ofReal (max B 1) :=
    ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hpow := ENNReal.rpow_le_rpow
    (hnorm.trans (mul_le_mul' hmax' le_rfl)) hs0.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hs0.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hs0.ne', ENNReal.rpow_one] at hpow
  change _ ≤ ENNReal.ofReal ((max B 1) ^ s) * ν E
  rw [← ENNReal.ofReal_rpow_of_nonneg (le_trans zero_le_one (le_max_right B 1)) hs0.le]
  exact hpow

/-- The rectangular `A_s` bound of a positive locally integrable weight is at least one, by
Hölder's inequality on a unit cube product. -/
theorem one_le_of_apBound' {m : ℕ} {d : Fin m → ℕ} {s A : ℝ} (hs : 1 < s)
    {v : Point d → ℝ} (hv0 : ∀ x, 0 < v x) (hv : LocallyIntegrable v volume)
    (hAp : ApBound s A v) : 1 ≤ A := by
  let R : Rectangle d := fun _ => ⟨0, 1, fun _ => zero_lt_one⟩
  have hR : IsCubeProduct R := fun _ _ _ => rfl
  have hvol : volume (rectangle R) = 1 := by
    simp [volume_rectangle, lowerCoord, upperCoord, R]
  have hH := volume_rpow_le_setLIntegral_mul hs hv0
    hv.aestronglyMeasurable.aemeasurable (rectangle R)
  have hA := hAp R hR
  rw [hvol, ENNReal.one_rpow] at hH
  simp only [hvol, div_one] at hA
  exact ENNReal.one_le_ofReal.mp (hH.trans hA)

/-- The sparse overlap in the form used on the slices: uniform constants `c, C` for the sparsity
parameter `η = 2^{-s} A^{-1}`. The sparse pieces of the endpoint formulation are Lebesgue
null-measurable, hence null-measurable for `v dx`; `[v]_{A_s} ≥ 1` gives `η ≤ 1`. -/
theorem exists_sparseOverlapExponential_of_sparseOverlap (hover : Maximal.SparseOverlap)
    {m : ℕ} (hm : 2 ≤ m) (d : Fin m → ℕ) (hd : ∀ i, 0 < d i) (s A : ℝ) (hs : 1 < s) :
    ∃ c C : ℝ, 0 < c ∧ ∀ v : Point d → ℝ,
      (∀ x, 0 < v x) → LocallyIntegrable v volume → ApBound s A v →
        SparseOverlapExponential v ((2 : ℝ) ^ (-s) * A⁻¹) c C := by
  obtain ⟨C, c, hc, hbound⟩ := hover m d hm hd s hs A
  refine ⟨c, C, hc, ?_⟩
  intro v hv0 hv hAp D G hG _hfinite hweak hsparse
  have hA := one_le_of_apBound' hs hv0 hv hAp
  have hA0 : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have heta0 : 0 < (2 : ℝ) ^ (-s) * A⁻¹ :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (inv_pos.mpr hA0)
  have heta1 : (2 : ℝ) ^ (-s) * A⁻¹ ≤ 1 := by
    have hpow : (2 : ℝ) ^ (-s) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    have hinv : A⁻¹ ≤ 1 := (inv_le_one₀ hA0).mpr hA
    exact (mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr hA0.le)).trans
      (by simpa only [one_mul] using hinv)
  have hchar := apBound_iff_characteristic.mp hAp
  have hsparse' : Weighted.MeasureSparse (Weighted.weightedMeasure v)
      ((2 : ℝ) ^ (-s) * A⁻¹) G := by
    obtain ⟨E, hE, hdis⟩ := hsparse
    exact ⟨E, fun R hR => ⟨(hE R hR).1.mono_ac (withDensity_absolutelyContinuous volume _),
      (hE R hR).2⟩, hdis⟩
  have h := (hbound v ⟨hv0, hv⟩ hchar D G hG hweak _ heta0 heta1 hsparse').2
  simpa only [one_div, Weighted.weightedMeasure] using h

/-- The lower density bound for rectangular weights:
`A⁻¹ (|E|/|R|)^s ≤ ν(E)/ν(R)` for `ν = v dx` with `[v]_{A_s} ≤ A`, every product of cubes `R`
and every null-measurable `E ⊂ R`. A measurable `E' ⊂ E` with `|E'| = |E|` reduces it to the
measurable case of the lower density bound, written there without division. -/
theorem lowerDensity_of_rectangularDensity (hden : Maximal.RectangularDensity) {m : ℕ}
    (d : Fin m → ℕ) (hd : ∀ i, 0 < d i) (s A : ℝ) (hs : 1 < s) :
    ∀ v : Point d → ℝ, (∀ x, 0 < v x) → LocallyIntegrable v volume → ApBound s A v →
      LowerDensity s A v := by
  obtain ⟨C, δ, -, hRD⟩ := hden m d hd s hs A
  intro v hv0 hv hAp R hR E hER hE
  rcases le_or_gt A 0 with hA | hA
  · rw [ENNReal.ofReal_of_nonpos (inv_nonpos.2 hA), zero_mul]
    exact bot_le
  have hw : Weighted.IsWeight v := ⟨hv0, hv⟩
  have hs0 : 0 ≤ s := by linarith
  obtain ⟨E', hE'E, hE'm, hE'ae⟩ := hE.exists_measurable_subset_ae_eq
  have hvolE : volume E' = volume E := measure_congr hE'ae
  set ν := Weighted.weightedMeasure v with hν
  set V := volume (rectangle R) with hV
  set W := ν (rectangle R) with hW
  have hV0 : V ≠ 0 := Weighted.volume_rectangle_ne_zero R
  have hVt : V ≠ ∞ := Weighted.volume_rectangle_ne_top R
  have hW0 : W ≠ 0 := Weighted.weightedMeasure_rectangle_ne_zero hw R
  have hWt : W ≠ ∞ := Weighted.weightedMeasure_rectangle_ne_top hw.2 R
  -- The measurable case: `|E'|^s ν(R) ≤ [v]_{A_s} ν(E') |R|^s ≤ A ν(E) |R|^s`.
  have hmain : volume E ^ s * W ≤ ENNReal.ofReal A * ν E * V ^ s := by
    have h := (hRD v hw (apBound_iff_characteristic.mp hAp) R hR E' (hE'E.trans hER) hE'm).1
    rw [hvolE] at h
    refine h.trans ?_
    gcongr ?_ * ?_ * _
    · exact apBound_iff_characteristic.mp hAp
    · exact measure_mono hE'E
  have hVs0 : V ^ s ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hV0) hVt).ne'
  have hVst : V ^ s ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hs0 hVt
  have hA' : ENNReal.ofReal A⁻¹ * ENNReal.ofReal A = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hA.le), inv_mul_cancel₀ hA.ne', ENNReal.ofReal_one]
  change ENNReal.ofReal A⁻¹ * (volume E / V) ^ s ≤ ν E / W
  rw [ENNReal.le_div_iff_mul_le (Or.inl hW0) (Or.inl hWt), ENNReal.div_rpow_of_nonneg _ _ hs0,
    div_eq_mul_inv]
  calc ENNReal.ofReal A⁻¹ * (volume E ^ s * (V ^ s)⁻¹) * W
      = ENNReal.ofReal A⁻¹ * (volume E ^ s * W) * (V ^ s)⁻¹ := by ring
    _ ≤ ENNReal.ofReal A⁻¹ * (ENNReal.ofReal A * ν E * V ^ s) * (V ^ s)⁻¹ := by gcongr
    _ = (ENNReal.ofReal A⁻¹ * ENNReal.ofReal A) * ν E * (V ^ s * (V ^ s)⁻¹) := by ring
    _ = ν E := by rw [hA', ENNReal.mul_inv_cancel hVs0 hVst, one_mul, mul_one]

/-- Three estimates on the first `n` blocks with constants depending only on
the block dimensions, `s` and `A`: the lower rectangular weight density bound,
the weighted strong maximal estimate and the sparse overlap estimate. -/
theorem exists_densityMaximalAndOverlapOnSlices_of_rectangularEstimates (hden : Maximal.RectangularDensity)
    (hmax : Maximal.WeightedFullGridMaximal)
    (hover : Maximal.SparseOverlap) {n : ℕ} (hn : 2 ≤ n) (d : Fin n → ℕ) (hd : ∀ i, 0 < d i)
    (s A : ℝ) (hs : 1 < s) :
    ∃ C₁ c₂ C₂ : ℝ, 0 < c₂ ∧ DensityMaximalAndOverlapOnSlices n d s A C₁ c₂ C₂ := by
  obtain ⟨C₁, hC₁⟩ := exists_strongMaximalBound_of_weightedFullGridMaximal hmax d hd s A hs
  obtain ⟨c₂, C₂, hc₂, hC₂⟩ :=
    exists_sparseOverlapExponential_of_sparseOverlap hover hn d hd s A hs
  exact ⟨C₁, c₂, C₂, hc₂, fun v hv0 hv hAp =>
    ⟨lowerDensity_of_rectangularDensity hden d hd s A hs v hv0 hv hAp, hC₁ v hv0 hv hAp,
      hC₂ v hv0 hv hAp⟩⟩

/-- The slice conclusions of the Córdoba–Fefferman selection: an incomparable
`𝓖 ⊂ 𝓕` with `1/2`-sparse slices and the slice halo containment. -/
theorem orderedSliceSelection_of_selection (hsel : Maximal.Selection) {n : ℕ} (hn : 1 ≤ n)
    (d : Fin (n + 1) → ℕ) (hd : ∀ i, 0 < d i) (D : ∀ i, CubeGrid (d i)) :
    OrderedSliceSelection D := by
  intro F hF hFD
  obtain ⟨G, hGF, hinc, _, hsparse, hhalo, _⟩ := hsel n hn d hd D F hFD hF
  refine ⟨G, hGF, hinc, fun t => ⟨hsparse t, ?_⟩⟩
  simpa only [one_div] using hhalo t

/-! ## The slice hypothesis in the last block -/

section LastBlock

variable {n : ℕ} {d : Fin (n + 1) → ℕ}

/-- In the last block, the uniform rectangular weight condition on complementary slices is the bound `[ϱ(·, t)]_{A_s} ≤ A` for the
slice weights `x' ↦ ϱ(x', t)` of `appendLastPoint`. -/
theorem sliceApBound_of_sliceCoordinateWeight_last {s A : ℝ} {w : Point d → ℝ}
    (h : SliceCoordinateWeight (Fin.last n) s A w) : SliceApBound s A w := by
  filter_upwards [h] with t ht
  rw [apBound_iff_characteristic, ← rectangularCharacteristic_slice_last]
  exact ht

/-- Larger constants preserve the endpoint estimate. -/
theorem logEndpointBound_mono {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)}
    {G : Set (Rectangle d)} {C C' : ℝ} (hCC' : C ≤ C') (h : LogEndpointBound μ S G C) :
    LogEndpointBound μ S G C' := fun f hf lam hlam =>
  (h f hf lam hlam).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hCC') le_rfl)

/-- **The dyadic slicing estimate in the last block**, for fixed block dimensions
(the weighted dyadic Zygmund endpoint with `j = m`). The constant depends only on the block dimensions,
`s` and `A`. -/
theorem slicingEndpoint_last_of_dims (hsel : Maximal.Selection)
    (hden : Maximal.RectangularDensity) (hmax : Maximal.WeightedFullGridMaximal)
    (hover : Maximal.SparseOverlap) (hn : 2 ≤ n)
    (d : Fin (n + 1) → ℕ) (hd : ∀ i, 0 < d i) (s A : ℝ) (hs : 1 < s) :
    ∃ C : ℝ, ∀ (D : ∀ i, CubeGrid (d i)) (w : Point d → ℝ),
      Weighted.IsWeight w → SliceCoordinateWeight (Fin.last n) s A w →
      ∀ E ⊆ gridRectangles D,
        (SignedWeaklyIncomparable {Fin.last n} E ∨
          SignedWeaklyIncomparable ({Fin.last n}ᶜ) E) →
        LogEndpointBound (n := n) (d := d) (Weighted.weightedMeasure w) rectangle E C := by
  -- Without a positive bound `A` no weight satisfies the slice hypothesis.
  by_cases hA : 0 < A
  swap
  · refine ⟨0, fun D w hw hslice => ?_⟩
    exact absurd (pos_of_sliceApBound hs hw.1 hw.2
      (sliceApBound_of_sliceCoordinateWeight_last hslice)) hA
  obtain ⟨C₁, c₂, C₂, hc₂, hsup⟩ := exists_densityMaximalAndOverlapOnSlices_of_rectangularEstimates hden hmax hover hn
    (fun i : Fin n => d i.castSucc) (fun i => hd i.castSucc) s A hs
  obtain ⟨C, hC⟩ := logEndpointBound_of_sliceEstimates (d := d) hn hs hA hc₂ hsup
  refine ⟨C, fun D w hw hslice E hED hE => ?_⟩
  have hE' := signedWeaklyIncomparable_compl_singleton hE
  -- The weak incomparability of slices: the slices of incomparable subfamilies.
  have hslices : ∀ G ⊆ E, Incomparable G → ∀ t, WeaklyIncomparable (sliceFamily G t) ∧
      ∀ x', overlap G (appendLastPoint x' t) = overlap (sliceFamily G t) x' :=
    fun G hGE hinc t =>
      ⟨weaklyIncomparable_sliceFamily (by omega) hED hE' hGE hinc t,
        overlap_appendLastPoint_of_injOn (injOn_initialProjection (hGE.trans hED) hinc t)⟩
  exact hC w hw.1 hw.2 (sliceApBound_of_sliceCoordinateWeight_last hslice) D E
    (orderedSliceSelection_of_selection hsel (by omega) d hd D) hED hslices

end LastBlock

/-! ## Uniformity over the block dimensions -/

/-- The dimension vectors with entries at most `N`. -/
def boundedDims (k N : ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset fun _ => Finset.range (N + 1)

theorem mem_boundedDims_of_sum {k : ℕ} {d : Fin k → ℕ} {N : ℕ} (h : ∑ i, d i = N) :
    d ∈ boundedDims k N := by
  rw [boundedDims, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_range, Nat.lt_succ_iff, ← h]
  exact Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)

/-- A family of estimates, each with its own constant for every dimension vector, holds with
one constant for all dimension vectors of a given total dimension. -/
theorem exists_uniform_of_dims {k : ℕ} (N : ℕ) (P : (Fin k → ℕ) → ℝ → Prop)
    (hmono : ∀ d C C', C ≤ C' → P d C → P d C')
    (h : ∀ d : Fin k → ℕ, (∀ i, 0 < d i) → ∃ C, P d C) :
    ∃ C : ℝ, ∀ d : Fin k → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N → P d C := by
  classical
  let Cd : (Fin k → ℕ) → ℝ := fun d =>
    if hd : ∀ i, 0 < d i then Classical.choose (h d hd) else 0
  refine ⟨∑ d ∈ boundedDims k N, max (Cd d) 0, fun d hd hsum => ?_⟩
  have hP : P d (Cd d) := by
    simp only [Cd]
    split_ifs
    exact Classical.choose_spec (h d hd)
  refine hmono d _ _ ?_ hP
  calc Cd d ≤ max (Cd d) 0 := le_max_left _ _
    _ ≤ ∑ d ∈ boundedDims k N, max (Cd d) 0 :=
      Finset.single_le_sum (f := fun d => max (Cd d) 0) (fun _ _ => le_max_right _ _)
        (mem_boundedDims_of_sum hsum)

/-- **The dyadic slicing estimate in the last block** (the weighted dyadic Zygmund endpoint with `j = m`),
from the results of maximal estimates and sparse overlap: the statement `SlicingEndpoint` for the distinguished
coordinate `j = m`, with a constant depending only on `m`, the total dimension, `s` and `A`. -/
theorem slicingEndpoint_last_of_rectangularEstimates (hsel : Maximal.Selection)
    (hden : Maximal.RectangularDensity) (hmax : Maximal.WeightedFullGridMaximal)
    (hover : Maximal.SparseOverlap) :
    ∀ n : ℕ, 2 ≤ n → ∀ totalDim : ℕ, ∀ s A : ℝ, 1 < s → ∃ C : ℝ,
      ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = totalDim →
      ∀ (D : ∀ i, CubeGrid (d i)) (w : Point d → ℝ),
        Weighted.IsWeight w → SliceCoordinateWeight (Fin.last n) s A w →
        ∀ E ⊆ gridRectangles D,
          (SignedWeaklyIncomparable {Fin.last n} E ∨
            SignedWeaklyIncomparable ({Fin.last n}ᶜ) E) →
          LogEndpointBound (n := n) (d := d) (Weighted.weightedMeasure w) rectangle E C := by
  intro n hn totalDim s A hs
  exact exists_uniform_of_dims totalDim _
    (fun d C C' hCC' h D w hw hslice E hED hE =>
      logEndpointBound_mono hCC' (h D w hw hslice E hED hE))
    (fun d hd => slicingEndpoint_last_of_dims hsel hden hmax hover hn d hd s A hs)

/-- **The dyadic slicing estimate in the last block** (the weighted dyadic Zygmund endpoint, `j = m`). -/
theorem slicingEndpoint_last :
    ∀ n : ℕ, 2 ≤ n → ∀ totalDim : ℕ, ∀ s A : ℝ, 1 < s → ∃ C : ℝ,
      ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = totalDim →
      ∀ (D : ∀ i, CubeGrid (d i)) (w : Point d → ℝ),
        Weighted.IsWeight w → SliceCoordinateWeight (Fin.last n) s A w →
        ∀ E ⊆ gridRectangles D,
          (SignedWeaklyIncomparable {Fin.last n} E ∨
            SignedWeaklyIncomparable ({Fin.last n}ᶜ) E) →
          LogEndpointBound (n := n) (d := d) (Weighted.weightedMeasure w) rectangle E C :=
  slicingEndpoint_last_of_rectangularEstimates Maximal.selection Maximal.rectangularDensity
    Maximal.weightedFullGridMaximal Maximal.sparseOverlap

/-! ## A general distinguished coordinate -/

/-- The reduction "permuting coordinates, we may take `j = m`" of the proof of
the weighted dyadic Zygmund endpoint: the estimate for the distinguished last block, for all dimension
vectors of a given total dimension, gives the estimate for every distinguished block with the
same constant. The block permutation `σ` with `σ m = j`, keeping the order of the other blocks,
preserves Lebesgue measure; it carries `ϱ dx` to `ϱ ∘ σ⁻¹ dx`, the grids `𝒟^i` to `𝒟^{σ i}`,
the family `𝓔` to the permuted family, the sign groups `{j}, {j}ᶜ` to `{m}, {m}ᶜ`, the slice
hypothesis in block `j` to the slice hypothesis in the last block, and `M_{𝓔,μ}` to the maximal
function of the permuted family. -/
theorem slicingEndpoint_of_last
    (h : ∀ n : ℕ, 2 ≤ n → ∀ totalDim : ℕ, ∀ s A : ℝ, 1 < s → ∃ C : ℝ,
      ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = totalDim →
      ∀ (D : ∀ i, CubeGrid (d i)) (w : Point d → ℝ),
        Weighted.IsWeight w → SliceCoordinateWeight (Fin.last n) s A w →
        ∀ E ⊆ gridRectangles D,
          (SignedWeaklyIncomparable {Fin.last n} E ∨
            SignedWeaklyIncomparable ({Fin.last n}ᶜ) E) →
          LogEndpointBound (n := n) (d := d) (Weighted.weightedMeasure w) rectangle E C) :
    SlicingEndpoint := by
  intro n hn totalDim s A hs
  obtain ⟨C, hC⟩ := h n hn totalDim s A hs
  refine ⟨C, fun d hd hsum j D w hw hslice E hED hE => ?_⟩
  obtain ⟨σ, hσl, hσ⟩ := exists_perm_last j
  subst hσl
  have hpre : σ ⁻¹' {σ (Fin.last n)} = {Fin.last n} := by
    ext i
    simp
  have hpre' : σ ⁻¹' ({σ (Fin.last n)}ᶜ) = {Fin.last n}ᶜ := by
    rw [Set.preimage_compl, hpre]
  refine logEndpointBound_of_perm σ (hC (fun i => d (σ i)) (fun i => hd _) ?_ (permGrid σ D) _
    (isWeight_comp_permPoint_symm σ hw) (sliceCoordinateWeight_perm σ hσ hslice) _ ?_ ?_)
  · rw [Equiv.sum_comp σ d]
    exact hsum
  · rintro _ ⟨R, hR, rfl⟩
    exact permRect_mem_gridRectangles σ (hED hR)
  · rcases hE with hE | hE
    · left
      have h' := hE.perm σ
      rwa [hpre] at h'
    · right
      have h' := hE.perm σ
      rwa [hpre'] at h'

/-- **The weighted dyadic slicing estimate** follows from the Córdoba–Fefferman
selection, the rectangular weight density bounds, the weighted strong
maximal estimate and sparse overlap. -/
theorem slicingEndpoint_of_rectangularEstimates (hsel : Maximal.Selection)
    (hden : Maximal.RectangularDensity) (hmax : Maximal.WeightedFullGridMaximal)
    (hover : Maximal.SparseOverlap) : SlicingEndpoint :=
  slicingEndpoint_of_last (slicingEndpoint_last_of_rectangularEstimates hsel hden hmax hover)

/-- **The dyadic slicing estimate** (the weighted dyadic Zygmund endpoint). -/
theorem slicingEndpoint : SlicingEndpoint :=
  slicingEndpoint_of_last slicingEndpoint_last

/-! ## Dyadic graph families -/

/-- The two cases of the one monotone relation (Dyadic Zygmund families) used in the proof of
the dyadic Zygmund estimate by slicing, for `Φ : ℤ^{m-1} → ℤ` with `m = n + 1 ≥ 2`:

* if `Φ` is nondecreasing in every variable, then `𝒵_Φ` is weakly incomparable with signs
  `({1, …, m-1}, {m})`;
* if `Φ` is nondecreasing in variable `i` and nonincreasing in all other variables, then `𝒵_Φ`
  is weakly incomparable with signs `({i}, {1, …, m} ∖ {i})`. A variable on which `Φ` does not
  depend may be assigned either sign, so this is the case `P₊(Φ) = {i}` of the lemma.

The variable `i : Fin n` of `Φ` is the coordinate `i.castSucc`. -/
def SignedGraph : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) →
    ∀ (D : ∀ i, CubeGrid (d i)) (Phi : (Fin n → ℤ) → ℤ),
      ((∀ i, NondecreasingInVariable Phi i) →
          SignedWeaklyIncomparable ({Fin.last n}ᶜ) (dyadicZygmundRectangles D Phi)) ∧
        ∀ i : Fin n, NondecreasingInVariable Phi i →
          (∀ i' : Fin n, i' ≠ i → NonincreasingInVariable Phi i') →
          SignedWeaklyIncomparable {i.castSucc} (dyadicZygmundRectangles D Phi)

/-- A dyadic `Φ`-Zygmund family consists of grid rectangles. -/
theorem dyadicZygmundRectangles_subset_gridRectangles {n : ℕ} {d : Fin (n + 1) → ℕ}
    (D : ∀ i, CubeGrid (d i)) (Phi : (Fin n → ℤ) → ℤ) :
    dyadicZygmundRectangles D Phi ⊆ gridRectangles D := by
  rintro R ⟨k, hk⟩ i
  exact ⟨_, hk i⟩

/-- **Dyadic Zygmund estimate by slicing**, from the dyadic slicing
estimate and the two cases of the one monotone relation stated in `SignedGraph`: in the first case the sign group `P₋ = {m}` is a singleton,
in the second `P₊ = {j}`; then the weighted dyadic Zygmund endpoint applies in the coordinate `j`. -/
theorem dyadicZygmundBySlicing_of_slicingEndpoint (hE : SlicingEndpoint) (h : SignedGraph) :
    DyadicZygmundBySlicing := by
  intro n hn totalDim s A hs
  obtain ⟨C, hC⟩ := hE n hn totalDim s A hs
  refine ⟨C, fun d hd hsum D Phi j hcase w hw hslice => ?_⟩
  refine hC d hd hsum j D w hw hslice _ (dyadicZygmundRectangles_subset_gridRectangles D Phi) ?_
  rcases hcase with ⟨hmono, rfl⟩ | ⟨i, rfl, hi, hi'⟩
  · exact Or.inr ((h n (by omega) d hd D Phi).1 hmono)
  · exact Or.inl ((h n (by omega) d hd D Phi).2 i hi hi')

/-- **Dyadic Zygmund estimate by slicing**, conditional on the
hypothesis `SignedGraph`, the two cases of the one monotone relation used in the proof. -/
theorem dyadicZygmundBySlicing_of_signedGraph (h : SignedGraph) : DyadicZygmundBySlicing :=
  dyadicZygmundBySlicing_of_slicingEndpoint slicingEndpoint h

/-! ## Sparse overlap -/

/-- **Sparse overlap from the dyadic slicing estimate**.
The endpoint estimate with logarithmic power `m - 2` gives the strong estimate
`∫ (M_{𝓔,μ} f)^p dμ ≤ K (p - 1)^{-(m-1)} ∫ |f|^p dμ` for `1 < p ≤ 2`
(the passage from the endpoint to strong L^p: truncation, the layer-cake formula and Tonelli's theorem,
`lintegral_maximal_rpow_le`). For an `η`-sparse `𝓖 ⊂ 𝓔`, duality on the sparse pieces gives
the moments `‖h_𝓖‖_{L^q(μ)} ≤ max(K, 1) η⁻¹ q^{m-1} μ(sh 𝓖)^{1/q}` for `q ≥ 2`, first for finite
subfamilies and then by monotone convergence (`lintegral_overlap_rpow_le`); Chebyshev's
inequality and the tail integral give the exponential bound
(`lintegral_exp_le_of_moments_tail`). The constants depend only on `m` and the endpoint constant,
hence only on `m`, the total dimension, `s` and `A`. -/
theorem sparseOverlapBySlicing_of_slicingEndpoint (hE : SlicingEndpoint) :
    SparseOverlapBySlicing := by
  intro n hn totalDim s A hs
  obtain ⟨Cend, hCend⟩ := hE n hn totalDim s A hs
  obtain ⟨K, hK, hLp⟩ := lintegral_maximal_rpow_le n (by omega) Cend
  obtain ⟨c₀, C₀, hc₀, hC₀, hexp⟩ := lintegral_exp_le_of_moments_tail n (by omega)
  have hK₁0 : 0 < max K 1 := lt_max_of_lt_right one_pos
  have hcf : 0 ≤ c₀ / max K 1 ^ (n : ℝ)⁻¹ := div_nonneg hc₀.le (Real.rpow_nonneg hK₁0.le _)
  refine ⟨c₀ / max K 1 ^ (n : ℝ)⁻¹, C₀, div_pos hc₀ (Real.rpow_pos_of_pos hK₁0 _), hC₀, ?_⟩
  intro d hd hsum j D w hw hslice E hED hEs G hGE eta heta _ hsp
  set μ := Weighted.weightedMeasure w with hμ
  have hC := hCend d hd hsum j D w hw hslice E hED hEs
  have : SFinite μ := by rw [hμ, Weighted.weightedMeasure]; infer_instance
  have hμv : μ ≪ volume := withDensity_absolutelyContinuous _ _
  have hG : G.Countable := (Weighted.gridRectangles_countable D).mono (hGE.trans hED)
  -- The sparse pieces are Lebesgue null-measurable, since `ϱ > 0`.
  have hsp' : Specification.MeasureSparse μ eta G :=
    measureSparse_of_weighted_ae (Filter.Eventually.of_forall hw.1) hw.2 hsp
  rcases eq_or_ne (μ (shadow G)) ∞ with hsh | hsh
  · rw [hsh, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC₀).ne']
    exact le_top
  have hmom : ∀ q : ℝ, 2 ≤ q → ∫⁻ x, overlap G x ^ q ∂μ ≤
      ENNReal.ofReal ((max K 1 * eta⁻¹ * q ^ n) ^ q) * μ (shadow G) := fun q hq =>
    lintegral_overlap_rpow_le hμv hK (hLp μ rectangle _ hC) hG hGE hsh heta hsp' hq
  have hovm : Measurable (overlap G) := measurable_overlap hG
  set H : Point d → ℝ := fun x => (overlap G x).toReal with hH
  have hHm : Measurable H := hovm.ennreal_toReal
  have hH0 : ∀ x, 0 ≤ H x := fun x => ENNReal.toReal_nonneg
  have hKl : 0 < max K 1 * eta⁻¹ := mul_pos hK₁0 (inv_pos.mpr heta)
  have hmom' : ∀ q : ℝ, 2 ≤ q → ∫⁻ x, ENNReal.ofReal (H x ^ q) ∂μ ≤
      ENNReal.ofReal ((max K 1 * eta⁻¹ * q ^ n) ^ q) * μ (shadow G) := by
    intro q hq
    refine le_trans (lintegral_mono fun x => ?_) (hmom q hq)
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by linarith)]
    exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le (by linarith)
  have hbound := hexp μ (shadow G) H (max K 1 * eta⁻¹) hHm hH0 hKl hmom'
  -- `h_𝓖 < ∞` almost everywhere, by the second moment.
  have hae : ∀ᵐ x ∂μ, overlap G x < ∞ := by
    have hne : ∫⁻ x, overlap G x ^ (2 : ℝ) ∂μ ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsh) (hmom 2 le_rfl)
    filter_upwards [ae_lt_top (hovm.pow_const _) hne] with x hx
    by_contra hx'
    rw [not_lt, top_le_iff] at hx'
    rw [hx', ENNReal.top_rpow_of_pos two_pos] at hx
    exact lt_irrefl _ hx
  refine le_trans (le_of_eq ?_) hbound
  refine lintegral_congr_ae (ae_restrict_of_ae (hae.mono fun x hx => ?_))
  have hx' : overlap G x = ENNReal.ofReal (H x) := (ENNReal.ofReal_toReal hx.ne).symm
  have hηH : 0 ≤ eta * H x := mul_nonneg heta.le (hH0 x)
  have hpos : 0 ≤ c₀ / max K 1 ^ (n : ℝ)⁻¹ * (eta * H x) ^ (n : ℝ)⁻¹ :=
    mul_nonneg hcf (Real.rpow_nonneg hηH _)
  dsimp only
  rw [hx', ← ENNReal.ofReal_mul heta.le, ENNReal.ofReal_rpow_of_nonneg hηH (by positivity),
    ← ENNReal.ofReal_mul hcf, exp_ofReal hpos]
  congr 2
  have := heta.ne'
  have := hK₁0.ne'
  rw [show H x / (max K 1 * eta⁻¹) = eta * H x / max K 1 by field_simp,
    Real.div_rpow hηH hK₁0.le]
  ring

/-- **Sparse overlap from slicing** (the sparse overlap under the slice condition). -/
theorem sparseOverlapBySlicing : SparseOverlapBySlicing :=
  sparseOverlapBySlicing_of_slicingEndpoint slicingEndpoint

end

end Zygmund.DyadicFamilies.Slicing
