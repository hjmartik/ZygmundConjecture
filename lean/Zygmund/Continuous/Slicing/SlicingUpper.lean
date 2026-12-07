module

public import Zygmund.Continuous.Comparison
public import Zygmund.Continuous.GridTransport
public import Zygmund.Continuous.SliceTransport
public import Zygmund.Continuous.BoundsFromDyadicCounts
public import Zygmund.DependentSides.Soria.Rectangles.GraphEstimates
public import Zygmund.ChangeOfMeasure.WeightedFromLebesgueMaximal
public import Zygmund.DyadicFamilies.SignedEstimates.VolumeOne
public import Zygmund.Continuous.Slicing.WeightNorm
public import Zygmund.Continuous.Slicing.ExactTransfer
public import Zygmund.Continuous.Slicing.SliceCriteria

/-!
# Continuous upper estimates for one or several dependent sides

This module proves all upper estimates for continuous graph families for the full range `1 < p < ∞` and all
indicated weights, together with the volume-one endpoint sharpness and the strong bound for restricted dyadic graphs:

* **The maximal estimates for separately monotone maps** (`continuousZygmund_endpoint`): weighted `L log^{m-2} L` endpoint
  for mixed-sign separately monotone `φ` and `ϱ ∈ A_∞`.
* **The endpoint under the slice-weight hypothesis** (`continuousSlicing_both`, `continuousSlicing_lebesgue_monotone`):
  **both** the `L log^{m-2} L` endpoint and the all-`p` (`1 < p < ∞`) strong `L^p(μ)` bound
  `C (p')^{m-1}` under the uniform rectangular weight condition on complementary slices and the family doubling condition for any singleton sign
  group `{j}` (`j = m` or `j < m`).
* **The strong estimate for separately monotone maps** (`width_le_pow_pred`, `widthCount_le_rpow_pred`,
  `fullGrid_weighted_endpoint`, `continuous_weighted_endpoint_pred`, `antitoneZygmund_strongAllP`,
  `continuousZygmundStrong_upper`, `volumeOne_endpoint_sharp`):
  - all-`p` (`1 < p < ∞`) strong `L^p(μ)` bound `≲_μ (p')^{m-1}` for every separately monotone `φ`
    (both mixed signs and the all-nonincreasing `A_+ = ∅` case via the uniform weighted bounds from the Lebesgue maximal estimate);
  - weighted endpoint with power `m - 1` for every `ϱ ∈ A_∞` via full-grid label width
    `W_E(T) ≤ (T + 1)^{m-1}` and the transfer of dyadic maximal estimates;
  - sharp Lebesgue endpoint power `m - 1` for the continuous volume-one family.
* **Coupled Soria upper bounds** (`dyadicSoria_restrictedGraphs_allP`, `nonlinearSoria_upper_allP`):
  uses `Zygmund.DyadicFamilies.Soria.dyadicSoriaRestrictedGraphs` and establishes
  the endpoint with two distinguished side lengths (endpoint power `3/2`, strong `L^p(μ)` power `2` for all `1 < p < ∞`).
  The optimal endpoint power for Soria’s four-factor family remains open.
* **Monomial upper bounds** (`monomialStrong_upper_allP`, `monomialStrongDyadic_upper_allP`):
  all-`p` (`1 < p < ∞`) weighted strong bounds with power `k` for both the continuous monomial
  family `𝓡(S)` and the integer-exponent dyadic family `𝒟_Γ` (the monomial families with k free sides,
  non-independent-factor scope).

-/

open BoxIntegral MeasureTheory Set
open scoped ENNReal BigOperators

namespace Zygmund.DyadicFamilies.HalfOpen.Continuous.SlicingUpper

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification Zygmund.Weighted
  Zygmund.DyadicFamilies.Continuous Zygmund.DyadicFamilies.HalfOpen.Continuous.WeightNorm
  Zygmund.DyadicFamilies.HalfOpen.Continuous.ExactTransfer
  Zygmund.DyadicFamilies.HalfOpen.Continuous.SliceCriteria

/-! ## Lebesgue doubling, the maximal estimates for separately monotone maps and the endpoint under the slice-weight hypothesis -/

/-- Lebesgue measure satisfies `FamilyDoubling` with constant `2^d` on every family of open
rectangles, since `|2R| = 2^d |R|` where `d = d₁ + ⋯ + d_m`. -/
public theorem familyDoubling_volume {m : ℕ} (d : Fin m → ℕ) (G : Set (Rectangle d)) :
    FamilyDoubling volume ((2 : ℝ) ^ ∑ i, d i) G := by
  intro R _
  have h2 : concentricDilate 2 R = Set.univ.pi fun k : Fin (∑ i, d i) =>
      Set.Ioo ((3 * lowerCoord R k - upperCoord R k) / 2)
        ((3 * upperCoord R k - lowerCoord R k) / 2) := by
    ext x
    simp only [concentricDilate, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_Ioo, lowerCoord, upperCoord, abs_sub_lt_iff]
    constructor
    · intro h k
      have hk := h (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2
      simp only [Sigma.eta, Equiv.apply_symm_apply] at hk
      constructor <;> linarith [hk.1, hk.2]
    · intro h i j
      have hk := h (finSigmaFinEquiv ⟨i, j⟩)
      rw [Equiv.symm_apply_apply] at hk
      constructor <;> linarith [hk.1, hk.2]
  rw [h2, Real.volume_pi_Ioo, openRectangle_eq_interior, interior_rectangle, Real.volume_pi_Ioo]
  refine le_of_eq ?_
  have hlen : ∀ k : Fin (∑ i, d i),
      ENNReal.ofReal ((3 * upperCoord R k - lowerCoord R k) / 2 -
        (3 * lowerCoord R k - upperCoord R k) / 2) =
      ENNReal.ofReal 2 * ENNReal.ofReal (upperCoord R k - lowerCoord R k) := fun k => by
    rw [show (3 * upperCoord R k - lowerCoord R k) / 2 -
          (3 * lowerCoord R k - upperCoord R k) / 2 =
        2 * (upperCoord R k - lowerCoord R k) by ring,
      ENNReal.ofReal_mul zero_le_two]
  simp_rw [hlen]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow zero_le_two]

/-- **The maximal estimates for separately monotone maps (mixed signs, `A_∞`)**: for `m = n + 1 ≥ 3`, every separately
monotone `φ` nondecreasing in at least one variable, and every rectangular `A_s` weight `w` with
`[w]_{A_s} ≤ A`, `M_{𝓡_φ,μ}` satisfies the `L log^{m-2} L` endpoint uniformly in `φ`, `w`, and
the positive block dimensions with sum `totalDim`. -/
public theorem continuousZygmund_endpoint (n : ℕ) (hn : 2 ≤ n) (totalDim : ℕ) (s A : ℝ)
    (hs : 1 < s) :
    ∃ C : ℝ, ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = totalDim →
      ∀ phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ), SeparatelyMonotone phi →
      ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        EndpointBound (weightedMeasure w) openRectangle (zygmundRectangles d phi)
          ((n : ℝ) - 1) C := by
  exact continuousZygmund_uniform n hn totalDim s A hs

/-- **The endpoint under the slice-weight hypothesis (both estimates)**: fix `1 ≤ j ≤ m` (`m = n + 1 ≥ 3`) and a
separately monotone `φ` with singleton sign group `{j}` (`j = m` with `φ` nondecreasing in every
variable, or `j < m` with `φ` nondecreasing in `s_j` and nonincreasing in all other variables).
Under the uniform rectangular weight condition on complementary slices off `j` and the family doubling condition on `𝓡_φ`, **both** the
`L log^{m-2} L` endpoint and the all-`p` (`1 < p < ∞`) strong `L^p(μ)` bound `C (p')^{m-1}` hold,
with constants depending only on `m`, the total dimension, `s`, `A`, and `Dc`. -/
public theorem continuousSlicing_both (n : ℕ) (hn : 2 ≤ n) (totalDim : ℕ) (s A Dc : ℝ)
    (hs : 1 < s) :
    ∃ C₁ C₂ : ℝ, ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = totalDim →
      ∀ (phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)) (j : Fin (n + 1)),
        SingletonGroup phi j →
      ∀ w : Point d → ℝ, IsWeight w → SliceApBoundAt j s A w →
        FamilyDoubling (weightedMeasure w) Dc (zygmundRectangles d phi) →
        EndpointBound (weightedMeasure w) openRectangle (zygmundRectangles d phi)
            ((n : ℝ) - 1) C₁ ∧
          StrongEstimateAllP (weightedMeasure w) openRectangle (zygmundRectangles d phi)
            (n : ℝ) C₂ := by
  obtain ⟨C₁, hC₁⟩ := continuousZygmundSingleton_uniform n hn totalDim s A Dc hs
  have hα : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨C₂, hC₂⟩ := exists_strongEstimateAllP_of_endpointBound ((n : ℝ) - 1) C₁ hα
  refine ⟨C₁, C₂, fun d hd hsum phi j hj w hw hslice hD => ?_⟩
  have hend := hC₁ d hd hsum phi j hj w hw hslice hD
  have hloc : IsLocallyFiniteMeasure (weightedMeasure w) :=
    isLocallyFiniteMeasure_weightedMeasure hw.2
  have hdata := measurableFiniteExhaustion_openRectangle (weightedMeasure w) (zygmundRectangles d phi)
  have hstr := hC₂ (weightedMeasure w) openRectangle (zygmundRectangles d phi) hloc
    hdata.1 hdata.2 hend
  rw [sub_add_cancel] at hstr
  exact ⟨hend, hstr⟩

/-- Lebesgue / coordinatewise-nondecreasing instantiation of the endpoint under the slice-weight hypothesis (`j = m`,
completing the first proof of the Zygmund conjecture): both the `L log^{m-2} L` endpoint and the
all-`p` (`1 < p < ∞`) strong `L^p` bound `C (p')^{m-1}` hold uniformly in monotone `φ`. -/
public theorem continuousSlicing_lebesgue_monotone (n : ℕ) (hn : 2 ≤ n) (totalDim : ℕ) :
    ∃ C₁ C₂ : ℝ, ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = totalDim →
      ∀ phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ), Monotone phi →
        EndpointBound volume openRectangle (zygmundRectangles d phi) ((n : ℝ) - 1) C₁ ∧
          StrongEstimateAllP volume openRectangle (zygmundRectangles d phi) (n : ℝ) C₂ := by
  obtain ⟨C₁, C₂, hC⟩ :=
    continuousSlicing_both n hn totalDim 2 1 ((2 : ℝ) ^ totalDim) one_lt_two
  refine ⟨C₁, C₂, fun d hd hsum phi hphi => ?_⟩
  have hslice : SliceApBoundAt (Fin.last n) 2 1 (fun _ : Point d => (1 : ℝ)) := by
    rw [sliceApBoundAt_iff_sliceCoordinateWeight_exact]
    exact Filter.Eventually.of_forall fun _ => by
      rw [ENNReal.ofReal_one]
      exact Weighted.rectangularCharacteristic_one_le 2
  have hD : FamilyDoubling (weightedMeasure (fun _ : Point d => (1 : ℝ)))
      ((2 : ℝ) ^ totalDim) (zygmundRectangles d phi) := by
    rw [Weighted.weightedMeasure_one, ← hsum]
    exact familyDoubling_volume d (zygmundRectangles d phi)
  have h := hC d hd hsum phi (Fin.last n) ((singletonGroup_last_iff phi).2 hphi)
    (fun _ => 1) Weighted.isWeight_one hslice hD
  rwa [Weighted.weightedMeasure_one] at h

/-! ## Weighted full-grid endpoint (`α = m - 1`) and the strong estimate for separately monotone maps -/

/-- Every coordinatewise antichain in `{0, …, T}^{n+1}` injects into `{0, …, T}^n` by forgetting
the last coordinate, so `width V ≤ (T + 1)^n`. -/
public theorem width_le_pow_pred (n T : ℕ) (V : Finset (Fin (n + 1) → Fin (T + 1))) :
    Zygmund.IncomparableLabelVectors.width V ≤ (T + 1) ^ n := by
  classical
  unfold Zygmund.IncomparableLabelVectors.width
  refine Finset.sup_le fun A hA => ?_
  have hanti : IsAntichain (· ≤ ·) (A : Set (Fin (n + 1) → Fin (T + 1))) :=
    (Finset.mem_filter.mp hA).2
  let π : (Fin (n + 1) → Fin (T + 1)) → (Fin n → Fin (T + 1)) := fun v i => v i.castSucc
  have hinj : Set.InjOn π (A : Set (Fin (n + 1) → Fin (T + 1))) := by
    intro u hu v hv huv
    have hinit : ∀ i : Fin n, u i.castSucc = v i.castSucc := fun i => congrFun huv i
    rcases le_total (u (Fin.last n)) (v (Fin.last n)) with hle | hle
    · by_contra hne
      exact hanti hu hv hne fun k => by
        cases k using Fin.lastCases with
        | last => exact hle
        | cast i => exact (hinit i).le
    · by_contra hne
      exact hanti hv hu (Ne.symm hne) fun k => by
        cases k using Fin.lastCases with
        | last => exact hle
        | cast i => exact (hinit i).symm.le
  calc A.card = (A.image π).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Fin n → Fin (T + 1)) := Finset.card_le_univ _
    _ = (T + 1) ^ n := by simp

/-- Universal label-width bound for every dyadic family in `m = n + 1` factors:
`W_E(T) ≤ (T + 1)^{m-1}` for all `T ≥ 0`. -/
public theorem widthCount_le_rpow_pred {n : ℕ} {d : Fin (n + 1) → ℕ}
    (E : Set (Rectangle d)) (T : ℕ) :
    (Zygmund.DyadicFamilies.LabelCounting.widthCount E T : ℝ) ≤ 1 * ((T : ℝ) + 1) ^ (n : ℝ) := by
  have hnat : Zygmund.DyadicFamilies.LabelCounting.widthCount E T ≤ (T + 1) ^ n :=
    Zygmund.DyadicFamilies.LabelCounting.widthCount_le fun H r _ =>
      width_le_pow_pred n T (Zygmund.DyadicFamilies.LabelCounting.labelImage r H)
  rw [one_mul, Real.rpow_natCast]
  exact_mod_cast hnat

/-- Weighted full-grid endpoint (`α = m - 1 = n`) for every `ϱ ∈ A_∞` (`[ϱ]_{A_s} ≤ A`) and
every subfamily `E` of any product grid `D`, from the counting principle for geometric maximal operators and `widthCount_le_rpow_pred`. -/
public theorem fullGrid_weighted_endpoint (n : ℕ) (hn : 1 ≤ n) (d : Fin (n + 1) → ℕ)
    (hd : ∀ i, 0 < d i) (s A : ℝ) (hs : 1 < s) :
    ∃ C : ℝ, ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)), E ⊆ gridRectangles D →
        EndpointBound (weightedMeasure w) rectangle E (n : ℝ) C := by
  obtain ⟨C, hC⟩ := Zygmund.DyadicFamilies.LabelCounting.labelCountEndpoint d (by omega) hd
    s hs A 1 (n : ℝ) (Nat.cast_nonneg n)
  refine ⟨C, fun w hw hA D E hE => ?_⟩
  rw [endpointBound_rectangle_iff_measureMaximal]
  exact hC w hw hA D E hE (widthCount_le_rpow_pred E)

/-- Weighted continuous endpoint with power `m - 1 = n` for **every** scale set `S ⊆ (0, ∞)^{n+1}`
and every `ϱ ∈ A_∞` (`[ϱ]_{A_s} ≤ A`), via `fullGrid_weighted_endpoint` and
the transfer of dyadic maximal estimates. -/
public theorem continuous_weighted_endpoint_pred (n : ℕ) (hn : 1 ≤ n) (d : Fin (n + 1) → ℕ)
    (hd : ∀ i, 0 < d i) (s A : ℝ) (hs : 1 < s) :
    ∃ C : ℝ, ∀ (S : Set (Fin (n + 1) → ℝ)), (∀ t ∈ S, ∀ i, 0 < t i) →
      ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        EndpointBound (weightedMeasure w) openRectangle
          (Zygmund.DyadicFamilies.Continuous.scaleRectangles S) (n : ℝ) C := by
  obtain ⟨C₀, hC₀⟩ := fullGrid_weighted_endpoint n hn d hd s A hs
  set C₀' : ℝ := max C₀ 0
  have hC₀' : 0 ≤ C₀' := le_max_right _ _
  set Kmax : ℝ := max 1 ((8 : ℝ) ^ (((∑ i, d i : ℕ) : ℝ) * s) * A)
  have hKmax0 : 0 ≤ Kmax := zero_le_one.trans (le_max_left _ _)
  refine ⟨(3 : ℝ) ^ (∑ i, d i) * C₀' * Kmax * (1 + Real.log Kmax) ^ (n : ℝ),
    fun S hS w hw hA => ?_⟩
  have hAp : RectangularAp s w := ⟨hs, hw, hA.trans_lt ENNReal.ofReal_lt_top⟩
  have hF : ∀ tau : ∀ i, Fin (d i) → Fin 3,
      EndpointBound (weightedMeasure w) rectangleIco (roundedFamily tau S) (n : ℝ) C₀' := by
    intro tau
    have hG : roundedFamily (d := d) tau S ⊆
        gridRectangles fun i => Zygmund.Endpoint.shiftedGrid (tau i) := by
      rw [← shiftedRectangles_eq_gridRectangles]
      exact roundedFamily_subset_shiftedRectangles tau S
    rw [endpointBound_rectangleIco_iff_of_grid hG w]
    exact endpointBound_of_le_const (hC₀ w hw hA _ _ hG) (le_max_left _ _)
  have htr := (continuousTransfer_ap_exact hd hAp hS).1 (Nat.cast_nonneg n) hC₀' hF
  refine endpointBound_of_le_const htr ?_
  have hK1 : 1 ≤ apComparisonConst s w := one_le_apComparisonConst hAp
  have hKle : apComparisonConst s w ≤ Kmax :=
    (apComparisonConst_le hAp hA).trans (le_max_right _ _)
  have hlog : (1 + Real.log (apComparisonConst s w)) ^ (n : ℝ) ≤
      (1 + Real.log Kmax) ^ (n : ℝ) := by
    refine Real.rpow_le_rpow (by linarith [Real.log_nonneg hK1]) ?_ (Nat.cast_nonneg n)
    linarith [Real.log_le_log (by linarith) hKle]
  have h1 : (3 : ℝ) ^ (∑ i, d i) * C₀' * apComparisonConst s w ≤
      (3 : ℝ) ^ (∑ i, d i) * C₀' * Kmax :=
    mul_le_mul_of_nonneg_left hKle (by positivity)
  exact mul_le_mul h1 hlog (Real.rpow_nonneg (by linarith [Real.log_nonneg hK1]) _)
    (by positivity)

/-- Unmixed (all-nonincreasing) case of the strong estimate for separately monotone maps: when `φ` is nonincreasing
in every variable (`A_+ = ∅`), each rounded family `𝓔^τ(S_φ)` is weakly incomparable, so
the uniform weighted bounds from the Lebesgue maximal estimate and the transfer of dyadic maximal estimates yield `‖M_{𝓡_φ,μ}‖_{p → p} ≲_μ (p')^{m-1}`
for all `1 < p < ∞`. -/
public theorem antitoneZygmund_strongAllP (n : ℕ) (hn : 1 ≤ n) (d : Fin (n + 1) → ℕ)
    (hd : ∀ i, 0 < d i) (s A : ℝ) (hs : 1 < s) :
    ∃ C : ℝ, ∀ phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ),
      (∀ i, Zygmund.DyadicFamilies.Continuous.AntitoneIn phi i) →
      ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        StrongEstimateAllP (weightedMeasure w) openRectangle (zygmundRectangles d phi)
          (n : ℝ) C := by
  obtain ⟨C₀, hC₀⟩ := Weighted.weightedWeaklyIncomparableMaximal d (by omega) hd s hs A
  set C₀' : ℝ := max C₀ 0
  have hC₀' : 0 ≤ C₀' := le_max_right _ _
  set Kmax : ℝ := max 1 ((8 : ℝ) ^ (((∑ i, d i : ℕ) : ℝ) * s) * A)
  have hKmax0 : 0 ≤ Kmax := zero_le_one.trans (le_max_left _ _)
  refine ⟨(3 : ℝ) ^ (∑ i, d i) * Kmax * C₀', fun phi hanti w hw hA => ?_⟩
  have hAp : RectangularAp s w := ⟨hs, hw, hA.trans_lt ENNReal.ofReal_lt_top⟩
  have hdom : ∀ f : Point d → ℝ, AEMeasurable f (weightedMeasure w) →
      ∀ᵐ x ∂weightedMeasure w, setAverageMaximal (weightedMeasure w) openRectangle
          (Zygmund.DyadicFamilies.Continuous.scaleRectangles (graphScales phi)) f x ≤
        ENNReal.ofReal Kmax * ⨆ tau : ∀ i, Fin (d i) → Fin 3,
          setAverageMaximal (weightedMeasure w) rectangleIco
            (roundedFamily tau (graphScales phi)) f x := by
    intro f _
    have hKle : apComparisonConst s w ≤ Kmax :=
      (apComparisonConst_le hAp hA).trans (le_max_right _ _)
    refine ae_of_all _ fun x =>
      (continuousComparison_ap_exact hd hAp (graphScales_pos phi) f x).trans
        (mul_le_mul' (ENNReal.ofReal_le_ofReal hKle) le_rfl)
  have hF : ∀ tau : ∀ i, Fin (d i) → Fin 3,
      StrongEstimateAllP (weightedMeasure w) rectangleIco
        (roundedFamily tau (graphScales phi)) (n : ℝ) C₀' := by
    intro tau p hp1 f hf
    have hG : roundedFamily (d := d) tau (graphScales phi) ⊆
        gridRectangles fun i => Zygmund.Endpoint.shiftedGrid (tau i) := by
      rw [← shiftedRectangles_eq_gridRectangles]
      exact roundedFamily_subset_shiftedRectangles tau (graphScales phi)
    have hWI := weaklyIncomparable_roundedFamily_of_antitone (d := d) hanti tau
    have hbound : eLpNorm (measureMaximal (weightedMeasure w)
          (roundedFamily (d := d) tau (graphScales phi)) f)
          (ENNReal.ofReal p) (weightedMeasure w) ≤
        ENNReal.ofReal (C₀ * (p / (p - 1)) ^ (n : ℝ)) *
          eLpNorm f (ENNReal.ofReal p) (weightedMeasure w) := by
      have h0 := hC₀ w hw hA (fun i => Zygmund.Endpoint.shiftedGrid (tau i))
        (roundedFamily (d := d) tau (graphScales phi)) hG hWI p hp1 f hf
      have hexp : (((n + 1 : ℕ) : ℝ) - 1) = (n : ℝ) := by push_cast; ring
      change eLpNorm (measureMaximal (weightedMeasure w)
            (roundedFamily (d := d) tau (graphScales phi)) f)
            (ENNReal.ofReal p) (weightedMeasure w) ≤
          ENNReal.ofReal (C₀ * (p / (p - 1)) ^ (((n + 1 : ℕ) : ℝ) - 1)) *
            eLpNorm f (ENNReal.ofReal p) (weightedMeasure w) at h0
      rwa [hexp] at h0
    rw [eLpNorm_congr_ae (setAverageMaximal_rectangleIco_ae_eq_measureMaximal
      (Weighted.weightedMeasure_absolutelyContinuous w)
      (roundedFamily_countable (d := d) tau (graphScales phi)) f)]
    have hC0le : C₀ ≤ C₀' := le_max_left _ _
    refine hbound.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    exact mul_le_mul_of_nonneg_right hC0le
      (Real.rpow_nonneg (div_nonneg (zero_le_one.trans hp1.le) (sub_pos.2 hp1).le) _)
  have htr := strongEstimateAllP_scaleRectangles_of_ae_domination hKmax0 hC₀' hdom hF
  rwa [scaleRectangles_graphScales] at htr

/-- **The strong estimate for separately monotone maps (upper estimates)**: for `m = n + 1 ≥ 3`, every separately
monotone `φ` (allowing both mixed signs and all-nonincreasing `A_+ = ∅`), and every `ϱ ∈ A_∞`
with `[ϱ]_{A_s} ≤ A`, `M_{𝓡_φ,μ}` satisfies **both** the all-`p` (`1 < p < ∞`) strong bound
`C₁ (p')^{m-1}` and the weighted endpoint with power `m - 1`. -/
public theorem continuousZygmundStrong_upper (n : ℕ) (hn : 2 ≤ n) (d : Fin (n + 1) → ℕ)
    (hd : ∀ i, 0 < d i) (s A : ℝ) (hs : 1 < s) :
    ∃ C₁ C₂ : ℝ, ∀ phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ),
      SeparatelyMonotoneAny phi →
      ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        StrongEstimateAllP (weightedMeasure w) openRectangle (zygmundRectangles d phi)
            (n : ℝ) C₁ ∧
          EndpointBound (weightedMeasure w) openRectangle (zygmundRectangles d phi)
            (n : ℝ) C₂ := by
  obtain ⟨Cm_end, hCm_end⟩ := continuousZygmund_endpoint n hn (∑ i, d i) s A hs
  have hα : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨Cm, hCm⟩ := exists_strongEstimateAllP_of_endpointBound ((n : ℝ) - 1) Cm_end hα
  obtain ⟨Ca, hCa⟩ := antitoneZygmund_strongAllP n (by omega) d hd s A hs
  obtain ⟨C₂, hC₂⟩ := continuous_weighted_endpoint_pred n (by omega) d hd s A hs
  refine ⟨max Cm Ca, C₂, fun phi hphi w hw hA => ?_⟩
  have hend : EndpointBound (weightedMeasure w) openRectangle (zygmundRectangles d phi)
      (n : ℝ) C₂ := by
    have h := hC₂ (graphScales phi) (graphScales_pos phi) w hw hA
    rwa [scaleRectangles_graphScales] at h
  refine ⟨?_, hend⟩
  rcases (separatelyMonotoneAny_iff phi).1 hphi with hmix | hanti
  · have hm_end := hCm_end d hd rfl phi hmix w hw hA
    have hloc : IsLocallyFiniteMeasure (weightedMeasure w) :=
      isLocallyFiniteMeasure_weightedMeasure hw.2
    have hdata := measurableFiniteExhaustion_openRectangle (weightedMeasure w) (zygmundRectangles d phi)
    have hstr := hCm (weightedMeasure w) openRectangle (zygmundRectangles d phi) hloc
      hdata.1 hdata.2 hm_end
    rw [sub_add_cancel] at hstr
    intro p hp1 f hf
    refine (hstr p hp1 f hf).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _)
  · have hstr := hCa phi hanti w hw hA
    intro p hp1 f hf
    refine (hstr p hp1 f hf).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    exact mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _)

/-- The volume-one scale function `φ_d(s) = (∏_{i < m} s_i^{d_i})^{-1/d_m}` on `(0, ∞)^n` for
arbitrary positive block dimensions `d : Fin (n + 1) → ℕ`, so that every open rectangle in
`zygmundRectangles d (volumeOnePhi d)` has Lebesgue volume one. -/
@[expose] public noncomputable def volumeOnePhi {n : ℕ} (d : Fin (n + 1) → ℕ)
    (s : Fin n → Set.Ioi (0 : ℝ)) : Set.Ioi (0 : ℝ) :=
  ⟨(∏ i : Fin n, (s i : ℝ) ^ d i.castSucc) ^ (-((d (Fin.last n) : ℝ)⁻¹)),
    Real.rpow_pos_of_pos (Finset.prod_pos fun i _ => pow_pos (s i).2 _) _⟩

/-- **The strong estimate for separately monotone maps (volume-one sharpness)**: for `m = n + 1 ≥ 2` and any
positive block dimensions `d : Fin (n + 1) → ℕ`, the continuous family `𝓡_{φ_d}` of all open
products of cubes of Lebesgue volume one in `ℝ^{d₁} × ⋯ × ℝ^{d_m}` has sharp Lebesgue endpoint
power `m - 1`: the endpoint estimate holds with power `m - 1`, and every admissible Lebesgue
endpoint power `α` satisfies `m - 1 ≤ α`. -/
public theorem volumeOne_endpoint_sharp (n : ℕ) (hn : 1 ≤ n) (d : Fin (n + 1) → ℕ)
    (hd : ∀ i, 0 < d i) :
    (∃ C : ℝ, EndpointBound volume openRectangle
        (zygmundRectangles d (volumeOnePhi d)) (n : ℝ) C) ∧
    (∀ (α C : ℝ), EndpointBound volume openRectangle
        (zygmundRectangles d (volumeOnePhi d)) α C →
      (n : ℝ) ≤ α) := by
  constructor
  · obtain ⟨C, hC⟩ := continuous_weighted_endpoint_pred n hn d hd 2 1 one_lt_two
    refine ⟨C, ?_⟩
    have h1 : rectangularCharacteristic 2 (fun _ : Point d => (1 : ℝ)) ≤ ENNReal.ofReal 1 := by
      rw [ENNReal.ofReal_one]
      exact Weighted.rectangularCharacteristic_one_le 2
    have h := hC (graphScales (volumeOnePhi d)) (graphScales_pos (volumeOnePhi d))
      (fun _ => 1) Weighted.isWeight_one h1
    rw [Weighted.weightedMeasure_one, scaleRectangles_graphScales] at h
    exact h
  · intro α C hE
    classical
    let L : ℕ := ∏ i : Fin (n + 1), d i
    have hLpos : 0 < L := Finset.prod_pos fun i _ => hd i
    have hL1 : 1 ≤ L := hLpos
    let q : Fin (n + 1) → ℕ := fun i => L / d i
    have hq_mul : ∀ i, d i * q i = L :=
      fun i => Nat.mul_div_cancel' (Finset.dvd_prod_of_mem d (Finset.mem_univ i))
    have hq_pos : ∀ i, 0 < q i := fun i =>
      Nat.div_pos (Nat.le_of_dvd hLpos (Finset.dvd_prod_of_mem d (Finset.mem_univ i))) (hd i)
    have hvol_Ioo : ∀ (lo up : Fin (n + 1) → ℝ), (∀ i, lo i ≤ up i) →
        volume (Set.univ.pi fun k : Fin (∑ i, d i) =>
          Set.Ioo (lo (finSigmaFinEquiv.symm k).1) (up (finSigmaFinEquiv.symm k).1)) =
        ENNReal.ofReal (∏ i : Fin (n + 1), (up i - lo i) ^ d i) := by
      intro lo up hle
      rw [Real.volume_pi_Ioo]
      calc ∏ k : Fin (∑ i, d i),
              ENNReal.ofReal (up (finSigmaFinEquiv.symm k).1 - lo (finSigmaFinEquiv.symm k).1)
          = ∏ p : (i : Fin (n + 1)) × Fin (d i), ENNReal.ofReal (up p.1 - lo p.1) :=
            Equiv.prod_comp finSigmaFinEquiv.symm (fun p => ENNReal.ofReal (up p.1 - lo p.1))
        _ = ∏ i : Fin (n + 1), ∏ _j : Fin (d i), ENNReal.ofReal (up i - lo i) :=
            Fintype.prod_sigma _
        _ = ∏ i : Fin (n + 1), ENNReal.ofReal ((up i - lo i) ^ d i) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ENNReal.ofReal_pow (sub_nonneg.2 (hle i))]
        _ = ENNReal.ofReal (∏ i : Fin (n + 1), (up i - lo i) ^ d i) :=
            (ENNReal.ofReal_prod_of_nonneg fun i _ => pow_nonneg (sub_nonneg.2 (hle i)) _).symm
    let c_d : ℝ := ∏ i : Fin (n + 1), (1 - (2 : ℝ) ^ (-(q i : ℤ))) ^ d i
    have hc_pos : 0 < c_d := by
      refine Finset.prod_pos fun i _ => pow_pos (sub_pos.2 ?_) _
      have hqi : (-(q i : ℤ)) < 0 := by have := hq_pos i; omega
      simpa using (zpow_lt_zpow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).2 hqi
    have hpow_add : ∀ N : ℕ, 1 ≤ N → ∀ u v : ℝ, 1 ≤ u → 0 ≤ v → u + v ^ N ≤ (u + v) ^ N := by
      intro N hN u v hu hv
      induction N with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => simp
        | succ m =>
          have h1 := ih (by omega)
          have h2 : 0 ≤ v ^ (m + 1) := pow_nonneg hv _
          rw [pow_succ (u + v), pow_succ v]
          nlinarith
    refine Zygmund.DyadicFamilies.Signed.le_of_choose_le_log_rpow hn hc_pos
      (K := max C 0 * 2 * (L : ℝ) ^ max α 0) fun J _ => ?_
    let Q0 : Set (Point d) := Set.univ.pi fun k : Fin (∑ i, d i) =>
      Set.Ioo (0 : ℝ) ((2 : ℝ) ^ (-((q (finSigmaFinEquiv.symm k).1 * J : ℕ) : ℤ)))
    have hQ0m : MeasurableSet Q0 := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
    have hQ0vol : volume Q0 = ENNReal.ofReal ((2 : ℝ) ^ (-(((n + 1) * L * J : ℕ) : ℤ))) := by
      rw [hvol_Ioo (fun _ => 0) (fun i => (2 : ℝ) ^ (-((q i * J : ℕ) : ℤ))) (fun _ => by positivity)]
      congr 1
      have hfac : ∀ i : Fin (n + 1),
          ((2 : ℝ) ^ (-((q i * J : ℕ) : ℤ)) - 0) ^ d i = (2 : ℝ) ^ (-((L * J : ℕ) : ℤ)) := by
        intro i
        rw [sub_zero, ← zpow_natCast, ← zpow_mul]
        congr 1
        have hqm : ((d i : ℤ) * (q i : ℤ)) = (L : ℤ) := by exact_mod_cast hq_mul i
        push_cast
        nlinarith
      simp_rw [hfac]
      rw [Zygmund.DyadicFamilies.Signed.prod_two_zpow, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      congr 1
      push_cast
      ring
    let fJ : Point d → ℝ := Q0.indicator fun _ => 1
    have hfJ_loc : LocallyIntegrable fJ volume := (locallyIntegrable_const 1).indicator hQ0m
    let lamJ : ℝ := (2 : ℝ) ^ (-(((n + 1) * L * J : ℕ) : ℤ) - 1)
    have hlamJ_pos : 0 < lamJ := by positivity
    have hinv_lamJ : lamJ⁻¹ = (2 : ℝ) ^ ((n + 1) * L * J + 1) := by
      dsimp only [lamJ]
      rw [← zpow_neg, ← zpow_natCast]
      congr 1
      push_cast
      ring
    have horlicz : ∫⁻ x, ENNReal.ofReal (logOrliczReal α (|fJ x| / lamJ)) ∂volume =
        ENNReal.ofReal (2 * Real.log (Real.exp 1 + 2 ^ ((n + 1) * L * J + 1)) ^ α) := by
      have hfun : (fun x => ENNReal.ofReal (logOrliczReal α (|fJ x| / lamJ))) =
          Q0.indicator (fun _ => ENNReal.ofReal
            (2 ^ ((n + 1) * L * J + 1) *
              Real.log (Real.exp 1 + 2 ^ ((n + 1) * L * J + 1)) ^ α)) := by
        funext x
        by_cases hx : x ∈ Q0
        · simp only [fJ, logOrliczReal, Set.indicator_of_mem hx, abs_one, one_div, hinv_lamJ]
        · simp only [fJ, logOrliczReal, Set.indicator_of_notMem hx, abs_zero, zero_div, zero_mul,
            ENNReal.ofReal_zero]
      rw [hfun, lintegral_indicator_const hQ0m, hQ0vol,
        ← ENNReal.ofReal_mul (mul_nonneg (by positivity)
          (Real.rpow_nonneg (zero_le_one.trans
            (Zygmund.DyadicFamilies.Signed.one_le_log_exp_add (by positivity))) _))]
      congr 1
      rw [zpow_neg, zpow_natCast, pow_succ]
      field_simp
    let Ia : (Fin (n + 1) → ℕ) → Rectangle d := fun a i =>
      ⟨fun _ => 0, fun _ => (2 : ℝ) ^ ((q i : ℤ) * ((a i : ℤ) - J)), fun _ => by positivity⟩
    let Ua : (Fin (n + 1) → ℕ) → Set (Point d) := fun a =>
      Set.univ.pi fun k : Fin (∑ i, d i) =>
        Set.Ioo ((2 : ℝ) ^ ((q (finSigmaFinEquiv.symm k).1 : ℤ) *
            ((a (finSigmaFinEquiv.symm k).1 : ℤ) - J - 1)))
          ((2 : ℝ) ^ ((q (finSigmaFinEquiv.symm k).1 : ℤ) *
            ((a (finSigmaFinEquiv.symm k).1 : ℤ) - J)))
    have hsum0 : ∀ a : Fin (n + 1) → ℕ, ∑ i, a i = (n + 1) * J →
        ∑ i : Fin (n + 1), ((a i : ℤ) - J) = 0 := by
      intro a ha
      rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ha, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    have hIa_mem : ∀ a : Fin (n + 1) → ℕ, ∑ i, a i = (n + 1) * J →
        Ia a ∈ zygmundRectangles d (volumeOnePhi d) := by
      intro a ha
      have h0 := hsum0 a ha
      rw [Fin.sum_univ_castSucc] at h0
      refine ⟨fun i => ⟨(2 : ℝ) ^ ((q i.castSucc : ℤ) * ((a i.castSucc : ℤ) - J)),
        Set.mem_Ioi.2 (by positivity)⟩, fun i j => ?_⟩
      simp only [Ia, sub_zero]
      rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
      · simp only [Fin.snoc_castSucc]
      · simp only [Fin.snoc_last, volumeOnePhi]
        have hfac : ∀ k : Fin n,
            ((2 : ℝ) ^ ((q k.castSucc : ℤ) * ((a k.castSucc : ℤ) - J))) ^ d k.castSucc =
            (2 : ℝ) ^ ((L : ℤ) * ((a k.castSucc : ℤ) - J)) := by
          intro k
          rw [← zpow_natCast, ← zpow_mul]
          congr 1
          have hqm : ((d k.castSucc : ℤ) * (q k.castSucc : ℤ)) = (L : ℤ) := by
            exact_mod_cast hq_mul k.castSucc
          nlinarith
        simp_rw [hfac]
        rw [Zygmund.DyadicFamilies.Signed.prod_two_zpow, ← Finset.mul_sum,
          show ∑ k : Fin n, ((a k.castSucc : ℤ) - J) = -((a (Fin.last n) : ℤ) - J) by linarith,
          ← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_mul zero_le_two]
        congr 1
        have hdl : (d (Fin.last n) : ℝ) ≠ 0 := by exact_mod_cast (hd (Fin.last n)).ne'
        have hqm : (d (Fin.last n) : ℝ) * (q (Fin.last n) : ℝ) = (L : ℝ) := by
          exact_mod_cast hq_mul (Fin.last n)
        push_cast
        rw [← hqm]
        field_simp [hdl]
    have hIa_open : ∀ a : Fin (n + 1) → ℕ, openRectangle (Ia a) = Set.univ.pi fun k : Fin (∑ i, d i) =>
        Set.Ioo (0 : ℝ) ((2 : ℝ) ^ ((q (finSigmaFinEquiv.symm k).1 : ℤ) *
          ((a (finSigmaFinEquiv.symm k).1 : ℤ) - J))) := by
      intro a
      ext x
      simp only [openRectangle, Ia, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies,
        Set.mem_Ioo]
      constructor
      · intro h k
        simpa using h (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2
      · intro h i j
        have hk := h (finSigmaFinEquiv ⟨i, j⟩)
        rw [Equiv.symm_apply_apply] at hk
        exact hk
    have hIa_vol : ∀ a : Fin (n + 1) → ℕ, ∑ i, a i = (n + 1) * J →
        volume (openRectangle (Ia a)) = 1 := by
      intro a ha
      rw [hIa_open a, hvol_Ioo (fun _ => 0) (fun i => (2 : ℝ) ^ ((q i : ℤ) * ((a i : ℤ) - J)))
        (fun _ => by positivity)]
      have hfac : ∀ i : Fin (n + 1),
          ((2 : ℝ) ^ ((q i : ℤ) * ((a i : ℤ) - J)) - 0) ^ d i =
          (2 : ℝ) ^ ((L : ℤ) * ((a i : ℤ) - J)) := by
        intro i
        rw [sub_zero, ← zpow_natCast, ← zpow_mul]
        congr 1
        have hqm : ((d i : ℤ) * (q i : ℤ)) = (L : ℤ) := by exact_mod_cast hq_mul i
        nlinarith
      simp_rw [hfac]
      rw [Zygmund.DyadicFamilies.Signed.prod_two_zpow, ← Finset.mul_sum, hsum0 a ha, mul_zero,
        zpow_zero, ENNReal.ofReal_one]
    have hQ0_sub : ∀ a : Fin (n + 1) → ℕ, Q0 ⊆ openRectangle (Ia a) := by
      intro a
      rw [hIa_open a]
      refine Set.pi_mono fun k _ => Set.Ioo_subset_Ioo_right ((zpow_le_zpow_iff_right₀ one_lt_two).2 ?_)
      have h1 : (0 : ℤ) ≤ (q (finSigmaFinEquiv.symm k).1 : ℤ) * (a (finSigmaFinEquiv.symm k).1 : ℤ) :=
        mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      push_cast
      linarith
    have hUa_sub : ∀ a : Fin (n + 1) → ℕ, Ua a ⊆ openRectangle (Ia a) := by
      intro a
      rw [hIa_open a]
      exact Set.pi_mono fun k _ => Set.Ioo_subset_Ioo_left (by positivity)
    have hUa_vol : ∀ a : Fin (n + 1) → ℕ, ∑ i, a i = (n + 1) * J →
        volume (Ua a) = ENNReal.ofReal c_d := by
      intro a ha
      rw [hvol_Ioo (fun i => (2 : ℝ) ^ ((q i : ℤ) * ((a i : ℤ) - J - 1)))
        (fun i => (2 : ℝ) ^ ((q i : ℤ) * ((a i : ℤ) - J)))
        (fun i => (zpow_le_zpow_iff_right₀ one_lt_two).2 (by
          have : (0 : ℤ) ≤ (q i : ℤ) := Int.natCast_nonneg _
          nlinarith))]
      congr 1
      have hdiff : ∀ i : Fin (n + 1),
          ((2 : ℝ) ^ ((q i : ℤ) * ((a i : ℤ) - J)) -
            (2 : ℝ) ^ ((q i : ℤ) * ((a i : ℤ) - J - 1))) ^ d i =
          (2 : ℝ) ^ ((L : ℤ) * ((a i : ℤ) - J)) * (1 - (2 : ℝ) ^ (-(q i : ℤ))) ^ d i := by
        intro i
        have he : (q i : ℤ) * ((a i : ℤ) - J - 1) = (q i : ℤ) * ((a i : ℤ) - J) + -(q i : ℤ) := by
          ring
        rw [he, zpow_add₀ two_ne_zero, ← mul_one_sub, mul_pow, ← zpow_natCast, ← zpow_mul]
        congr 2
        have hqm : ((d i : ℤ) * (q i : ℤ)) = (L : ℤ) := by exact_mod_cast hq_mul i
        nlinarith
      simp_rw [hdiff]
      rw [Finset.prod_mul_distrib, Zygmund.DyadicFamilies.Signed.prod_two_zpow, ← Finset.mul_sum,
        hsum0 a ha, mul_zero, zpow_zero, one_mul]
    have hUa_disj : ∀ a b : Fin (n + 1) → ℕ, a ≠ b → Disjoint (Ua a) (Ua b) := by
      intro a b hab
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hab
      rw [Set.disjoint_left]
      intro x hxa hxb
      let j0 : Fin (d i) := ⟨0, hd i⟩
      have ha' := Set.mem_univ_pi.1 hxa (finSigmaFinEquiv (n := d) ⟨i, j0⟩)
      have hb' := Set.mem_univ_pi.1 hxb (finSigmaFinEquiv (n := d) ⟨i, j0⟩)
      rw [Equiv.symm_apply_apply] at ha' hb'
      rcases lt_or_gt_of_ne hi with hlt | hlt
      · have hle : (2 : ℝ) ^ ((q i : ℤ) * ((a i : ℤ) - J)) ≤
            (2 : ℝ) ^ ((q i : ℤ) * ((b i : ℤ) - J - 1)) := by
          refine (zpow_le_zpow_iff_right₀ one_lt_two).2 ?_
          have h1 : (a i : ℤ) ≤ (b i : ℤ) - 1 := by omega
          have hq0 : (0 : ℤ) ≤ (q i : ℤ) := Int.natCast_nonneg _
          nlinarith
        exact lt_irrefl _ (ha'.2.trans_le (hle.trans hb'.1.le))
      · have hle : (2 : ℝ) ^ ((q i : ℤ) * ((b i : ℤ) - J)) ≤
            (2 : ℝ) ^ ((q i : ℤ) * ((a i : ℤ) - J - 1)) := by
          refine (zpow_le_zpow_iff_right₀ one_lt_two).2 ?_
          have h1 : (b i : ℤ) ≤ (a i : ℤ) - 1 := by omega
          have hq0 : (0 : ℤ) ≤ (q i : ℤ) := Int.natCast_nonneg _
          nlinarith
        exact lt_irrefl _ (hb'.2.trans_le (hle.trans ha'.1.le))
    have hUa_lvl : ∀ a : Fin (n + 1) → ℕ, ∑ i, a i = (n + 1) * J →
        Ua a ⊆ {x | ENNReal.ofReal lamJ <
          setAverageMaximal volume openRectangle (zygmundRectangles d (volumeOnePhi d)) fJ x} := by
      intro a ha x hx
      have havg : ENNReal.ofReal lamJ <
          (∫⁻ y in openRectangle (Ia a), ENNReal.ofReal |fJ y| ∂volume) /
            volume (openRectangle (Ia a)) := by
        rw [hIa_vol a ha, div_one]
        have hlt : ENNReal.ofReal lamJ < ENNReal.ofReal ((2 : ℝ) ^ (-(((n + 1) * L * J : ℕ) : ℤ))) := by
          rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
          exact (zpow_lt_zpow_iff_right₀ one_lt_two).2 (sub_one_lt _)
        refine hlt.trans_le ?_
        rw [← hQ0vol, ← Set.inter_eq_left.2 (hQ0_sub a), ← Measure.restrict_apply hQ0m,
          ← lintegral_indicator_one hQ0m]
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ Q0
        · simp [fJ, hy]
        · simp [fJ, hy]
      exact havg.trans_le (le_iSup₂_of_le (Ia a) (hIa_mem a ha)
        (le_iSup_of_le (hUa_sub a hx) le_rfl))
    let Aset := {a : Fin (n + 1) → ℕ // ∑ i, a i = (n + 1) * J}
    let _ : Fintype Aset :=
      Fintype.ofEquiv _ (Sym.equivNatSumOfFintype (Fin (n + 1)) ((n + 1) * J))
    have hcard : Fintype.card Aset = ((n + 1) * J + n).choose n := by
      rw [Fintype.card_eq_nat_card]
      exact Zygmund.DyadicFamilies.Signed.natCard_sum_eq n ((n + 1) * J)
    have hlow : ENNReal.ofReal (c_d * (((n + 1) * J + n).choose n : ℝ)) ≤
        volume {x | ENNReal.ofReal lamJ <
          setAverageMaximal volume openRectangle (zygmundRectangles d (volumeOnePhi d)) fJ x} := by
      calc ENNReal.ofReal (c_d * (((n + 1) * J + n).choose n : ℝ))
          = ∑ a : Aset, volume (Ua a.1) := by
            rw [Finset.sum_congr rfl fun a _ => hUa_vol a.1 a.2, Finset.sum_const, Finset.card_univ,
              hcard, nsmul_eq_mul, ENNReal.ofReal_mul hc_pos.le, ENNReal.ofReal_natCast, mul_comm]
        _ = volume (⋃ a : Aset, Ua a.1) :=
            ((measure_iUnion (fun a b hab => hUa_disj a.1 b.1 fun h => hab (Subtype.ext h))
              fun a => MeasurableSet.univ_pi fun _ => measurableSet_Ioo).trans
              (tsum_fintype _)).symm
        _ ≤ volume {x | ENNReal.ofReal lamJ <
              setAverageMaximal volume openRectangle (zygmundRectangles d (volumeOnePhi d)) fJ x} :=
            measure_mono (Set.iUnion_subset fun a => hUa_lvl a.1 a.2)
    have h1 := hlow.trans (hE fJ hfJ_loc lamJ hlamJ_pos)
    rw [horlicz] at h1
    have h2 := Zygmund.DyadicFamilies.Signed.le_max_mul_of_ofReal_le
      (mul_nonneg zero_le_two (Real.rpow_nonneg (zero_le_one.trans
        (Zygmund.DyadicFamilies.Signed.one_le_log_exp_add (by positivity))) _)) h1
    have hlog_le : Real.log (Real.exp 1 + 2 ^ ((n + 1) * L * J + 1)) ^ α ≤
        (L : ℝ) ^ max α 0 * Real.log (Real.exp 1 + 2 ^ ((n + 1) * J + 1)) ^ α := by
      have hL1_log : 1 ≤ Real.log (Real.exp 1 + 2 ^ ((n + 1) * J + 1)) :=
        Zygmund.DyadicFamilies.Signed.one_le_log_exp_add (by positivity)
      have hL2_log : 1 ≤ Real.log (Real.exp 1 + 2 ^ ((n + 1) * L * J + 1)) :=
        Zygmund.DyadicFamilies.Signed.one_le_log_exp_add (by positivity)
      rcases le_or_gt 0 α with hα0 | hα0
      · rw [max_eq_left hα0, ← Real.mul_rpow (Nat.cast_nonneg L) (zero_le_one.trans hL1_log)]
        refine Real.rpow_le_rpow (zero_le_one.trans hL2_log) ?_ hα0
        rw [← Real.log_pow]
        refine Real.log_le_log (by positivity) ?_
        have hexp_le : (n + 1) * L * J + 1 ≤ ((n + 1) * J + 1) * L := by
          have : 1 ≤ L := hL1
          nlinarith
        calc Real.exp 1 + (2 : ℝ) ^ ((n + 1) * L * J + 1)
            ≤ Real.exp 1 + ((2 : ℝ) ^ ((n + 1) * J + 1)) ^ L := by
              rw [← pow_mul]
              exact add_le_add le_rfl (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp_le)
          _ ≤ (Real.exp 1 + (2 : ℝ) ^ ((n + 1) * J + 1)) ^ L :=
              hpow_add L hL1 (Real.exp 1) ((2 : ℝ) ^ ((n + 1) * J + 1))
                (Real.one_le_exp zero_le_one) (by positivity)
      · rw [max_eq_right hα0.le, Real.rpow_zero, one_mul]
        refine Real.rpow_le_rpow_of_nonpos (by linarith) ?_ hα0.le
        refine Real.log_le_log (by positivity) ?_
        have hexp_le : (n + 1) * J + 1 ≤ (n + 1) * L * J + 1 := by
          calc (n + 1) * J + 1 = (n + 1) * 1 * J + 1 := by ring
            _ ≤ (n + 1) * L * J + 1 :=
              Nat.add_le_add_right (Nat.mul_le_mul_right J (Nat.mul_le_mul_left (n + 1) hL1)) 1
        exact add_le_add le_rfl (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp_le)
    calc c_d * (((n + 1) * J + n).choose n : ℝ)
        ≤ max C 0 * (2 * Real.log (Real.exp 1 + 2 ^ ((n + 1) * L * J + 1)) ^ α) := h2
      _ ≤ max C 0 * (2 * ((L : ℝ) ^ max α 0 *
            Real.log (Real.exp 1 + 2 ^ ((n + 1) * J + 1)) ^ α)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le zero_le_two)
            (le_max_right _ _)
      _ = max C 0 * 2 * (L : ℝ) ^ max α 0 *
            Real.log (Real.exp 1 + 2 ^ ((n + 1) * J + 1)) ^ α := by ring

/-! ## Coupled Soria (the endpoint with two distinguished coordinates, the endpoint with two distinguished side lengths) and monomials (the monomial families with k free sides) -/

/-- **Restricted successive monotone graphs (the endpoint with two distinguished coordinates, `Zygmund.DependentSides.Soria.Rectangles.GraphEstimates`)**:
uses `dyadicSoriaRestrictedGraphs` and extends its strong bound on every
coupled restricted-graph family `scaleRectangles D Γ` to `StrongEstimateAllP` (`1 < p < ∞`) via
the strong estimate with power growth in p′. -/
public theorem dyadicSoria_restrictedGraphs_allP (d : Fin 4 → ℕ) (hd : ∀ i, 0 < d i)
    (s : ℝ) (hs : 1 < s) (A : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 2 ∧ ∃ c C₁ C₂ : ℝ, 0 < c ∧
      ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, CubeGrid (d i)) (A₁ A₂ : Set (ℝ × ℝ)) (Phi Psi : ℝ × ℝ → ℝ),
        MonotoneOn Phi A₁ → MonotoneOn Psi A₂ →
        ∀ Γ : Set (Fin 4 → ℤ),
          (∀ γ ∈ Γ, (fun i => (γ i : ℝ)) ∈
            Zygmund.DyadicFamilies.Soria.coupledTuples A₁ A₂ Phi Psi) →
          Zygmund.DyadicFamilies.Soria.SoriaConclusions w
              (Zygmund.DyadicFamilies.scaleRectangles D Γ) ρ c C₁ ∧
            StrongEstimateAllP (weightedMeasure w) rectangle
              (Zygmund.DyadicFamilies.scaleRectangles D Γ) 2 C₂ := by
  obtain ⟨ρ, hρ0, hρ12, c, C₁, hc, hG⟩ :=
    Zygmund.DyadicFamilies.Soria.dyadicSoriaRestrictedGraphs d hd s hs A
  refine ⟨ρ, hρ0, hρ12, c, C₁, max (max C₁ 0 * 2 ^ (2 : ℝ)) 1, hc,
    fun w hw hA D A₁ A₂ Phi Psi hPhi hPsi Γ hΓ => ?_⟩
  have hconc := hG w hw hA D A₁ A₂ Phi Psi hPhi hPsi Γ hΓ
  refine ⟨hconc, strongEstimateAllP_of_strongEstimate (by norm_num) (le_max_right _ _) ?_⟩
  intro p hp1 hp2 f hf
  refine (hconc.2.1 p hp1 hp2 f hf).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  exact mul_le_mul_of_nonneg_right (le_max_left _ _)
    (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _)

/-- **The endpoint with two distinguished side lengths (upper estimates, all `1 < p < ∞`)**: for coordinatewise nondecreasing
`φ, χ` and every `ϱ ∈ A_∞` with `[ϱ]_{A_s} ≤ A`, `M_{𝓡(S),μ}` satisfies the endpoint estimate with
power `3/2` and the strong `L^p(μ)` bound `C₂ (p')^2` for all `1 < p < ∞`, uniformly in `φ, χ`.
The optimal endpoint power for Soria’s four-factor family lies in `[1, 3/2]` and remains open. -/
public theorem nonlinearSoria_upper_allP (d : Fin 4 → ℕ) (hd : ∀ i, 0 < d i) (s A : ℝ)
    (hs : 1 < s) :
    ∃ C₁ C₂ : ℝ,
      ∀ phi chi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ),
        Monotone phi → Monotone chi →
        ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
          EndpointBound (weightedMeasure w) openRectangle
              (Zygmund.DyadicFamilies.Continuous.scaleRectangles (soriaScales phi chi))
              (3 / 2) C₁ ∧
            StrongEstimateAllP (weightedMeasure w) openRectangle
              (Zygmund.DyadicFamilies.Continuous.scaleRectangles (soriaScales phi chi))
              2 C₂ := by
  obtain ⟨C₁, hC₁⟩ := nonlinearSoria d hd s A hs
  refine ⟨C₁, max (max C₁ 0 * 2 ^ (2 : ℝ)) 1, fun phi chi hphi hchi w hw hA => ?_⟩
  obtain ⟨hend, hstr⟩ := hC₁ phi chi hphi hchi w hw hA
  refine ⟨hend, strongEstimateAllP_of_strongEstimate (by norm_num) (le_max_right _ _) ?_⟩
  intro p hp1 hp2 f hf
  refine (hstr p hp1 hp2 f hf).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  exact mul_le_mul_of_nonneg_right (le_max_left _ _)
    (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _)

/-- **The monomial families with k free sides (continuous upper estimate, all `1 < p < ∞`)**: for `1 ≤ k < m` and
every `ϱ ∈ A_∞` with `[ϱ]_{A_s} ≤ A`, `M_{𝓡(S),μ}` satisfies `‖M_{𝓡(S),μ} f‖_p ≤ C (p')^k ‖f‖_p`
for all `1 < p < ∞`, uniformly in the real exponents `a`. -/
public theorem monomialStrong_upper_allP (m : ℕ) (d : Fin m → ℕ) (hd : ∀ i, 0 < d i)
    (k : ℕ) (hk1 : 1 ≤ k) (hkm : k < m) (s A : ℝ) (hs : 1 < s) :
    ∃ C : ℝ, ∀ a : Fin m → Fin m → ℝ,
      ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        StrongEstimateAllP (weightedMeasure w) openRectangle
          (Zygmund.DyadicFamilies.Continuous.scaleRectangles (monomialScales k a)) (k : ℝ) C := by
  obtain ⟨C₀, hC₀⟩ := (monomialStrong m d hd k hk1 hkm).1 s A hs
  refine ⟨max (max C₀ 0 * 2 ^ (k : ℝ)) 1, fun a w hw hA => ?_⟩
  refine strongEstimateAllP_of_strongEstimate (Nat.cast_nonneg k) (le_max_right _ _) ?_
  intro p hp1 hp2 f hf
  refine (hC₀ a w hw hA p hp1 hp2 f hf).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  exact mul_le_mul_of_nonneg_right (le_max_left _ _)
    (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _)

/-- **The monomial families with k free sides (integer-exponent dyadic upper estimate, all `1 < p < ∞`)**: for
`1 ≤ k < m`, integer exponents `a`, any product grid `D`, and every `ϱ ∈ A_∞` with `[ϱ]_{A_s} ≤ A`,
`M_{𝒟_Γ,μ}` satisfies `‖M_{𝒟_Γ,μ} f‖_p ≤ C (p')^k ‖f‖_p` for all `1 < p < ∞`, uniformly in `a`
and `D`. -/
public theorem monomialStrongDyadic_upper_allP (m : ℕ) (d : Fin m → ℕ) (hd : ∀ i, 0 < d i)
    (k : ℕ) (hk1 : 1 ≤ k) (hkm : k < m) (s A : ℝ) (hs : 1 < s) :
    ∃ C : ℝ, ∀ (a : Fin m → Fin m → ℤ) (D : ∀ i, CubeGrid (d i)),
      ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        StrongEstimateAllP (weightedMeasure w) rectangle
          (dyadicScaleRectangles D (monomialScales k fun j i => (a j i : ℝ))) (k : ℝ) C := by
  obtain ⟨C₀, hC₀⟩ := (monomialStrongDyadic m d hd k hk1 hkm).1 s A hs
  refine ⟨max (max C₀ 0 * 2 ^ (k : ℝ)) 1, fun a D w hw hA => ?_⟩
  refine strongEstimateAllP_of_strongEstimate (Nat.cast_nonneg k) (le_max_right _ _) ?_
  intro p hp1 hp2 f hf
  refine (hC₀ a D w hw hA p hp1 hp2 f hf).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  exact mul_le_mul_of_nonneg_right (le_max_left _ _)
    (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _)

end Zygmund.DyadicFamilies.HalfOpen.Continuous.SlicingUpper
