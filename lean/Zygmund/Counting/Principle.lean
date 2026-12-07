module

public import Zygmund.DependentSides.CoupledAndSeveralSides
public import Zygmund.DyadicFamilies.Estimates.FixedOverlapAndVolumeOne
public import Zygmund.Counting.Estimates
public import Zygmund.Counting.DistinctGrowth
public import Zygmund.MaximalEstimates.WeakIncomparability.CountingAndMartingale
public import Zygmund.Continuous.Slicing.SlicingUpper
public import Zygmund.ChangeOfMeasure.MeasuresHalfOpen
import Zygmund.Counting.MixedSignsAndOverlap
import Zygmund.Slicing.WeightEstimates.SingletonEndpoints
import Zygmund.Continuous.ZygmundEstimates
import Zygmund.DyadicFamilies.Signed.VolumeOne
import Zygmund.Slicing.Endpoint
import Zygmund.FixedFamily.Exhaustion.FixedFamily
import Zygmund.ChangeOfMeasure.MeasureBoundary

/-! # Maximal estimates from the distinct-label count and width -/

open MeasureTheory
open scoped ENNReal

namespace Zygmund.HalfOpen

open Zygmund.RectangleGeometry Zygmund.Weighted
open Zygmund.DyadicFamilies (HalfOpenGrid halfOpenGridRectangles SignedWeaklyIncomparable)
open Zygmund.DyadicFamilies.HalfOpen
open Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection
open Zygmund.DyadicFamilies.HalfOpen.MeasureComparison
open Zygmund.DyadicFamilies.FixedFamily (EndpointEstimate StrongBound SetSparse setShadow setOverlap)
open Zygmund.Endpoint.Specification (setAverageMaximal)

private theorem signedShiftedGridEstimates_by_counting {n : ℕ} (hn : 2 ≤ n)
    (d : Fin (n + 1) → ℕ) (hd : ∀ i, 0 < d i) {s A : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, _root_.Zygmund.DyadicFamilies.Continuous.SignedShiftedGridEstimates d s A C := by
  classical
  obtain ⟨C, _, hC⟩ := signedEndpointByWidth d (by omega) hd (A := A) hs
  refine ⟨C, fun τ σ G hG hσ w hw hA => ?_⟩
  let P : Finset (Fin (n + 1)) := Finset.univ.filter fun i => σ i = true
  have hP (i : Fin (n + 1)) : i ∈ P ↔ σ i = true := by simp [P]
  obtain ⟨hpos, hneg, hex⟩ := _root_.Zygmund.DyadicFamilies.Continuous.signedWeaklyIncomparable_iff_slicing.1 hσ
  have hGsign : SignedWeaklyIncomparable G P := by
    obtain ⟨i, hi⟩ := hpos
    obtain ⟨j, hj⟩ := hneg
    refine ⟨⟨i, (hP i).2 hi⟩, ⟨j, Finset.mem_compl.2 (fun h => hj ((hP j).1 h))⟩, ?_⟩
    rintro I hI J hJ ⟨h₁, h₂⟩
    exact hex I hI J hJ
      ⟨fun l hl => _root_.Zygmund.DyadicFamilies.Continuous.cubeIco_ssubset_iff_coe.1 (h₁ l ((hP l).2 hl)),
       fun l hl => _root_.Zygmund.DyadicFamilies.Continuous.cubeIco_ssubset_iff_coe.1 (h₂ l (fun h => hl ((hP l).1 h)))⟩
  let D (i : Fin (n + 1)) : HalfOpenGrid (d i) :=
    _root_.Zygmund.DyadicFamilies.EstimateImplications.halfOpenGridOfIcoGrid (Endpoint.shiftedGrid (τ i)) (Endpoint.icoGrid_shiftedGrid (τ i))
  have hgrid : G ⊆ halfOpenGridRectangles D := by
    rw [_root_.Zygmund.DyadicFamilies.EstimateImplications.halfOpenGridRectangles_eq_gridRectangles]
    have hD : (fun i => (D i).toCubeGrid) = fun i => Endpoint.shiftedGrid (τ i) := by
      funext i
      exact _root_.Zygmund.DyadicFamilies.EstimateImplications.toCubeGrid_halfOpenGridOfIcoGrid _ _
    rwa [hD, ← _root_.Zygmund.DyadicFamilies.Continuous.shiftedRectangles_eq_gridRectangles]
  have hexp : ((n + 1 - 2 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [show n + 1 - 2 = n - 1 by omega, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  simpa only [hexp] using hC w hw hA D G P hgrid hGsign

/-- The continuous Zygmund endpoint from the width count on the shifted dyadic grids. -/
public theorem continuousZygmund_counting {n : ℕ} (hn : 2 ≤ n)
    (d : Fin (n + 1) → ℕ) (hd : ∀ i, 0 < d i) {s A : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, ∀ phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ),
      _root_.Zygmund.DyadicFamilies.Continuous.SeparatelyMonotone phi →
      ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        _root_.Zygmund.DyadicFamilies.Continuous.EndpointBound (weightedMeasure w)
          _root_.Zygmund.DyadicFamilies.Continuous.openRectangle (zygmundRectangles d phi) ((n : ℝ) - 1) C := by
  obtain ⟨C, hC⟩ := signedShiftedGridEstimates_by_counting hn d hd (A := A) hs
  exact _root_.Zygmund.DyadicFamilies.Continuous.continuousZygmundFromDyadicBounds n hn d hd s A C hs hC

/-- The Zygmund conjecture, using the width-count endpoint and the free-side lower bound. -/
public theorem zygmund_counting : LebesgueMonotoneGraphEndpointAndSharpness := by
  intro n hn d hd
  obtain ⟨C, hC⟩ := continuousZygmund_counting hn d hd (A := 1) one_lt_two
  refine ⟨⟨C, fun phi hphi => ?_⟩, fun phi _ α C' hα hE =>
    _root_.Zygmund.DyadicFamilies.Continuous.continuousZygmundEndpointLower n hn d hd phi α C' hα hE⟩
  have h := hC phi (separatelyMonotone_of_forall_monotoneIn (by omega) hphi)
    _ Weighted.isWeight_one rectangularCharacteristic_one_le_ofReal_one
  rwa [Weighted.weightedMeasure_one] at h

/-- The Zygmund conjecture, using the slice estimate and the same free-side lower bound. -/
public theorem zygmund_slicing : LebesgueMonotoneGraphEndpointAndSharpness := by
  intro n hn d hd
  obtain ⟨C, _, hC⟩ := Continuous.SlicingUpper.continuousSlicing_lebesgue_monotone n hn (∑ i, d i)
  refine ⟨⟨C, fun phi hphi => ?_⟩, fun phi _ α C' hα hE =>
    _root_.Zygmund.DyadicFamilies.Continuous.continuousZygmundEndpointLower n hn d hd phi α C' hα hE⟩
  exact (hC d hd rfl phi ((_root_.Zygmund.DyadicFamilies.Continuous.singletonGroup_last_iff phi).1
    (Or.inl ⟨rfl, hphi⟩))).1

/-- The Zygmund conjecture with one constant at fixed total dimension. -/
@[expose] public def ZygmundAtTotalDimension (n totalDim : ℕ) : Prop :=
  (∃ C : ℝ, ∀ (d : Fin (n + 1) → ℕ), (∀ i, 0 < d i) → ∑ i, d i = totalDim →
    ∀ phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ),
      (∀ i, _root_.Zygmund.DyadicFamilies.Continuous.MonotoneIn phi i) →
      EndpointEstimate volume _root_.Zygmund.DyadicFamilies.Continuous.openRectangle (zygmundRectangles d phi)
        ((n : ℝ) - 1) C) ∧
  ∀ (d : Fin (n + 1) → ℕ), (∀ i, 0 < d i) → ∑ i, d i = totalDim →
    ∀ phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ),
      (∀ i, _root_.Zygmund.DyadicFamilies.Continuous.MonotoneIn phi i) → ∀ α C : ℝ, 0 ≤ α →
      EndpointEstimate volume _root_.Zygmund.DyadicFamilies.Continuous.openRectangle (zygmundRectangles d phi) α C →
        (n : ℝ) - 1 ≤ α

private theorem zygmundAtTotalDimension_of_intro (h : LebesgueMonotoneGraphEndpointAndSharpness) {n : ℕ} (hn : 2 ≤ n)
    (totalDim : ℕ) : ZygmundAtTotalDimension n totalDim := by
  refine ⟨?_, fun d hd _ => (h n hn d hd).2⟩
  exact _root_.Zygmund.DyadicFamilies.Slicing.exists_uniform_of_dims totalDim _
    (fun _ _ _ hle h' phi hphi f hf lam hlam =>
      (h' phi hphi f hf lam hlam).trans
        (mul_le_mul' (ENNReal.ofReal_le_ofReal hle) le_rfl))
    (fun d hd => (h n hn d hd).1)

/-- The Zygmund conjecture with a total-dimension constant, by counting. -/
public theorem zygmund_counting_uniform {n : ℕ} (hn : 2 ≤ n) (totalDim : ℕ) :
    ZygmundAtTotalDimension n totalDim :=
  zygmundAtTotalDimension_of_intro zygmund_counting hn totalDim

/-- The same theorem, by slicing. -/
public theorem zygmund_slicing_uniform {n : ℕ} (hn : 2 ≤ n) (totalDim : ℕ) :
    ZygmundAtTotalDimension n totalDim :=
  zygmundAtTotalDimension_of_intro zygmund_slicing hn totalDim

export _root_.Zygmund.DyadicFamilies.HalfOpen (lebesgueReyMaximalAndOverlapEstimates lebesgueWeaklyIncomparableOptimalPowers lebesgueLastSignDyadicGraphEndpoint lebesgueSingletonSignEndpointBySlicing
  lebesgueSignedDyadicEstimatesAndObstruction lebesgueSeparateMonotonicityBounds lebesgueCountGrowthMaximalEstimates)

/-- The sparse-overlap estimate of Rey’s conjecture with specified constants. -/
@[expose] public def ReySparseBound {n : ℕ} (d : Fin (n + 1) → ℕ) (c C : ℝ) : Prop :=
  ∀ (D : ∀ i, HalfOpenGrid (d i)) (G : Set (Rectangle d)), G ⊆ halfOpenGridRectangles D →
    WeaklyIncomparable G → SetSparse volume rectangleIco (1 / 2) G →
    (∫⁻ x in setShadow rectangleIco G,
      exp (ENNReal.ofReal c * setOverlap rectangleIco G x ^ (1 / (n : ℝ)))) ≤
      ENNReal.ofReal C * volume (setShadow rectangleIco G)

/-- The common half-open sparse-overlap conclusion of Rey’s conjecture. -/
@[expose] public def ReySparseOverlap {n : ℕ} (d : Fin (n + 1) → ℕ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ReySparseBound d c C

private theorem overlap_half (c β : ℝ) (hc : 0 ≤ c) (hβ : 0 ≤ β) (t : ℝ≥0∞) :
    exp (ENNReal.ofReal (c * (1 / 2 : ℝ) ^ (1 / β)) * t ^ (1 / β)) =
      exp (ENNReal.ofReal c * (ENNReal.ofReal (1 / 2) * t) ^ (1 / β)) := by
  have hpow : 0 ≤ 1 / β := by positivity
  rw [ENNReal.mul_rpow_of_nonneg _ _ hpow,
    ENNReal.ofReal_mul hc, ENNReal.ofReal_rpow_of_nonneg (by norm_num) hpow, mul_assoc]

/-- Rey’s conjecture from the martingale estimate and duality. -/
public theorem rey_martingale {n : ℕ} (d : Fin (n + 1) → ℕ)
    (hn : 2 ≤ n + 1) (hd : ∀ i, 0 < d i) :
    WeaklyIncomparableLebesgueStrong n (∑ i, d i) ∧ ReySparseOverlap d := by
  have h := weaklyIncomparableLebesgueStrong_martingale hn (∑ i, d i)
  refine ⟨h, ?_⟩
  obtain ⟨B, hB, hstrong⟩ := h
  let c := 1 / 2 * (Real.exp 1 * B) ^ (-1 / (n : ℝ))
  have hc : 0 < c := by dsimp [c]; positivity
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  refine ⟨c * (1 / 2 : ℝ) ^ (1 / (n : ℝ)), Real.exp 1 + 1, by positivity, ?_⟩
  intro D G hG hweak hsp
  have hgrid : G ⊆ gridRectangles (fun i => (D i).toCubeGrid) := hG
  have hct := (Weighted.gridRectangles_countable _).mono hgrid
  have hfin (R : Rectangle d) (_ : R ∈ G) : volume (rectangleIco R) ≠ ⊤ := by
    rw [Endpoint.measure_rectangleIco Measure.AbsolutelyContinuous.rfl]
    exact Weighted.volume_rectangle_ne_top R
  have h := (Exhaustion.FixedFamily.fixedStrongOverlap_all_q_and_exp hnpos hB
    (fun p hp => by simpa only [Real.rpow_natCast] using hstrong d hd rfl D G hG hweak p hp)
    (Set.Subset.rfl : G ⊆ G)
    (Or.inl ⟨hct, fun R _ => _root_.Zygmund.DyadicFamilies.FixedFamily.measurableSet_rectangleIco R⟩)
    hfin (by norm_num) hsp).2
  simpa only [overlap_half c (n : ℝ) hc.le hnpos.le, c] using h

/-- The same conclusions of Rey’s conjecture from the distinct-label estimates. -/
public theorem rey_counting {n : ℕ} (d : Fin (n + 1) → ℕ)
    (hn : 2 ≤ n + 1) (hd : ∀ i, 0 < d i) :
    WeaklyIncomparableLebesgueStrong n (∑ i, d i) ∧ ReySparseOverlap d := by
  refine ⟨weaklyIncomparableLebesgueStrong_counting hn _, ?_⟩
  obtain ⟨c, hc, hov⟩ := weaklyIncomparableSparseByCounts d hn hd (A := 1) one_lt_two
  refine ⟨c * (1 / 2 : ℝ) ^ (1 / (n : ℝ)), Real.exp 1 + 1, ?_, ?_⟩
  · apply mul_pos hc
    positivity
  · intro D G hG hweak hsp
    have h := hov _ Weighted.isWeight_one rectangularCharacteristic_one_le_ofReal_one
      D G hG hweak G Set.Subset.rfl (1 / 2) (by norm_num) (by norm_num)
    rw [Weighted.weightedMeasure_one] at h
    simpa only [overlap_half c (n : ℝ) hc.le (by positivity)] using h hsp

/-- Rey’s conjecture with both sparse constants chosen at fixed block count and total dimension. -/
@[expose] public def ReyAtTotalDimension (n totalDim : ℕ) : Prop :=
  WeaklyIncomparableLebesgueStrong n totalDim ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (d : Fin (n + 1) → ℕ), (∀ i, 0 < d i) → ∑ i, d i = totalDim →
        ReySparseBound d c C

private theorem reyAtTotalDimension_of_parts {n : ℕ} (totalDim : ℕ)
    (hstrong : WeaklyIncomparableLebesgueStrong n totalDim)
    (hsparse : ∀ (d : Fin (n + 1) → ℕ), (∀ i, 0 < d i) → ReySparseOverlap d) :
    ReyAtTotalDimension n totalDim := by
  let P (d : Fin (n + 1) → ℕ) (B : ℝ) := 1 ≤ B ∧
    ∃ c C : ℝ, 0 < c ∧ B⁻¹ ≤ c ∧ C ≤ B ∧ ReySparseBound d c C
  have hmono (d : Fin (n + 1) → ℕ) (B B' : ℝ) (h : B ≤ B') : P d B → P d B' := by
    rintro ⟨hB, c, C, hc, hl, hu, hSparse⟩
    exact ⟨hB.trans h, c, C, hc,
      (inv_anti₀ (zero_lt_one.trans_le hB) h).trans hl, hu.trans h, hSparse⟩
  obtain ⟨B, hB⟩ := _root_.Zygmund.DyadicFamilies.Slicing.exists_uniform_of_dims totalDim P hmono (fun d hd => by
    obtain ⟨c, C, hc, h⟩ := hsparse d hd
    refine ⟨max 1 (max c⁻¹ C), le_max_left .., c, C, hc, ?_,
      (le_max_right c⁻¹ C).trans (le_max_right 1 _), h⟩
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hc)
      ((le_max_left c⁻¹ C).trans (le_max_right 1 (max c⁻¹ C))))
  let B' := max B 1
  have hB' : 0 < B' := zero_lt_one.trans_le (le_max_right B 1)
  refine ⟨hstrong, B'⁻¹, B', inv_pos.mpr hB', hB', fun d hd hsum D G hG hw hs => ?_⟩
  obtain ⟨_, c, C, _, hl, hu, h⟩ := hmono d B B' (le_max_left B 1) (hB d hd hsum)
  exact (lintegral_mono fun _ => Weighted.exp_monotone_ennreal
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hl) le_rfl)).trans
      ((h D G hG hw hs).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hu) le_rfl))

/-- Rey’s conjecture with total-dimension constants, by martingale projection and duality. -/
public theorem rey_martingale_uniform {n : ℕ} (hn : 2 ≤ n + 1) (totalDim : ℕ) :
    ReyAtTotalDimension n totalDim :=
  reyAtTotalDimension_of_parts totalDim (weaklyIncomparableLebesgueStrong_martingale hn totalDim)
    (fun d hd => (rey_martingale d hn hd).2)

/-- The same theorem, by counting distinct labels. -/
public theorem rey_counting_uniform {n : ℕ} (hn : 2 ≤ n + 1) (totalDim : ℕ) :
    ReyAtTotalDimension n totalDim :=
  reyAtTotalDimension_of_parts totalDim (weaklyIncomparableLebesgueStrong_counting hn totalDim)
    (fun d hd => (rey_counting d hn hd).2)

private theorem sparseIco_of_measureSparse {m : ℕ} {d : Fin m → ℕ}
    {G : Set (Rectangle d)} (h : MeasureSparse volume (1 / 2) G) :
    SetSparse volume rectangleIco (1 / 2) G := by
  obtain ⟨W, hW, hdisj⟩ := h
  refine ⟨fun R => W R ∩ rectangleIco R, fun R hR => ?_,
    fun R hR J hJ hRJ => (hdisj hR hJ hRJ).mono Set.inter_subset_left Set.inter_subset_left⟩
  obtain ⟨hWmeas, hWsub, hWmass⟩ := hW R hR
  have hcut : (W R ∩ rectangleIco R : Set (Point d)) =ᵐ[volume] W R := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [Endpoint.rectangleIco_ae_eq_rectangle Measure.AbsolutelyContinuous.rfl R]
      with _ hx
    exact ⟨fun h => h.1, fun h => ⟨h, hx.mpr (hWsub h)⟩⟩
  refine ⟨hWmeas.congr hcut.symm, Set.inter_subset_right, ?_⟩
  rw [measure_congr hcut, Endpoint.measure_rectangleIco Measure.AbsolutelyContinuous.rfl]
  exact hWmass

/-- Both sharpness assertions in Rey’s conjecture on half-open rectangles of the standard grid. -/
public theorem reySharpnessIco {m : ℕ} (d : Fin m → ℕ) (hm : 2 ≤ m) (hd : ∀ i, 0 < d i) :
    (∀ β C : ℝ, β < (m : ℝ) - 1 →
      ¬ ∀ G ⊆ gridRectangles (standardGrid d), Incomparable G → ∀ p : ℝ, 1 < p →
        StrongBound volume rectangleIco G p (C * (p / (p - 1)) ^ β)) ∧
    (∀ γ c C : ℝ, 0 < γ → γ < (m : ℝ) - 1 → 0 < c →
      ¬ ∀ G ⊆ gridRectangles (standardGrid d), Incomparable G →
        SetSparse volume rectangleIco (1 / 2) G →
          (∫⁻ x in setShadow rectangleIco G,
            exp (ENNReal.ofReal c * setOverlap rectangleIco G x ^ (1 / γ))) ≤
            ENNReal.ofReal C * volume (setShadow rectangleIco G)) := by
  obtain ⟨hstrong, hsparse⟩ := lebesgueWeaklyIncomparableOptimalPowers m d hm hd
  constructor
  · intro β C hβ h
    apply hstrong β C hβ
    intro G hG hinc p hp f hf
    rw [← eLpNorm_congr_ae (_root_.Zygmund.DyadicFamilies.Continuous.setAverageMaximal_rectangleIco_ae_eq
      Measure.AbsolutelyContinuous.rfl ((Weighted.gridRectangles_countable _).mono hG) f)]
    exact h G hG hinc p hp f hf
  · intro γ c C hγ hlt hc h
    apply hsparse γ c C hγ hlt hc
    intro G hG hinc hsp
    have hGct := (Weighted.gridRectangles_countable _).mono hG
    have hIco := h G hG hinc (sparseIco_of_measureSparse hsp)
    rwa [lintegral_setOverlap_rectangleIco_eq Measure.AbsolutelyContinuous.rfl hGct
      (fun t => exp (ENNReal.ofReal c * t ^ (1 / γ))),
      measure_congr (setShadow_rectangleIco_ae_eq Measure.AbsolutelyContinuous.rfl hGct)] at hIco

/-- The dyadic endpoint on half-open grids by slicing in the singleton coordinate. -/
public theorem dyadicEndpoint_slicing {n : ℕ} (d : Fin (n + 1) → ℕ) (hn : 2 ≤ n)
    (hd : ∀ i, 0 < d i) : ∃ C : ℝ,
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (G : Set (Rectangle d)), G ⊆ halfOpenGridRectangles D →
      ∀ j : Fin (n + 1),
        (SignedWeaklyIncomparable G {j} ∨ SignedWeaklyIncomparable G {j}ᶜ) →
        EndpointEstimate volume rectangleIco G ((n : ℝ) - 1) C := by
  obtain ⟨C, hC⟩ := _root_.Zygmund.HalfOpen.Slicing.singletonEndpoint_martingale n hn d hd 2 1 one_lt_two
  refine ⟨C, fun D G hG j hj => ?_⟩
  have hslice : _root_.Zygmund.DyadicFamilies.Continuous.SliceApBoundAt j 2 1 (fun _ : Point d => (1 : ℝ)) :=
    _root_.Zygmund.DyadicFamilies.Continuous.sliceApBoundAt_iff_sliceCoordinateWeight.2
      (Filter.Eventually.of_forall fun _ => rectangularCharacteristic_one_le_ofReal_one)
  have h := hC _ Weighted.isWeight_one j hslice D G hG hj
  rwa [Weighted.weightedMeasure_one] at h

/-- The dyadic Zygmund endpoint on the half-open grids, the last-coordinate case of the dyadic endpoint by slicing. -/
public theorem dyadicZygmundEndpoint {n : ℕ} (d : Fin (n + 1) → ℕ) (hn : 2 ≤ n)
    (hd : ∀ i, 0 < d i) : ∃ C : ℝ,
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (G : Set (Rectangle d)), G ⊆ halfOpenGridRectangles D →
      SignedWeaklyIncomparable G {Fin.last n}ᶜ →
        EndpointEstimate volume rectangleIco G ((n : ℝ) - 1) C := by
  obtain ⟨C, hC⟩ := dyadicEndpoint_slicing d hn hd
  exact ⟨C, fun D G hG hsign => hC D G hG (Fin.last n) (Or.inr hsign)⟩

/-- The maximal estimates for signed dyadic families on half-open dyadic rectangles, including the volume-one lower bound. -/
public theorem dyadicSignedEstimates {n : ℕ} (d : Fin (n + 1) → ℕ) (hn : 2 ≤ n)
    (hd : ∀ i, 0 < d i) :
    (∃ C : ℝ, ∀ (D : ∀ i, HalfOpenGrid (d i)) (G : Set (Rectangle d)),
      G ⊆ halfOpenGridRectangles D →
      ((∃ P : Finset (Fin (n + 1)), SignedWeaklyIncomparable G P) ∨ WeaklyIncomparable G) →
      ∀ p : ℝ, 1 < p → StrongBound volume rectangleIco G p (C * (p / (p - 1)) ^ (n : ℝ))) ∧
    (∃ C : ℝ, ∀ (D : ∀ i, HalfOpenGrid (d i)) (G : Set (Rectangle d)),
      G ⊆ halfOpenGridRectangles D → ∀ P : Finset (Fin (n + 1)), SignedWeaklyIncomparable G P →
      EndpointEstimate volume rectangleIco G ((n : ℝ) - 1) C) ∧
    WeaklyIncomparable (Signed.VolumeOne.volumeOneDyadic d) ∧
      ∀ α C : ℝ, EndpointEstimate volume rectangleIco (Signed.VolumeOne.volumeOneDyadic d) α C →
        (n : ℝ) ≤ α := by
  obtain ⟨C₁, hstrong⟩ := lebesgueSignedDyadicStrongEstimate (n + 1) d (by omega) hd
  obtain ⟨C₂, _, hend⟩ := signedEndpointByWidth d (by omega) hd (A := 1) one_lt_two
  refine ⟨⟨C₁, ?_⟩, ⟨C₂, ?_⟩, ?_, fun α C h =>
    Signed.VolumeOne.endpointPower_ge_of_volumeOneDyadic (by omega) d hd α C h⟩
  · intro D G hG hsign p hp
    have hG' : G ⊆ gridRectangles (fun i => (D i).toCubeGrid) := hG
    have h := hstrong _ G hG' hsign p hp
    have hpow : ((↑(n + 1) : ℝ) - 1) = (n : ℝ) := by push_cast; ring
    rw [hpow] at h
    intro f hf
    rw [eLpNorm_congr_ae (_root_.Zygmund.DyadicFamilies.Continuous.setAverageMaximal_rectangleIco_ae_eq
      Measure.AbsolutelyContinuous.rfl ((Weighted.gridRectangles_countable _).mono hG') f)]
    exact h f hf
  · intro D G hG P hsign
    have h := hend _ Weighted.isWeight_one rectangularCharacteristic_one_le_ofReal_one D G P hG hsign
    rw [Weighted.weightedMeasure_one] at h
    have hpow : ((↑(n + 1 - 2 : ℕ)) : ℝ) = (n : ℝ) - 1 := by
      rw [show n + 1 - 2 = n - 1 by omega, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    exact hpow ▸ h
  · exact _root_.Zygmund.DyadicFamilies.incomparableWeaklyIncomparable _ _ _ (by omega)
      (Signed.VolumeOne.incomparable_volumeOneDyadic d hd)

private theorem count_bound_real (N : ℕ → ℕ) {B α : ℝ} (hB : 0 < B) (hα : 0 ≤ α)
    (hN : ∀ T : ℕ, (N T : ℝ) ≤ B * ((T : ℝ) + 1) ^ α) (T : ℝ) (hT : 0 ≤ T) :
    (N ⌊T⌋₊ : ℝ) ≤ B * (1 + T) ^ α * Real.log (Real.exp 1 + T) ^ (0 : ℝ) := by
  rw [Real.rpow_zero, mul_one]
  have hfloor : (↑⌊T⌋₊ : ℝ) ≤ T := Nat.floor_le hT
  exact (hN _).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (by linarith) hα) hB.le)

/-- The counting principle on half-open rectangles, by specialization of the weighted
count theorem and its logarithmic consequences. -/
public theorem labelCounts_lebesgue {n : ℕ} (d : Fin (n + 1) → ℕ) (hn : 2 ≤ n + 1)
    (hd : ∀ i, 0 < d i) (B : ℝ) (hB : 0 < B) :
    (∀ α : ℝ, 0 ≤ α → ∃ C : ℝ, 0 < C ∧
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (G : Set (Rectangle d)), G ⊆ halfOpenGridRectangles D →
      (∀ T : ℕ, (pairwiseWidthCount G T : ℝ) ≤ B * ((T : ℝ) + 1) ^ α) →
      ∀ f : Point d → ℝ, LocallyIntegrable f volume → ∀ lam : ℝ, 0 < lam →
        volume {x | ENNReal.ofReal lam < setAverageMaximal volume rectangleIco G f x} ≤
          ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal
            (|f x| / lam * Real.log (Real.exp 1 + |f x| / lam) ^ α)) ∧
    (∀ β : ℝ, 0 ≤ β → ∃ C : ℝ, 0 < C ∧
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (G : Set (Rectangle d)), G ⊆ halfOpenGridRectangles D →
      (∀ T : ℕ, (pairwiseDistinctCount G T : ℝ) ≤ B * ((T : ℝ) + 1) ^ β) →
      ∀ p : ℝ, 1 < p → StrongBound volume rectangleIco G p (C * (p / (p - 1)) ^ β)) ∧
    (∀ β : ℝ, 0 < β → ∃ c : ℝ, 0 < c ∧
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (G : Set (Rectangle d)), G ⊆ halfOpenGridRectangles D →
      (∀ T : ℕ, (pairwiseDistinctCount G T : ℝ) ≤ B * ((T : ℝ) + 1) ^ β) →
      ∀ H ⊆ G, ∀ η : ℝ, 0 < η → η ≤ 1 → SetSparse volume rectangleIco η H →
        (∫⁻ x in setShadow rectangleIco H,
          _root_.Zygmund.RectangleGeometry.exp (ENNReal.ofReal c *
            (ENNReal.ofReal η * setOverlap rectangleIco H x) ^ (1 / β))) ≤
          ENNReal.ofReal (Real.exp 1 + 1) * volume (setShadow rectangleIco H)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro α hα
    obtain ⟨C, hC, hend⟩ := labelCountLogarithmicEndpoint d hn hd (A := 1)
      one_lt_two hα (θ := 0) le_rfl
    refine ⟨C * B, mul_pos hC hB, fun D G hG hN f hf lam hlam => ?_⟩
    have h := hend _ Weighted.isWeight_one rectangularCharacteristic_one_le_ofReal_one
      D G hG B hB (count_bound_real _ hB hα hN)
    rw [Weighted.weightedMeasure_one] at h
    simpa only [Real.rpow_zero, mul_one] using h f hf lam hlam
  · intro β hβ
    obtain ⟨C, hC, hstrong⟩ := Density.labelCountLogarithmicStrong d hn hd (A := 1)
      one_lt_two hβ
    refine ⟨C * B, mul_pos hC hB, fun D G hG hN p hp => ?_⟩
    have h := hstrong B 0 hB le_rfl _ Weighted.isWeight_one
      rectangularCharacteristic_one_le_ofReal_one D G hG (count_bound_real _ hB hβ hN) p hp
    simpa only [Weighted.weightedMeasure_one, Real.rpow_zero, mul_one] using h
  · intro β hβ
    obtain ⟨c, hc, hexp⟩ := Density.labelCountLogarithmicSparseExponential d hn hd (A := 1)
      one_lt_two hB hβ (θ := 0) le_rfl
    refine ⟨c, hc, fun D G hG hN H hH η hη hη₁ hsp => ?_⟩
    have h := hexp _ Weighted.isWeight_one rectangularCharacteristic_one_le_ofReal_one
      D G hG (count_bound_real _ hB hβ.le hN) H hH η hη hη₁
    rw [Weighted.weightedMeasure_one] at h
    simpa only [Density.normalizedOverlapExponential_zero_log hc hβ] using h hsp

/-- The three families in the estimates for several dependent sides. -/
public theorem severalDependentSides : LebesgueFourParameterSuccessiveBounds ∧ LebesgueSuccessiveBoundsWithIndependentSide ∧ LebesgueMonomialBoundsAndGridVariants := by
  have h := _root_.Zygmund.DyadicFamilies.HalfOpen.MeasureComparison.coupledAndSeveralDependentSides.2
  exact ⟨h.1, h.2.1, h.2.2.2⟩

end Zygmund.HalfOpen
