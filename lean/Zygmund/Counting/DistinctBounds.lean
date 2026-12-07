module

public import Zygmund.Counting.Comparable.LocalSparse
public import Zygmund.Counting.Moments.Rectangles
import Zygmund.Counting.Moments.Series
import Zygmund.Counting.Counts.Rescaling
import Zygmund.DyadicFamilies.Estimates.Tail
import Zygmund.Weights.MeasureTransfer
import Zygmund.Endpoint.BoundaryConvention
import Zygmund.FixedFamily.Weighted.SingleMoment
import Zygmund.Continuous.GridTransport
import Zygmund.FixedFamily.Exhaustion.StrongRange
import Zygmund.DyadicFamilies.Estimates.Selection
import Zygmund.ChangeOfMeasure.MeasureBoundary
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

open MeasureTheory Set
open scoped Classical ENNReal

namespace Zygmund.HalfOpen.Density

open Zygmund.RectangleGeometry Zygmund.Weighted
open Zygmund.DyadicFamilies (HalfOpenGrid halfOpenGridRectangles)
open Zygmund.DyadicFamilies.FixedFamily Zygmund.DyadicFamilies.LabelCounting
open Zygmund.DyadicFamilies.HalfOpen (tsum_subtype_le_of_finset
  isLocallyFiniteMeasure_weightedMeasure measure_halo_le_of_maximalBound_two)
open Zygmund.DyadicFamilies.HalfOpen.Exhaustion.StrongRange (strongBound_const_mono)
open Zygmund.DyadicFamilies.HalfOpen.MeasureComparison
open Zygmund.HalfOpen.FixedFamily
open Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection

variable {m : ℕ} {d : Fin (m + 1) → ℕ}

/-- A singleton family contributes one label even at zero budget. -/
private theorem one_le_distinctCount_of_nonempty {𝓔 : Set (Rectangle d)}
    (h𝓔 : 𝓔.Nonempty) (T : ℕ) : 1 ≤ pairwiseDistinctCount 𝓔 T := by
  obtain ⟨I, hI⟩ := h𝓔
  let F : Finset (Rectangle d) := {I}
  let r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1) := fun _ _ => 0
  have hadm : AdmissiblePairwiseLabels 𝓔 T F r := by
    refine ⟨?_, ?_, fun _ _ _ _ _ _ => le_rfl⟩
    · simpa [F] using hI
    · intro J hJ L hL
      rw [Finset.mem_singleton.mp hJ, Finset.mem_singleton.mp hL]
      unfold _root_.Zygmund.DyadicFamilies.RectanglesIntersect
      rw [inter_self]
      apply nonempty_of_measure_ne_zero (μ := volume)
      rw [Endpoint.measure_rectangleIco Measure.AbsolutelyContinuous.rfl]
      exact volume_rectangle_ne_zero I
  simpa [labelImage, F] using card_labelImage_le_pairwiseDistinctCount hadm

/-- The local sparse estimate and the real-budget rescaling of the distinct
count give all overlap moments of a half-sparse family. -/
public theorem halfSparseDistinctMoments (d : Fin (m + 1) → ℕ) (hm : 2 ≤ m + 1)
    (hd : ∀ i, 0 < d i) {s A : ℝ} (hs : 1 < s) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (w : Point d → ℝ), IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (𝓔 : Set (Rectangle d)), 𝓔 ⊆ halfOpenGridRectangles D →
      ∀ G ⊆ 𝓔, G.Nonempty →
        SetSparse (weightedMeasure w) rectangleIco (1 / 2) G →
        ∀ q : ℝ, 1 ≤ q →
          let μ := weightedMeasure w
          eLpNorm (setOverlap rectangleIco G) (ENNReal.ofReal q) μ ≤
            ENNReal.ofReal (B * (pairwiseDistinctCount 𝓔 ⌊q⌋₊ : ℝ)) *
              μ (setShadow rectangleIco G) ^ (1 / q) := by
  obtain ⟨C, _, n, hn, hlocal⟩ := localSparse d hd (A := A) hs
  let c := max C 1
  have hc : 1 ≤ c := le_max_right _ _
  let b : ℝ := 4 * n
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : 1 ≤ b := by dsimp [b]; linarith
  obtain ⟨R, hR, hscale⟩ := labelCountRescaling (m + 1) hm
  obtain ⟨S, hS, hseries⟩ := momentSeries_le_of_count_rescaling (m + 1) hc hR.le
  let B := 8 * max S 1 * b
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  intro w hw hchar D 𝓔 h𝓔 G hG hGne hsp q hq μ
  let D' := fun i => (D i).toCubeGrid
  have h𝓔' : 𝓔 ⊆ gridRectangles D' := h𝓔
  have hGct : G.Countable := (Weighted.gridRectangles_countable D').mono (hG.trans h𝓔')
  let N : ℝ → ℝ := fun t => pairwiseDistinctCount 𝓔 ⌊t⌋₊
  have hN : ∀ t : ℝ, 0 ≤ N t := fun _ => Nat.cast_nonneg _
  have hN1 : ∀ t : ℝ, 1 ≤ N t := fun t => by
    dsimp [N]
    exact_mod_cast one_le_distinctCount_of_nonempty (hGne.mono hG) ⌊t⌋₊
  let a : ℝ → ℝ := fun K => b * N (c * (K + 1))
  have ha1 : ∀ K : ℝ, 0 ≤ K → 1 ≤ a K := fun K _ =>
    one_le_mul_of_one_le_of_one_le hb (hN1 _)
  have ham : MonotoneOn a (Set.Ici 0) := by
    intro K _ L _ hKL
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hb)
    dsimp [N]
    exact_mod_cast pairwiseDistinctCount_budget_mono 𝓔
      (Nat.floor_mono (mul_le_mul_of_nonneg_left (add_le_add hKL le_rfl) (zero_le_one.trans hc)))
  -- Every finite subset of the density subfamily is sparse and lies in the
  -- same density subfamily of itself, so the local sum bounds the full sum.
  have haloc : ∀ (E : Set (Point d)), NullMeasurableSet E μ → μ E < ⊤ →
      ∀ K : ℝ, 0 ≤ K →
      ∑' I : {I : Rectangle d // I ∈ G ∧
        ENNReal.ofReal ((2 : ℝ) ^ (-K)) * μ (rectangleIco I) ≤ μ (E ∩ rectangleIco I)},
        μ (E ∩ rectangleIco I.1) ≤ ENNReal.ofReal (a K) * μ E := by
    intro E hE _ K hK
    refine tsum_subtype_le_of_finset
      {I | I ∈ G ∧ ENNReal.ofReal ((2 : ℝ) ^ (-K)) * μ (rectangleIco I) ≤ μ (E ∩ rectangleIco I)}
      (fun I => μ (E ∩ rectangleIco I)) ?_
    intro F hF
    have hFG : (F : Set (Rectangle d)) ⊆ G := fun I hI => (hF hI).1
    have hEq : endpointDensityFamily μ rectangleIco E K F = F :=
      Finset.filter_eq_self.2 fun I hI => (hF hI).2
    have hspF : SetSparse μ rectangleIco (1 / 2) (F : Set (Rectangle d)) := by
      obtain ⟨P, hP, hdisj⟩ := hsp
      exact ⟨P, fun I hI => hP I (hFG hI), hdisj.mono hFG⟩
    have h := hlocal w hw hchar D 𝓔 h𝓔 F (hFG.trans hG) hspF E
      (hE.mono_ac (volume_absolutelyContinuous_weightedMeasure hw)) K hK
    dsimp only at h
    rw [hEq] at h
    refine h.trans (mul_le_mul' ?_ le_rfl)
    rw [show a K = 4 * (n : ℝ) * N (c * (K + 1)) from rfl,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
    apply mul_le_mul' le_rfl
    dsimp [N]
    rw [ENNReal.ofReal_natCast]
    exact_mod_cast pairwiseDistinctCount_budget_mono 𝓔
      (Nat.floor_mono (mul_le_mul_of_nonneg_right (le_max_left C 1) (by linarith)))
  have hgeo := hseries N (fun t _ => hN t)
    (fun t u ht htu => (hscale d hd D' 𝓔 h𝓔' t u ht htu).1) b (zero_le_one.trans hb) q hq
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have htwo : ENNReal.ofReal (1 / 2 : ℝ) ^ (-(1 / q)) ≤ 2 := by
    rw [one_div (2 : ℝ), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat,
      ENNReal.inv_rpow, ENNReal.rpow_neg, inv_inv]
    calc (2 : ℝ≥0∞) ^ (1 / q) ≤ (2 : ℝ≥0∞) ^ (1 : ℝ) :=
          ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) ((div_le_one hq0).2 hq)
      _ = 2 := ENNReal.rpow_one _
  have hmom := localOverlapMoment_rectangles μ G hGct (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) hsp ha1 ham haloc hq
  refine hmom.trans ?_
  calc
    _ ≤ 4 * 2 * μ (setShadow rectangleIco G) ^ (1 / q) *
        ENNReal.ofReal (max S 1 * b * N q) := by
          refine mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl htwo) le_rfl) (hgeo.trans ?_)
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hb)) (hN q))
    _ = ENNReal.ofReal (B * N q) * μ (setShadow rectangleIco G) ^ (1 / q) := by
      have h8 : (4 : ℝ≥0∞) * 2 = ENNReal.ofReal 8 := by norm_num
      rw [h8, show B * N q = 8 * (max S 1 * b * N q) by dsimp [B]; ring,
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
      ac_rfl

/-- The half-sparse moment at twice the conjugate exponent implies the exact
distinct-count strong estimate, with one constant for all exponents. -/
public theorem strongDistinctBound (d : Fin (m + 1) → ℕ) (hm : 2 ≤ m + 1)
    (hd : ∀ i, 0 < d i) {s A : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (w : Point d → ℝ), IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (𝓔 : Set (Rectangle d)), 𝓔 ⊆ halfOpenGridRectangles D →
      ∀ p : ℝ, 1 < p → StrongBound (weightedMeasure w) rectangleIco 𝓔 p
        (C * (pairwiseDistinctCount 𝓔 ⌊p / (p - 1)⌋₊ : ℝ)) := by
  obtain ⟨B, hB, hmom⟩ := halfSparseDistinctMoments d hm hd (A := A) hs
  obtain ⟨L, hL⟩ := densityMeasureFullGridL2Bound d hm hd s hs A
  obtain ⟨R, hR, hscale⟩ := labelCountRescaling (m + 1) hm
  let L' := max L 1
  let K : ℝ := 4 * L' ^ 2
  have hK : 1 ≤ K := by
    have hL' : 1 ≤ L' := le_max_right _ _
    dsimp [K]
    nlinarith
  let C₀ : ℝ := 4 * K * B * (R * 2 ^ (m + 1))
  refine ⟨max C₀ 1, le_max_right _ _, ?_⟩
  intro w hw hchar D 𝓔 h𝓔 p hp
  rcases 𝓔.eq_empty_or_nonempty with rfl | hne
  · intro f _
    have hzero : Endpoint.Specification.setAverageMaximal (weightedMeasure w) rectangleIco ∅ f = 0 := by
      funext x
      simp [Endpoint.Specification.setAverageMaximal]
    rw [hzero, eLpNorm_zero]
    exact zero_le
  let μ := weightedMeasure w
  let D' := fun i => (D i).toCubeGrid
  have h𝓔' : 𝓔 ⊆ gridRectangles D' := h𝓔
  have hct := (Weighted.gridRectangles_countable D').mono h𝓔'
  let _ : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_weightedMeasure hw
  have hμ : μ ≪ volume := weightedMeasure_absolutelyContinuous w
  have hfin : ∀ I ∈ 𝓔, MeasurableSet (rectangleIco I) ∧ μ (rectangleIco I) ≠ ⊤ := by
    intro I _
    refine ⟨measurableSet_rectangleIco I, ?_⟩
    rw [Endpoint.measure_rectangleIco hμ]
    exact weightedMeasure_rectangle_ne_top hw.2 I
  have h2 : MaximalBound μ 𝓔 2 L' :=
    maximalBound_const_mono (le_max_left _ _)
      (MaximalBound.mono h𝓔' hct (hL w hw hchar D'))
  -- The weighted full-grid L² estimate gives the finite-union halo.
  have hhalo : HaloEstimate μ rectangleIco 𝓔 K := by
    intro U _ hU
    let S := setShadow rectangleIco U
    have hS : MeasurableSet S :=
      measurableSet_setShadow hU.countable fun I _ => measurableSet_rectangleIco I
    let f : Point d → ℝ := S.indicator fun _ => 1
    have hae : {x | (1 / 2 : ℝ≥0∞) ≤ Endpoint.Specification.setAverageMaximal μ rectangleIco 𝓔 f x}
        =ᵐ[μ] {x | (1 / 2 : ℝ≥0∞) ≤ measureMaximal μ 𝓔 f x} := by
      rw [Filter.eventuallyEqSet_iff]
      filter_upwards [_root_.Zygmund.DyadicFamilies.Continuous.setAverageMaximal_rectangleIco_ae_eq_measureMaximal hμ hct f]
        with x hx
      simp only [hx]
    change μ {x | (1 / 2 : ℝ≥0∞) ≤ Endpoint.Specification.setAverageMaximal μ rectangleIco 𝓔 f x}
      ≤ ENNReal.ofReal K * μ S
    rw [measure_congr hae]
    exact measure_halo_le_of_maximalBound_two
      (zero_le_one.trans (le_max_right L 1)) h2 hS
  let q : ℝ := p / (p - 1)
  have hq : 1 < q := one_lt_div_sub_one hp
  let N : ℝ → ℝ := fun t => pairwiseDistinctCount 𝓔 ⌊t⌋₊
  have hN : ∀ t, 0 ≤ N t := fun _ => Nat.cast_nonneg _
  have hN1 : ∀ t, 1 ≤ N t := fun t => by
    dsimp [N]
    exact_mod_cast one_le_distinctCount_of_nonempty hne ⌊t⌋₊
  let M := B * N (2 * q)
  have hM : 0 < M := mul_pos hB (zero_lt_one.trans_le (hN1 _))
  have hsingle := singleMomentStrong μ rectangleIco 𝓔 (Or.inl hct) hfin p hp K M
    (zero_le_one.trans hK) hM hhalo
  have hstrong : StrongBound μ rectangleIco 𝓔 p (4 * K ^ (1 / p) * M) := by
    apply hsingle
    intro G hGE hGfin hsp
    rcases G.eq_empty_or_nonempty with rfl | hG
    · have he : setOverlap (d := d) rectangleIco ∅ = 0 := by
        funext x
        simp [setOverlap]
      rw [he, eLpNorm_zero]
      exact zero_le
    exact hmom w hw hchar D 𝓔 h𝓔 G hGE hG hsp (2 * q) (by linarith)
  have hquot : (1 + 2 * q) / (1 + q) ≤ 2 := by
    apply (div_le_iff₀ (by linarith)).2
    linarith
  have hrescale : N (2 * q) ≤ (R * 2 ^ (m + 1)) * N q :=
    ((hscale d hd D' 𝓔 h𝓔' q (2 * q) (by linarith) (by linarith)).1).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hquot _) hR.le) (hN q))
  have hKp : K ^ (1 / p) ≤ K := by
    calc K ^ (1 / p) ≤ K ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hK ((div_le_one (by linarith)).2 hp.le)
      _ = K := Real.rpow_one K
  refine strongBound_const_mono ?_ hstrong
  calc
    4 * K ^ (1 / p) * M ≤ (4 * K) * (B * ((R * 2 ^ (m + 1)) * N q)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hKp (by norm_num))
        (mul_le_mul_of_nonneg_left hrescale hB.le) hM.le (by positivity)
    _ = C₀ * N q := by dsimp [C₀]; ring
    _ ≤ max C₀ 1 * N q := mul_le_mul_of_nonneg_right (le_max_left _ _) (hN q)

/-- The distinct-count strong estimate gives overlap moments for every positive
sparsity parameter, including the first moment. -/
public theorem sparseDistinctMoments (d : Fin (m + 1) → ℕ) (hm : 2 ≤ m + 1)
    (hd : ∀ i, 0 < d i) {s A : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (w : Point d → ℝ), IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (𝓔 : Set (Rectangle d)), 𝓔 ⊆ halfOpenGridRectangles D →
      ∀ G ⊆ 𝓔, ∀ η : ℝ, 0 < η → η ≤ 1 →
        SetSparse (weightedMeasure w) rectangleIco η G →
        ∀ q : ℝ, 1 ≤ q →
          let μ := weightedMeasure w
          eLpNorm (fun x => ENNReal.ofReal η * setOverlap rectangleIco G x) (ENNReal.ofReal q) μ ≤
            ENNReal.ofReal (C * (pairwiseDistinctCount 𝓔 ⌊q⌋₊ : ℝ)) *
              μ (setShadow rectangleIco G) ^ (1 / q) := by
  obtain ⟨C, hC, hstrong⟩ := strongDistinctBound d hm hd (A := A) hs
  refine ⟨C, hC, ?_⟩
  intro w hw hchar D 𝓔 h𝓔 G hGE η hη _ hsp q hq μ
  rcases G.eq_empty_or_nonempty with rfl | hne
  · have hzero : setOverlap (d := d) rectangleIco ∅ = 0 := by
      funext x
      simp [setOverlap]
    simp only [hzero, Pi.zero_apply, mul_zero]
    change eLpNorm (0 : Point d → ℝ≥0∞) (ENNReal.ofReal q) μ ≤ _
    rw [eLpNorm_zero]
    exact zero_le
  let D' := fun i => (D i).toCubeGrid
  have h𝓔' : 𝓔 ⊆ gridRectangles D' := h𝓔
  have hct := (Weighted.gridRectangles_countable D').mono h𝓔'
  have hGct := hct.mono hGE
  have hμ : μ ≪ volume := weightedMeasure_absolutelyContinuous w
  have hsp' := measureSparse_of_setSparse_rectangleIco hμ hsp
  have hae := setOverlap_rectangleIco_ae_eq hμ hGct
  rw [eLpNorm_congr_ae (hae.mono fun x hx => congrArg (ENNReal.ofReal η * ·) hx),
    measure_congr (setShadow_rectangleIco_ae_eq hμ hGct),
    eLpNorm_const_mul_ennreal (measurable_overlap hGct).aestronglyMeasurable]
  have hcancel : ENNReal.ofReal η * ENNReal.ofReal η⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hη.le, mul_inv_cancel₀ hη.ne', ENNReal.ofReal_one]
  have hN : (1 : ℝ) ≤ (pairwiseDistinctCount 𝓔 ⌊q⌋₊ : ℝ) := by
    exact_mod_cast one_le_distinctCount_of_nonempty (hne.mono hGE) ⌊q⌋₊
  let M := C * (pairwiseDistinctCount 𝓔 ⌊q⌋₊ : ℝ)
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le hC hN
  rcases hq.eq_or_lt with rfl | hq'
  · -- The sum of the disjoint witness masses is at most the shadow mass.
    rw [ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_eNorm (measurable_overlap hGct).aestronglyMeasurable]
    simp only [eNorm_eq_self, div_one, ENNReal.rpow_one]
    refine (mul_le_mul' le_rfl (lintegral_overlap_le hGct hη hsp')).trans ?_
    rw [← mul_assoc, hcancel, one_mul]
    have hof : (1 : ℝ≥0∞) ≤ ENNReal.ofReal M := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hM
    simpa only [one_mul] using mul_le_mul' hof (le_rfl : μ (shadow G) ≤ μ (shadow G))
  have hq0 : 0 < q := by linarith
  have hqinv : 0 < 1 / q := one_div_pos.2 hq0
  rcases eq_or_ne (μ (shadow G)) ⊤ with htop | htop
  · rw [htop, ENNReal.top_rpow_of_pos hqinv,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (zero_lt_one.trans_le hM)).ne']
    exact le_top
  rcases eq_or_ne (μ (shadow G)) 0 with h0 | h0
  · have hnone : overlap G =ᵐ[μ] 0 :=
      ae_iff.2 (measure_mono_null (setOf_overlap_ne_zero_subset G) h0)
    rw [eLpNorm_congr_ae hnone, eLpNorm_zero, mul_zero]
    exact zero_le
  let p := q / (q - 1)
  have hp : 1 < p := one_lt_div_sub_one hq'
  have hp' : p / (p - 1) = q := by
    dsimp [p]
    field_simp
    ring
  have hmax : MaximalBound μ 𝓔 p M := by
    intro f hf
    have h := hstrong w hw hchar D 𝓔 h𝓔 p hp f hf
    rw [hp', eLpNorm_congr_ae
      (_root_.Zygmund.DyadicFamilies.Continuous.setAverageMaximal_rectangleIco_ae_eq_measureMaximal hμ hct f)] at h
    exact h
  have hdual := eLpNorm_overlap_le_of_maximalBound_conj hGct (zero_lt_one.trans_le hM) hη hsp'
    hq' (MaximalBound.mono hGE hGct hmax) h0 htop
  refine (mul_le_mul' le_rfl hdual).trans (le_of_eq ?_)
  rw [← mul_assoc, ← mul_assoc, hcancel, one_mul, mul_comm]

end Zygmund.HalfOpen.Density
