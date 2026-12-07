module

public import Zygmund.Counting.Exclusions.Classification
public import Zygmund.FixedFamily.Exhaustion.FixedFamily
public import Zygmund.DyadicFamilies.Estimates.GraphAndSoriaBounds
public import Zygmund.DyadicFamilies.Signed.Exponents
public import Zygmund.MaximalEstimates.Sharpness.SparseLower
public import Zygmund.MaximalEstimates.Sharpness.TableLower

/-! # Label-count estimates and volume-one lower bounds

The fixed-family estimate of the passage from sparse overlap to strong L^p applies to dyadic grid families.
The volume-one example supplies the endpoint lower bound in arbitrary positive block
dimensions used in the classification and the table of dyadic classes.
-/

open MeasureTheory Set
open scoped ENNReal
open Zygmund.RectangleGeometry Zygmund.Weighted
open Zygmund.Endpoint.Specification
open Zygmund.DyadicFamilies.FixedFamily

namespace Zygmund.DyadicFamilies.HalfOpen

/-- The passage from sparse overlap to strong L^p for a subfamily of a product dyadic grid. -/
public theorem fixedOverlapStrongAllExponents : FixedOverlapStrongAllExponents := by
  classical
  intro β K hβ
  obtain ⟨C, hC⟩ := Exhaustion.FixedFamily.overlapStrong_all_p_countable_or_isOpen hβ K
  refine ⟨C, ?_⟩
  intro m d μ D E hED hloc hhalo B hB hmom p hp
  let _ := hloc
  apply Exhaustion.StrongRange.strongBound_rectangle_iff_maximalBound.1
  apply hC m d μ rectangle E B hB
    (Or.inl ⟨(_root_.Zygmund.DyadicFamilies.FixedFamily.gridRectangles_countable D).mono hED,
      fun R _ => measurableSet_rectangle R⟩)
    (fun R _ => ((measure_mono (rectangle_subset_Icc R)).trans_lt
      isCompact_Icc.measure_lt_top).ne) _ _ p hp
  · intro U hU hfin
    change μ {x | (1 / 2 : ℝ≥0∞) ≤
      measureMaximal μ E ((shadow U).indicator fun _ => (1 : ℝ)) x} ≤
        ENNReal.ofReal K * μ (shadow U)
    simpa only [Set.Finite.coe_toFinset] using
      hhalo hfin.toFinset (by simpa using hU)
  · intro G hG hfin hs q hq
    change eLpNorm (overlap G) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (B * q ^ β) * μ (shadow G) ^ (1 / q)
    simpa only [Set.Finite.coe_toFinset] using
      hmom hfin.toFinset (by simpa using hG) (by rw [Set.Finite.coe_toFinset]; exact hs) q hq

/-- Endpoint, strong and exponential estimates from dyadic label counts (the counting principle). -/
public theorem labelCounts {m : ℕ} (d : Fin m → ℕ) : LabelCounts d :=
  labelCounts_of_fixedOverlapStrong fixedOverlapStrongAllExponents d

/-- The Lebesgue estimates from dyadic label counts (the counting principle). -/
public theorem lebesgueCountGrowthMaximalEstimates {m : ℕ} (d : Fin m → ℕ) : LebesgueCountGrowthMaximalEstimates d :=
  lebesgueCountGrowthMaximalEstimates_of_fixedOverlapStrong fixedOverlapStrongAllExponents d

/-- Maximal and overlap estimates for dyadic Soria families (the bounds for families with two distinguished coordinates). -/
public theorem dyadicSoriaAllExponents : DyadicSoriaAllExponents :=
  dyadicSoriaAllExponents_of_fixedOverlapStrong fixedOverlapStrongAllExponents

/-- The dyadic Soria bounds for graph families on their domains. -/
public theorem dyadicSoriaRestrictedGraphsAllExponents : DyadicSoriaRestrictedGraphsAllExponents :=
  dyadicSoriaRestrictedGraphsAllExponents_of_fixedOverlapStrong fixedOverlapStrongAllExponents

/-- Sharp endpoint and strong powers for the two coordinate containment classes. -/
public theorem coordinateCounts : Classification.CoordinateCounts :=
  Classification.coordinateCounts_of_endpointLowerBlocks
    Signed.Exponents.incomparableEndpointLowerBlocks

/-- The three restrictions on strict coordinate containments. -/
public theorem restrictionExamples : Classification.RestrictionExamples :=
  Classification.restrictionExamples_of_endpointLowerBlocks
    Signed.Exponents.incomparableEndpointLowerBlocks

/-- The table lower bounds in arbitrary positive block dimensions. -/
public theorem dyadicClassesSharpnessBlocks : _root_.Zygmund.DyadicFamilies.DyadicClassesSharpnessBlocks :=
  Witnesses.dyadicClassesSharpnessBlocks_of_incomparableEndpointLowerBlocks
    Signed.Exponents.incomparableEndpointLowerBlocks

private theorem measureSparse_of_setSparse_rectangleIco {m : ℕ} {d : Fin m → ℕ}
    {E : Set (Rectangle d)} {η : ℝ} (h : SetSparse volume rectangleIco η E) :
    Weighted.MeasureSparse volume η E := by
  obtain ⟨W, hW, hdisj⟩ := h
  refine ⟨fun R => W R ∩ rectangle R, fun R hR => ?_,
    fun R hR J hJ hRJ => (hdisj hR hJ hRJ).mono Set.inter_subset_left Set.inter_subset_left⟩
  obtain ⟨hm, hsub, hv⟩ := hW R hR
  have hae : (W R ∩ rectangle R : Set (Point d)) =ᵐ[volume] W R := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [_root_.Zygmund.DyadicFamilies.EstimateImplications.ae_mem_rectangleIco_iff (Set.countable_singleton R)] with x hx
    exact ⟨fun h => h.1, fun h => ⟨h, (hx R rfl).1 (hsub h)⟩⟩
  refine ⟨hm.congr hae.symm, Set.inter_subset_right, ?_⟩
  rw [measure_congr hae, ← Endpoint.measure_rectangleIco Measure.AbsolutelyContinuous.rfl R]
  exact hv

/-- Rey's two-parameter exponential lower bound in the standard dyadic grid. -/
public theorem reyTwoParameterExponentialLowerStd : ReyTwoParameterExponentialLowerStd := by
  intro d hd γ hγ0 hγ1
  rintro ⟨c, C, hc, h⟩
  have hpow : 1 < 1 / γ := by
    rw [lt_one_div (by norm_num) hγ0, div_one]
    exact hγ1
  refine (not_le.2 hpow) (Witnesses.reySimplexSharpness d hd (1 / γ) c C (by positivity) hc ?_)
  intro G hG hinc hsp
  have hgrid : (G : Set (Rectangle d)) ⊆ gridRectangles (standardGrid d) := by
    intro R hR i
    exact hG R hR i
  have hest := h _ hgrid hinc _ le_rfl (measureSparse_of_setSparse_rectangleIco hsp)
  have hshadow := _root_.Zygmund.DyadicFamilies.EstimateImplications.setShadow_rectangleIco_ae_eq G.countable_toSet
  rw [measure_congr hshadow, setLIntegral_congr hshadow]
  refine (lintegral_congr_ae (ae_restrict_of_ae ?_)).le.trans hest
  filter_upwards [_root_.Zygmund.DyadicFamilies.EstimateImplications.ae_mem_rectangleIco_iff G.countable_toSet] with x hx
  have hOverlap : setOverlap rectangleIco (G : Set (Rectangle d)) x = overlap (G : Set (Rectangle d)) x := by
    unfold setOverlap overlap
    apply tsum_congr
    intro R
    by_cases hR : x ∈ rectangle R.1
    · rw [Set.indicator_of_mem ((hx R.1 R.2).2 hR), Set.indicator_of_mem hR]
    · rw [Set.indicator_of_notMem (mt (hx R.1 R.2).1 hR), Set.indicator_of_notMem hR]
  rw [hOverlap]

/-- Sharpness of the dyadic table, including the lower endpoint bound for the Soria row. -/
public theorem dyadicClassesSharpness : DyadicClassesSharpness :=
  dyadicClassesSharpness_of_rey reyTwoParameterExponentialLowerStd

/-- Sharpness in Rey’s conjecture on incomparable families in the standard grid. -/
public theorem lebesgueWeaklyIncomparableOptimalPowers : LebesgueWeaklyIncomparableOptimalPowers := by
  intro m d hm hd
  obtain ⟨_, hstrong, hsparse⟩ := (dyadicClassesSharpness.1 m d hm hd).2.1
  constructor
  · intro β C hβ h
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    apply hstrong (max β 0) (le_max_right _ _) (max_lt hβ (by linarith))
    refine ⟨max C 0, fun G hG hinc p hp => ?_⟩
    apply Exhaustion.StrongRange.strongBound_rectangle_iff_maximalBound.1
    have hpower : 1 ≤ p / (p - 1) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    apply Exhaustion.StrongRange.strongBound_const_mono _ (h G hG hinc p hp)
    calc
      C * (p / (p - 1)) ^ β ≤ max C 0 * (p / (p - 1)) ^ β :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
      _ ≤ max C 0 * (p / (p - 1)) ^ max β 0 :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hpower (le_max_left _ _))
          (le_max_right _ _)
  · intro γ c C hγ0 hγ hc h
    apply hsparse γ hγ0 hγ
    exact ⟨c, C, hc, fun E hE hinc G hGE hsp =>
      h G (hGE.trans hE) (fun R hR J hJ => hinc R (hGE hR) J (hGE hJ)) hsp⟩

/-- The continuous Zygmund estimate for separately monotone maps. -/
public theorem lebesgueSeparateMonotonicityBounds : LebesgueSeparateMonotonicityBounds := by
  apply lebesgueSeparateMonotonicityBounds_of_antitone
  intro n hn d hd s A hs
  obtain ⟨C, _, hC⟩ := Signed.Exponents.weightedContinuousEndpoint_all d (by omega) hd s hs A
  refine ⟨C, fun phi _ w hw hA => ?_⟩
  exact (_root_.Zygmund.DyadicFamilies.Continuous.endpointBound_iff_endpointEstimate _ _ _ _ _).1 (hC phi w hw hA)

end Zygmund.DyadicFamilies.HalfOpen
