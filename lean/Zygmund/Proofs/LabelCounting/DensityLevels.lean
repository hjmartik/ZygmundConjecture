module

import Zygmund.Proofs.GridConversions
public import Zygmund.Specification.CountingReduction
import Zygmund.Proofs.LabelCounting.StoppingLabels
public import Zygmund.Counting.ModularEndpoint
import Zygmund.Counting.Moments.Rectangles
import Zygmund.Counting.RetainedPieces
import Zygmund.Measures.Weighted

/-! # The density level decomposition and the retained overlap integral -/

namespace Zygmund.Proofs.Supporting
open _root_.Zygmund.Specification
open MeasureTheory
open scoped ENNReal Classical BigOperators

/-- For a finite family, the sum over the density subfamily is the filtered finite sum. -/
public theorem densityMassSum_finset {m : ℕ} {d : Fin m → ℕ} (μ : Measure (Point d))
    (G : Finset (Rectangle d)) (F : Set (Point d)) (K : ℝ) :
    densityMassSum μ (G : Set (Rectangle d)) F K =
      ∑ I ∈ Zygmund.HalfOpen.endpointDensityFamily μ rectangleIco F K G,
        μ (F ∩ rectangleIco I) := by
  let H := Zygmund.HalfOpen.endpointDensityFamily μ rectangleIco F K G
  have hmem (I : Rectangle d) : I ∈ densitySubfamily μ (G : Set (Rectangle d)) F K ↔ I ∈ H :=
    Iff.symm (Finset.mem_filter (s := G) (a := I))
  let e : densitySubfamily μ (G : Set (Rectangle d)) F K ≃ H :=
    Equiv.subtypeEquivRight hmem
  unfold densityMassSum
  calc
    _ = ∑' I : H, μ (F ∩ rectangleIco I.val) :=
      e.tsum_eq (fun I : H => μ (F ∩ rectangleIco I.val))
    _ = _ := by
      rw [tsum_fintype]
      exact Finset.sum_attach H (fun I => μ (F ∩ rectangleIco I))

/-- Integrate the pointwise bound for the count of retained pieces. -/
public theorem retainedPiecesIntegral : RetainedPiecesIntegral := by
  intro m d μ _ H F Y B hB hY hcount
  rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ)), ENNReal.ofReal_ofNat]
  apply Zygmund.HalfOpen.sum_inter_measure_le_of_nullMeasurable_retained
    μ H rectangleIco Y F (fun R hR => (hY R hR).1)
    (fun R hR => (hY R hR).2.1.trans Set.inter_subset_left) ?_ _
    (ae_restrict_of_ae hcount)
  intro R hR
  have h := mul_le_mul' (le_refl (4 : ℝ≥0∞)) (hY R hR).2.2
  have h4 : (4 : ℝ≥0∞) * (1 / 4) = 1 := by
    rw [← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4),
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [← mul_assoc, h4, one_mul] at h
  exact h

/-- At level `j` the density cutoff is `2^{-(2j+3)}`. The discarded
terms cost at most one quarter of the sum of rectangle masses. -/
public theorem countingLevelDecomposition : CountingLevelDecomposition := by
  intro m d μ _ G f hf _ havg
  let S := setShadow rectangleIco (G : Set (Rectangle d))
  let F (j : ℕ) := S ∩ {x | (2 : ℝ) ^ ((j : ℤ) - 1) ≤ f x ∧ f x < (2 : ℝ) ^ j}
  let f' := hf.mk f
  have hm : Measurable f' := hf.measurable_mk
  have hS : MeasurableSet S :=
    Zygmund.DyadicFamilies.FixedFamily.measurableSet_setShadow G.finite_toSet.countable
      (fun R _ => Zygmund.DyadicFamilies.FixedFamily.measurableSet_rectangleIco R)
  have hsub (R : Rectangle d) (hR : R ∈ G) : rectangleIco R ⊆ S :=
    fun x hx => Set.mem_iUnion.mpr ⟨⟨R, hR⟩, hx⟩
  have hfin (R : Rectangle d) (_ : R ∈ G) : μ (rectangleIco R) ≠ ⊤ :=
    measure_ne_top_of_subset (Zygmund.DyadicFamilies.FixedFamily.rectangleIco_subset_Icc R)
      isCompact_Icc.measure_lt_top.ne
  have htest (R : Rectangle d) (hR : R ∈ G) :
      μ (rectangleIco R) ≤ ∫⁻ x in rectangleIco R, ENNReal.ofReal (f' x) ∂μ := by
    have h := havg R hR
    change 1 < (∫⁻ x in rectangleIco R, ENNReal.ofReal (f x) ∂μ) / μ (rectangleIco R) at h
    have heq : (∫⁻ x in rectangleIco R, ENNReal.ofReal (f x) ∂μ) =
        ∫⁻ x in rectangleIco R, ENNReal.ofReal (f' x) ∂μ :=
      lintegral_congr_ae (ae_restrict_of_ae (hf.ae_eq_mk.fun_comp ENNReal.ofReal))
    rw [heq] at h
    by_cases hzero : μ (rectangleIco R) = 0
    · rw [hzero]
      exact zero_le
    · simpa only [one_mul] using
        (ENNReal.le_div_iff_mul_le (Or.inl hzero) (Or.inl (hfin R hR))).mp h.le
  have hbound := Zygmund.HalfOpen.endpoint_testing_sum G rectangleIco S hS hm hsub hfin htest
  change (∑ R ∈ G, μ (rectangleIco R)) ≤
    4 * ∑' j : ℕ, (2 : ℝ≥0∞) ^ j * densityMassSum μ (G : Set (Rectangle d)) (F j) (2 * j + 3)
  apply hbound.trans_eq
  congr 1
  apply tsum_congr
  intro j
  have hlevel : Zygmund.HalfOpen.endpointLayer S f' j =ᵐ[μ] F j := by
    filter_upwards [hf.ae_eq_mk] with x hx
    have hpow : (2 : ℝ) ^ ((j : ℤ) - 1) = (2 : ℝ) ^ ((j : ℝ) - 1) := by
      rw [← Real.rpow_intCast]
      norm_cast
    simp only [Zygmund.HalfOpen.endpointLayer, F, Set.mem_inter_iff, Set.mem_ofPred_eq,
      hpow, hx, f']
  have hmass (I : Rectangle d) :
      μ (Zygmund.HalfOpen.endpointLayer S f' j ∩ rectangleIco I) =
        μ (F j ∩ rectangleIco I) :=
    measure_congr (ae_eq_set_inter hlevel (ae_of_all _ fun _ => Iff.rfl))
  rw [densityMassSum_finset]
  congr 1
  simp only [Zygmund.HalfOpen.endpointDensityFamily, hmass]

/-- Summing the local density bounds at the moment-dependent levels gives the
overlap moments. -/
public theorem localOverlapToMoments : LocalOverlapToMoments := by
  intro m N _
  refine ⟨4, by norm_num, ?_⟩
  intro d _ _ D μ _ G hG η hη hη1 hsp A hAm hA hlocal q hq
  have hGc : G.Countable :=
    (Zygmund.Weighted.gridRectangles_countable (fun i => (D i).toProofGrid.toCubeGrid)).mono hG
  have h := Zygmund.HalfOpen.localOverlapMoment_rectangles μ G hGc hη hη1 hsp hA
    (hAm.monotoneOn _) (fun F hF hFfin K hK => hlocal K hK F hF hFfin) hq
  refine h.trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_rpow_of_pos hη]
  congr 1
  unfold Zygmund.HalfOpen.momentSeries
  apply tsum_congr
  intro j
  rw [show (j : ℝ) + 1 = ((j + 1 : ℕ) : ℝ) by norm_cast,
    ENNReal.ofReal_mul (by positivity), Real.rpow_neg (by norm_num), Real.rpow_natCast,
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat, ENNReal.inv_pow]

end Zygmund.Proofs.Supporting
