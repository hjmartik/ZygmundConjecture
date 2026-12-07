module

public import Zygmund.Proofs.LacunaryLowerLabels
public import Zygmund.Proofs.ReverseCount
import Zygmund.Continuous.Slicing.WeightNorm
import Zygmund.Counting.SignedCounts.Intersection
import Zygmund.FixedFamily.Implications.FullGridStrong

/-! # The strong lower bound in the sharp endpoint for a lacunary ratio

The label count applies to the full standard dyadic scale family. Lebesgue
averages over its half-open rectangles and their interiors agree, and the
countable union of their boundaries is null.
-/

open MeasureTheory
open scoped BigOperators ENNReal

namespace Zygmund.Statements
open _root_.Zygmund.Specification
open _root_.Zygmund.Specification.LabelCounts

noncomputable section

private def standardHalfOpenGrid (n : ℕ) : HalfOpenGrid n :=
  let D := Zygmund.DyadicFamilies.EstimateImplications.standardHalfOpenGrid n
  ⟨D.cubes, D.side_length, D.pairwise_disjoint, D.covers, D.nested⟩

private def lacunaryDyadicScales : Set (Fin 3 → ℤ) :=
  {k | (fun i => (2 : ℝ) ^ k i) ∈ lacunarySides}

private theorem dyadicLacunaryFamily_eq :
    dyadicScaleRectangles (fun _ => standardHalfOpenGrid 1) lacunaryDyadicScales =
      standardDyadicRectangles (fun _ : Fin 3 => 1) ∩ lacunaryFamily := by
  classical
  ext R
  constructor
  · rintro ⟨k, hk, hR⟩
    refine ⟨fun i => ⟨k i, hR i⟩, ⟨fun i => (2 : ℝ) ^ k i, hk, fun i j => ?_⟩⟩
    exact (standardHalfOpenGrid 1).side_length _ _ (hR i) j
  · rintro ⟨hR, s, hs, hside⟩
    choose k hk using hR
    refine ⟨k, ?_, hk⟩
    change (fun i => (2 : ℝ) ^ k i) ∈ lacunarySides
    have heq : (fun i => (2 : ℝ) ^ k i) = s := by
      funext i
      exact ((standardHalfOpenGrid 1).side_length _ _ (hk i) 0).symm.trans (hside i 0)
    exact heq ▸ hs

private theorem dyadicLacunaryFamily_countable :
    (standardDyadicRectangles (fun _ : Fin 3 => 1) ∩ lacunaryFamily).Countable := by
  exact (Zygmund.DyadicFamilies.EstimateImplications.halfOpenGridRectangles_countable
    (fun _ : Fin 3 => Zygmund.DyadicFamilies.EstimateImplications.standardHalfOpenGrid 1)).mono Set.inter_subset_left

/-- Half-open dyadic averages agree with open averages on the same rectangles.
Outside the union of their boundaries the latter are available to the continuous
operator. -/
public theorem dyadicLacunaryMaximal_ae_le (f : Point (fun _ : Fin 3 => 1) → ℝ) :
    setAverageMaximal volume rectangleIco
        (standardDyadicRectangles (fun _ : Fin 3 => 1) ∩ lacunaryFamily) f ≤ᵐ[volume]
      setAverageMaximal volume openRectangle lacunaryFamily f := by
  let E := standardDyadicRectangles (fun _ : Fin 3 => 1) ∩ lacunaryFamily
  have hboundary (R : Rectangle (fun _ : Fin 3 => 1)) :
      rectangleIco R =ᵐ[volume] openRectangle R := by
    have hopen : Zygmund.DyadicFamilies.Continuous.openRectangle R =ᵐ[volume]
        Zygmund.RectangleGeometry.rectangle R := by
      rw [Zygmund.DyadicFamilies.Continuous.openRectangle_eq_interior]
      exact Zygmund.Endpoint.interior_rectangle_ae_eq_rectangle
        Measure.AbsolutelyContinuous.rfl R
    exact (Zygmund.Endpoint.rectangleIco_ae_eq_rectangle
      Measure.AbsolutelyContinuous.rfl R).trans hopen.symm
  have havg (R : Rectangle (fun _ : Fin 3 => 1)) :
      setAverage volume (rectangleIco R) (fun y => ENNReal.ofReal |f y|) =
        setAverage volume (openRectangle R) (fun y => ENNReal.ofReal |f y|) := by
    unfold setAverage
    rw [Measure.restrict_congr_set (hboundary R), measure_congr (hboundary R)]
  have hmem : ∀ᵐ x ∂volume, ∀ R ∈ E, x ∈ rectangleIco R ↔ x ∈ openRectangle R :=
    (ae_ball_iff dyadicLacunaryFamily_countable).2 fun R _ => hboundary R
  filter_upwards [hmem] with x hx
  refine iSup₂_le fun R hR => iSup_le fun hxR => ?_
  rw [havg R]
  exact le_iSup₂_of_le R hR.2 (le_iSup_of_le ((hx R hR).mp hxR) le_rfl)

/-- The norm comparison holds for every finite exponent greater than one. -/
public theorem dyadicLacunaryNorm_le (p : ℝ) :
    maximalOpNorm volume rectangleIco
        (standardDyadicRectangles (fun _ : Fin 3 => 1) ∩ lacunaryFamily) p ≤
      maximalOpNorm volume openRectangle lacunaryFamily p := by
  refine le_sInf fun B hB => sInf_le fun f hf => ?_
  have hmeas : Measurable (setAverageMaximal volume rectangleIco
      (standardDyadicRectangles (fun _ : Fin 3 => 1) ∩ lacunaryFamily) f) := by
    rw [← dyadicLacunaryFamily_eq]
    exact measurable_dyadicScaleMaximal _ _ _
  refine (eLpNorm_mono_eNorm_ae hmeas.aestronglyMeasurable ?_).trans (hB f hf)
  filter_upwards [dyadicLacunaryMaximal_ae_le f] with x hx
  simpa only [eNorm_eq_self] using hx

/-- The standard dyadic subfamily gives the quadratic strong lower bound for
the continuous maximal operator via the reverse estimate of the counting principle for geometric maximal operators. -/
public theorem lacunaryStrongLower :
    ∃ c > (0 : ℝ), StrongGrowthLowerBound volume openRectangle lacunaryFamily 2 c := by
  obtain ⟨c, hc, reverseBound⟩ := dyadicLabelReverseBound 3 3 (by decide)
  refine ⟨c, hc, ?_⟩
  intro p hp
  let q := p / (p - 1)
  have hq : 1 < q := (lt_div_iff₀ (sub_pos.mpr hp)).2 (by linarith)
  let T := ⌊q⌋₊
  have hT : 1 ≤ T := Nat.le_floor (by simpa only [Nat.cast_one] using hq.le)
  let E := standardDyadicRectangles (fun _ : Fin 3 => 1) ∩ lacunaryFamily
  obtain ⟨H, r, hr, hcard⟩ := lacunaryQuadraticLabelCount T hT
  have hcount : (T + 1) ^ 2 ≤ distinctCount E q :=
    hcard.trans (Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection.card_labelImage_le_pairwiseDistinctCount hr)
  have hqcount : q ^ 2 ≤ (distinctCount E q : ℝ) := by
    have hqT := (Nat.lt_floor_add_one q).le
    calc
      q ^ 2 ≤ ((T : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (by linarith) hqT _
      _ ≤ _ := by exact_mod_cast hcount
  have hqcount' : ENNReal.ofReal (q ^ 2) ≤ (distinctCount E q : ℝ≥0∞) := by
    simpa using ENNReal.ofReal_le_ofReal hqcount
  have hreverse := reverseBound (fun _ => 1) (by simp) (by simp)
    (fun _ => standardHalfOpenGrid 1) lacunaryDyadicScales p hp
  rw [dyadicLacunaryFamily_eq] at hreverse
  have hcq : 0 < c * q ^ 2 := by positivity
  apply (Zygmund.DyadicFamilies.HalfOpen.Continuous.WeightNorm.ofReal_le_maximalOpNorm_iff_normLowerBound
    (show 0 < c * q ^ (2 : ℝ) by rw [Real.rpow_ofNat]; exact hcq)).mp
  rw [Real.rpow_ofNat, ENNReal.ofReal_mul hc.le]
  exact ((mul_le_mul_right hqcount' _).trans hreverse).trans (dyadicLacunaryNorm_le p)

end

end Zygmund.Statements
