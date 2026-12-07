module

import Zygmund.Proofs.GridConversions
public import Zygmund.Specification.DensityFibres
import all Zygmund.Proofs.LabelCounting.StoppingLabels
import all Zygmund.Counting.Shadow.HalfOpen
import Zygmund.Counting.Comparable.Domination
import Zygmund.Counting.Comparable.CompetitorIntersections
import all Zygmund.Counting.Fibre.Rectangles
import Zygmund.Counting.Fibre.DensitySupply
import Zygmund.DyadicFamilies.SignedEstimates.VolumeOne
import Zygmund.Counting.FiniteFamilies.Density
import Zygmund.Weights.Specification.AverageAndSparsityIdentities
import Zygmund.Weights.MeasureTransfer

/-! # Fibre densities on a rectangular shadow -/

namespace Zygmund.Proofs.Supporting
open _root_.Zygmund.Specification
open MeasureTheory Set
open Density
open scoped ENNReal Classical

private theorem fibreMass_eq_library {m : ℕ} {d : Fin m → ℕ}
    {w v : Point d → ℝ} (hwv : w =ᵐ[volume] v) :
    ∀ᵐ x ∂volume, ∀ i, fibreMeasure w i x =
      Zygmund.DyadicFamilies.LabelCounting.fibreMeasure v i x := by
  exact ae_all_iff.2 (Zygmund.DyadicFamilies.LabelCounting.ae_fibreMeasure_eq hwv)

private theorem goodSet_ae_eq_library {m : ℕ} {d : Fin m → ℕ}
    {w v : Point d → ℝ} (hwv : w =ᵐ[volume] v) {D : ∀ i, HalfOpenGrid (d i)}
    {Q : Rectangle d} (hQ : Q ∈ halfOpenGridRectangles D) {B δ : ℝ}
    (hFibre : FibreUpperComparison D w B δ)
    (F : Set (Point d)) (J : Set (Rectangle d))
    (hJ : ∀ R ∈ J, R ∈ halfOpenGridRectangles D) :
    (⋃ R ∈ J, fibreDensityGoodSet w Q R F) =ᵐ[volume]
      Zygmund.HalfOpen.RectangularShadow.densityGoodSetIco v Q F J := by
  filter_upwards [fibreMass_eq_library hwv, ae_all_iff.2 hFibre] with x hx hf
  have hmass (R : Rectangle d) (hR : R ∈ halfOpenGridRectangles D) (i : Fin m) :
      0 < fibreMeasure w i x (cubeIco (R i)) ∧
        fibreMeasure w i x (cubeIco (R i)) ≠ ⊤ := by
    obtain ⟨k, hk⟩ := hR i
    exact ⟨(hf i k (R i) hk).1, (hf i k (R i) hk).2.1.ne⟩
  have hd (R : Rectangle d) (hR : R ∈ halfOpenGridRectangles D) (i : Fin m) :
      ENNReal.ofReal (setDensity (fibreMeasure w i x) (fibreSet F i x) (cubeIco (R i))) =
        Zygmund.DyadicFamilies.LabelCounting.fibreMeasure v i x
          (Zygmund.DyadicFamilies.LabelCounting.fibreSet F i x ∩
            Zygmund.RectangleGeometry.cubeIco (R i)) /
        Zygmund.DyadicFamilies.LabelCounting.fibreMeasure v i x
          (Zygmund.RectangleGeometry.cubeIco (R i)) := by
    have he := Zygmund.HalfOpen.Density.ofReal_setDensity_eq_div
      (fibreMeasure w i x) (fibreSet F i x) (cubeIco (R i)) (hmass R hR i).1 (hmass R hR i).2
    rw [← hx i]
    exact he
  have hiff (R : Rectangle d) (hR : R ∈ J) (i : Fin m) :
      setDensity (fibreMeasure w i x) (fibreSet F i x) (cubeIco (R i)) ≤
        4 * setDensity (fibreMeasure w i x) (fibreSet F i x) (cubeIco (Q i)) ↔
      Zygmund.DyadicFamilies.LabelCounting.fibreMeasure v i x
          (Zygmund.DyadicFamilies.LabelCounting.fibreSet F i x ∩
            Zygmund.RectangleGeometry.cubeIco (R i)) /
        Zygmund.DyadicFamilies.LabelCounting.fibreMeasure v i x
          (Zygmund.RectangleGeometry.cubeIco (R i)) ≤
      4 * (Zygmund.DyadicFamilies.LabelCounting.fibreMeasure v i x
          (Zygmund.DyadicFamilies.LabelCounting.fibreSet F i x ∩
            Zygmund.RectangleGeometry.cubeIco (Q i)) /
        Zygmund.DyadicFamilies.LabelCounting.fibreMeasure v i x
          (Zygmund.RectangleGeometry.cubeIco (Q i))) := by
    rw [← hd R (hJ R hR) i, ← hd Q hQ i, ← ENNReal.ofReal_ofNat (n := 4),
      ← ENNReal.ofReal_mul (by norm_num)]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num)
      (div_nonneg measureReal_nonneg measureReal_nonneg))).symm
  simp only [Set.mem_iUnion, fibreDensityGoodSet,
    Zygmund.HalfOpen.RectangularShadow.densityGoodSetIco, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨R, hR, ⟨hxF, hxR⟩, hc⟩
    exact ⟨hxF, R, hR, hxR, fun i => (hiff R hR i).mp (hc i)⟩
  · rintro ⟨hxF, R, hR, hxR, hc⟩
    exact ⟨R, hR, ⟨hxF, hxR⟩, fun i => (hiff R hR i).mpr (hc i)⟩

/-- The rectangular-shadow estimate uses the assumed upper comparison on the
top cube of each coordinate fibre. -/
public theorem rectangularShadowFibreBound : RectangularShadowFibreBound := by
  intro m d hm hd D w hw B δ hB hδ hδ1 hFibre Q hQ F hF hFQ J hJ
  let v := Zygmund.Weighted.positiveRepresentative w
  have hvw := Zygmund.Weighted.positiveRepresentative_ae_eq hw.2
  have hv := Zygmund.Weighted.isWeight_positiveRepresentative hw.2 hw.1
  have hμ : weightedMeasure v = weightedMeasure w :=
    Zygmund.Weighted.weightedMeasure_congr_ae hvw
  have htop : Zygmund.HalfOpen.RectangularShadow.TopFibreComparison v Q B δ := by
    intro i
    have h := hFibre i
    obtain ⟨k, hk⟩ := hQ i
    refine ae_restrict_of_ae ?_
    filter_upwards [h, fibreMass_eq_library hvw.symm] with x hx hwx
    let ν := fibreMeasure w i x
    have hac : ν ≪ volume := withDensity_absolutelyContinuous _ _
    have hP : cubeIco (Q i) =ᵐ[volume] (Q i : Set (Fin (d i) → ℝ)) :=
      Zygmund.HalfOpen.RectangularShadow.ae_cube_boundaries (Q i)
    have hPν := hP.filter_mono hac.ae_le
    have he := measure_congr hPν
    have hprop := hx k (Q i) hk
    rw [← hwx i]
    dsimp only
    change 0 < ν ↑(Q i) ∧ ν ↑(Q i) ≠ ⊤ ∧ _
    rw [← he]
    refine ⟨hprop.1, hprop.2.1.ne, ?_⟩
    intro H hH hHP
    have hHae : H ∩ cubeIco (Q i) =ᵐ[volume] H := by
      filter_upwards [hP] with y hy
      exact ⟨And.left, fun hm => ⟨hm, hy.mpr (hHP hm)⟩⟩
    have ht := hprop.2.2 (H ∩ cubeIco (Q i))
      (hH.inter (Zygmund.HalfOpen.Fibre.measurableSet_cubeIco _)) Set.inter_subset_right
    rw [measure_congr (hHae.filter_mono hac.ae_le), measure_congr hHae, measure_congr hP] at ht
    exact ht
  have hJ' (R : Rectangle d) (hRJ : R ∈ J) :
      R ∈ Zygmund.DyadicFamilies.halfOpenGridRectangles (fun i => (D i).toProofGrid) ∧
      ∀ i, R i ≤ Q i :=
    ⟨(hJ R hRJ).1,
      fun i => BoxIntegral.Box.le_iff_bounds.2
        ⟨fun j => (Zygmund.DyadicFamilies.Signed.rectangleIco_subset_iff_bounds.mp (hJ R hRJ).2 i j).2,
          fun j => (Zygmund.DyadicFamilies.Signed.rectangleIco_subset_iff_bounds.mp (hJ R hRJ).2 i j).1⟩⟩
  have h := Zygmund.HalfOpen.RectangularShadow.densityShadow_halfOpen_of_fibreComparison
    hm hd v hv (fun i => (D i).toProofGrid) Q hQ B δ hB hδ hδ1 htop F hF hFQ J hJ'
  have hset : (⋃ R ∈ J, fibreDensityGoodSet w Q R F) =ᵐ[weightedMeasure w]
      Zygmund.HalfOpen.RectangularShadow.densityGoodSetIco v Q F J :=
    (goodSet_ae_eq_library hvw.symm hQ hFibre F J (fun R hR => (hJ R hR).1)).filter_mono
    (withDensity_absolutelyContinuous volume (fun x => ENNReal.ofReal (w x))).ae_le
  rw [measure_congr hset, ← hμ]
  exact h

/-- The intersection with larger-label competitors has the same stopping
parents. Its fibre comparisons and the shadow estimate bound the discarded mass. -/
public theorem comparableLabelLoss : ComparableLabelLoss := by
  intro m d hm hd D G hG w hw B δ hB hδ hδ1 hFibre F hF I hI H hH n hn U X
  let D' := fun i => (D i).toProofGrid
  let J := competitorIntersections I H n
  have hHI : (H : Set (Rectangle d)) ⊆ halfOpenGridRectangles D :=
    fun R hR => hG (Finset.mem_of_mem_erase (hH hR))
  have hJU : setShadow rectangleIco J = U :=
    Zygmund.HalfOpen.Density.competitorIntersections_setShadow (D := D') hn (hG hI) hHI
  have hJ (R : Rectangle d) (hR : R ∈ J) :
      R ∈ halfOpenGridRectangles D ∧ rectangleIco R ⊆ rectangleIco I := by
    refine ⟨(Zygmund.HalfOpen.Density.competitorIntersection_admissible
      (D := D') (hG hI) hHI hR).1, ?_⟩
    obtain ⟨_, W, _, _, heq⟩ := hR
    rw [heq]
    exact Set.inter_subset_left
  let v := Zygmund.Weighted.positiveRepresentative w
  have hvw := Zygmund.Weighted.positiveRepresentative_ae_eq hw.2
  have hv := Zygmund.Weighted.isWeight_positiveRepresentative hw.2 hw.1
  have hvForests := Zygmund.HalfOpen.Fibre.rectangleStoppingForests
    (D := D') hv F hG
  have hvincl := Zygmund.HalfOpen.Density.ae_comparableLabelSet_le_goodSet
    (D := D') hG hI hH hn (hvForests.mono fun _ hx _ => hx)
  have hc :
      ∀ᵐ x ∂volume, x ∈ X →
        x ∈ ⋃ R ∈ J, fibreDensityGoodSet w I R (F ∩ rectangleIco I) := by
    filter_upwards [fibreMass_eq_library hvw.symm,
      hvincl.filter_mono (Zygmund.Weighted.volume_absolutelyContinuous_weightedMeasure hv).ae_le,
      goodSet_ae_eq_library hvw.symm (hG hI) hFibre (F ∩ rectangleIco I) J
        (fun R hR => (hJ R hR).1)] with x hx ht he hX
    apply he.mpr
    apply ht
    change x ∈ manyComparableLabels w F G H I n at hX
    change x ∈ Zygmund.HalfOpen.Density.comparableLabelSet v F G H I n
    simp only [manyComparableLabels, Set.mem_ofPred_eq, rectangleLabelVector, Pi.le_def,
      rectangleLabel, stoppingOverlap_eq, hx] at hX
    exact hX
  have hmX := measure_mono_ae (hc.filter_mono
    (show weightedMeasure w ≪ volume from withDensity_absolutelyContinuous _ _).ae_le)
  have hmass := rectangularShadowFibreBound hm hd D w hw B δ hB hδ hδ1 hFibre I (hG hI)
    (F ∩ rectangleIco I)
    (hF.inter (Zygmund.DyadicFamilies.FixedFamily.measurableSet_rectangleIco I)).nullMeasurableSet
    Set.inter_subset_right J hJ
  rw [hJU] at hmass
  exact ⟨hJU, hc, hmX.trans hmass⟩

end Zygmund.Proofs.Supporting
