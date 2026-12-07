module

public import Zygmund.MaximalEstimates.GraphFamilies.FullProductAndSlices
public import Zygmund.Slicing.Graph
public import Zygmund.Counting.FiniteFamilies.Maximal
public import Zygmund.FixedFamily.Implications.FullGridStrong

namespace Zygmund.DyadicFamilies.HalfOpen.GraphFamilies

/-- Containment, selection, unique projections and overlaps on every exact graph slice. -/
public theorem exactGraphSliceSelection : ExactGraphSliceSelection := by
  intro n N hn
  refine ⟨4 * ((2 : ℝ) ^ (n + 1)) ^ 2, by positivity, fun d hd _hsum D Φ hΦ => ?_⟩
  have hslice : ∀ G ⊆ Zygmund.RectangleGeometry.dyadicZygmundRectangles D Φ,
      Zygmund.RectangleGeometry.Incomparable G → ∀ t, ExactGraphSlice G t := by
    intro G hG hinc t
    have hGD : G ⊆ Zygmund.RectangleGeometry.gridRectangles D :=
      hG.trans (Slicing.dyadicZygmundRectangles_subset_gridRectangles D Φ)
    have hcontain : ∀ I ∈ G, ∀ J ∈ G, t ∈ I (Fin.last n) → t ∈ J (Fin.last n) →
        Zygmund.RectangleGeometry.rectangle (Zygmund.RectangleGeometry.initialProjection I) ⊆
          Zygmund.RectangleGeometry.rectangle (Zygmund.RectangleGeometry.initialProjection J) →
        I (Fin.last n) ≤ J (Fin.last n) ∧ I = J := by
      intro I hI J hJ htI htJ hsub
      have hinit : ∀ i : Fin n, I i.castSucc ≤ J i.castSucc :=
        Zygmund.Endpoint.rectangle_subset_rectangle_iff.1 hsub
      obtain ⟨k, hk⟩ := hG hI
      obtain ⟨l, hl⟩ := hG hJ
      have hkl : ∀ i : Fin n, k i ≤ l i := by
        intro i
        have hki : I i.castSucc ∈ (D i.castSucc).cubes (k i) := by
          simpa only [Fin.snoc_castSucc] using hk i.castSucc
        have hli : J i.castSucc ∈ (D i.castSucc).cubes (l i) := by
          simpa only [Fin.snoc_castSucc] using hl i.castSucc
        exact _root_.Zygmund.DyadicFamilies.exponent_le_of_le (hd i.castSucc) hki hli (hinit i)
      have hΦkl : Φ k ≤ Φ l :=
        _root_.Zygmund.DyadicFamilies.le_of_coordinatewise Φ k l
          (fun i => Or.inl ⟨fun a x y hxy => hΦ i a hxy, hkl i⟩)
      have hklast : I (Fin.last n) ∈ (D (Fin.last n)).cubes (Φ k) := by
        simpa only [Fin.snoc_last] using hk (Fin.last n)
      have hllast : J (Fin.last n) ∈ (D (Fin.last n)).cubes (Φ l) := by
        simpa only [Fin.snoc_last] using hl (Fin.last n)
      have hlast : I (Fin.last n) ≤ J (Fin.last n) := by
        rcases Slicing.last_le_or_le_of_mem (hGD hI) (hGD hJ) htI htJ with h | h
        · exact h
        · have hΦlk : Φ l ≤ Φ k :=
            _root_.Zygmund.DyadicFamilies.exponent_le_of_le (hd (Fin.last n)) hllast hklast h
          have hΦeq : Φ l = Φ k := le_antisymm hΦlk hΦkl
          have hllast' : J (Fin.last n) ∈ (D (Fin.last n)).cubes (Φ k) := hΦeq ▸ hllast
          exact (_root_.Zygmund.DyadicFamilies.eq_of_le_of_mem hllast' hklast h).symm.le
      have hIJ : I = J :=
        hinc I hI J hJ (Slicing.rectangle_subset_of_initial_of_last hinit hlast)
      exact ⟨hlast, hIJ⟩
    have hinc_slice : Zygmund.RectangleGeometry.Incomparable
        (Zygmund.RectangleGeometry.sliceFamily G t) := by
      rintro _ ⟨I, ⟨hI, htI⟩, rfl⟩ _ ⟨J, ⟨hJ, htJ⟩, rfl⟩ hsub
      exact congrArg Zygmund.RectangleGeometry.initialProjection
        (hcontain I hI J hJ htI htJ hsub).2
    have hinj := Slicing.injOn_initialProjection hGD hinc t
    refine ⟨hcontain, hinc_slice, ?_,
      fun x' => Zygmund.Endpoint.overlap_appendLastPoint_of_injOn hinj x'⟩
    rintro _ ⟨R, ⟨hR, htR⟩, rfl⟩
    exact ⟨R, ⟨hR, htR, rfl⟩, fun S ⟨hS, htS, hSR⟩ => hinj ⟨hS, htS⟩ ⟨hR, htR⟩ hSR⟩
  refine ⟨hslice, fun F hF hFfin => ?_⟩
  have hFD : F ⊆ Zygmund.RectangleGeometry.gridRectangles D :=
    hF.trans (Slicing.dyadicZygmundRectangles_subset_gridRectangles D Φ)
  obtain ⟨G, hGF, hinc, hsp, hsp_slice, _hslice_halo, hhalo⟩ :=
    Maximal.selection n (by omega) d hd D F hFD hFfin
  refine ⟨G, hGF, hinc, hsp, ?_, fun t =>
    ⟨hsp_slice t, hslice G (hGF.trans hF) hinc t⟩⟩
  set U := Zygmund.RectangleGeometry.shadow G with hU
  set f : Zygmund.RectangleGeometry.Point d → ℝ := U.indicator fun _ => (1 : ℝ) with hf_def
  set M := Zygmund.RectangleGeometry.maximal (Zygmund.RectangleGeometry.gridRectangles D) f
    with hM_def
  have hUm : MeasurableSet U :=
    Zygmund.Weighted.measurableSet_shadow (hFfin.subset hGF).countable
  have hfm : AEMeasurable f MeasureTheory.volume :=
    (measurable_const.indicator hUm).aemeasurable
  have hMm : Measurable M :=
    Zygmund.Weighted.measurable_maximal (Zygmund.Weighted.gridRectangles_countable D) f
  have h2ne : ENNReal.ofReal (2 : ℝ) ≠ 0 := by norm_num
  have hL2 := LabelCounting.maximalBound_volume_gridRectangles
    (m := n + 1) (by omega) hd D (p := 2) (by norm_num) f hfm
  rw [show (2 : ℝ) / (2 - 1) = 2 by norm_num] at hL2
  have hMnorm : MeasureTheory.eLpNorm M (ENNReal.ofReal 2) MeasureTheory.volume =
      (∫⁻ x, M x ^ (2 : ℝ) ∂MeasureTheory.volume) ^ (1 / (2 : ℝ)) := by
    rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal h2ne ENNReal.ofReal_ne_top
        hMm.aestronglyMeasurable,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [eNorm_eq_self]
  have hfnorm : MeasureTheory.eLpNorm f (ENNReal.ofReal 2) MeasureTheory.volume =
      MeasureTheory.volume U ^ (1 / (2 : ℝ)) := by
    rw [hf_def, MeasureTheory.eLpNorm_indicator_const hUm.nullMeasurableSet h2ne
        ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)]
    simp
  change MeasureTheory.eLpNorm M (ENNReal.ofReal 2) MeasureTheory.volume ≤
    ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) *
      MeasureTheory.eLpNorm f (ENNReal.ofReal 2) MeasureTheory.volume at hL2
  rw [hMnorm, hfnorm] at hL2
  have hsq : ∫⁻ x, M x ^ (2 : ℝ) ∂MeasureTheory.volume ≤
      ENNReal.ofReal (((2 : ℝ) ^ (n + 1)) ^ 2) * MeasureTheory.volume U := by
    have hpow := ENNReal.rpow_le_rpow hL2 (by norm_num : (0 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
      one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)] at hpow
    simpa only [Real.rpow_two] using hpow
  set S := {x | (1 / 2 : ENNReal) ≤ M x} with hS
  have hcheb : ENNReal.ofReal (1 / 4) * MeasureTheory.volume S ≤
      ∫⁻ x, M x ^ (2 : ℝ) ∂MeasureTheory.volume := by
    have hhalf : (1 / 2 : ENNReal) = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
        ENNReal.ofReal_ofNat]
    have hquarter : ENNReal.ofReal (1 / 4) = (1 / 2 : ENNReal) ^ (2 : ℝ) := by
      rw [hhalf, ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
      norm_num
    rw [hquarter]
    calc (1 / 2 : ENNReal) ^ (2 : ℝ) * MeasureTheory.volume S
        = ∫⁻ _ in S, (1 / 2 : ENNReal) ^ (2 : ℝ) ∂MeasureTheory.volume := by
          rw [MeasureTheory.setLIntegral_const]
      _ ≤ ∫⁻ x in S, M x ^ (2 : ℝ) ∂MeasureTheory.volume :=
          MeasureTheory.setLIntegral_mono' (measurableSet_le measurable_const hMm) fun x hx =>
            ENNReal.rpow_le_rpow hx (by norm_num)
      _ ≤ ∫⁻ x, M x ^ (2 : ℝ) ∂MeasureTheory.volume := MeasureTheory.setLIntegral_le_lintegral _ _
  have hS_le : MeasureTheory.volume S ≤
      ENNReal.ofReal (4 * ((2 : ℝ) ^ (n + 1)) ^ 2) * MeasureTheory.volume U := by
    calc MeasureTheory.volume S
        = ENNReal.ofReal 4 * (ENNReal.ofReal (1 / 4) * MeasureTheory.volume S) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
      _ ≤ ENNReal.ofReal 4 * (∫⁻ x, M x ^ (2 : ℝ) ∂MeasureTheory.volume) :=
          mul_le_mul' le_rfl hcheb
      _ ≤ ENNReal.ofReal 4 *
          (ENNReal.ofReal (((2 : ℝ) ^ (n + 1)) ^ 2) * MeasureTheory.volume U) :=
          mul_le_mul' le_rfl hsq
      _ = ENNReal.ofReal (4 * ((2 : ℝ) ^ (n + 1)) ^ 2) * MeasureTheory.volume U := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
  exact (MeasureTheory.measure_mono hhalo).trans hS_le

end Zygmund.DyadicFamilies.HalfOpen.GraphFamilies
