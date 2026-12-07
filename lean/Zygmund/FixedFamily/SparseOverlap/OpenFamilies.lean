module

public import Zygmund.FixedFamily.SparseOverlap.WeightedEstimates
public import Zygmund.FixedFamily.Exhaustion.FixedFamily
public import Zygmund.Continuous.SoriaEstimates
public import Zygmund.FixedFamily.Implications.FullGridStrong

namespace Zygmund.DyadicFamilies.HalfOpen.Exhaustion.Applications

/-- The open-family sparse estimates and their Lebesgue converse via the full maximal L² bound. -/
public theorem openSparseDeductions : StrongToSparseOpen ∧ SparseToStrongOpenVolume := by
  refine ⟨?_, ?_⟩
  · -- Part 1: `StrongToSparseOpen`, via the passage from strong L^p to sparse overlap (`fixedStrongOverlap_all_q_and_exp`)
    -- and the open-rectangle identifications in `Zygmund.Continuous.SoriaEstimates`.
    intro m d μ hμ E β B hβ hB hstrong G hGE η hη _hη1 hsp
    have : MeasureTheory.IsLocallyFiniteMeasure μ := hμ
    exact (Zygmund.DyadicFamilies.Continuous.exponentialOverlap_iff μ G β
      (1 / 2 * (Real.exp 1 * B) ^ (-1 / β)) (Real.exp 1 + 1) η).2
      (Zygmund.DyadicFamilies.HalfOpen.Exhaustion.FixedFamily.fixedStrongOverlap_all_q_and_exp
        hβ hB hstrong hGE
        (Or.inr fun R _ => Zygmund.DyadicFamilies.Continuous.isOpen_openRectangle R)
        (fun R _ => Zygmund.DyadicFamilies.Continuous.measure_openRectangle_ne_top μ R)
        hη
        ((Zygmund.DyadicFamilies.Continuous.openSparse_iff_setSparse μ η G).1 hsp)).2
  · -- Part 2: `SparseToStrongOpenVolume`, via the continuous-to-dyadic comparison on the
    -- Full open-cube family `F`, the Lebesgue halo bound, the moment bound from exponential overlap, and the passage from sparse overlap to strong L^p.
    intro m hm d hd
    dsimp only
    set Spos : Set (Fin m → ℝ) := {s | ∀ i, 0 < s i} with hSpos_def
    set F : Set (Zygmund.RectangleGeometry.Rectangle d) :=
      Zygmund.DyadicFamilies.Continuous.scaleRectangles (d := d) Spos with hF_def
    -- Step 1: Lebesgue `L²` bound for the full open-cube family `F`.
    -- Each rounded family `𝓔^τ(Spos)` lies in the shifted dyadic grid `𝒟_τ`, where the
    -- iterated one-parameter maximal bound gives `‖M_{𝓔^τ(Spos)}‖_{p→p} ≤ (p')^m`.
    have hdom : ∀ f x,
        Zygmund.Endpoint.Specification.setAverageMaximal
          MeasureTheory.volume Zygmund.DyadicFamilies.Continuous.openRectangle F f x ≤
          ENNReal.ofReal ((8 : ℝ) ^ (∑ i, d i)) *
            ⨆ tau : ∀ i, Fin (d i) → Fin 3,
              Zygmund.Endpoint.Specification.setAverageMaximal
                MeasureTheory.volume Zygmund.RectangleGeometry.rectangleIco
                (Zygmund.DyadicFamilies.Continuous.roundedFamily tau Spos) f x := by
      intro f x
      refine Zygmund.DyadicFamilies.Continuous.setAverageMaximal_scale_le_of_cover
        (S := Spos) MeasureTheory.volume (fun _ hs => hs) ENNReal.ofReal_ne_top
        (fun R _ _ I _ hRI => ?_) f x
      rw [MeasureTheory.measure_congr
        (Zygmund.DyadicFamilies.Continuous.rectangleIco_ae_eq_rectangle I),
        ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
      exact Zygmund.DyadicFamilies.Continuous.volume_rectangle_le_of_side_lt fun i j => (hRI i j).2
    have hrounded : ∀ tau : ∀ i, Fin (d i) → Fin 3,
        Zygmund.DyadicFamilies.Continuous.StrongBound MeasureTheory.volume
          Zygmund.RectangleGeometry.rectangleIco
          (Zygmund.DyadicFamilies.Continuous.roundedFamily tau Spos) (m : ℝ) 1 := by
      intro tau p hp1 _hp2
      let G : ∀ i, Zygmund.DyadicFamilies.HalfOpenGrid (d i) := fun i =>
        Zygmund.DyadicFamilies.EstimateImplications.halfOpenGridOfIcoGrid
          (Zygmund.Endpoint.shiftedGrid (tau i))
          (Zygmund.Endpoint.icoGrid_shiftedGrid (tau i))
      have hsub : Zygmund.DyadicFamilies.Continuous.roundedFamily tau Spos ⊆
          Zygmund.DyadicFamilies.halfOpenGridRectangles G := by
        intro R hR
        rw [Zygmund.DyadicFamilies.EstimateImplications.halfOpenGridRectangles_eq_gridRectangles]
        have hGeq : (fun i => (G i).toCubeGrid) =
            fun i => Zygmund.Endpoint.shiftedGrid (tau i) :=
          funext fun i => Zygmund.DyadicFamilies.EstimateImplications.toCubeGrid_halfOpenGridOfIcoGrid _ _
        rw [hGeq, ← Zygmund.DyadicFamilies.Continuous.shiftedRectangles_eq_gridRectangles]
        rcases hR with ⟨s, _, hs⟩
        exact fun i => ⟨_, hs i⟩
      have hbd := Zygmund.DyadicFamilies.EstimateImplications.strongBound_rectangleIco_of_maximalBound hsub
        (Zygmund.DyadicFamilies.LabelCounting.maximalBound_volume_gridRectangles hm hd
          (fun i => (G i).toCubeGrid) hp1)
      intro f hf
      rw [one_mul, Real.rpow_natCast]
      exact hbd f hf
    have hFstrong := Zygmund.DyadicFamilies.Continuous.strongBound_of_domination
      (show (0 : ℝ) ≤ (8 : ℝ) ^ (∑ i, d i) by positivity)
      (Zygmund.DyadicFamilies.Continuous.aestronglyMeasurable_setAverageMaximal_openRectangle
        MeasureTheory.volume F)
      hdom hrounded
    set K : ℝ :=
      ((8 : ℝ) ^ (∑ i, d i) * (Fintype.card (∀ i, Fin (d i) → Fin 3) : ℝ) * max (1 : ℝ) 0) *
        ((2 : ℝ) / (2 - 1)) ^ (m : ℝ) with hK_def
    have hKpos : 0 < K := by
      have hcard : 0 < (Fintype.card (∀ i, Fin (d i) → Fin 3) : ℝ) :=
        Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨fun _ _ => 0⟩)
      have hmax : (0 : ℝ) < max (1 : ℝ) 0 := lt_of_lt_of_le zero_lt_one (le_max_left 1 0)
      rw [hK_def]
      positivity
    have hF2 : Zygmund.DyadicFamilies.FixedFamily.StrongBound MeasureTheory.volume
        Zygmund.DyadicFamilies.Continuous.openRectangle F 2 K :=
      hFstrong 2 (by norm_num) le_rfl
    -- Step 2: Finite-union halo bound for every subfamily `E ⊆ F`.
    have hhalo : ∀ E ⊆ F,
        Zygmund.DyadicFamilies.FixedFamily.HaloEstimate MeasureTheory.volume
          Zygmund.DyadicFamilies.Continuous.openRectangle E (4 * K ^ 2) := by
      intro E hEF
      have hE2 : Zygmund.DyadicFamilies.FixedFamily.StrongBound MeasureTheory.volume
          Zygmund.DyadicFamilies.Continuous.openRectangle E 2 K := fun f hf =>
        (Zygmund.DyadicFamilies.Continuous.eLpNorm_le_eLpNorm_of_le
          (Zygmund.DyadicFamilies.Continuous.aestronglyMeasurable_setAverageMaximal_openRectangle
            MeasureTheory.volume E f)
          (fun x => Zygmund.DyadicFamilies.FixedFamily.setAverageMaximal_mono hEF f x)
          (by norm_num : (0 : ℝ) < 2)).trans (hF2 f hf)
      exact Zygmund.DyadicFamilies.HalfOpen.Exhaustion.FixedFamily.haloOfStrongBound_countable_or_isOpen
        (Or.inr fun R _ => Zygmund.DyadicFamilies.Continuous.isOpen_openRectangle R)
        (fun R _ => Zygmund.DyadicFamilies.Continuous.measure_openRectangle_ne_top
          MeasureTheory.volume R)
        hE2
    -- Step 3: Uniform converse from finite `1/2`-sparse exponential overlap to full strong `L^p`.
    refine ⟨K, hKpos, hF2, hhalo, ?_⟩
    intro γ c C hγ hc _hC
    set B₀ : ℝ := max 1 C * (γ / (Real.exp 1 * c)) ^ γ with hB₀_def
    have hB₀pos : 0 < B₀ :=
      mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 C))
        (Real.rpow_pos_of_pos (div_pos hγ (mul_pos (Real.exp_pos 1) hc)) γ)
    obtain ⟨C₀, hC₀⟩ :=
      Zygmund.DyadicFamilies.HalfOpen.Exhaustion.FixedFamily.overlapStrong_all_p_countable_or_isOpen
        hγ (4 * K ^ 2)
    refine ⟨max (C₀ * B₀) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun E hEF hexp => ?_⟩
    refine Zygmund.DyadicFamilies.HalfOpen.Exhaustion.FixedFamily.fullStrongEstimate_const_mono
      (le_max_left (C₀ * B₀) 1)
      (hC₀ m d MeasureTheory.volume Zygmund.DyadicFamilies.Continuous.openRectangle E B₀ hB₀pos
        (Or.inr fun R _ => Zygmund.DyadicFamilies.Continuous.isOpen_openRectangle R)
        (fun R _ => Zygmund.DyadicFamilies.Continuous.measure_openRectangle_ne_top
          MeasureTheory.volume R)
        (hhalo E hEF) ?_)
    intro G hGE hG hsp q hq
    have hGm : Measurable (Zygmund.DyadicFamilies.FixedFamily.setOverlap
        Zygmund.DyadicFamilies.Continuous.openRectangle G) :=
      Zygmund.DyadicFamilies.FixedFamily.measurable_setOverlap hG fun R _ =>
        (Zygmund.DyadicFamilies.Continuous.isOpen_openRectangle R).measurableSet
    have hsupp : Function.support
        (Zygmund.DyadicFamilies.FixedFamily.setOverlap
          Zygmund.DyadicFamilies.Continuous.openRectangle G) ⊆
        Zygmund.DyadicFamilies.FixedFamily.setShadow
          Zygmund.DyadicFamilies.Continuous.openRectangle G := by
      intro x hx
      by_contra hx'
      exact hx (Zygmund.DyadicFamilies.FixedFamily.setOverlap_eq_zero_of_notMem hx')
    rw [← MeasureTheory.eLpNorm_restrict_eq_of_support_subset hGm.aestronglyMeasurable hsupp]
    have hsharp := Zygmund.DyadicFamilies.FixedFamily.eLpNorm_le_of_lintegral_exp_le_sharp
      (ν := MeasureTheory.volume.restrict
        (Zygmund.DyadicFamilies.FixedFamily.setShadow
          Zygmund.DyadicFamilies.Continuous.openRectangle G))
      hGm.aemeasurable.restrict hγ hc
      (by
        rw [MeasureTheory.Measure.restrict_apply_univ]
        exact hexp G hGE hG hsp)
      (by linarith : (1 : ℝ) ≤ q)
    rwa [MeasureTheory.Measure.restrict_apply_univ] at hsharp

end Zygmund.DyadicFamilies.HalfOpen.Exhaustion.Applications
