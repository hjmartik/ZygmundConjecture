module

public import Zygmund.MaximalEstimates.GraphFamilies.FullProductAndSlices
public import Zygmund.FixedFamily.Implications.LowerWitnesses
public import Zygmund.Continuous.FreeScaleLower
public import Zygmund.Continuous.SoriaEstimates
public import Zygmund.Slicing.Endpoint

namespace Zygmund.DyadicFamilies.HalfOpen.GraphFamilies

/-- The full-grid witnesses give the lower norm bound and both necessary powers. -/
public theorem continuousJMZLower : FullOpenMaximalLower := by
  intro m N hm
  -- For a fixed positive dimension decomposition `d`, compare a full dyadic product grid
  -- with its open interiors in `allOpenProducts d`.
  have hper_lower : ∀ d : Fin m → ℕ, (∀ i, 0 < d i) →
      ∃ c : ℝ, 0 < c ∧ ∀ p : ℝ, 1 < p → p ≤ 2 →
        Continuous.NormLowerBound MeasureTheory.volume Continuous.openRectangle
          (allOpenProducts d) p (c * (p / (p - 1)) ^ m) := by
    intro d hd
    obtain ⟨c, hc, hlow⟩ := Continuous.strongMaximal_lower d hd (by omega)
    let D : ∀ i, Zygmund.RectangleGeometry.CubeGrid (d i) :=
      fun i => Endpoint.shiftedGrid (d := d i) fun _ => 0
    have hsub : Zygmund.RectangleGeometry.gridRectangles D ⊆ allOpenProducts d := by
      intro R hR
      choose k hk using hR
      refine ⟨fun i => (2 : ℝ) ^ (k i), fun i => by positivity, fun i j => ?_⟩
      exact (D i).side_length (k i) (R i) (hk i) j
    have hdom : ∀ f : Zygmund.RectangleGeometry.Point d → ℝ,
        ∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure (Zygmund.RectangleGeometry.Point d)),
          Zygmund.Endpoint.Specification.setAverageMaximal
              MeasureTheory.volume Zygmund.RectangleGeometry.rectangle
              (Zygmund.RectangleGeometry.gridRectangles D) f x ≤
            Zygmund.Endpoint.Specification.setAverageMaximal
              MeasureTheory.volume Continuous.openRectangle (allOpenProducts d) f x := by
      intro f
      have hmem : ∀ᵐ x ∂(MeasureTheory.volume :
            MeasureTheory.Measure (Zygmund.RectangleGeometry.Point d)),
          ∀ R ∈ Zygmund.RectangleGeometry.gridRectangles D,
            x ∈ Continuous.openRectangle R ↔ x ∈ Zygmund.RectangleGeometry.rectangle R :=
        (MeasureTheory.ae_ball_iff (Continuous.countable_gridRectangles D)).2 fun R _ =>
          Filter.eventuallyEqSet_iff.1 (Continuous.openRectangle_ae_eq R)
      filter_upwards [hmem] with x hx
      refine iSup₂_le fun R hR => iSup_le fun hxR => ?_
      rw [← Continuous.average_openRectangle R (fun y => ENNReal.ofReal |f y|)]
      exact Continuous.le_setAverageMaximal (hsub hR) ((hx R hR).2 hxR)
    refine ⟨c, hc, fun p hp1 hp2 B hB => hlow D p hp1 hp2 B fun f hf => ?_⟩
    refine le_trans ?_ (hB f hf)
    refine MeasureTheory.eLpNorm_mono_eNorm_ae
      (Continuous.measurable_setAverageMaximal Continuous.measurableSet_rectangle
        (Continuous.countable_gridRectangles D) f).aestronglyMeasurable ?_
    filter_upwards [hdom f] with x hx
    simpa only [eNorm_eq_self] using hx
  -- Bound the reciprocal of the per-decomposition lower constant uniformly over all
  -- positive decompositions of `N`, then invert to get a single positive `c`.
  let P : (Fin m → ℕ) → ℝ → Prop := fun d M =>
    0 < M ∧ ∀ p : ℝ, 1 < p → p ≤ 2 →
      Continuous.NormLowerBound MeasureTheory.volume Continuous.openRectangle
        (allOpenProducts d) p (M⁻¹ * (p / (p - 1)) ^ m)
  have hmono : ∀ d M M', M ≤ M' → P d M → P d M' := by
    rintro d M M' hMM' ⟨hM0, hM⟩
    refine ⟨lt_of_lt_of_le hM0 hMM', fun p hp1 hp2 B hB => ?_⟩
    have hpp : 0 ≤ (p / (p - 1)) ^ m :=
      pow_nonneg (div_nonneg (by linarith) (by linarith)) m
    exact le_trans (mul_le_mul_of_nonneg_right (inv_anti₀ hM0 hMM') hpp) (hM p hp1 hp2 B hB)
  have hper : ∀ d : Fin m → ℕ, (∀ i, 0 < d i) → ∃ M, P d M := by
    intro d hd
    obtain ⟨c, hc, hlow⟩ := hper_lower d hd
    refine ⟨c⁻¹, inv_pos.2 hc, fun p hp1 hp2 => ?_⟩
    rw [inv_inv]
    exact hlow p hp1 hp2
  obtain ⟨M, hM⟩ := Slicing.exists_uniform_of_dims N P hmono hper
  let M' : ℝ := max M 1
  have hM'0 : 0 < M' := lt_max_of_lt_right zero_lt_one
  refine ⟨M'⁻¹, inv_pos.2 hM'0, fun d hd hsum => ?_⟩
  have hlow : ∀ p : ℝ, 1 < p → p ≤ 2 →
      Continuous.NormLowerBound MeasureTheory.volume Continuous.openRectangle
        (allOpenProducts d) p (M'⁻¹ * (p / (p - 1)) ^ m) :=
    (hmono d M M' (le_max_left M 1) (hM d hd hsum)).2
  have hlow' : ∀ p : ℝ, 1 < p → p ≤ 2 →
      Continuous.NormLowerBound MeasureTheory.volume Continuous.openRectangle
        (allOpenProducts d) p (M'⁻¹ * (p / (p - 1)) ^ (m : ℝ)) := by
    intro p hp1 hp2
    rw [Real.rpow_natCast]
    exact hlow p hp1 hp2
  have hstrong_lower : ∀ β B : ℝ,
      FixedFamily.StrongEstimate MeasureTheory.volume Continuous.openRectangle
        (allOpenProducts d) β B →
      (m : ℝ) ≤ β := by
    intro β B hS
    by_contra hlt
    exact _root_.Zygmund.DyadicFamilies.EstimateImplications.false_of_normLowerBound_of_strongEstimate (inv_pos.2 hM'0) (not_le.1 hlt) hlow' hS
  refine ⟨hlow, ?_, ?_⟩
  · intro α C hα hend
    obtain ⟨C', hC'⟩ := Continuous.openEndpointImpliesStrong d α C hα
    have hS := hC' MeasureTheory.volume inferInstance (allOpenProducts d) hend
    have hmα : (m : ℝ) ≤ α + 1 :=
      hstrong_lower (α + 1) C' ((Continuous.strongBound_iff_strongEstimate _ _ _ _ _).1 hS)
    linarith
  · intro β B _ hS
    exact hstrong_lower β B fun p hp1 _ => hS p hp1

end Zygmund.DyadicFamilies.HalfOpen.GraphFamilies
