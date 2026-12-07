module

public import Zygmund.FixedFamily.SparseOverlap.WeightedEstimates
public import Zygmund.FixedFamily.Exhaustion.FixedFamily
public import Zygmund.Slicing.Endpoint
public import Zygmund.Measures.Weighted
public import Zygmund.FixedFamily.SparseOverlap.WeightedOverlap
public import Zygmund.Continuous.Comparison

namespace Zygmund.DyadicFamilies.HalfOpen.Exhaustion.Applications

/-- The sparse overlap under the slice condition from the weighted dyadic Zygmund endpoint, the passage from the endpoint to strong L^p and the passage from strong L^p to sparse overlap. -/
public theorem sparseOverlapBySlicing : Slicing.SparseOverlapBySlicing := by
  intro n hn totalDim s A hs
  -- The weighted dyadic Zygmund endpoint in both singleton sign cases.
  have overlap : Maximal.SparseOverlap := by
    intro m d hm hd t ht A
    obtain ⟨C, c, _, hc, hbound⟩ := weightedOverlapOfWeightedMaximal
      Measures.weightedMaximal m (∑ i, d i) hm t ht A
    exact ⟨C, c, hc, hbound d hd rfl⟩
  obtain ⟨Cend, hCend⟩ := Slicing.slicingEndpoint_of_rectangularEstimates Measures.selection
    Measures.rectangularDensity Maximal.weightedFullGridMaximal overlap n hn totalDim s A hs
  have hα : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    linarith
  -- The passage from the endpoint to strong L^p with `α = m - 2 = n - 1`.
  obtain ⟨Cα, hCα⟩ := Exhaustion.FixedFamily.fixedEndpointStrong_all_p_countable_or_isOpen hα
  -- Enlarge the endpoint constant to at least `1` so `Aend^(1/p) ≤ Aend` uniformly in `1 < p < ∞`.
  set Aend : ℝ := max Cend 1
  have hAend1 : (1 : ℝ) ≤ Aend := le_max_right Cend 1
  have hAend0 : (0 : ℝ) ≤ Aend := by linarith
  set B : ℝ := max Cα 1 * Aend
  have hBpos : (0 : ℝ) < B :=
    mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right Cα 1)) (by linarith)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set c : ℝ := 1 / 2 * (Real.exp 1 * B) ^ (-1 / (n : ℝ))
  have hc_pos : (0 : ℝ) < c := by positivity
  have hC_pos : (0 : ℝ) < Real.exp 1 + 1 := by positivity
  refine ⟨c, Real.exp 1 + 1, hc_pos, hC_pos, ?_⟩
  intro d hd hsum j D w hw hslice E hED hEs G hGE eta heta _heta1 hsp
  set μ := Weighted.weightedMeasure w
  have : MeasureTheory.IsLocallyFiniteMeasure μ :=
    Continuous.isLocallyFiniteMeasure_weightedMeasure hw.2
  have hEc : E.Countable := (Weighted.gridRectangles_countable D).mono hED
  have hEmeas : ∀ R ∈ E, MeasurableSet (_root_.Zygmund.RectangleGeometry.rectangle R) :=
    fun R _ => Weighted.measurableSet_rectangle R
  have hEfin : ∀ R ∈ E, μ (_root_.Zygmund.RectangleGeometry.rectangle R) ≠ ⊤ :=
    fun R _ => Continuous.weightedMeasure_rectangle_ne_top hw.2 R
  -- Identify the Orlicz endpoint (`LogEndpointBound` → `EndpointBound` → `EndpointEstimate`).
  have hlog : Endpoint.Specification.LogEndpointBound (n := n) (d := d) μ
      _root_.Zygmund.RectangleGeometry.rectangle E Aend :=
    Slicing.logEndpointBound_mono (le_max_left Cend 1) (hCend d hd hsum j D w hw hslice E hED hEs)
  have hend : _root_.Zygmund.DyadicFamilies.FixedFamily.EndpointEstimate μ _root_.Zygmund.RectangleGeometry.rectangle E ((n : ℝ) - 1) Aend :=
    (Continuous.endpointBound_iff_logEndpointBound (by omega : 1 ≤ n) μ
      _root_.Zygmund.RectangleGeometry.rectangle E Aend).2 hlog
  -- Uniform full-range (`1 < p < ∞`) strong bound with power `β = n = m - 1`.
  have hstrong : ∀ p : ℝ, 1 < p →
      Weighted.MaximalBound μ E p (B * (p / (p - 1)) ^ (n : ℝ)) := by
    intro p hp
    have hSp := hCα Aend hAend0 (n + 1) d μ _root_.Zygmund.RectangleGeometry.rectangle E
      (Or.inl ⟨hEc, hEmeas⟩) hEfin hend p hp
    have hexp : ((n : ℝ) - 1) + 1 = (n : ℝ) := by ring
    rw [hexp] at hSp
    refine StrongRange.strongBound_rectangle_iff_maximalBound.1
      (StrongRange.strongBound_const_mono ?_ hSp)
    have hp0 : (0 : ℝ) < p := by linarith
    have h1p_le : 1 / p ≤ 1 := by rw [div_le_one hp0]; linarith
    have hAend_pow : Aend ^ (1 / p) ≤ Aend := calc
      Aend ^ (1 / p) ≤ Aend ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hAend1 h1p_le
      _ = Aend := Real.rpow_one Aend
    have hCαA : Cα * Aend ^ (1 / p) ≤ B :=
      (mul_le_mul_of_nonneg_right (le_max_left Cα 1) (Real.rpow_nonneg hAend0 _)).trans
        (mul_le_mul_of_nonneg_left hAend_pow (le_trans zero_le_one (le_max_right Cα 1)))
    have hpp0 : (0 : ℝ) ≤ (p / (p - 1)) ^ (n : ℝ) :=
      Real.rpow_nonneg (div_nonneg hp0.le (by linarith)) _
    exact mul_le_mul_of_nonneg_right hCαA hpp0
  -- The passage from strong L^p to sparse overlap on the `η`-sparse subfamily `G ⊆ E`.
  have hGc : G.Countable := hEc.mono hGE
  have hμG : ∀ R ∈ G, μ (_root_.Zygmund.RectangleGeometry.rectangle R) ≠ ⊤ := fun R hR => hEfin R (hGE hR)
  have hexp_bound := (Exhaustion.FixedFamily.fixedStrongOverlap_coordinateBoxes
    hn_pos hBpos hstrong hGE hGc hμG hsp).2
  rw [← one_div (n : ℝ)]
  exact hexp_bound

end Zygmund.DyadicFamilies.HalfOpen.Exhaustion.Applications
