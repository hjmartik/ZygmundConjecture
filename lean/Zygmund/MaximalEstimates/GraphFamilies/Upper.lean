module

public import Zygmund.MaximalEstimates.GraphFamilies.FullProductAndSlices
public import Zygmund.FixedFamily.Implications.FullGridEndpoint
public import Zygmund.FixedFamily.Implications.FullGridStrong
public import Zygmund.Continuous.SoriaEstimates
public import Zygmund.Slicing.Endpoint

namespace Zygmund.DyadicFamilies.HalfOpen.GraphFamilies

/-- The JMZ endpoint and all-exponent strong estimate for unrestricted products of open cubes. -/
public theorem continuousJMZUpper : FullOpenMaximalUpper := by
  intro m N hm
  -- Pass from fixed block dimensions `d` to uniformity over all decompositions summing to `N`.
  have hmono : ∀ (d : Fin m → ℕ) (C C' : ℝ), C ≤ C' →
      (∀ E ⊆ allOpenProducts d,
        Continuous.EndpointBound MeasureTheory.volume Continuous.openRectangle E ((m : ℝ) - 1) C ∧
        Exhaustion.StrongRange.FullStrongEstimate MeasureTheory.volume Continuous.openRectangle E m C) →
      (∀ E ⊆ allOpenProducts d,
        Continuous.EndpointBound MeasureTheory.volume Continuous.openRectangle E ((m : ℝ) - 1) C' ∧
        Exhaustion.StrongRange.FullStrongEstimate MeasureTheory.volume Continuous.openRectangle E m C') := by
    intro d C C' hCC' h E hE
    refine ⟨(h E hE).1.mono_const hCC', fun p hp => ?_⟩
    exact Exhaustion.StrongRange.strongBound_const_mono
      (mul_le_mul_of_nonneg_right hCC'
        (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _))
      ((h E hE).2 p hp)
  have hfixed : ∀ d : Fin m → ℕ, (∀ i, 0 < d i) → ∃ C : ℝ,
      ∀ E ⊆ allOpenProducts d,
        Continuous.EndpointBound MeasureTheory.volume Continuous.openRectangle E ((m : ℝ) - 1) C ∧
        Exhaustion.StrongRange.FullStrongEstimate MeasureTheory.volume Continuous.openRectangle E m C := by
    intro d hd
    let S : Set (Fin m → ℝ) := {s | ∀ i, 0 < s i}
    have hS : ∀ s ∈ S, ∀ i, 0 < s i := fun _ hs => hs
    -- Dyadic JMZ endpoint and `1 < p ≤ 2` strong bounds on all half-open grid families.
    obtain ⟨C_end₀, h_end₀⟩ := _root_.Zygmund.DyadicFamilies.EstimateImplications.jmzEndpoint m d hm hd
    obtain ⟨C_str₀, h_str₀⟩ := _root_.Zygmund.DyadicFamilies.EstimateImplications.fullGridStrong m d hm hd
    -- Each shifted grid `τ` forms a product of half-open grids containing `roundedFamily τ S`.
    let G := fun (τ : ∀ i, Fin (d i) → Fin 3) i =>
      _root_.Zygmund.DyadicFamilies.EstimateImplications.halfOpenGridOfIcoGrid (Endpoint.shiftedGrid (τ i)) (Endpoint.icoGrid_shiftedGrid (τ i))
    have hrounded_sub : ∀ τ, Continuous.roundedFamily τ S ⊆ halfOpenGridRectangles (G τ) := by
      intro τ
      rw [_root_.Zygmund.DyadicFamilies.EstimateImplications.halfOpenGridRectangles_eq_gridRectangles]
      have hG : (fun i => (G τ i).toCubeGrid) = fun i => Endpoint.shiftedGrid (τ i) := by
        funext i
        exact _root_.Zygmund.DyadicFamilies.EstimateImplications.toCubeGrid_halfOpenGridOfIcoGrid _ _
      rw [hG, ← Continuous.shiftedRectangles_eq_gridRectangles]
      rintro R ⟨s, -, hs⟩ i
      exact ⟨_, hs i⟩
    -- Pointwise domination `M_{allOpenProducts d} f ≤ 8^{∑ dᵢ} max_τ M_{roundedFamily τ S} f`.
    let K : ℝ := (8 : ℝ) ^ (∑ i, d i)
    have hK1 : 1 ≤ K := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 8)
    have hdom : ∀ f x,
        Endpoint.Specification.setAverageMaximal MeasureTheory.volume Continuous.openRectangle
            (allOpenProducts d) f x ≤
          ENNReal.ofReal K * ⨆ τ : ∀ i, Fin (d i) → Fin 3,
            Endpoint.Specification.setAverageMaximal MeasureTheory.volume
              _root_.Zygmund.RectangleGeometry.rectangleIco (Continuous.roundedFamily τ S) f x := by
      intro f x
      have hKeq : ENNReal.ofReal K = (8 : ENNReal) ^ (∑ i, d i) := by
        rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
      rw [hKeq]
      exact Continuous.setAverageMaximal_scale_le_of_cover MeasureTheory.volume hS
        (ENNReal.pow_ne_top (by norm_num))
        (fun R _ _ I _ hRI => by
          rw [MeasureTheory.measure_congr (Continuous.rectangleIco_ae_eq_rectangle I)]
          exact Continuous.volume_rectangle_le_of_side_lt fun i j => (hRI i j).2) f x
    -- Transfer the dyadic endpoint and `1 < p ≤ 2` strong estimates to `allOpenProducts d`.
    have hα0 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
      linarith
    have hend_full := Continuous.endpointBound_of_domination hK1 hα0 hdom
      (fun τ => h_end₀ (G τ) (Continuous.roundedFamily τ S) (hrounded_sub τ) trivial)
    have hstr12_full := Continuous.strongBound_of_domination (zero_le_one.trans hK1)
      (Continuous.aestronglyMeasurable_setAverageMaximal_openRectangle MeasureTheory.volume _) hdom
      (fun τ => h_str₀ (G τ) (Continuous.roundedFamily τ S) (hrounded_sub τ) trivial)
    -- Extend the `1 < p ≤ 2` strong bound to all `1 < p < ∞` via rectangle Hölder.
    set C_str := K * (Fintype.card (∀ i, Fin (d i) → Fin 3) : ℝ) * max C_str₀ 0
    have hfull : Exhaustion.StrongRange.FullStrongEstimate MeasureTheory.volume
        Continuous.openRectangle (allOpenProducts d) m (max C_str 1 * 2 ^ (m : ℝ)) := by
      intro p hp
      have h12 : ∀ q : ℝ, 1 < q → q ≤ 2 →
          FixedFamily.StrongBound MeasureTheory.volume Continuous.openRectangle (allOpenProducts d) q
            (max C_str 1 * (1 : ℝ) ^ (1 / q) * (q / (q - 1)) ^ (m : ℝ)) := by
        intro q hq1 hq2
        rw [Real.one_rpow, mul_one]
        exact hstr12_full.mono_const (le_max_left _ _) q hq1 hq2
      have hall := Exhaustion.StrongRange.strongBound_all_p_of_rpow_const
        (Nat.cast_nonneg m) (le_max_right C_str 1) zero_le_one h12 p hp
      rwa [Real.one_rpow, mul_one] at hall
    -- Combine both bounds under a single constant and pass to every subfamily `E ⊆ allOpenProducts d`.
    set C_end := (Fintype.card (∀ i, Fin (d i) → Fin 3) : ℝ) * max C_end₀ 0 *
      (K * (1 + Real.log K) ^ ((m : ℝ) - 1))
    refine ⟨max C_end (max C_str 1 * 2 ^ (m : ℝ)), fun E hE => ⟨?_, ?_⟩⟩
    · intro f hf lam hlam
      exact le_trans
        (MeasureTheory.measure_mono fun x hx =>
          lt_of_lt_of_le hx (FixedFamily.setAverageMaximal_mono hE f x))
        ((hend_full.mono_const (le_max_left _ _)) f hf lam hlam)
    · intro p hp f hf
      refine (Continuous.eLpNorm_le_eLpNorm_of_le
        (Continuous.aestronglyMeasurable_setAverageMaximal_openRectangle MeasureTheory.volume E f)
        (FixedFamily.setAverageMaximal_mono hE f) (zero_lt_one.trans hp)).trans ?_
      exact Exhaustion.StrongRange.strongBound_const_mono
        (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _))
        (hfull p hp) f hf
  obtain ⟨C₀, hC₀⟩ := Slicing.exists_uniform_of_dims N
    (fun (d : Fin m → ℕ) (C : ℝ) =>
      ∀ E ⊆ allOpenProducts d,
        Continuous.EndpointBound MeasureTheory.volume Continuous.openRectangle E ((m : ℝ) - 1) C ∧
        Exhaustion.StrongRange.FullStrongEstimate MeasureTheory.volume Continuous.openRectangle E m C)
    hmono hfixed
  refine ⟨max C₀ 1, lt_max_of_lt_right zero_lt_one, fun d hd hsum => ?_⟩
  exact hmono d C₀ (max C₀ 1) (le_max_left _ _) (hC₀ d hd hsum)

end Zygmund.DyadicFamilies.HalfOpen.GraphFamilies
