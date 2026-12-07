module

public import Zygmund.Lacunary.MarkedCells.Rounding
public import Zygmund.Lacunary
import Zygmund.Continuous.FamilyDoubling.Dilation
import Zygmund.Continuous.FamilyDoubling.Transfer
import Zygmund.Weights.Specification.AverageAndSparsityIdentities
import Mathlib.Tactic

open MeasureTheory
open scoped BigOperators ENNReal

namespace Zygmund.Lacunary.MarkedCells

open Zygmund.RectangleGeometry Zygmund.Weighted
open Zygmund.DyadicFamilies.Continuous Zygmund.FamilyDoubling
open Zygmund.Lacunary
open Zygmund.WeightedFamilies.Continuous (roundedHalfOpenGrid)

open Zygmund.DyadicFamilies (HalfOpenGrid halfOpenGridRectangles)
open Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection (pairwiseWidthCount)
open Zygmund.Endpoint.Specification (setAverageMaximal)

private theorem monotone_logScaleRounding :
    Monotone (fun v : ℝ => rounding ((2 : ℝ) ^ v)) := by
  intro a b hab
  exact Zygmund.Endpoint.rounding_mono (by positivity)
    ((Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).2 hab)

/-- The translated lacunary family satisfies a weighted endpoint estimate, uniform for a fixed
rectangular weight characteristic. Its Lebesgue lower bound needs only monotonicity of the
comparison function and its value at zero. -/
public theorem lacunaryEndpointAndSharpness :
    (∀ s A : ℝ, 1 < s → ∃ C > (0 : ℝ), ∀ w : Point (fun _ : Fin 3 => 1) → ℝ, IsWeight w →
      rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      LacunaryEndpointBound (weightedMeasure w) Zygmund.Lacunary.iteratedLogGrowth C) ∧
    (∀ (Θ : ℝ → ℝ), Θ 0 = 0 → MonotoneOn Θ (Set.Ici 0) →
      (∃ B > (0 : ℝ), LacunaryEndpointBound volume Θ B) →
      ∃ c > (0 : ℝ), ∃ t₀ : ℝ, ∀ t : ℝ, t₀ ≤ t → c * Zygmund.Lacunary.iteratedLogGrowth t ≤ Θ t) := by
  -- The lower bound is the Lebesgue test on the cubes `(0, 2^{-N})^3`.
  refine ⟨fun s A hs => ?_, lacunaryEndpoint_sharpGrowth⟩
  -- Width bound `W(T) ≲ (1 + T) log(e + T)` for the rounded dyadic families,
  -- uniformly in the grid.
  obtain ⟨B, hB, hCount⟩ := lacunaryDyadicWidthCountByCells
  -- The power and logarithmic bounds for the counts with `α = θ = 1`; its constant depends only on
  -- the dimension, `s` and the bound `A` for `[w]_{A_s}`.
  obtain ⟨C, hC, hEndpoint⟩ := _root_.Zygmund.WeightedFamilies.labelCountLogarithmicEndpoint_uniform
    (n := 2) (by decide) (∑ _i : Fin 3, 1) s A 1 1 hs zero_le_one zero_le_one
  -- The dyadic `Ψ` estimate for every rounded family, uniformly over the weights.
  have hrounded : ∀ w : Point (fun _ : Fin 3 => 1) → ℝ, IsWeight w →
      rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (τ : ∀ _ : Fin 3, Fin 1 → Fin 3) (f : Point (fun _ : Fin 3 => 1) → ℝ),
        LocallyIntegrable f (weightedMeasure w) → ∀ lam : ℝ, 0 < lam →
        let μ := weightedMeasure w
        μ {x | ENNReal.ofReal lam < setAverageMaximal μ rectangleIco
          (roundedFamily τ lacunarySides) f x} ≤
          ENNReal.ofReal (C * B) * ∫⁻ x, ENNReal.ofReal
            (Zygmund.Lacunary.iteratedLogGrowth (|f x| / lam)) ∂μ := by
    intro w hw hA τ f hf lam hlam
    rw [roundedFamily_lacunarySides]
    let D : ∀ i : Fin 3, HalfOpenGrid ((fun _ : Fin 3 => 1) i) :=
      fun i => roundedHalfOpenGrid (τ i)
    let b : Fin 3 → ℝ → ℤ := fun _ v => rounding ((2 : ℝ) ^ v)
    have hΓ : ∀ v ∈ lacunaryLogScales, ∃ (center : ℝ) (k : ℤ),
        v = lacunaryScaleTuple center k := by
      rintro _ ⟨r, _, j, _, rfl⟩
      exact ⟨Real.logb 2 r, (j : ℤ), rfl⟩
    have hb : ∀ i, MonotoneOn (b i) ((fun v : Fin 3 → ℝ => v i) '' lacunaryLogScales) :=
      fun _ => monotone_logScaleRounding.monotoneOn _
    let E := dyadicScaleRectangles (fun i => (D i).toCubeGrid)
      ((fun v i => (2 : ℝ) ^ b i (v i)) '' lacunaryLogScales)
    have hE : E ⊆ halfOpenGridRectangles D := fun _ hR => hR.1
    -- The counting principle uses real budgets and takes the natural floor in the count.
    have hwidth (T : ℝ) (hT : 0 ≤ T) :
        (pairwiseWidthCount E ⌊T⌋₊ : ℝ) ≤
          B * (1 + T) ^ (1 : ℝ) * Real.log (Real.exp 1 + T) ^ (1 : ℝ) := by
      have hfloor : (⌊T⌋₊ : ℝ) ≤ T := Nat.floor_le hT
      have hlog :
          Real.log (Real.exp 1 + (⌊T⌋₊ : ℝ)) ≤ Real.log (Real.exp 1 + T) :=
        Real.log_le_log (by positivity) (add_le_add le_rfl hfloor)
      have hlog₀ : 0 ≤ Real.log (Real.exp 1 + (⌊T⌋₊ : ℝ)) :=
        Real.log_nonneg
          ((Real.one_le_exp zero_le_one).trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))
      simp only [Real.rpow_one]
      exact (hCount (fun _ => 1) (fun _ => by decide) D ⌊T⌋₊ lacunaryLogScales b hΓ hb).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add le_rfl hfloor) hB.le)
          hlog hlog₀ (by positivity))
    simpa only [Real.rpow_one, Zygmund.Lacunary.iteratedLogGrowth, mul_assoc] using
      hEndpoint (fun _ => 1) (fun _ => by decide) rfl w (ae_of_all volume hw.1) hw.2 hA
        D E hE B hB hwidth f hf lam hlam
  -- The transfer of dyadic maximal estimates: the doubling constant of `w` on the
  -- family depends only on `s` and `A`, and `Ψ(2t) ≲ Ψ(t)`.
  have hpos : ∀ t ∈ lacunarySides, ∀ i, 0 < t i := by
    rw [← rpow_image_lacunaryLogScales]
    rintro _ ⟨g, _, rfl⟩ i
    exact Real.rpow_pos_of_pos (by norm_num) _
  let Dw : ℝ := (8 : ℝ) ^ (((∑ i : Fin 3, (fun _ : Fin 3 => 1) i : ℕ) : ℝ) * s) * A
  let K : ℝ := comparisonConstant (fun _ : Fin 3 => 1) Dw
  have hK : 1 ≤ K := comparisonConstantOneLe 3 (fun _ : Fin 3 => 1) Dw
  refine ⟨(3 : ℝ) ^ (∑ i : Fin 3, (fun _ : Fin 3 => 1) i) * (C * B) *
    iteratedLogDilationConstant K, ?_, ?_⟩
  · have hΨ := one_le_iteratedLogDilationConstant hK
    positivity
  · intro w hw hA
    have hD : FamilyDoubling (weightedMeasure w) Dw (scaleRectangles lacunarySides) :=
      _root_.Zygmund.WeightedFamilies.Continuous.familyDoubling_scaleRectangles_of_ap hpos hs hw hA
    exact orliczEndpointTransfer 3 (fun _ : Fin 3 => 1) Dw lacunarySides hpos
      (weightedMeasure w) hD Zygmund.Lacunary.iteratedLogGrowth (C * B)
      (iteratedLogDilationConstant K)
      (fun _ ht => iteratedLogOrlicz_nonneg ht) iteratedLogOrlicz_monotoneOn
      (fun _ ht => iteratedLogOrlicz_mul_le hK ht) (hrounded w hw hA)

end Zygmund.Lacunary.MarkedCells
