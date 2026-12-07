module

public import Zygmund.Lacunary.Growth
public import Zygmund.Lacunary.Rounding
public import Zygmund.Counting.WeakIncomparability.GrowthUniform
import Zygmund.Weights.Specification.AverageAndSparsityIdentities

/-! The dyadic endpoint for the three-parameter family with a lacunary log-ratio. -/

open MeasureTheory
open scoped BigOperators ENNReal
open Zygmund.RectangleGeometry Zygmund.Weighted
open Zygmund.DyadicFamilies (HalfOpenGrid halfOpenGridRectangles scaleRectangles)
open Zygmund.DyadicFamilies.Continuous (dyadicScaleRectangles)
open Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection (pairwiseWidthCount)
open Zygmund.Endpoint.Specification (setAverageMaximal)

namespace Zygmund.Lacunary

/-- The weighted dyadic endpoint for monotone integer scale maps on a lacunary family. -/
public theorem lacunaryDyadicEndpoint (d : Fin 3 → ℕ) (hd : ∀ i, 0 < d i)
    {w : Point d → ℝ} (hw : RectangularAInfty w) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (Γ : Set (Fin 3 → ℝ)) (b : Fin 3 → ℝ → ℤ),
        (∀ v ∈ Γ, ∃ (center : ℝ) (k : ℤ), v = lacunaryScaleTuple center k) →
        (∀ i, MonotoneOn (b i) ((fun v : Fin 3 → ℝ => v i) '' Γ)) →
        ∀ f : Point d → ℝ, LocallyIntegrable f (weightedMeasure w) →
        ∀ lam : ℝ, 0 < lam →
          let E := dyadicScaleRectangles (fun i => (D i).toCubeGrid)
            ((fun v i => (2 : ℝ) ^ b i (v i)) '' Γ)
          let μ := weightedMeasure w
          μ {x | ENNReal.ofReal lam < setAverageMaximal μ rectangleIco E f x} ≤
            ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (iteratedLogGrowth (|f x| / lam)) ∂μ := by
  obtain ⟨s, hws⟩ := hw
  obtain ⟨B, hB, hCount⟩ := lacunaryDyadicWidthCount
  obtain ⟨C, hC, hEndpoint⟩ := _root_.Zygmund.WeightedFamilies.labelCountLogarithmicEndpoint_uniform
    (n := 2) (by decide) (∑ i, d i) s (rectangularCharacteristic s w).toReal 1 1
    hws.1 zero_le_one zero_le_one
  refine ⟨C * B, mul_pos hC hB, fun D Γ b hΓ hb f hf lam hlam => ?_⟩
  let E := dyadicScaleRectangles (fun i => (D i).toCubeGrid)
    ((fun v i => (2 : ℝ) ^ b i (v i)) '' Γ)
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
    exact (hCount d hd D ⌊T⌋₊ Γ b hΓ hb).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add le_rfl hfloor) hB.le)
        hlog hlog₀ (by positivity))
  simpa only [Real.rpow_one, iteratedLogGrowth, mul_assoc] using
    hEndpoint d hd rfl w (ae_of_all volume hws.2.1.1) hws.2.1.2
      (characteristic_le_ofReal_toReal hws) D E hE B hB hwidth f hf lam hlam

private theorem dyadicScaleRectangles_floor_eq {d : Fin 3 → ℕ} (hd : ∀ i, 0 < d i)
    (D : ∀ i, HalfOpenGrid (d i)) (Γ : Set (Fin 3 → ℤ)) :
    let Γreal := (fun (v : Fin 3 → ℤ) i => (v i : ℝ)) '' Γ
    dyadicScaleRectangles (fun i => (D i).toCubeGrid) ((fun v i => (2 : ℝ) ^ ⌊v i⌋) '' Γreal) =
      scaleRectangles (fun i => (D i).toCubeGrid) Γ := by
  let G := fun i => (D i).toCubeGrid
  ext R
  constructor
  · rintro ⟨hGrid, _, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, hSides⟩
    refine ⟨v, hv, fun i => ?_⟩
    obtain ⟨k, hk⟩ := hGrid i
    let j : Fin (d i) := ⟨0, hd i⟩
    have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ v i := by
      rw [← (G i).side_length k (R i) hk j]
      simpa only [Int.floor_intCast] using hSides i j
    have hk_eq : k = v i :=
      le_antisymm ((zpow_le_zpow_iff_right₀ one_lt_two).1 hpow.le)
        ((zpow_le_zpow_iff_right₀ one_lt_two).1 hpow.ge)
    simpa only [hk_eq] using hk
  · rintro ⟨v, hv, hR⟩
    refine ⟨fun i => ⟨v i, hR i⟩, _, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, fun i j => ?_⟩
    simpa only [Int.floor_intCast] using (G i).side_length (v i) (R i) (hR i) j

/-- The dyadic width bound for integer scale tuples with the given lacunary log-ratio. -/
public theorem lacunaryIntegerDyadicWidthCount :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d : Fin 3 → ℕ), (∀ i, 0 < d i) →
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (T : ℕ) (Γ : Set (Fin 3 → ℤ)),
        (∀ v ∈ Γ, ∃ (center : ℝ) (k : ℤ),
          (fun i => (v i : ℝ)) = lacunaryScaleTuple center k) →
        let E := scaleRectangles (fun i => (D i).toCubeGrid) Γ
        (pairwiseWidthCount E T : ℝ) ≤ C * (1 + (T : ℝ)) * Real.log (Real.exp 1 + (T : ℝ)) := by
  obtain ⟨C, hC, hCount⟩ := lacunaryDyadicWidthCount
  refine ⟨C, hC, fun d hd D T Γ hΓ => ?_⟩
  let Γreal : Set (Fin 3 → ℝ) := (fun (v : Fin 3 → ℤ) i => (v i : ℝ)) '' Γ
  have hΓreal : ∀ v ∈ Γreal, ∃ (center : ℝ) (k : ℤ), v = lacunaryScaleTuple center k := by
    rintro _ ⟨v, hv, rfl⟩
    exact hΓ v hv
  -- Taking the integer floor fixes the integer tuples and is monotone on the real projections.
  have h := hCount d hd D T Γreal (fun _ => Int.floor) hΓreal
    (fun _ => Int.floor_mono.monotoneOn _)
  dsimp only at h ⊢
  rwa [dyadicScaleRectangles_floor_eq hd D Γ] at h

/-- The same endpoint for integer scale tuples with the given lacunary log-ratio. -/
public theorem lacunaryIntegerDyadicEndpoint (d : Fin 3 → ℕ) (hd : ∀ i, 0 < d i)
    {w : Point d → ℝ} (hw : RectangularAInfty w) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (Γ : Set (Fin 3 → ℤ)),
        (∀ v ∈ Γ, ∃ (center : ℝ) (k : ℤ),
          (fun i => (v i : ℝ)) = lacunaryScaleTuple center k) →
        ∀ f : Point d → ℝ, LocallyIntegrable f (weightedMeasure w) →
        ∀ lam : ℝ, 0 < lam →
          let E := scaleRectangles (fun i => (D i).toCubeGrid) Γ
          let μ := weightedMeasure w
          μ {x | ENNReal.ofReal lam < setAverageMaximal μ rectangleIco E f x} ≤
            ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (iteratedLogGrowth (|f x| / lam)) ∂μ := by
  obtain ⟨C, hC, hEndpoint⟩ := lacunaryDyadicEndpoint d hd hw
  refine ⟨C, hC, fun D Γ hΓ f hf lam hlam => ?_⟩
  let Γreal : Set (Fin 3 → ℝ) := (fun (v : Fin 3 → ℤ) i => (v i : ℝ)) '' Γ
  have hΓreal : ∀ v ∈ Γreal, ∃ (center : ℝ) (k : ℤ), v = lacunaryScaleTuple center k := by
    rintro _ ⟨v, hv, rfl⟩
    exact hΓ v hv
  have h := hEndpoint D Γreal (fun _ => Int.floor) hΓreal
    (fun _ => Int.floor_mono.monotoneOn _) f hf lam hlam
  dsimp only at h ⊢
  rwa [dyadicScaleRectangles_floor_eq hd D Γ] at h

end Zygmund.Lacunary
