module

import Zygmund.Proofs.GridConversions
public import Zygmund.Specification.LacunaryCounting
import Zygmund.Lacunary.MarkedCells.Rounding
import Zygmund.Lacunary.RoundedFamily
import Zygmund.Proofs.MainBounds
import Mathlib.Tactic

/-! # From lacunary width counts to the rounded dyadic endpoint -/

open Zygmund.Specification MeasureTheory
open scoped ENNReal Classical
open Zygmund.DyadicFamilies (HalfOpenGrid.toCubeGrid)

namespace Zygmund.Proofs

private noncomputable def logRound (a : ℝ) := rounding ((2 : ℝ) ^ a)

private theorem roundFamily (D : ∀ _ : Fin 3, Zygmund.Specification.HalfOpenGrid 1) :
    roundedRectangles (d := fun _ : Fin 3 => 1) D lacunarySides =
      Zygmund.DyadicFamilies.Continuous.dyadicScaleRectangles (fun i => (D i).toProofGrid.toCubeGrid)
        ((fun v i => (2 : ℝ) ^ logRound (v i)) '' lacunaryLogScales) := by
  have hExp : (fun (v : Fin 3 → ℝ) i => (2 : ℝ) ^ v i) '' lacunaryLogScales = lacunarySides :=
    Zygmund.Lacunary.rpow_image_lacunaryLogScales
  rw [← hExp]
  ext R
  constructor
  · rintro ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, hR⟩
    exact ⟨fun i => ⟨_, hR i⟩, _, ⟨v, hv, rfl⟩, fun i j => (D i).side_length _ _ (hR i) j⟩
  · rintro ⟨hG, _, ⟨v, hv, rfl⟩, hSides⟩
    refine ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, fun i => ?_⟩
    obtain ⟨k, hk⟩ := hG i
    have eq : (2 : ℝ)^k = (2 : ℝ)^logRound (v i) :=
      ((D i).side_length k _ hk 0).symm.trans (hSides i 0)
    change R i ∈ (D i).cubes (logRound (v i))
    exact ((zpow_right_injective₀ (by norm_num : (0:ℝ) < 2) (by norm_num)) eq) ▸ hk

public theorem lacunaryRoundedWidth : LacunaryRoundedWidth := by
  obtain ⟨C,hC,count⟩ := Zygmund.Lacunary.MarkedCells.lacunaryDyadicWidthCountByCells
  refine ⟨C,hC,fun D T => ?_⟩
  rw [roundFamily, add_comm (T:ℝ) 1]
  apply count (fun _ => 1) (fun _ => by decide) (fun i => (D i).toProofGrid) T lacunaryLogScales (fun _ => logRound)
  · rintro _ ⟨s, _, j, _, rfl⟩
    exact ⟨_, _, rfl⟩
  · intro i x _ y _ h
    exact Zygmund.Endpoint.rounding_mono (by positivity)
      ((Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2)).2 h)

public theorem lacunaryDyadicEndpoint : LacunaryDyadicEndpoint := by
  intro s A hs
  obtain ⟨B,hB,count⟩ := lacunaryRoundedWidth
  obtain ⟨C,hC,endpoint⟩ := Zygmund.WeightedFamilies.labelCountLogarithmicEndpoint_uniform
    (n := 2) (by decide) 3 s A 1 1 hs zero_le_one zero_le_one
  refine ⟨C * B, mul_pos hC hB, ?_⟩
  intro D w hw hA f hf lam hlam
  let E := roundedRectangles (d := fun _ : Fin 3 => 1) D lacunarySides
  have inGrid : E ⊆ Zygmund.DyadicFamilies.halfOpenGridRectangles (fun i => (D i).toProofGrid) := by
    rintro R ⟨k, _, hk⟩ i
    exact ⟨k i, hk i⟩
  have width : ∀ T : ℝ, 0 ≤ T → (LabelCounts.pairwiseWidthCount E ⌊T⌋₊ : ℝ) ≤
      B * (1+T) ^ (1:ℝ) * Real.log (Real.exp 1 + T) ^ (1:ℝ) := by
    intro T hT
    have hfloor := Nat.floor_le hT
    have hlog := Real.log_le_log (show 0 < Real.exp 1 + (⌊T⌋₊:ℝ) by positivity)
      (add_le_add (le_refl (Real.exp 1)) hfloor)
    have hn : 0 ≤ Real.log (Real.exp 1 + (⌊T⌋₊:ℝ)) :=
      Real.log_nonneg ((Real.one_le_exp zero_le_one).trans (le_add_of_nonneg_right (by positivity)))
    simp only [Real.rpow_one]
    exact (count D ⌊T⌋₊).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (by linarith : (⌊T⌋₊:ℝ)+1 ≤ 1+T) hB.le) hlog hn (by positivity))
  have result := 
    endpoint (fun _ => 1) (fun _ => by decide) (by decide) w hw.2 hw.1
      ((rectangularCharacteristic_eq_library s w).ge.trans hA) (fun i => (D i).toProofGrid) E inGrid B hB width f hf lam hlam
  dsimp only at result
  have meas : Zygmund.Weighted.weightedMeasure w = weightedMeasure w := rfl
  have maximal (x : Point (fun _ : Fin 3 => 1)) :
      Zygmund.Endpoint.Specification.setAverageMaximal (weightedMeasure w)
        Zygmund.RectangleGeometry.rectangleIco E f x =
      setAverageMaximal (weightedMeasure w) rectangleIco E f x := rfl
  simpa only [meas, maximal, iteratedLogGrowth, Real.rpow_one, mul_assoc] using result

end Zygmund.Proofs
