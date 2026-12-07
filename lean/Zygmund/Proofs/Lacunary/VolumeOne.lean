module

public import Zygmund.Specification.LacunaryCounting
import Zygmund.Proofs.Maximal.LebesgueSeparatelyMonotone
import Zygmund.DependentSides.IndependentFactors.TensorLowerBounds
import Zygmund.Lacunary.Sharpness
import Zygmund.Lacunary.RoundedFamily
import Zygmund.Continuous.FamilyDoubling.Dilation
import Mathlib.Tactic

/-! # Volume-one rectangles, the iterated logarithm and the corner test -/

open Zygmund.Specification MeasureTheory
open scoped ENNReal Classical

namespace Zygmund.Proofs

private theorem volume_three_sides {R : Rectangle (fun _ : Fin 3 => 1)} {v : Fin 3 → ℝ}
    (h : HasSides R v) : volume (openRectangle R) = ENNReal.ofReal (v 0 * v 1 * v 2) := by
  have pos (i : Fin 3) : 0 < v i := (h i 0) ▸ sub_pos.mpr ((R i).lower_lt_upper 0)
  change volume (Zygmund.DyadicFamilies.Continuous.openRectangle R) = _
  rw [Zygmund.DyadicFamilies.HalfOpen.Uncoupled.volume_openRectangle_of_hasSides h]
  simp only [Fin.prod_univ_three, pow_one, ENNReal.ofReal_mul ((pos 0).le),
    mul_assoc, ENNReal.ofReal_mul (pos 1).le]

private theorem ratioVolume {R : Rectangle (fun _ : Fin 3 => 1)} {s r : ℝ}
    (hs : 0 < s) (hr : 0 < r) (h : HasSides R ![r*s, s/r, (s^2)⁻¹]) :
    volume (openRectangle R) = 1 := by
  rw [volume_three_sides h]
  change ENNReal.ofReal (r * s * (s / r) * (s ^ 2)⁻¹) = 1
  rw [show r * s * (s / r) * (s ^ 2)⁻¹ = 1 by field_simp]
  exact ENNReal.ofReal_one

public theorem lacunarySideLengthGeometry : LacunarySideLengthGeometry := by
  refine ⟨Zygmund.Lacunary.rpow_image_lacunaryLogScales, ?_⟩
  rintro R ⟨_, ⟨s, hs, j, _, rfl⟩, h⟩
  exact ratioVolume hs (show 0 < (2 : ℝ) ^ (2 ^ j : ℕ) by positivity) h

public theorem iteratedLogDoubling : IteratedLogDoubling := by
  open Zygmund.FamilyDoubling in
    exact ⟨iteratedLogOrlicz_monotoneOn, iteratedLogDilationConstant 2,
      zero_lt_one.trans_le (one_le_iteratedLogDilationConstant one_le_two),
      fun _ ht => iteratedLogOrlicz_mul_le one_le_two ht.le⟩

public theorem lacunaryCornerTest : LacunaryCornerTest := by
  intro N hN
  have h := Zygmund.Lacunary.lacunaryCube_levelSet_lower N hN
  have cube : Zygmund.Lacunary.testCube N = lacunaryTestCube N := by
    ext x
    change (x ∈ Set.univ.pi (fun _ : Fin 3 => Set.Ioo (0 : ℝ) ((2 : ℝ)^(-(N:ℤ))))) ↔
      (∀ i : Fin 3, 0 < x i ∧ x i < ((2 : ℝ)^N)⁻¹)
    simp [Set.mem_pi]
  rw [cube, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)] at h
  norm_num only [ENNReal.ofReal_ofNat] at h
  exact h

public theorem fullVolumeOneBenchmark : FullVolumeOneBenchmark := by
  let d : Fin 3 → ℕ := fun _ => 1
  let E := scaleRectangles (d := d) fullVolumeOneSideLengths
  have iffVol (R : Rectangle d) : R ∈ E ↔ volume (openRectangle R) = 1 := by
    constructor
    · rintro ⟨_, ⟨s, r, hs, hr, rfl⟩, h⟩
      exact ratioVolume hs hr h
    · intro hv
      let v (i : Fin 3) := (R i).upper 0 - (R i).lower 0
      have pos (i : Fin 3) : 0 < v i := sub_pos.mpr ((R i).lower_lt_upper 0)
      have sides : HasSides R v := by
        intro i j
        have hj : j = 0 := Subsingleton.elim _ _
        rw [hj]
      have prod : v 0 * v 1 * v 2 = 1 := by
        rw [volume_three_sides sides, ← ENNReal.ofReal_one] at hv
        exact (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (mul_nonneg (pos 0).le (pos 1).le) (pos 2).le) zero_le_one).mp hv
      let s := Real.sqrt (v 0 * v 1)
      have hs : 0 < s := Real.sqrt_pos.2 (mul_pos (pos 0) (pos 1))
      have sq : s ^ 2 = v 0 * v 1 := Real.sq_sqrt (mul_nonneg (pos 0).le (pos 1).le)
      refine ⟨v, ⟨s, v 0 / s, hs, div_pos (pos 0) hs, ?_⟩, sides⟩
      funext i
      fin_cases i
      · change v 0 = v 0 / s * s
        field_simp
      · change v 1 = s / (v 0 / s)
        field_simp [ne_of_gt (pos 0), ne_of_gt (pos 1), ne_of_gt hs]
        nlinarith
      · change v 2 = (s^2)⁻¹
        rw [sq]
        field_simp [ne_of_gt (pos 0), ne_of_gt (pos 1), ne_of_gt hs]
        nlinarith
  have hd (i : Fin 3) : 0 < d i := by decide
  have C := Zygmund.Proofs.FamilyEstimates.continuousMonotone
  have he : E = zygmundRectangles d (volumeOnePhiReal d) := by
    ext R
    rw [iffVol, C.volumeOneFamily 2 (by decide) d hd]
    exact ⟨fun h => ⟨fun i j k => congrArg (fun l => (R i).upper l - (R i).lower l)
      (Subsingleton.elim j k), h⟩, And.right⟩
  refine ⟨iffVol, ?_, ?_⟩
  · obtain ⟨K, hK, bound⟩ := C.nonincreasingEndpoint 2 3 (by decide)
    refine ⟨K, hK, ?_⟩
    change EndpointEstimate volume openRectangle E 2 K
    rw [he]
    exact bound d hd (by decide) _ (C.volumeOneAntitone 2 (by decide) d hd)
  · change EndpointPowerLowerBound volume openRectangle E 2
    rw [he]
    exact C.volumeOneSharp 2 (by decide) d hd

end Zygmund.Proofs
