module

public import Zygmund.Lacunary.Geometry

public section

open MeasureTheory
open scoped ENNReal

namespace Zygmund.Lacunary

/-- The union of the corners has the exact volume given by the parameter count.
Every point in it has a permitted rectangle whose average exceeds the test threshold. -/
theorem corner_cube_test (N : ℕ) (hN : 16 ≤ N) :
    volume (⋃ i : CornerIndex N, testCorner i) =
      (((N / 4 + 1) * Nat.log 2 (N / 4) : ℕ) : ℝ≥0∞) / 8 ∧
    (⋃ i : CornerIndex N, testCorner i) ⊆
      {x | ∃ (s : ℝ) (j : ℕ), 0 < s ∧ 1 ≤ j ∧
        x ∈ lacunaryRectangle s j ∧
        ((2 : ℝ≥0∞) ^ (3 * N + 1))⁻¹ <
          volume (testCube N ∩ lacunaryRectangle s j) / volume (lacunaryRectangle s j)} := by
  classical
  obtain ⟨_, hrectangles, hdisj, hcube⟩ := corner_geometry N hN
  constructor
  · have hmeas (i : CornerIndex N) : MeasurableSet (testCorner i) := by
      rw [testCorner]
      exact MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)
    have hvolume (i : CornerIndex N) : volume (testCorner i) = (1 : ℝ≥0∞) / 8 :=
      (hrectangles i).2.2.2.2
    have hcard : Fintype.card (CornerIndex N) = (N / 4 + 1) * Nat.log 2 (N / 4) := by
      simp only [CornerIndex, Fintype.card_prod, Fintype.card_fin]
    rw [measure_iUnion hdisj hmeas, tsum_fintype]
    simp only [hvolume, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard,
      div_eq_mul_inv, one_mul]
  · intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hrect, hcubeSub, hcornerSub, hrectVol, _⟩ := hrectangles i
    refine ⟨(2 : ℝ) ^ i.1.val, i.2.val + 1, by positivity,
      Nat.succ_le_succ (Nat.zero_le _), ?_, ?_⟩
    · rw [← hrect]
      exact hcornerSub hi
    · rw [← hrect, Set.inter_eq_left.mpr hcubeSub, hrectVol, div_one, hcube]
      rw [ENNReal.inv_lt_inv]
      have hpow : (2 : ℕ) ^ (3 * N) < (2 : ℕ) ^ (3 * N + 1) := by
        rw [pow_succ]
        have hpos : 0 < (2 : ℕ) ^ (3 * N) := by positivity
        omega
      exact_mod_cast hpow

end Zygmund.Lacunary
