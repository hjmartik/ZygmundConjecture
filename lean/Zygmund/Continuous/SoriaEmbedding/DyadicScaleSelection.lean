module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

namespace Zygmund.DyadicFamilies.SoriaEmbedding

/-- The dyadic interval and intermediate value argument in Soria's Lemma 4. -/
public theorem exists_soria_first_scale_of_dyadic_values
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ioi 0))
    (hdyadic : ∀ k : ℤ, g ((2 : ℝ) ^ k) = 1)
    (hmid : ∀ k : ℤ, g ((3 / 2 : ℝ) * (2 : ℝ) ^ k) ≤ (2 : ℝ) ^ (k - 1))
    {a y : ℝ} (ha : 0 < a) (hay : a < y) (hy : y < 1) :
    ∃ s ∈ Set.Icc a (2 * a), g s = y := by
  -- Choose `j : ℤ` with `2^(j - 1) < a ≤ 2^j`.
  obtain ⟨n, hlt, hle⟩ := exists_mem_Ioc_zpow ha (by norm_num : (1 : ℝ) < 2)
  let j : ℤ := n + 1
  have hlow : (2 : ℝ) ^ (j - 1) < a := by
    have hj : j - 1 = n := add_sub_cancel_right n 1
    rwa [hj]
  have hhigh : a ≤ (2 : ℝ) ^ j := hle
  have h2pos : ∀ k : ℤ, (0 : ℝ) < (2 : ℝ) ^ k :=
    fun k => zpow_pos (by norm_num : (0 : ℝ) < 2) k
  have h2step : ∀ k : ℤ, (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := fun k => by
    calc
      (2 : ℝ) ^ k = (2 : ℝ) ^ ((k - 1) + 1) := by rw [sub_add_cancel]
      _ = (2 : ℝ) ^ (k - 1) * 2 := by rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
      _ = 2 * (2 : ℝ) ^ (k - 1) := mul_comm _ _
  have h2j : (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (j - 1) := h2step j
  have hIcc_pos : Set.Icc a (2 * a) ⊆ Set.Ioi 0 := fun _ hx => lt_of_lt_of_le ha hx.1
  -- Either `I₁ = [(3/2)·2^(j - 1), 2^j]` or `I₂ = [2^j, (3/2)·2^j]` lies in `[a, 2a]`.
  by_cases hcase : a ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ (j - 1)
  · have hI₁_le : (3 / 2 : ℝ) * (2 : ℝ) ^ (j - 1) ≤ (2 : ℝ) ^ j := by
      linarith [h2j, h2pos (j - 1)]
    have hsub_Icc :
        Set.Icc ((3 / 2 : ℝ) * (2 : ℝ) ^ (j - 1)) ((2 : ℝ) ^ j) ⊆ Set.Icc a (2 * a) :=
      Set.Icc_subset_Icc hcase (by linarith [h2j, hlow])
    have hy_mem :
        y ∈ Set.Icc (g ((3 / 2 : ℝ) * (2 : ℝ) ^ (j - 1))) (g ((2 : ℝ) ^ j)) :=
      ⟨by linarith [hmid (j - 1), h2step (j - 1), h2pos (j - 1 - 1), hlow, hay],
       by linarith [hdyadic j, hy]⟩
    obtain ⟨s, hs, hgs⟩ :=
      intermediate_value_Icc hI₁_le (hg.mono (hsub_Icc.trans hIcc_pos)) hy_mem
    exact ⟨s, hsub_Icc hs, hgs⟩
  · have hcase' : (3 / 2 : ℝ) * (2 : ℝ) ^ (j - 1) < a := not_le.mp hcase
    have hI₂_le : (2 : ℝ) ^ j ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ j := by
      linarith [h2pos j]
    have hsub_Icc :
        Set.Icc ((2 : ℝ) ^ j) ((3 / 2 : ℝ) * (2 : ℝ) ^ j) ⊆ Set.Icc a (2 * a) :=
      Set.Icc_subset_Icc hhigh (by linarith [h2j, hcase'])
    have hy_mem :
        y ∈ Set.Icc (g ((3 / 2 : ℝ) * (2 : ℝ) ^ j)) (g ((2 : ℝ) ^ j)) :=
      ⟨by linarith [hmid j, hlow, hay],
       by linarith [hdyadic j, hy]⟩
    obtain ⟨s, hs, hgs⟩ :=
      intermediate_value_Icc' hI₂_le (hg.mono (hsub_Icc.trans hIcc_pos)) hy_mem
    exact ⟨s, hsub_Icc hs, hgs⟩

end Zygmund.DyadicFamilies.SoriaEmbedding
