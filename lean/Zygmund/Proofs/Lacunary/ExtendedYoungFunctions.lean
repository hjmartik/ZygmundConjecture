module

public import Zygmund.Specification.Main.Lacunary
import Zygmund.Lacunary.IteratedLogarithm
import Zygmund.Lacunary.Sharpness
import Mathlib.Tactic

/-! # The sharp lacunary endpoint for extended-valued Young functions -/

namespace Zygmund.Proofs.FamilyEstimates

open Zygmund.Specification MeasureTheory Filter
open scoped BigOperators Classical ENNReal

/-- Eventual Young-function necessity when infinite values are allowed. -/
public theorem extendedYoungSharpness :
    Zygmund.Specification.LacunarySharpnessExtended := by
  intro Θ hΘ₀ hΘ hest
  obtain ⟨B, hB, hbound⟩ := hest
  by_cases hinf : ∃ a : ℝ, 0 ≤ a ∧ Θ a = ⊤
  · -- Beyond a nonnegative point where `Θ` is infinite, monotonicity gives `Θ = ⊤`.
    obtain ⟨a, ha, hatop⟩ := hinf
    refine ⟨1, one_pos, a, ha, fun t ht => ?_⟩
    have hle : Θ a ≤ Θ t := hΘ ha (ha.trans ht) ht
    rw [hatop, top_le_iff] at hle
    rw [hle]
    exact le_top
  · -- `Θ` is finite on the nonnegative axis: pass to its real part.
    push Not at hinf
    have hΦ₀ : (fun t : ℝ => (Θ t).toReal) 0 = 0 := by
      show (Θ 0).toReal = 0
      rw [hΘ₀, ENNReal.toReal_zero]
    have hΦ : MonotoneOn (fun t : ℝ => (Θ t).toReal) (Set.Ici 0) := by
      intro x hx y hy hxy
      exact ENNReal.toReal_mono (hinf y hy) (hΘ hx hy hxy)
    have hbd : WeakEndpoint volume openRectangle lacunaryFamily
        (fun t : ℝ => (Θ t).toReal) B := by
      intro f hf lam hlam
      refine (hbound f hf lam hlam).trans_eq ?_
      congr 1
      refine lintegral_congr fun x => ?_
      exact (ENNReal.ofReal_toReal (hinf _ (div_nonneg (abs_nonneg _) hlam.le))).symm
    obtain ⟨c, hc, t₁, ht₁⟩ :=
      Zygmund.Lacunary.lacunaryEndpoint_sharpGrowth (fun t : ℝ => (Θ t).toReal)
        hΦ₀ hΦ ⟨B, hB, hbd⟩
    refine ⟨c, hc, max t₁ 0, le_max_right _ _, fun t ht => ?_⟩
    have h1 := ht₁ t ((le_max_left _ _).trans ht)
    have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
    exact (ENNReal.ofReal_le_ofReal h1).trans (ENNReal.ofReal_toReal (hinf t ht0)).le

end Zygmund.Proofs.FamilyEstimates
