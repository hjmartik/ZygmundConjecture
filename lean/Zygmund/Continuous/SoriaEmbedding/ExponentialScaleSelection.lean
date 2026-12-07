module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace Zygmund.DyadicFamilies.SoriaEmbedding

/-- The choice of the second scale in Soria's Proposition 6. -/
public theorem exists_soria_second_scale {a b s : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (has : a ≤ s) (hsa : s ≤ 2 * a) :
    ∃ t : ℝ, 1 / a ≤ t ∧ t ≤ 6 / a ∧ t * Real.exp t = b * Real.exp (6 / s) := by
  -- Soria's argument: with `h(t) = t e^t` and `u = 1/a`,
  --   `h(u) ≤ e^{2u} ≤ a e^{3u} ≤ b e^{6/s} ≤ e^{6u} ≤ h(6u)`,
  -- and the intermediate value theorem for `h` on `[u, 6u]` produces `t`.
  obtain ⟨u, hu_def⟩ : ∃ u : ℝ, u = 1 / a := ⟨_, rfl⟩
  rw [← hu_def]
  have ha0 : a ≠ 0 := ha.ne'
  have hs : 0 < s := lt_of_lt_of_le ha has
  have hb0 : 0 < b := ha.trans hab
  have ha1 : a < 1 := hab.trans hb
  have hu : 0 < u := by rw [hu_def]; exact one_div_pos.2 ha
  have hau : a * u = 1 := by rw [hu_def]; field_simp
  have h6 : 6 / a = 6 * u := by rw [hu_def]; ring
  -- Exponential form of `log (1/a) ≤ 1/a`.
  have hlog : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  -- `h(1/a) ≤ e^{2/a}`.
  have h1 : u * Real.exp u ≤ Real.exp (2 * u) :=
    calc u * Real.exp u ≤ Real.exp u * Real.exp u :=
          mul_le_mul_of_nonneg_right hlog (Real.exp_pos u).le
      _ = Real.exp (2 * u) := by rw [← Real.exp_add, show u + u = 2 * u by ring]
  -- `e^{2/a} ≤ a e^{3/a}`, again from `1/a ≤ e^{1/a}`.
  have hae : 1 ≤ a * Real.exp u :=
    calc (1 : ℝ) = a * u := hau.symm
      _ ≤ a * Real.exp u := mul_le_mul_of_nonneg_left hlog ha.le
  have h2 : Real.exp (2 * u) ≤ a * Real.exp (3 * u) :=
    calc Real.exp (2 * u) = 1 * Real.exp (2 * u) := (one_mul _).symm
      _ ≤ (a * Real.exp u) * Real.exp (2 * u) :=
          mul_le_mul_of_nonneg_right hae (Real.exp_pos _).le
      _ = a * Real.exp (3 * u) := by
          rw [mul_assoc, ← Real.exp_add, show u + 2 * u = 3 * u by ring]
  -- `a e^{3/a} ≤ b e^{6/s}`, using `a < b` and `s ≤ 2a`.
  have h36 : 3 * u ≤ 6 / s := by
    rw [le_div_iff₀ hs]
    nlinarith [mul_le_mul_of_nonneg_left hsa hu.le, hau]
  have h3 : a * Real.exp (3 * u) ≤ b * Real.exp (6 / s) :=
    calc a * Real.exp (3 * u) ≤ b * Real.exp (3 * u) :=
          mul_le_mul_of_nonneg_right hab.le (Real.exp_pos _).le
      _ ≤ b * Real.exp (6 / s) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h36) hb0.le
  -- `b e^{6/s} ≤ e^{6/a}`, using `b < 1` and `a ≤ s`.
  have h66 : 6 / s ≤ 6 * u := by
    rw [div_le_iff₀ hs]
    nlinarith [mul_le_mul_of_nonneg_left has hu.le, hau]
  have h4 : b * Real.exp (6 / s) ≤ Real.exp (6 * u) :=
    calc b * Real.exp (6 / s) ≤ 1 * Real.exp (6 / s) :=
          mul_le_mul_of_nonneg_right hb.le (Real.exp_pos _).le
      _ = Real.exp (6 / s) := one_mul _
      _ ≤ Real.exp (6 * u) := Real.exp_le_exp.2 h66
  -- `e^{6/a} ≤ h(6/a)`, since `6/a ≥ 1`.
  have h16 : 1 ≤ 6 * u := by nlinarith [mul_pos hu (sub_pos.2 ha1), hau]
  have h5 : Real.exp (6 * u) ≤ 6 * u * Real.exp (6 * u) :=
    calc Real.exp (6 * u) = 1 * Real.exp (6 * u) := (one_mul _).symm
      _ ≤ 6 * u * Real.exp (6 * u) :=
          mul_le_mul_of_nonneg_right h16 (Real.exp_pos _).le
  have hlow : u * Real.exp u ≤ b * Real.exp (6 / s) := h1.trans (h2.trans h3)
  have hup : b * Real.exp (6 / s) ≤ 6 * u * Real.exp (6 * u) := h4.trans h5
  -- Intermediate value theorem for the continuous function `h` on `[1/a, 6/a]`.
  have hle : u ≤ 6 * u := by linarith
  have hcont : ContinuousOn (fun t : ℝ => t * Real.exp t) (Set.Icc u (6 * u)) :=
    (by fun_prop : Continuous fun t : ℝ => t * Real.exp t).continuousOn
  obtain ⟨t, ⟨ht1, ht2⟩, hteq⟩ := intermediate_value_Icc hle hcont ⟨hlow, hup⟩
  refine ⟨t, ht1, ?_, hteq⟩
  rw [h6]
  exact ht2

end Zygmund.DyadicFamilies.SoriaEmbedding
