module

public import Zygmund.DependentSides.IndependentFactors.Interpolant
public import Zygmund.Continuous.SoriaEmbedding.DyadicScaleSelection
public import Zygmund.Continuous.SoriaEmbedding.ExponentialScaleSelection

/-!
# Soria's pair of maps realizes the prescribed sides (the example with two dependent sides sharing one free side)

For `φ(s, t) = t eᵗ e^{-6/s}` and `ψ(s, t) = t eᵗ ψ₀(s)` we prove that both maps are
nondecreasing in each variable, and the completion quoted from Soria's Proposition 6: for
every `0 < a < c < b < 1` there are `s, t` with `a ≤ s ≤ 2a`, `1/a ≤ t ≤ 6/a`,
`φ(s, t) = b` and `ψ(s, t) = c`.

The proof follows Soria. The ratio `g = ψ₀ / u`, `u(s) = e^{-6/s}`, is continuous, equals `1`
at the dyadic nodes and is at most `2^{k-1}` at `(3/2) 2^k`, so the first scale selector gives
`s ∈ [a, 2a]` with `g(s) = c/b`. The second scale selector then gives `t ∈ [1/a, 6/a]` with
`t eᵗ = b e^{6/s}`. Hence `φ(s, t) = b` and `ψ(s, t) = t eᵗ u(s) g(s) = b (c/b) = c`.
-/

public section

namespace Zygmund.DyadicFamilies.HalfOpen.Uncoupled

open Zygmund.DyadicFamilies.SoriaEmbedding

/-- `t ↦ t eᵗ` is nondecreasing on `(0, ∞)`. -/
theorem mul_exp_le_mul_exp {t t' : ℝ} (ht : 0 < t) (htt' : t ≤ t') :
    t * Real.exp t ≤ t' * Real.exp t' :=
  mul_le_mul htt' (Real.exp_le_exp.2 htt') (Real.exp_pos _).le (ht.le.trans htt')

/-- Soria's first map `φ(s, t) = t eᵗ e^{-6/s}` is nondecreasing in each variable. -/
theorem monotone_soriaPhi : Monotone soriaPhi := by
  intro p q hpq
  have hp1 : (0 : ℝ) < p.1 := p.1.2
  have hp2 : (0 : ℝ) < p.2 := p.2.2
  have h1 : (p.1 : ℝ) ≤ q.1 := hpq.1
  have h2 : (p.2 : ℝ) ≤ q.2 := hpq.2
  rw [← Subtype.coe_le_coe]
  show (p.2 : ℝ) * Real.exp p.2 * soriaU p.1 ≤ (q.2 : ℝ) * Real.exp q.2 * soriaU q.1
  exact mul_le_mul (mul_exp_le_mul_exp hp2 h2) (soriaU_le_of_le hp1 h1) (soriaU_pos _).le
    (mul_nonneg (hp2.le.trans h2) (Real.exp_pos _).le)

/-- Soria's second map `ψ(s, t) = t eᵗ ψ₀(s)` is nondecreasing in each variable. -/
theorem monotone_soriaPsi : Monotone soriaPsi := by
  intro p q hpq
  have hp1 : (0 : ℝ) < p.1 := p.1.2
  have hq1 : (0 : ℝ) < q.1 := q.1.2
  have hp2 : (0 : ℝ) < p.2 := p.2.2
  have h1 : (p.1 : ℝ) ≤ q.1 := hpq.1
  have h2 : (p.2 : ℝ) ≤ q.2 := hpq.2
  rw [← Subtype.coe_le_coe]
  show (p.2 : ℝ) * Real.exp p.2 * soriaPsi0 p.1 ≤ (q.2 : ℝ) * Real.exp q.2 * soriaPsi0 q.1
  exact mul_le_mul (mul_exp_le_mul_exp hp2 h2) (soriaPsi0_monotoneOn hp1 hq1 h1)
    (soriaPsi0_pos _).le (mul_nonneg (hp2.le.trans h2) (Real.exp_pos _).le)

/-- Soria's Proposition 6: Soria's pair realizes every pair of sides `0 < a < c < b < 1` with
`a ≤ s ≤ 2a` and `1/a ≤ t ≤ 6/a`. -/
theorem soria_realization : UncoupledRealization soriaPhi soriaPsi := by
  intro a b c ha hac hcb hb1
  have hb : 0 < b := ha.trans (hac.trans hcb)
  have hab : a < b := hac.trans hcb
  -- The value `y = c/b` of the ratio `g = ψ₀ / u` lies in `(a, 1)`.
  have hy1 : a < c / b := by
    rw [lt_div_iff₀ hb]
    have : a * b < a * 1 := mul_lt_mul_of_pos_left hb1 ha
    linarith
  have hy2 : c / b < 1 := by
    rw [div_lt_one hb]
    exact hcb
  -- First scale: `s ∈ [a, 2a]` with `ψ₀(s) / u(s) = c/b`.
  obtain ⟨s, hs, hgs⟩ :=
    exists_soria_first_scale_of_dyadic_values (g := fun s => soriaPsi0 s / soriaU s)
      continuousOn_soriaRatio soriaRatio_dyadic soriaRatio_mid_le ha hy1 hy2
  have hgs' : soriaPsi0 s / soriaU s = c / b := hgs
  -- Second scale: `t ∈ [1/a, 6/a]` with `t eᵗ = b e^{6/s}`.
  obtain ⟨t, ht1, ht2, hteq⟩ := exists_soria_second_scale ha hab hb1 hs.1 hs.2
  have hspos : 0 < s := lt_of_lt_of_le ha hs.1
  have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht1
  have hexp : Real.exp (6 / s) * soriaU s = 1 := by
    unfold soriaU
    rw [← Real.exp_add, show 6 / s + -6 / s = 0 by ring, Real.exp_zero]
  have hpsi : soriaPsi0 s = c / b * soriaU s :=
    (div_eq_iff (soriaU_pos s).ne').1 hgs'
  refine ⟨(⟨s, hspos⟩, ⟨t, htpos⟩), hs, ⟨ht1, ht2⟩, ?_, ?_⟩
  · -- `φ(s, t) = t eᵗ u(s) = b e^{6/s} u(s) = b`.
    show t * Real.exp t * soriaU s = b
    rw [hteq, mul_assoc, hexp, mul_one]
  · -- `ψ(s, t) = t eᵗ ψ₀(s) = b e^{6/s} (c/b) u(s) = c`.
    show t * Real.exp t * soriaPsi0 s = c
    rw [hteq, hpsi]
    calc b * Real.exp (6 / s) * (c / b * soriaU s)
        = c * (Real.exp (6 / s) * soriaU s) * (b / b) := by ring
      _ = c := by rw [hexp, div_self hb.ne']; ring

end Zygmund.DyadicFamilies.HalfOpen.Uncoupled
