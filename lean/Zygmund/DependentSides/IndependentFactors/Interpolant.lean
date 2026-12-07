module

public import Zygmund.Continuous.PrescribedCover
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Soria's interpolant and the two uncoupled sides (the example with two dependent sides sharing one free side)

Let `φ, ψ : (0, ∞)² → (0, ∞)` be nondecreasing in each variable. The family of
the example with two dependent sides sharing one free side consists of the open rectangles with side lengths
`(s, t, φ(s, t), ψ(s, t))`, and the larger family `𝓡⁺` adjoins a free fifth side `u`.

The lower bounds use
`φ(s, t) = t eᵗ e^{-6/s}` and `ψ(s, t) = t eᵗ ψ₀(s)`, where `ψ₀` is Soria's interpolant of
`u(s) = e^{-6/s}`: on each dyadic interval `[2^k, 2^{k+1}]`, `ψ₀` equals `u(2^k)` on the first
half-step `[2^k, (3/2) 2^k]` and is linear from `u(2^k)` at `(3/2) 2^k` to `u(2^{k+1})` at
`2^{k+1}`.

This module defines these objects and states the statements of the example with two dependent sides sharing one free side.
-/

open MeasureTheory

@[expose] public section

namespace Zygmund.DyadicFamilies.HalfOpen.Uncoupled

open Zygmund.RectangleGeometry Zygmund.Weighted Zygmund.DyadicFamilies.Continuous
  Zygmund.Endpoint.Specification

noncomputable section

/-! ## Soria's interpolant -/

/-- The function `u(s) = e^{-6/s}` interpolated by `ψ₀`. -/
def soriaU (s : ℝ) : ℝ := Real.exp (-6 / s)

/-- The position of `s` in its dyadic interval `[2^k, 2^{k+1})`, `k = ⌊log₂ s⌋`, measured
from the midpoint `(3/2) 2^k` in units of the half-step `2^{k-1}` and clamped to `[0, 1]`:
it is `0` on `[2^k, (3/2) 2^k]` and rises linearly to `1` at `2^{k+1}`. -/
def soriaWeight (s : ℝ) : ℝ :=
  min 1 (max 0 ((s - 3 / 2 * (2 : ℝ) ^ Int.log 2 s) / (2 : ℝ) ^ (Int.log 2 s - 1)))

/-- Soria's interpolant `ψ₀`: for `2^k ≤ s < 2^{k+1}`,
`ψ₀(s) = (1 - θ) u(2^k) + θ u(2^{k+1})`, where `θ = soriaWeight s`. Thus
`ψ₀(2^k) = ψ₀((3/2) 2^k) = u(2^k)` and `ψ₀` is linear on `[(3/2) 2^k, 2^{k+1}]`. -/
def soriaPsi0 (s : ℝ) : ℝ :=
  (1 - soriaWeight s) * soriaU ((2 : ℝ) ^ Int.log 2 s) +
    soriaWeight s * soriaU ((2 : ℝ) ^ (Int.log 2 s + 1))

theorem soriaWeight_nonneg (s : ℝ) : 0 ≤ soriaWeight s :=
  le_min zero_le_one (le_max_left _ _)

theorem soriaWeight_le_one (s : ℝ) : soriaWeight s ≤ 1 :=
  min_le_left _ _

/-- `ψ₀` is positive: it is a convex combination of two values of `u`. -/
theorem soriaPsi0_pos (s : ℝ) : 0 < soriaPsi0 s := by
  have h0 := soriaWeight_nonneg s
  have h1 := soriaWeight_le_one s
  have hu1 : 0 < soriaU ((2 : ℝ) ^ Int.log 2 s) := Real.exp_pos _
  have hu2 : 0 < soriaU ((2 : ℝ) ^ (Int.log 2 s + 1)) := Real.exp_pos _
  unfold soriaPsi0
  rcases eq_or_lt_of_le h1 with h | h
  · rw [h]; simpa using hu2
  · have : 0 < 1 - soriaWeight s := by linarith
    positivity

/-! ## Properties of Soria's interpolant -/

/-- `u` is positive. -/
theorem soriaU_pos (s : ℝ) : 0 < soriaU s :=
  Real.exp_pos _

/-- `u(s) = e^{-6/s}` is nondecreasing on `(0, ∞)`. -/
theorem soriaU_le_of_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : soriaU x ≤ soriaU y := by
  unfold soriaU
  apply Real.exp_le_exp.2
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (by norm_num) hx hxy

/-- `u(2^k) ≤ u(2^{k+1})`. -/
theorem soriaU_zpow_le_succ (k : ℤ) : soriaU ((2 : ℝ) ^ k) ≤ soriaU ((2 : ℝ) ^ (k + 1)) :=
  soriaU_le_of_le (zpow_pos (by norm_num) k)
    (zpow_le_zpow_right₀ (by norm_num) (by omega))

/-- `u` is continuous on `(0, ∞)`. -/
theorem continuousOn_soriaU : ContinuousOn soriaU (Set.Ioi 0) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  show ContinuousAt (fun s : ℝ => Real.exp (-6 / s)) x
  exact (continuousAt_const.div continuousAt_id (ne_of_gt hx)).rexp

/-- The dyadic interval of `s`: if `2^k ≤ s < 2^{k+1}`, then `⌊log₂ s⌋ = k`. -/
theorem soria_int_log_eq {k : ℤ} {s : ℝ} (h1 : (2 : ℝ) ^ k ≤ s) (h2 : s < (2 : ℝ) ^ (k + 1)) :
    Int.log 2 s = k := by
  have hs : 0 < s := lt_of_lt_of_le (zpow_pos (by norm_num) k) h1
  apply le_antisymm
  · have := (Int.lt_zpow_iff_log_lt (R := ℝ) (b := 2) (by norm_num) (x := k + 1) hs).1
      (by exact_mod_cast h2)
    omega
  · exact (Int.zpow_le_iff_le_log (R := ℝ) (b := 2) (by norm_num) hs).1 (by exact_mod_cast h1)

/-- On `[2^k, 2^{k+1})` the interpolation parameter is `max 0 ((s - (3/2) 2^k) / 2^{k-1})`;
the upper clamp is inactive there. -/
theorem soriaWeight_of_mem {k : ℤ} {s : ℝ} (h1 : (2 : ℝ) ^ k ≤ s)
    (h2 : s < (2 : ℝ) ^ (k + 1)) :
    soriaWeight s = max 0 ((s - 3 / 2 * (2 : ℝ) ^ k) / (2 : ℝ) ^ (k - 1)) := by
  unfold soriaWeight
  rw [soria_int_log_eq h1 h2]
  apply min_eq_right
  apply max_le zero_le_one
  have hk1 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by
    rw [zpow_add_one₀ two_ne_zero]; ring
  have hkm : (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ k / 2 := by
    rw [zpow_sub_one₀ two_ne_zero]; ring
  rw [div_le_one (zpow_pos (by norm_num) _), hkm]
  linarith

/-- `ψ₀(s) = u(2^k) + θ (u(2^{k+1}) - u(2^k))` with `k = ⌊log₂ s⌋` and `θ = soriaWeight s`. -/
theorem soriaPsi0_eq_add (s : ℝ) :
    soriaPsi0 s = soriaU ((2 : ℝ) ^ Int.log 2 s) +
      soriaWeight s * (soriaU ((2 : ℝ) ^ (Int.log 2 s + 1)) - soriaU ((2 : ℝ) ^ Int.log 2 s)) := by
  unfold soriaPsi0; ring

/-- `ψ₀(s)` lies above the value of `u` at the left end of the dyadic interval of `s`. -/
theorem soriaU_le_soriaPsi0 (s : ℝ) : soriaU ((2 : ℝ) ^ Int.log 2 s) ≤ soriaPsi0 s := by
  rw [soriaPsi0_eq_add]
  have := mul_nonneg (soriaWeight_nonneg s) (sub_nonneg.2 (soriaU_zpow_le_succ (Int.log 2 s)))
  linarith

/-- `ψ₀(s)` lies below the value of `u` at the right end of the dyadic interval of `s`. -/
theorem soriaPsi0_le_soriaU (s : ℝ) : soriaPsi0 s ≤ soriaU ((2 : ℝ) ^ (Int.log 2 s + 1)) := by
  rw [soriaPsi0_eq_add]
  have := mul_le_of_le_one_left (sub_nonneg.2 (soriaU_zpow_le_succ (Int.log 2 s)))
    (soriaWeight_le_one s)
  linarith

/-- `ψ₀` is flat on the first half-step: `ψ₀(s) = u(2^k)` for `2^k ≤ s ≤ (3/2) 2^k`. -/
theorem soriaPsi0_of_mem_flat (k : ℤ) {s : ℝ}
    (hs : s ∈ Set.Icc ((2 : ℝ) ^ k) (3 / 2 * (2 : ℝ) ^ k)) : soriaPsi0 s = soriaU ((2 : ℝ) ^ k) := by
  have hk := zpow_pos (by norm_num : (0 : ℝ) < 2) k
  have hkm := zpow_pos (by norm_num : (0 : ℝ) < 2) (k - 1)
  have h2 : s < (2 : ℝ) ^ (k + 1) := by
    rw [zpow_add_one₀ two_ne_zero]; linarith [hs.2]
  have hw : soriaWeight s = 0 := by
    rw [soriaWeight_of_mem hs.1 h2]
    apply max_eq_left
    rw [div_le_iff₀ hkm, zero_mul]
    linarith [hs.2]
  rw [soriaPsi0_eq_add, hw, soria_int_log_eq hs.1 h2]
  ring

/-- `ψ₀` is linear on the second half-step: from `u(2^k)` at `(3/2) 2^k` to `u(2^{k+1})` at
`2^{k+1}`. -/
theorem soriaPsi0_of_mem_linear (k : ℤ) {s : ℝ}
    (hs : s ∈ Set.Icc (3 / 2 * (2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))) :
    soriaPsi0 s = soriaU ((2 : ℝ) ^ k) + (s - 3 / 2 * (2 : ℝ) ^ k) / (2 : ℝ) ^ (k - 1) *
      (soriaU ((2 : ℝ) ^ (k + 1)) - soriaU ((2 : ℝ) ^ k)) := by
  have hk := zpow_pos (by norm_num : (0 : ℝ) < 2) k
  have hkm := zpow_pos (by norm_num : (0 : ℝ) < 2) (k - 1)
  have hk1 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by
    rw [zpow_add_one₀ two_ne_zero]; ring
  have hkm' : (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ k / 2 := by
    rw [zpow_sub_one₀ two_ne_zero]; ring
  rcases eq_or_lt_of_le hs.2 with heq | hlt
  · -- At the right end `s = 2^{k+1}` the interpolant has reached `u(2^{k+1})`.
    have hflat : soriaPsi0 s = soriaU ((2 : ℝ) ^ (k + 1)) :=
      soriaPsi0_of_mem_flat (k + 1) ⟨heq.ge, by rw [heq]; linarith⟩
    have hone : (s - 3 / 2 * (2 : ℝ) ^ k) / (2 : ℝ) ^ (k - 1) = 1 := by
      rw [div_eq_one_iff_eq hkm.ne', heq, hk1, hkm']
      ring
    rw [hflat, hone]
    ring
  · have h1 : (2 : ℝ) ^ k ≤ s := by linarith [hs.1]
    have hw : soriaWeight s = (s - 3 / 2 * (2 : ℝ) ^ k) / (2 : ℝ) ^ (k - 1) := by
      rw [soriaWeight_of_mem h1 hlt]
      exact max_eq_right (div_nonneg (by linarith [hs.1]) hkm.le)
    rw [soriaPsi0_eq_add, hw, soria_int_log_eq h1 hlt]

/-- On each closed dyadic interval `[2^j, 2^{j+1}]`, `ψ₀` agrees with the continuous function
`u(2^j) + max(0, (s - (3/2) 2^j) / 2^{j-1}) (u(2^{j+1}) - u(2^j))`. -/
theorem soriaPsi0_eq_piece (j : ℤ) {s : ℝ}
    (hs : s ∈ Set.Icc ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1))) :
    soriaPsi0 s = soriaU ((2 : ℝ) ^ j) + max 0 ((s - 3 / 2 * (2 : ℝ) ^ j) / (2 : ℝ) ^ (j - 1)) *
      (soriaU ((2 : ℝ) ^ (j + 1)) - soriaU ((2 : ℝ) ^ j)) := by
  have hpos := zpow_pos (by norm_num : (0 : ℝ) < 2) (j - 1)
  rcases le_total s (3 / 2 * (2 : ℝ) ^ j) with h | h
  · rw [soriaPsi0_of_mem_flat j ⟨hs.1, h⟩, max_eq_left]
    · ring
    · rw [div_le_iff₀ hpos, zero_mul]; linarith
  · rw [soriaPsi0_of_mem_linear j ⟨h, hs.2⟩, max_eq_right (div_nonneg (by linarith) hpos.le)]

/-- `ψ₀` is nondecreasing on `(0, ∞)`. Within one dyadic interval this is the monotonicity of
the interpolation parameter; across intervals, `ψ₀(x) ≤ u(2^{k+1}) ≤ u(2^l) ≤ ψ₀(y)`. -/
theorem soriaPsi0_monotoneOn : MonotoneOn soriaPsi0 (Set.Ioi 0) := by
  intro x hx y _ hxy
  have hx' : (0 : ℝ) < x := hx
  have hlog : Int.log 2 x ≤ Int.log 2 y := Int.log_mono_right hx' hxy
  rcases eq_or_lt_of_le hlog with heq | hlt
  · have hw : soriaWeight x ≤ soriaWeight y := by
      unfold soriaWeight
      rw [heq]
      gcongr
    have hD := sub_nonneg.2 (soriaU_zpow_le_succ (Int.log 2 y))
    have := mul_le_mul_of_nonneg_right hw hD
    rw [soriaPsi0_eq_add x, soriaPsi0_eq_add y, heq]
    linarith
  · calc soriaPsi0 x ≤ soriaU ((2 : ℝ) ^ (Int.log 2 x + 1)) := soriaPsi0_le_soriaU x
      _ ≤ soriaU ((2 : ℝ) ^ Int.log 2 y) :=
          soriaU_le_of_le (zpow_pos (by norm_num) _)
            (zpow_le_zpow_right₀ (by norm_num) (by omega))
      _ ≤ soriaPsi0 y := soriaU_le_soriaPsi0 y

/-- `ψ₀` is continuous on `(0, ∞)`: near a point of `(2^k, 2^{k+1})` it agrees with one
piece formula, and at a node `2^k` the pieces of `[2^{k-1}, 2^k]` and `[2^k, 2^{k+1}]` give
left and right continuity. -/
theorem continuousOn_soriaPsi0 : ContinuousOn soriaPsi0 (Set.Ioi 0) := by
  intro x hx
  have hx' : (0 : ℝ) < x := hx
  apply ContinuousAt.continuousWithinAt
  have h1 : (2 : ℝ) ^ Int.log 2 x ≤ x := by
    have := Int.zpow_log_le_self (R := ℝ) (b := 2) (by norm_num) hx'
    exact_mod_cast this
  have h2 : x < (2 : ℝ) ^ (Int.log 2 x + 1) := by
    have := Int.lt_zpow_succ_log_self (R := ℝ) (b := 2) (by norm_num) x
    exact_mod_cast this
  generalize Int.log 2 x = k at h1 h2
  have hcont : ∀ j : ℤ, Continuous fun s : ℝ => soriaU ((2 : ℝ) ^ j) +
      max 0 ((s - 3 / 2 * (2 : ℝ) ^ j) / (2 : ℝ) ^ (j - 1)) *
        (soriaU ((2 : ℝ) ^ (j + 1)) - soriaU ((2 : ℝ) ^ j)) := fun j =>
    continuous_const.add
      ((continuous_const.max ((continuous_id.sub continuous_const).div_const _)).mul
        continuous_const)
  rw [continuousAt_iff_continuous_left_right]
  constructor
  · rcases eq_or_lt_of_le h1 with heq | hlt
    · -- `x = 2^k` is a node: use the piece of `[2^{k-1}, 2^k]`.
      have hm : (2 : ℝ) ^ (k - 1) < x := by
        rw [← heq]; exact zpow_lt_zpow_right₀ (by norm_num) (by omega)
      have hk' : k - 1 + 1 = k := by ring
      refine ((hcont (k - 1)).continuousWithinAt).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [Ioc_mem_nhdsLE hm] with s hs
        apply soriaPsi0_eq_piece (k - 1)
        rw [hk', heq]
        exact ⟨hs.1.le, hs.2⟩
      · apply soriaPsi0_eq_piece (k - 1)
        rw [hk', heq]
        exact ⟨hm.le, le_rfl⟩
    · refine ((hcont k).continuousWithinAt).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [Ioc_mem_nhdsLE hlt] with s hs
        exact soriaPsi0_eq_piece k ⟨hs.1.le, hs.2.trans h2.le⟩
      · exact soriaPsi0_eq_piece k ⟨h1, h2.le⟩
  · refine ((hcont k).continuousWithinAt).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [Ico_mem_nhdsGE h2] with s hs
      exact soriaPsi0_eq_piece k ⟨h1.trans hs.1, hs.2.le⟩
    · exact soriaPsi0_eq_piece k ⟨h1, h2.le⟩

/-- The ratio `g = ψ₀ / u` equals `1` at the dyadic nodes. -/
theorem soriaRatio_dyadic (k : ℤ) : soriaPsi0 ((2 : ℝ) ^ k) / soriaU ((2 : ℝ) ^ k) = 1 := by
  have hk := zpow_pos (by norm_num : (0 : ℝ) < 2) k
  rw [soriaPsi0_of_mem_flat k ⟨le_rfl, by linarith⟩]
  exact div_self (soriaU_pos _).ne'

/-- The ratio `g = ψ₀ / u` at the intermediate node: `g((3/2) 2^k) = e^{-2/2^k}`. -/
theorem soriaRatio_mid (k : ℤ) :
    soriaPsi0 (3 / 2 * (2 : ℝ) ^ k) / soriaU (3 / 2 * (2 : ℝ) ^ k) = Real.exp (-2 / (2 : ℝ) ^ k) := by
  have hk := zpow_pos (by norm_num : (0 : ℝ) < 2) k
  rw [soriaPsi0_of_mem_flat k ⟨by linarith, le_rfl⟩]
  unfold soriaU
  rw [← Real.exp_sub]
  congr 1
  field_simp
  ring

/-- `g((3/2) 2^k) ≤ 2^{k-1}`: with `x = 2/2^k`, this is `e^{-x} ≤ 1/x`, i.e. `x ≤ e^x`. -/
theorem soriaRatio_mid_le (k : ℤ) :
    soriaPsi0 (3 / 2 * (2 : ℝ) ^ k) / soriaU (3 / 2 * (2 : ℝ) ^ k) ≤ (2 : ℝ) ^ (k - 1) := by
  rw [soriaRatio_mid]
  have hk := zpow_pos (by norm_num : (0 : ℝ) < 2) k
  have hx : (0 : ℝ) < 2 / (2 : ℝ) ^ k := by positivity
  have h1 : (2 : ℝ) ^ (k - 1) = 1 / (2 / (2 : ℝ) ^ k) := by
    rw [zpow_sub_one₀ two_ne_zero, one_div_div]; ring
  have h2 : (-2 : ℝ) / (2 : ℝ) ^ k = -(2 / (2 : ℝ) ^ k) := by ring
  rw [h1, h2, Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le hx (by linarith [Real.add_one_le_exp (2 / (2 : ℝ) ^ k)])

/-- The ratio `g = ψ₀ / u` is continuous on `(0, ∞)`. -/
theorem continuousOn_soriaRatio : ContinuousOn (fun s => soriaPsi0 s / soriaU s) (Set.Ioi 0) :=
  continuousOn_soriaPsi0.div continuousOn_soriaU fun x _ => (soriaU_pos x).ne'

/-! ## The pair of maps -/

/-- Soria's first map `φ(s, t) = t eᵗ e^{-6/s}`. -/
def soriaPhi (st : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ)) : Set.Ioi (0 : ℝ) :=
  ⟨(st.2 : ℝ) * Real.exp st.2 * soriaU st.1, by
    have h := st.2.2
    have : 0 < soriaU st.1 := Real.exp_pos _
    simp only [Set.mem_Ioi] at h ⊢
    positivity⟩

/-- Soria's second map `ψ(s, t) = t eᵗ ψ₀(s)`. -/
def soriaPsi (st : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ)) : Set.Ioi (0 : ℝ) :=
  ⟨(st.2 : ℝ) * Real.exp st.2 * soriaPsi0 st.1, by
    have h := st.2.2
    have := soriaPsi0_pos st.1
    simp only [Set.mem_Ioi] at h ⊢
    positivity⟩

/-! ## The families of the example with two dependent sides sharing one free side -/

/-- The side-length tuples `S = {(s, t, φ(s, t), ψ(s, t)) : s, t > 0}`. -/
def uncoupledScales (phi psi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)) :
    Set (Fin 4 → ℝ) :=
  Set.range fun st : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) =>
    ![(st.1 : ℝ), st.2, phi st, psi st]

/-- The side-length tuples `S × (0, ∞)` of `𝓡⁺ = 𝓡(S × (0, ∞))`: the first four sides form a
tuple of `S` and the fifth side is an arbitrary positive number. -/
def uncoupledFreeScales (phi psi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)) :
    Set (Fin 5 → ℝ) :=
  {v | Fin.init v ∈ uncoupledScales phi psi ∧ 0 < v (Fin.last 4)}

/-! ## Contracts of the example with two dependent sides sharing one free side -/

/-- The completion in Soria's Proposition 6: for every `0 < a < c < b < 1` there are `s, t`
with `a ≤ s ≤ 2a`, `1/a ≤ t ≤ 6/a`, `φ(s, t) = b` and `ψ(s, t) = c`. -/
def UncoupledRealization (phi psi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)) :
    Prop :=
  ∀ a b c : ℝ, 0 < a → a < c → c < b → b < 1 →
    ∃ st : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ), (st.1 : ℝ) ∈ Set.Icc a (2 * a) ∧
      (st.2 : ℝ) ∈ Set.Icc (1 / a) (6 / a) ∧ (phi st : ℝ) = b ∧ (psi st : ℝ) = c

/-- The strong bound with power growth in p′ on the whole range `1 < p < ∞`: `‖M_{G,μ} f‖_{L^p(μ)} ≤ C (p')^β ‖f‖_{L^p(μ)}`
for every `μ`-measurable `f`, where `p' = p/(p-1)`. -/
def StrongBoundAllExponents {m : ℕ} {d : Fin m → ℕ} (μ : Measure (Point d))
    (S : Rectangle d → Set (Point d)) (G : Set (Rectangle d)) (β C : ℝ) : Prop :=
  ∀ p : ℝ, 1 < p → ∀ f : Point d → ℝ, AEMeasurable f μ →
    eLpNorm (setAverageMaximal μ S G f) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (C * (p / (p - 1)) ^ β) * eLpNorm f (ENNReal.ofReal p) μ

/-- The example with two dependent sides sharing one free side, upper bounds for `𝓡(S)` (`r = 2`): for coordinatewise
nondecreasing `φ, ψ` and `dμ = ϱ dx` with `[ϱ]_{A_s} ≤ A`, the endpoint estimate with power `2`
and the strong estimate with power `3` for `1 < p < ∞`, with a constant depending only on
`d, s, A`. -/
def UncoupledSoriaUpper : Prop :=
  ∀ d : Fin 4 → ℕ, (∀ i, 0 < d i) → ∀ s A : ℝ, 1 < s → ∃ C : ℝ,
    ∀ phi psi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ), Monotone phi → Monotone psi →
      ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        EndpointBound (weightedMeasure w) openRectangle
            (scaleRectangles (uncoupledScales phi psi)) 2 C ∧
          StrongBoundAllExponents (weightedMeasure w) openRectangle
            (scaleRectangles (uncoupledScales phi psi)) 3 C

/-- The example with two dependent sides sharing one free side, upper bounds for `𝓡⁺ = 𝓡(S × (0, ∞))` (`r = 3`): the endpoint
estimate with power `3` and the strong estimate with power `4` for `1 < p < ∞`, uniformly in
`φ, ψ`. -/
def UncoupledSoriaFreeUpper : Prop :=
  ∀ d : Fin 5 → ℕ, (∀ i, 0 < d i) → ∀ s A : ℝ, 1 < s → ∃ C : ℝ,
    ∀ phi psi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ), Monotone phi → Monotone psi →
      ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        EndpointBound (weightedMeasure w) openRectangle
            (scaleRectangles (uncoupledFreeScales phi psi)) 3 C ∧
          StrongBoundAllExponents (weightedMeasure w) openRectangle
            (scaleRectangles (uncoupledFreeScales phi psi)) 4 C

/-- The example with two dependent sides sharing one free side, the four Lebesgue lower bounds for one pair `φ, ψ`: strong power at
least `3` for `𝓡(S)` and `4` for `𝓡⁺`, with `c > 0` depending only on `d`, and every
admissible endpoint power is at least `2` for `𝓡(S)` and at least `3` for `𝓡⁺`. -/
def UncoupledSoriaLower (phi psi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)) :
    Prop :=
  (∀ d : Fin 4 → ℕ, (∀ i, 0 < d i) → ∃ c : ℝ, 0 < c ∧ ∀ p : ℝ, 1 < p → p ≤ 2 →
      NormLowerBound volume openRectangle (scaleRectangles (d := d) (uncoupledScales phi psi)) p
        (c * (p / (p - 1)) ^ 3)) ∧
    (∀ d : Fin 5 → ℕ, (∀ i, 0 < d i) → ∃ c : ℝ, 0 < c ∧ ∀ p : ℝ, 1 < p → p ≤ 2 →
      NormLowerBound volume openRectangle
        (scaleRectangles (d := d) (uncoupledFreeScales phi psi)) p (c * (p / (p - 1)) ^ 4)) ∧
    (∀ d : Fin 4 → ℕ, (∀ i, 0 < d i) → ∀ α C : ℝ, 0 ≤ α →
      EndpointBound volume openRectangle (scaleRectangles (d := d) (uncoupledScales phi psi))
        α C → 2 ≤ α) ∧
    (∀ d : Fin 5 → ℕ, (∀ i, 0 < d i) → ∀ α C : ℝ, 0 ≤ α →
      EndpointBound volume openRectangle
        (scaleRectangles (d := d) (uncoupledFreeScales phi psi)) α C → 3 ≤ α)

/-- The two Lebesgue strong lower bounds of the example with two dependent sides sharing one free side on the whole range
`1 < p < ∞`: `‖M_{𝓡(S)}‖_{L^p → L^p} ≥ c (p')^3` and `‖M_{𝓡⁺}‖_{L^p → L^p} ≥ c (p')^4`, with
`c > 0` depending only on `d`. -/
def UncoupledSoriaStrongLowerAllExponents
    (phi psi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)) : Prop :=
  (∀ d : Fin 4 → ℕ, (∀ i, 0 < d i) → ∃ c : ℝ, 0 < c ∧ ∀ p : ℝ, 1 < p →
      NormLowerBound volume openRectangle (scaleRectangles (d := d) (uncoupledScales phi psi)) p
        (c * (p / (p - 1)) ^ 3)) ∧
    (∀ d : Fin 5 → ℕ, (∀ i, 0 < d i) → ∃ c : ℝ, 0 < c ∧ ∀ p : ℝ, 1 < p →
      NormLowerBound volume openRectangle
        (scaleRectangles (d := d) (uncoupledFreeScales phi psi)) p (c * (p / (p - 1)) ^ 4))

/-- The example with two dependent sides sharing one free side: the upper bounds for every coordinatewise nondecreasing pair, and
Soria's pair `(soriaPhi, soriaPsi)`, which is coordinatewise nondecreasing, attains all four
powers; its strong lower bounds hold for every `1 < p < ∞`. -/
def UncoupledSoria : Prop :=
  UncoupledSoriaUpper ∧ UncoupledSoriaFreeUpper ∧
    Monotone soriaPhi ∧ Monotone soriaPsi ∧ UncoupledSoriaLower soriaPhi soriaPsi ∧
    UncoupledSoriaStrongLowerAllExponents soriaPhi soriaPsi

end

end Zygmund.DyadicFamilies.HalfOpen.Uncoupled
