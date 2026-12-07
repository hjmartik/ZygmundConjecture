module

public import Zygmund.Endpoint.ShiftedGrid

/-!
# The rounding rule

The rule for rounding side lengths `ρ(s) = ⌈log₂ s⌉ + 2` is characterized by
`ρ(s) = k ⟺ 2^{k-3} < s ≤ 2^{k-2}`; in particular `4s ≤ 2^{ρ(s)} < 8s`, and `ρ` is
nondecreasing. The rounded rectangles `E_φ^τ` are products of cubes from the shifted grids
`D^{i,τ_i}`.
-/

open BoxIntegral Set

public section

namespace Zygmund.Endpoint

open Zygmund.RectangleGeometry

/-- The rule for rounding side lengths: `ρ(s) = k ⟺ 2^{k-3} < s ≤ 2^{k-2}` for `s > 0`. -/
theorem rounding_eq_iff {s : ℝ} (hs : 0 < s) (k : ℤ) :
    rounding s = k ↔ (2 : ℝ) ^ (k - 3) < s ∧ s ≤ (2 : ℝ) ^ (k - 2) := by
  have h1 : rounding s = k ↔ ⌈Real.logb 2 s⌉ = k - 2 := by
    unfold rounding
    constructor <;> intro h <;> omega
  rw [h1, Int.ceil_eq_iff, Real.lt_logb_iff_rpow_lt one_lt_two hs,
    Real.logb_le_iff_le_rpow one_lt_two hs]
  have e1 : ((k - 2 : ℤ) : ℝ) - 1 = ((k - 3 : ℤ) : ℝ) := by push_cast; ring
  rw [e1, Real.rpow_intCast, Real.rpow_intCast]

/-- `4s ≤ 2^{ρ(s)}` for `s > 0`. -/
theorem four_mul_le_zpow_rounding {s : ℝ} (hs : 0 < s) : 4 * s ≤ (2 : ℝ) ^ rounding s := by
  have h := ((rounding_eq_iff hs (rounding s)).1 rfl).2
  have e : (2 : ℝ) ^ rounding s = 4 * 2 ^ (rounding s - 2) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    ring
  rw [e]
  linarith

/-- `2^{ρ(s)} < 8s` for `s > 0`. -/
theorem zpow_rounding_lt_eight_mul {s : ℝ} (hs : 0 < s) : (2 : ℝ) ^ rounding s < 8 * s := by
  have h := ((rounding_eq_iff hs (rounding s)).1 rfl).1
  have e : (2 : ℝ) ^ rounding s = 8 * 2 ^ (rounding s - 3) := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    ring
  rw [e]
  linarith

/-- The rounding rule is nondecreasing on `(0, ∞)`. -/
theorem rounding_mono {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : rounding s ≤ rounding t := by
  unfold rounding
  have := Int.ceil_mono (Real.logb_le_logb_of_le one_lt_two hs hst)
  omega

/-- Each rounded rectangle `I ∈ E_φ^τ` is a product of cubes `I^i ∈ D^{i,τ_i}`. -/
theorem roundedRectangles_subset_gridRectangles {n : ℕ} {d : Fin (n + 1) → ℕ}
    (tau : ∀ i, Fin (d i) → Fin 3) (phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)) :
    roundedRectangles tau phi ⊆ gridRectangles (fun i => shiftedGrid (tau i)) := by
  intro R hR
  obtain ⟨k, -, hk⟩ := hR
  show ∀ i, ∃ k : ℤ, R i ∈ (shiftedGrid (tau i)).cubes k
  exact fun i => ⟨k i, hk i⟩

end Zygmund.Endpoint
