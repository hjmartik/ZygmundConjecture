module

public import Zygmund.Endpoint.RoundedScales

/-!
# Dyadic covers with prescribed side lengths

The dyadic covering at a prescribed scale: the `3^d` shifted grids are dyadic grids, and every cube of side `s`
lies in a shifted cube of side `L = 2^{ρ(s)}`; the closed cube even lies in the open one.

In one scalar coordinate the endpoints of the three partitions of the line into intervals of
length `L` are `L(ℤ + (-1)^{ρ(s)} t/3)`, `t = 0, 1, 2`; together they form `(L/3)ℤ`. Since
`s ≤ L/4 < L/3`, a closed interval `[x, x + s]` lies between consecutive points
`(N - 1)L/3 < x ≤ NL/3` with `x + s < (N + 1)L/3`. The partition having `(N - 1)L/3` as an
endpoint has no endpoint on `[x, x + s]`, so its interval starting at `(N - 1)L/3` contains
`[x, x + s]` in its interior.

As a consequence, every rectangle of `R_φ` lies in a rounded rectangle of `E_φ^τ` for some
`τ`, with side lengths less than eight times those of the rectangle.
-/

open BoxIntegral Set

public section

namespace Zygmund.Endpoint

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification

/-- Every integer `m` is `3z + e t` with `t ∈ {0, 1, 2}`, for `e = ±1`. -/
theorem exists_residue (m e : ℤ) (he : e = 1 ∨ e = -1) :
    ∃ t : ℕ, t < 3 ∧ ∃ z : ℤ, m = 3 * z + e * t := by
  have h3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases he with rfl | rfl
  · rcases h3 with h | h | h
    · exact ⟨0, by norm_num, m / 3, by omega⟩
    · exact ⟨1, by norm_num, m / 3, by omega⟩
    · exact ⟨2, by norm_num, m / 3, by omega⟩
  · rcases h3 with h | h | h
    · exact ⟨0, by norm_num, m / 3, by omega⟩
    · exact ⟨2, by norm_num, m / 3 + 1, by omega⟩
    · exact ⟨1, by norm_num, m / 3 + 1, by omega⟩

/-- One coordinate of the dyadic covering at a prescribed scale: for `s > 0` and `L = 2^{ρ(s)}`, every closed
interval `[x, x + s]` lies in the open interval `(a, a + L)` for an endpoint
`a = L(z + (-1)^{ρ(s)} t/3)` of one of the three shifted partitions. -/
theorem exists_shifted_interval {s : ℝ} (hs : 0 < s) (x : ℝ) :
    ∃ t : Fin 3, ∃ z : ℤ,
      (2 : ℝ) ^ rounding s * ((z : ℝ) + (-1 : ℝ) ^ rounding s * (t.val : ℝ) / 3) < x ∧
      x + s < (2 : ℝ) ^ rounding s * ((z : ℝ) + (-1 : ℝ) ^ rounding s * (t.val : ℝ) / 3) +
        (2 : ℝ) ^ rounding s := by
  have hL : (0 : ℝ) < 2 ^ rounding s := zpow_pos two_pos _
  have h4 : 4 * s ≤ (2 : ℝ) ^ rounding s := four_mul_le_zpow_rounding hs
  -- `N L/3` is the first point of `(L/3)ℤ` at or after `x`.
  have hN1 := Int.ceil_lt_add_one (3 * x / (2 : ℝ) ^ rounding s)
  have hN2 := Int.le_ceil (3 * x / (2 : ℝ) ^ rounding s)
  have hx : (2 : ℝ) ^ rounding s * (3 * x / (2 : ℝ) ^ rounding s) = 3 * x := by
    field_simp
  -- The shift `t` of the partition with endpoint `(N - 1)L/3`.
  obtain ⟨e, he, he'⟩ : ∃ e : ℤ, (-1 : ℝ) ^ rounding s = e ∧ (e = 1 ∨ e = -1) := by
    rcases neg_one_zpow_eq_one_or_eq_neg_one (rounding s) with h | h
    · exact ⟨1, by rw [h]; norm_num, Or.inl rfl⟩
    · exact ⟨-1, by rw [h]; norm_num, Or.inr rfl⟩
  obtain ⟨t, ht, z, hz⟩ := exists_residue (⌈3 * x / (2 : ℝ) ^ rounding s⌉ - 1) e he'
  have hzR : (z : ℝ) + (-1 : ℝ) ^ rounding s * (t : ℝ) / 3 =
      ((⌈3 * x / (2 : ℝ) ^ rounding s⌉ : ℝ) - 1) / 3 := by
    rw [he]
    have h' : ((⌈3 * x / (2 : ℝ) ^ rounding s⌉ - 1 : ℤ) : ℝ) = ((3 * z + e * t : ℤ) : ℝ) := by
      rw [hz]
    push_cast at h'
    linarith
  refine ⟨⟨t, ht⟩, z, ?_⟩
  dsimp only
  rw [hzR]
  have e1 : (2 : ℝ) ^ rounding s * (((⌈3 * x / (2 : ℝ) ^ rounding s⌉ : ℝ) - 1) / 3) =
      ((2 : ℝ) ^ rounding s * (⌈3 * x / (2 : ℝ) ^ rounding s⌉ : ℝ) - 2 ^ rounding s) / 3 := by
    ring
  have k1 := mul_lt_mul_of_pos_left
    (show (⌈3 * x / (2 : ℝ) ^ rounding s⌉ : ℝ) - 1 < 3 * x / (2 : ℝ) ^ rounding s by linarith) hL
  have k2 := mul_le_mul_of_nonneg_left hN2 hL.le
  rw [hx, mul_sub, mul_one] at k1
  rw [hx] at k2
  rw [e1]
  constructor <;> linarith

/-- The dyadic covering at a prescribed scale. -/
theorem prescribedCover : PrescribedCover := by
  intro d
  refine ⟨fun tau => ⟨shiftedGrid tau, rfl, icoGrid_shiftedGrid tau⟩, ?_⟩
  intro Q s hQ
  have hs : ∀ j, 0 < s := fun j => by
    rw [← hQ j]
    exact sub_pos.2 (Q.lower_lt_upper j)
  choose t z hz using fun j => exists_shifted_interval (hs j) (Q.lower j)
  refine ⟨t, ⟨fun j => (2 : ℝ) ^ rounding s *
      ((z j : ℝ) + (-1 : ℝ) ^ rounding s * ((t j).val : ℝ) / 3),
    fun j => (2 : ℝ) ^ rounding s *
      ((z j : ℝ) + (-1 : ℝ) ^ rounding s * ((t j).val : ℝ) / 3) + (2 : ℝ) ^ rounding s,
    fun j => lt_add_of_pos_right _ (zpow_pos two_pos _)⟩, ⟨z, fun j => ⟨rfl, rfl⟩⟩,
    fun j => ⟨(hz j).1, ?_⟩⟩
  have hu : Q.upper j = Q.lower j + s := by linarith [hQ j]
  rw [hu]
  exact (hz j).2

/-- Rounding commutes with appending the last side length. -/
theorem rounding_snoc {n : ℕ} (f : Fin n → ℝ) (x : ℝ) (i : Fin (n + 1)) :
    rounding ((Fin.snoc f x : Fin (n + 1) → ℝ) i) =
      (Fin.snoc (fun a => rounding (f a)) (rounding x) : Fin (n + 1) → ℤ) i := by
  cases i using Fin.lastCases with
  | last => simp only [Fin.snoc_last]
  | cast a => simp only [Fin.snoc_castSucc]

/-- The rounded cover in the proof of the maximal estimates for separately monotone maps: applying the dyadic covering at a prescribed scale in
each factor, every `R ∈ R_φ` lies strictly inside, coordinate by coordinate, a rounded
rectangle `I ∈ E_φ^τ` for some `τ`, and `ℓ(I^i) = 2^{ρ(ℓ(R^i))} < 8 ℓ(R^i)`. -/
theorem exists_roundedRectangle_cover {n : ℕ} {d : Fin (n + 1) → ℕ}
    (phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)) {R : Rectangle d}
    (hR : R ∈ zygmundRectangles d phi) :
    ∃ tau : ∀ i, Fin (d i) → Fin 3, ∃ I ∈ roundedRectangles tau phi, ∀ i j,
      ((I i).lower j < (R i).lower j ∧ (R i).upper j < (I i).upper j) ∧
        (I i).upper j - (I i).lower j < 8 * ((R i).upper j - (R i).lower j) := by
  obtain ⟨s, hs⟩ := hR
  have hpos : ∀ i, 0 < (Fin.snoc (fun a => (s a).1) (phi s).1 : Fin (n + 1) → ℝ) i := by
    intro i
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      exact (phi s).2
    | cast a =>
      rw [Fin.snoc_castSucc]
      exact (s a).2
  have hcov : ∀ i, ∃ tau : Fin (d i) → Fin 3, ∃ P ∈ shiftedCubes tau
      (rounding ((Fin.snoc (fun a => (s a).1) (phi s).1 : Fin (n + 1) → ℝ) i)),
      ∀ j, P.lower j < (R i).lower j ∧ (R i).upper j < P.upper j := fun i =>
    (prescribedCover (d i)).2 (R i) _ (hs i)
  choose tau I hI hIR using hcov
  refine ⟨tau, I, ⟨Fin.snoc (fun a => rounding (s a).1) (rounding (phi s).1), ⟨s, rfl⟩, ?_⟩, ?_⟩
  · intro i
    rw [← rounding_snoc]
    exact hI i
  · intro i j
    refine ⟨hIR i j, ?_⟩
    rw [shiftedCubes_upper (hI i) j, add_sub_cancel_left, hs i j]
    exact zpow_rounding_lt_eight_mul (hpos i)

end Zygmund.Endpoint
