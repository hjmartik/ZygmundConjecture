module

public import Zygmund.Endpoint.TranslatedCover

/-!
# Doubling on `R_φ` controls fixed dilates

The family condition `μ(2R) ≤ D μ(R)` gives the bound
`μ(NR) ≲_{N,d,D} μ(R)` via translates of `R`.

* translates of `R` belong to `R_φ`, and `R + h ⊆ 2R` when `|h^i|_∞ ≤ ℓ(R^i)/2`; hence
  `μ(R + kh) ≤ D μ(R + (k-1)h) ≤ ⋯ ≤ D^k μ(R)`;
* `NR` is covered by `(2N + 1)^{∑ d i}` translates `R + N h` with `|h^i|_∞ ≤ ℓ(R^i)/2`.

All rectangles of `R_φ` are open here: the measure is evaluated on `interior (rectangle R)`.
-/

open BoxIntegral MeasureTheory Set
open scoped ENNReal

public section

namespace Zygmund.Endpoint

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification

variable {n : ℕ} {d : Fin (n + 1) → ℕ} {phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)}
  {μ : Measure (Point d)} {Dc : ℝ}

/-- The chain in the proof of the family doubling condition: for `R ∈ R_φ` and `|h^i|_∞ ≤ ℓ(R^i)/2`,
`μ(R + kh) ≤ D μ(R + (k-1)h) ≤ ⋯ ≤ D^k μ(R)`. Each step applies the family doubling condition to the
translate `R + (k-1)h ∈ R_φ`, whose dilate `2(R + (k-1)h)` contains `R + kh`. -/
theorem measure_translateRectangle_nsmul_le
    (hD : ∀ R ∈ zygmundRectangles d phi,
      μ (concentricDilate 2 R) ≤ ENNReal.ofReal Dc * μ (interior (rectangle R)))
    {R : Rectangle d} (hR : R ∈ zygmundRectangles d phi) (h : ∀ i, Fin (d i) → ℝ)
    (hh : ∀ i j, |h i j| ≤ ((R i).upper j - (R i).lower j) / 2) (k : ℕ) :
    μ (interior (rectangle (translateRectangle R (k • h)))) ≤
      ENNReal.ofReal Dc ^ k * μ (interior (rectangle R)) := by
  induction k with
  | zero => simp [translateRectangle_zero]
  | succ k ih =>
    have hk : translateRectangle R ((k + 1) • h) =
        translateRectangle (translateRectangle R (k • h)) h := by
      rw [translateRectangle_translateRectangle, succ_nsmul]
    have hsub : interior (rectangle (translateRectangle R ((k + 1) • h))) ⊆
        concentricDilate 2 (translateRectangle R (k • h)) := by
      rw [hk]
      exact interior_translateRectangle_subset_concentricDilate_two _ h
        (fun i j => by rw [translateRectangle_side]; exact hh i j)
    calc μ (interior (rectangle (translateRectangle R ((k + 1) • h))))
        ≤ μ (concentricDilate 2 (translateRectangle R (k • h))) := measure_mono hsub
      _ ≤ ENNReal.ofReal Dc * μ (interior (rectangle (translateRectangle R (k • h)))) :=
          hD _ (translateRectangle_mem_zygmundRectangles hR _)
      _ ≤ ENNReal.ofReal Dc * (ENNReal.ofReal Dc ^ k * μ (interior (rectangle R))) := by
          gcongr
      _ = ENNReal.ofReal Dc ^ (k + 1) * μ (interior (rectangle R)) := by ring

/-- The family doubling condition with an explicit constant: for `N ≥ 1` and `R ∈ R_φ`,
`μ(NR) ≤ (2N + 1)^{∑ d i} max(D, 1)^N μ(R)`. The dilate is covered by the open translates
`R + latticeOffset R N a = R + N h_a` with `|h_a^i|_∞ ≤ ℓ(R^i)/2`, and each has measure at
most `D^N μ(R)`. -/
theorem measure_concentricDilate_le
    (hD : ∀ R ∈ zygmundRectangles d phi,
      μ (concentricDilate 2 R) ≤ ENNReal.ofReal Dc * μ (interior (rectangle R)))
    {R : Rectangle d} (hR : R ∈ zygmundRectangles d phi) {N : ℕ} (hN : N ≠ 0) :
    μ (concentricDilate N R) ≤
      ENNReal.ofReal ((Fintype.card (∀ i, Fin (d i) → Fin (2 * N + 1)) : ℝ) *
        max Dc 1 ^ N) * μ (interior (rectangle R)) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  -- Each lattice translation is `N h_a` with `|h_a| ≤ ℓ/2`.
  have htr : ∀ a : (∀ i, Fin (d i) → Fin (2 * N + 1)),
      μ (interior (rectangle (translateRectangle R (latticeOffset R N a)))) ≤
        ENNReal.ofReal Dc ^ N * μ (interior (rectangle R)) := by
    intro a
    set h : ∀ i, Fin (d i) → ℝ := fun i j => latticeOffset R N a i j / N with hh
    have he : latticeOffset R N a = N • h := by
      funext i j
      simp only [hh, Pi.smul_apply, nsmul_eq_mul]
      field_simp
    have hbound : ∀ i j, |h i j| ≤ ((R i).upper j - (R i).lower j) / 2 := by
      intro i j
      simp only [hh, abs_div, abs_of_pos hN']
      rw [div_le_iff₀ hN', mul_comm]
      exact abs_latticeOffset_le R N a i j
    rw [he]
    exact measure_translateRectangle_nsmul_le hD hR h hbound N
  calc μ (concentricDilate N R)
      ≤ μ (⋃ a : (∀ i, Fin (d i) → Fin (2 * N + 1)),
          interior (rectangle (translateRectangle R (latticeOffset R N a)))) :=
        measure_mono (concentricDilate_subset_iUnion_translate R N)
    _ ≤ ∑ a : (∀ i, Fin (d i) → Fin (2 * N + 1)),
          μ (interior (rectangle (translateRectangle R (latticeOffset R N a)))) :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _a : (∀ i, Fin (d i) → Fin (2 * N + 1)),
          ENNReal.ofReal Dc ^ N * μ (interior (rectangle R)) :=
        Finset.sum_le_sum fun a _ => htr a
    _ = (Fintype.card (∀ i, Fin (d i) → Fin (2 * N + 1)) : ℝ≥0∞) *
          (ENNReal.ofReal Dc ^ N * μ (interior (rectangle R))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (Fintype.card (∀ i, Fin (d i) → Fin (2 * N + 1)) : ℝ≥0∞) *
          (ENNReal.ofReal (max Dc 1) ^ N * μ (interior (rectangle R))) := by
        gcongr
        exact le_max_left _ _
    _ = ENNReal.ofReal ((Fintype.card (∀ i, Fin (d i) → Fin (2 * N + 1)) : ℝ) *
          max Dc 1 ^ N) * μ (interior (rectangle R)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          ENNReal.ofReal_pow (le_max_of_le_right zero_le_one), mul_assoc]

/-- The family doubling condition: for every `N ≥ 1` there is `K ≥ 1`, depending only on `N`, the dimensions
`d` and the doubling constant `D`, such that `μ(NR) ≤ K μ(R)` for all `R ∈ R_φ`, for every `φ`
and every measure `μ` doubling on `R_φ` with constant `D`. -/
theorem exists_measure_concentricDilate_le (d : Fin (n + 1) → ℕ) {N : ℕ} (hN : N ≠ 0)
    (Dc : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ))
      (μ : Measure (Point d)),
      (∀ R ∈ zygmundRectangles d phi,
        μ (concentricDilate 2 R) ≤ ENNReal.ofReal Dc * μ (interior (rectangle R))) →
      ∀ R ∈ zygmundRectangles d phi,
        μ (concentricDilate N R) ≤ ENNReal.ofReal K * μ (interior (rectangle R)) := by
  refine ⟨(Fintype.card (∀ i, Fin (d i) → Fin (2 * N + 1)) : ℝ) * max Dc 1 ^ N, ?_,
    fun phi μ hD R hR => measure_concentricDilate_le hD hR hN⟩
  have hcard : (1 : ℝ) ≤ (Fintype.card (∀ i, Fin (d i) → Fin (2 * N + 1)) : ℝ) :=
    Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨fun _ _ => 0⟩)
  exact one_le_mul_of_one_le_of_one_le hcard (one_le_pow₀ (le_max_right _ _))

end Zygmund.Endpoint
