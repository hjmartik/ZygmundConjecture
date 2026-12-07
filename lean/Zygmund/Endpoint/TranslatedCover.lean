module

public import Zygmund.Endpoint.Specification.RectangleAndWeightIdentities

/-!
# Translates of rectangles and the translated cover of a dilate

Geometry behind the family doubling condition. For a rectangle `R` and a translation vector `h`,
given block by block as `h i j` for the scalar coordinate `j` of the factor `i`:

* the translate `R + h` of a rectangle of `R_φ` again belongs to `R_φ`;
* if `|h i j| ≤ ℓ(R^i)/2` in every scalar coordinate, then the open rectangle
  `R + h` lies in the open concentric dilate `2R`;
* the open translates `R + ((a i j - N) ℓ(R^i)/2)_{i,j}`, with `0 ≤ a i j ≤ 2N`,
  cover the open dilate `NR`. Their number `(2N + 1)^{∑ d i}` depends only on `N`
  and the dimensions, and every translation has `|·| ≤ N ℓ(R^i)/2`.
-/

open BoxIntegral MeasureTheory Set

namespace Zygmund.Endpoint

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification

@[expose] public section

/-- The translate `R + h`: every corner of the factor `R^i` is shifted by `h i`. -/
def translateRectangle {m : ℕ} {d : Fin m → ℕ} (R : Rectangle d)
    (h : ∀ i, Fin (d i) → ℝ) : Rectangle d := fun i =>
  ⟨fun j => (R i).lower j + h i j, fun j => (R i).upper j + h i j,
    fun j => by linarith [(R i).lower_lt_upper j]⟩

/-- The lattice translations of step `ℓ(R^i)/2` used to cover `NR`:
`((a i j) - N) ℓ(R^i)/2` for `a i j ∈ {0, …, 2N}`. -/
noncomputable def latticeOffset {m : ℕ} {d : Fin m → ℕ} (R : Rectangle d) (N : ℕ)
    (a : ∀ i, Fin (d i) → Fin (2 * N + 1)) : ∀ i, Fin (d i) → ℝ := fun i j =>
  (((a i j : ℕ) : ℝ) - N) * (((R i).upper j - (R i).lower j) / 2)

end

public section

variable {m : ℕ} {d : Fin m → ℕ}

@[simp] theorem translateRectangle_lower (R : Rectangle d) (h : ∀ i, Fin (d i) → ℝ)
    (i : Fin m) (j : Fin (d i)) :
    (translateRectangle R h i).lower j = (R i).lower j + h i j := rfl

@[simp] theorem translateRectangle_upper (R : Rectangle d) (h : ∀ i, Fin (d i) → ℝ)
    (i : Fin m) (j : Fin (d i)) :
    (translateRectangle R h i).upper j = (R i).upper j + h i j := rfl

/-- Translation preserves every side length. -/
theorem translateRectangle_side (R : Rectangle d) (h : ∀ i, Fin (d i) → ℝ)
    (i : Fin m) (j : Fin (d i)) :
    (translateRectangle R h i).upper j - (translateRectangle R h i).lower j =
      (R i).upper j - (R i).lower j := by
  simp only [translateRectangle_lower, translateRectangle_upper]
  ring

theorem translateRectangle_zero (R : Rectangle d) : translateRectangle R 0 = R := by
  funext i
  show translateRectangle R 0 i = ⟨(R i).lower, (R i).upper, (R i).lower_lt_upper⟩
  unfold translateRectangle
  simp

theorem translateRectangle_translateRectangle (R : Rectangle d)
    (h h' : ∀ i, Fin (d i) → ℝ) :
    translateRectangle (translateRectangle R h) h' = translateRectangle R (h + h') := by
  funext i
  unfold translateRectangle
  simp [add_assoc]

/-- Translates of rectangles of `R_φ` belong to `R_φ`: the side lengths are unchanged. -/
theorem translateRectangle_mem_zygmundRectangles {n : ℕ} {d : Fin (n + 1) → ℕ}
    {phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)} {R : Rectangle d}
    (hR : R ∈ zygmundRectangles d phi) (h : ∀ i, Fin (d i) → ℝ) :
    translateRectangle R h ∈ zygmundRectangles d phi := by
  obtain ⟨s, hs⟩ := hR
  exact ⟨s, fun i j => by rw [translateRectangle_side, hs i j]⟩

/-- Membership in the open rectangle, coordinate by coordinate:
`|x - c| < ℓ/2` at the centre `c` of each scalar side. -/
theorem mem_interior_rectangle_iff (R : Rectangle d) (x : Point d) :
    x ∈ interior (rectangle R) ↔ ∀ i j,
      |x (finSigmaFinEquiv (n := d) ⟨i, j⟩) - ((R i).lower j + (R i).upper j) / 2| <
        ((R i).upper j - (R i).lower j) / 2 := by
  rw [← concentricDilate_one]
  simp only [concentricDilate, mem_ofPred_eq, one_mul]

/-- If `|h^i|_∞ ≤ ℓ(R^i)/2` for every factor, the open translate `R + h` lies in the open
dilate `2R`. -/
theorem interior_translateRectangle_subset_concentricDilate_two (R : Rectangle d)
    (h : ∀ i, Fin (d i) → ℝ)
    (hh : ∀ i j, |h i j| ≤ ((R i).upper j - (R i).lower j) / 2) :
    interior (rectangle (translateRectangle R h)) ⊆ concentricDilate 2 R := by
  intro x hx
  rw [mem_interior_rectangle_iff] at hx
  intro i j
  have h1 := hx i j
  simp only [translateRectangle_lower, translateRectangle_upper] at h1
  have h2 := hh i j
  rw [abs_lt] at h1 ⊢
  rw [abs_le] at h2
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The lattice translations satisfy `|·| ≤ N ℓ(R^i)/2`. -/
theorem abs_latticeOffset_le (R : Rectangle d) (N : ℕ)
    (a : ∀ i, Fin (d i) → Fin (2 * N + 1)) (i : Fin m) (j : Fin (d i)) :
    |latticeOffset R N a i j| ≤ N * (((R i).upper j - (R i).lower j) / 2) := by
  have hℓ : 0 < ((R i).upper j - (R i).lower j) / 2 := by
    linarith [(R i).lower_lt_upper j]
  have ha : ((a i j : ℕ) : ℝ) ≤ 2 * N := by
    have : (a i j : ℕ) ≤ 2 * N := Nat.lt_succ_iff.1 (a i j).isLt
    exact_mod_cast this
  have ha0 : (0 : ℝ) ≤ ((a i j : ℕ) : ℝ) := Nat.cast_nonneg _
  unfold latticeOffset
  rw [abs_mul, abs_of_pos hℓ]
  refine mul_le_mul_of_nonneg_right ?_ hℓ.le
  rw [abs_le]
  constructor <;> linarith

/-- Open intervals of length `ℓ` centred on the lattice `c + ℤ ℓ/2` cover the line; the
centres needed for `|y - c| < N ℓ/2` are `c + (a - N) ℓ/2` with `0 ≤ a ≤ 2N`. -/
theorem exists_lattice_center {c ℓ y : ℝ} (hℓ : 0 < ℓ) (N : ℕ)
    (hy : |y - c| < N * (ℓ / 2)) :
    ∃ a : Fin (2 * N + 1), |y - (c + ((a : ℕ) - (N : ℝ)) * (ℓ / 2))| < ℓ / 2 := by
  have hℓ2 : 0 < ℓ / 2 := by linarith
  set t := (y - c) / (ℓ / 2) with ht
  have hyt : y - c = t * (ℓ / 2) := by rw [ht]; field_simp
  rw [hyt, abs_mul, abs_of_pos hℓ2] at hy
  have htN : |t| < N := lt_of_mul_lt_mul_right hy hℓ2.le
  rw [abs_lt] at htN
  have hpos : 0 ≤ t + N + 1 / 2 := by linarith
  set b := ⌊t + N + 1 / 2⌋₊ with hb
  have hb1 : (b : ℝ) ≤ t + N + 1 / 2 := Nat.floor_le hpos
  have hb2 : t + N + 1 / 2 < b + 1 := Nat.lt_floor_add_one _
  have hblt : b < 2 * N + 1 := by
    have : (b : ℝ) < 2 * N + 1 := by linarith
    exact_mod_cast this
  refine ⟨⟨b, hblt⟩, ?_⟩
  have e : y - (c + ((b : ℝ) - N) * (ℓ / 2)) = (t - ((b : ℝ) - N)) * (ℓ / 2) := by
    linear_combination hyt
  show |y - (c + ((b : ℝ) - N) * (ℓ / 2))| < ℓ / 2
  rw [e, abs_mul, abs_of_pos hℓ2]
  have : |t - ((b : ℝ) - N)| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  calc |t - ((b : ℝ) - N)| * (ℓ / 2) < 1 * (ℓ / 2) := mul_lt_mul_of_pos_right this hℓ2
    _ = ℓ / 2 := one_mul _

/-- The translated cover: the open dilate `NR` is covered by the `(2N + 1)^{∑ d i}` open
translates `R + latticeOffset R N a`. -/
theorem concentricDilate_subset_iUnion_translate (R : Rectangle d) (N : ℕ) :
    concentricDilate N R ⊆ ⋃ a : (∀ i, Fin (d i) → Fin (2 * N + 1)),
      interior (rectangle (translateRectangle R (latticeOffset R N a))) := by
  intro x hx
  simp only [concentricDilate, mem_ofPred_eq] at hx
  have key : ∀ i j, ∃ a : Fin (2 * N + 1),
      |x (finSigmaFinEquiv (n := d) ⟨i, j⟩) - (((R i).lower j + (R i).upper j) / 2 +
        ((a : ℕ) - (N : ℝ)) * (((R i).upper j - (R i).lower j) / 2))| <
        ((R i).upper j - (R i).lower j) / 2 := by
    intro i j
    have hℓ : 0 < (R i).upper j - (R i).lower j := by linarith [(R i).lower_lt_upper j]
    exact exists_lattice_center hℓ N (hx i j)
  choose a ha using key
  refine mem_iUnion.2 ⟨a, ?_⟩
  rw [mem_interior_rectangle_iff]
  intro i j
  simp only [translateRectangle_lower, translateRectangle_upper]
  have e1 : ((R i).lower j + latticeOffset R N a i j + ((R i).upper j + latticeOffset R N a i j))
      / 2 = ((R i).lower j + (R i).upper j) / 2 + latticeOffset R N a i j := by ring
  have e2 : (R i).upper j + latticeOffset R N a i j - ((R i).lower j + latticeOffset R N a i j)
      = (R i).upper j - (R i).lower j := by ring
  rw [e1, e2]
  exact ha i j

end

end Zygmund.Endpoint
