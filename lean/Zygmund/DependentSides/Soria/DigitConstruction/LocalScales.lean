module

public import Zygmund.Counting.FiniteFamilies.Definitions

/-!
# Soria's scale family and many incomparable label vectors

The proof of the local overlap lower bound for the Soria example constructs `N³` scale tuples of Soria's family
`(s, t, st, st²)` using only `N²` groups of generations in each coordinate. The group
positions of distinct tuples are incomparable vectors, which gives the width lower bound
`W_ℰ(N² - 1) ≥ N³` for Soria's standard dyadic family.

Notation

| Lean | Mathematical meaning |
| --- | --- |
| `scalarDims` | four scalar coordinates, `[0,1)⁴ ⊂ ℝ⁴` |
| `soriaScales` | scale exponents `(a, b, a + b, a + 2b)`, side lengths `(s, t, st, st²)` |
| `soriaStandardFamily` | Soria's standard dyadic family: cubes `2^k [z, z + 1)` with these scales |
| `ScaleIndex N` | `z = (u, v, j) ∈ {0, …, N - 1}³` |
| `soriaL N`, `soriaA N` | `L = 4N` and the integer `A` |
| `soriaA₁ N z`, `soriaA₂ N z` | `a₁ = 2L²u - Lv + 3j + A`, `a₂ = -L²u + Lv - 2j + A` |
| `soriaGen b N z i` | the generation `nᵢ(z)` of `b (a₁, a₂, a₁ + a₂, a₁ + 2a₂)` |
| `soriaGroup N z i` | the group position `kᵢ(z) ∈ {1, …, N²}` |

To ensure `a₁, a₂ ≥ 1` on every tuple, take
`A = L² N + 1`. The groups in the four coordinates are the pairs `(u, -v)`, `(-u, v)`,
`(u, j)` and `(v, -j)`; `soriaGroup` is the position of the group in lexicographic order.

A cube of generation `n` has side length `2^{-n}`, so the scale exponent of the tuple `z`
is `-soriaGen b N z`.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.Soria

open Zygmund.RectangleGeometry LabelCounting

noncomputable section

/-! ## Soria's standard dyadic family -/

/-- Four scalar coordinates: rectangles in `ℝ⁴` are products of four intervals. -/
abbrev scalarDims : Fin 4 → ℕ := fun _ => 1

/-- The scale exponents `(a, b, a + b, a + 2b)`, `a, b ∈ ℤ`: side lengths `(s, t, st, st²)`
with `s = 2^a` and `t = 2^b`. -/
def soriaScales : Set (Fin 4 → ℤ) :=
  Set.range fun ab : ℤ × ℤ => ![ab.1, ab.2, ab.1 + ab.2, ab.1 + 2 * ab.2]

/-- Soria's standard dyadic family: products of standard dyadic intervals `2^{κ i} [z, z + 1)`,
`z ∈ ℤ` (the shifted cubes with zero shift), whose exponents `κ` lie in `soriaScales`. -/
def soriaStandardFamily : Set (Rectangle scalarDims) :=
  {R | ∃ κ ∈ soriaScales, ∀ i, R i ∈ shiftedCubes (fun _ => 0) (κ i)}

/-! ## The scale construction -/

/-- The index triples `z = (u, v, j) ∈ {0, …, N - 1}³`. -/
abbrev ScaleIndex (N : ℕ) := Fin N × Fin N × Fin N

/-- `L = 4N`. -/
def soriaL (N : ℕ) : ℤ := 4 * N

/-- The integer `A = L² N + 1`, for which `a₁, a₂ ≥ 1` on all tuples. -/
def soriaA (N : ℕ) : ℤ := soriaL N ^ 2 * N + 1

/-- `a₁ = 2L²u - Lv + 3j + A`. -/
def soriaA₁ (N : ℕ) (z : ScaleIndex N) : ℤ :=
  2 * soriaL N ^ 2 * (z.1 : ℤ) - soriaL N * (z.2.1 : ℤ) + 3 * (z.2.2 : ℤ) + soriaA N

/-- `a₂ = -L²u + Lv - 2j + A`. -/
def soriaA₂ (N : ℕ) (z : ScaleIndex N) : ℤ :=
  -(soriaL N ^ 2 * (z.1 : ℤ)) + soriaL N * (z.2.1 : ℤ) - 2 * (z.2.2 : ℤ) + soriaA N

/-- The four generations `nᵢ(z) = b (a₁, a₂, a₁ + a₂, a₁ + 2a₂)`. -/
def soriaGen (b N : ℕ) (z : ScaleIndex N) : Fin 4 → ℤ :=
  fun i => (b : ℤ) * ![soriaA₁ N z, soriaA₂ N z, soriaA₁ N z + soriaA₂ N z,
    soriaA₁ N z + 2 * soriaA₂ N z] i

/-- The group positions `kᵢ(z) ∈ {1, …, N²}`: the lexicographic positions of the pairs
`(u, -v)`, `(-u, v)`, `(u, j)` and `(v, -j)` in the four coordinates. -/
def soriaGroup (N : ℕ) (z : ScaleIndex N) : Fin 4 → ℕ :=
  ![(z.1 : ℕ) * N + (N - 1 - (z.2.1 : ℕ)) + 1, (N - 1 - (z.1 : ℕ)) * N + (z.2.1 : ℕ) + 1,
    (z.1 : ℕ) * N + (z.2.2 : ℕ) + 1, (z.2.1 : ℕ) * N + (N - 1 - (z.2.2 : ℕ)) + 1]

/-! ## Statements -/

/-- **The scale construction** (proof of the local overlap lower bound for the Soria example). For
`N ≥ 2` and `b ≥ 1`:

* `a₁, a₂ ≥ 1` for all `N³` tuples, so every generation is at least `b`;
* the side lengths `2^{-nᵢ(z)}` have Soria's relation `(s, t, st, st²)`;
* the group positions lie in `{1, …, N²}`;
* successive groups are separated by at least `b` generations: if `kᵢ(z) < kᵢ(z')` then
  `nᵢ(z) + b ≤ nᵢ(z')`;
* the group-position vectors of distinct tuples are incomparable: some coordinate of
  `k(z)` is smaller than that of `k(z')`. -/
def SoriaScaleConstruction : Prop :=
  ∀ N b : ℕ, 2 ≤ N → 1 ≤ b →
    (∀ z : ScaleIndex N, 1 ≤ soriaA₁ N z ∧ 1 ≤ soriaA₂ N z) ∧
    (∀ z : ScaleIndex N, ∀ i, (b : ℤ) ≤ soriaGen b N z i) ∧
    (∀ z : ScaleIndex N, (fun i => -soriaGen b N z i) ∈ soriaScales) ∧
    (∀ z : ScaleIndex N, ∀ i, 1 ≤ soriaGroup N z i ∧ soriaGroup N z i ≤ N ^ 2) ∧
    (∀ z z' : ScaleIndex N, ∀ i, soriaGroup N z i < soriaGroup N z' i →
      soriaGen b N z i + b ≤ soriaGen b N z' i) ∧
    (∀ z z' : ScaleIndex N, z ≠ z' → ∃ i, soriaGroup N z i < soriaGroup N z' i)

/-- **Width lower bound on Soria's family**. For every `N ≥ 2`, the
standard dyadic family with side lengths `(s, t, st, st²)` satisfies
`W_ℰ(N² - 1) ≥ N³`. -/
def SoriaWidthLower : Prop :=
  ∀ N : ℕ, 2 ≤ N → N ^ 3 ≤ widthCount soriaStandardFamily (N ^ 2 - 1)

/-! ## Base-`N` positions

A group position has the form `pN + q + 1` with digits `p, q ∈ {0, …, N - 1}`. These
positions compare as the pairs `(p, q)` in lexicographic order. -/

section Digits

/-- For digits `q, q' < N`, `pN + q < p'N + q'` exactly when `(p, q) < (p', q')`
lexicographically. -/
theorem digit_lt_iff {N p q p' q' : ℕ} (hq : q < N) (hq' : q' < N) :
    p * N + q < p' * N + q' ↔ p < p' ∨ (p = p' ∧ q < q') := by
  constructor
  · intro h
    rcases lt_trichotomy p p' with h1 | rfl | h1
    · exact Or.inl h1
    · exact Or.inr ⟨rfl, by omega⟩
    · have := Nat.mul_le_mul (show p' + 1 ≤ p from h1) (le_refl N)
      rw [add_mul, one_mul] at this
      omega
  · rintro (h1 | ⟨rfl, h2⟩)
    · have := Nat.mul_le_mul (show p + 1 ≤ p' from h1) (le_refl N)
      rw [add_mul, one_mul] at this
      omega
    · omega

/-- For digits `q, q' < N`, `pN + q = p'N + q'` exactly when `p = p'` and `q = q'`. -/
theorem digit_eq_iff {N p q p' q' : ℕ} (hq : q < N) (hq' : q' < N) :
    p * N + q = p' * N + q' ↔ p = p' ∧ q = q' := by
  constructor
  · intro h
    have h1 := mt (digit_lt_iff (p := p) (p' := p') hq hq').2 (by omega)
    have h2 := mt (digit_lt_iff (p := p') (p' := p) hq' hq).2 (by omega)
    omega
  · rintro ⟨rfl, rfl⟩
    rfl

/-- A position `pN + q + 1` with digits `p, q < N` lies in `{1, …, N²}`. -/
theorem digit_mem_Icc {N p q : ℕ} (hp : p < N) (hq : q < N) :
    1 ≤ p * N + q + 1 ∧ p * N + q + 1 ≤ N ^ 2 := by
  have := Nat.mul_le_mul (show p + 1 ≤ N from hp) (le_refl N)
  rw [add_mul, one_mul] at this
  rw [sq]
  omega

end Digits

/-! ## The scale construction -/

section ScaleConstruction

/-- An index `x ∈ {0, …, N - 1}`, viewed as an integer, satisfies `0 ≤ x ≤ N - 1`. -/
theorem fin_cast_bounds {N : ℕ} (x : Fin N) : (0 : ℤ) ≤ (x : ℤ) ∧ (x : ℤ) ≤ (N : ℤ) - 1 := by
  have := x.is_lt
  constructor <;> omega

/-- `a₁ ≥ -L(N - 1) + A ≥ 1`. -/
theorem one_le_soriaA₁ {N : ℕ} (hN : 2 ≤ N) (z : ScaleIndex N) : 1 ≤ soriaA₁ N z := by
  obtain ⟨hu0, -⟩ := fin_cast_bounds z.1
  obtain ⟨hv0, hv1⟩ := fin_cast_bounds z.2.1
  obtain ⟨hj0, -⟩ := fin_cast_bounds z.2.2
  have hn : (2 : ℤ) ≤ N := by exact_mod_cast hN
  have hn0 : (0 : ℤ) ≤ N := by linarith
  unfold soriaA₁ soriaA soriaL
  nlinarith [mul_nonneg (mul_nonneg hn0 hn0) hu0, mul_nonneg hn0 (sub_nonneg.2 hv1),
    mul_nonneg (mul_nonneg hn0 hn0) (by linarith : (0 : ℤ) ≤ N - 1)]

/-- `a₂ ≥ -L²(N - 1) - 2(N - 1) + A ≥ 1`. -/
theorem one_le_soriaA₂ {N : ℕ} (hN : 2 ≤ N) (z : ScaleIndex N) : 1 ≤ soriaA₂ N z := by
  obtain ⟨-, hu1⟩ := fin_cast_bounds z.1
  obtain ⟨hv0, -⟩ := fin_cast_bounds z.2.1
  obtain ⟨-, hj1⟩ := fin_cast_bounds z.2.2
  have hn : (2 : ℤ) ≤ N := by exact_mod_cast hN
  have hn0 : (0 : ℤ) ≤ N := by linarith
  unfold soriaA₂ soriaA soriaL
  nlinarith [mul_nonneg (mul_nonneg hn0 hn0) (sub_nonneg.2 hu1), mul_nonneg hn0 hv0,
    mul_nonneg hn0 (by linarith : (0 : ℤ) ≤ N - 1)]

/-- Every generation is at least `b`: `nᵢ(z) = b cᵢ` with `cᵢ ∈ {a₁, a₂, a₁ + a₂, a₁ + 2a₂}`,
all at least `1`. -/
theorem le_soriaGen {N : ℕ} (b : ℕ) (hN : 2 ≤ N) (z : ScaleIndex N) (i : Fin 4) :
    (b : ℤ) ≤ soriaGen b N z i := by
  have h1 := one_le_soriaA₁ hN z
  have h2 := one_le_soriaA₂ hN z
  have hb : (0 : ℤ) ≤ b := by positivity
  have key : ∀ c : ℤ, 1 ≤ c → (b : ℤ) ≤ b * c := fun c hc => by nlinarith
  fin_cases i
  · exact key (soriaA₁ N z) h1
  · exact key (soriaA₂ N z) h2
  · exact key (soriaA₁ N z + soriaA₂ N z) (by linarith)
  · exact key (soriaA₁ N z + 2 * soriaA₂ N z) (by linarith)

/-- The side lengths `2^{-nᵢ(z)}` have Soria's relation: the scale exponents
`-nᵢ(z)` are `(a, b', a + b', a + 2b')` with `a = -b a₁`, `b' = -b a₂`. -/
theorem neg_soriaGen_mem_soriaScales (b N : ℕ) (z : ScaleIndex N) :
    (fun i => -soriaGen b N z i) ∈ soriaScales := by
  refine ⟨(-((b : ℤ) * soriaA₁ N z), -((b : ℤ) * soriaA₂ N z)), ?_⟩
  funext i
  fin_cases i
  · rfl
  · rfl
  · show -((b : ℤ) * soriaA₁ N z) + -((b : ℤ) * soriaA₂ N z) =
      -((b : ℤ) * (soriaA₁ N z + soriaA₂ N z))
    ring
  · show -((b : ℤ) * soriaA₁ N z) + 2 * -((b : ℤ) * soriaA₂ N z) =
      -((b : ℤ) * (soriaA₁ N z + 2 * soriaA₂ N z))
    ring

/-- Every group position `kᵢ(z)` lies in `{1, …, N²}`. -/
theorem soriaGroup_mem_Icc {N : ℕ} (z : ScaleIndex N) (i : Fin 4) :
    1 ≤ soriaGroup N z i ∧ soriaGroup N z i ≤ N ^ 2 := by
  have hu := z.1.is_lt
  have hv := z.2.1.is_lt
  have hj := z.2.2.is_lt
  fin_cases i
  · exact digit_mem_Icc (p := z.1) (q := N - 1 - z.2.1) hu (by omega)
  · exact digit_mem_Icc (p := N - 1 - z.1) (q := z.2.1) (by omega) hv
  · exact digit_mem_Icc (p := z.1) (q := z.2.2) hu hj
  · exact digit_mem_Icc (p := z.2.1) (q := N - 1 - z.2.2) hv (by omega)

/-! ### Separation of successive groups

Before multiplication by `b`, the four generations are
`a₁ = 2L²u - Lv + 3j + A`, `a₂ = -L²u + Lv - 2j + A`, `a₁ + a₂ = L²u + j + 2A` and
`a₁ + 2a₂ = Lv - j + 3A`. The offsets in `j` have spread at most `3(N - 1) < L`, so a
lexicographically larger group gives a generation larger by at least one. -/

/-- First coordinate, groups `(u, -v)`. -/
theorem soria_sep_first {n u v j u' v' j' : ℤ} (hn : 2 ≤ n) (hv : 0 ≤ v) (hv' : v' ≤ n - 1)
    (hj : j ≤ n - 1) (hj' : 0 ≤ j') (h : u < u' ∨ (u = u' ∧ v' < v)) :
    2 * (4 * n) ^ 2 * u - 4 * n * v + 3 * j + 1 ≤ 2 * (4 * n) ^ 2 * u' - 4 * n * v' + 3 * j' := by
  have hn0 : (0 : ℤ) ≤ n := by linarith
  rcases h with h | ⟨rfl, h⟩
  · nlinarith [mul_nonneg (mul_nonneg hn0 hn0) (by linarith : (0 : ℤ) ≤ u' - u - 1),
      mul_nonneg hn0 (by linarith : (0 : ℤ) ≤ n - 1 - v' + v)]
  · nlinarith [mul_nonneg hn0 (by linarith : (0 : ℤ) ≤ v - v' - 1)]

/-- Second coordinate, groups `(-u, v)`. -/
theorem soria_sep_second {n u v j u' v' j' : ℤ} (hn : 2 ≤ n) (hv : v ≤ n - 1) (hv' : 0 ≤ v')
    (hj : 0 ≤ j) (hj' : j' ≤ n - 1) (h : u' < u ∨ (u = u' ∧ v < v')) :
    -((4 * n) ^ 2 * u) + 4 * n * v - 2 * j + 1 ≤ -((4 * n) ^ 2 * u') + 4 * n * v' - 2 * j' := by
  have hn0 : (0 : ℤ) ≤ n := by linarith
  rcases h with h | ⟨rfl, h⟩
  · nlinarith [mul_nonneg (mul_nonneg hn0 hn0) (by linarith : (0 : ℤ) ≤ u - u' - 1),
      mul_nonneg hn0 (by linarith : (0 : ℤ) ≤ n - 1 - v + v')]
  · nlinarith [mul_nonneg hn0 (by linarith : (0 : ℤ) ≤ v' - v - 1)]

/-- Third coordinate, groups `(u, j)`. -/
theorem soria_sep_third {n u j u' j' : ℤ} (hn : 2 ≤ n) (hj : j ≤ n - 1) (hj' : 0 ≤ j')
    (h : u < u' ∨ (u = u' ∧ j < j')) :
    (4 * n) ^ 2 * u + j + 1 ≤ (4 * n) ^ 2 * u' + j' := by
  have hn0 : (0 : ℤ) ≤ n := by linarith
  rcases h with h | ⟨rfl, h⟩
  · nlinarith [mul_nonneg (mul_nonneg hn0 hn0) (by linarith : (0 : ℤ) ≤ u' - u - 1)]
  · linarith

/-- Fourth coordinate, groups `(v, -j)`. -/
theorem soria_sep_fourth {n v j v' j' : ℤ} (hn : 2 ≤ n) (hj : 0 ≤ j) (hj' : j' ≤ n - 1)
    (h : v < v' ∨ (v = v' ∧ j' < j)) :
    4 * n * v - j + 1 ≤ 4 * n * v' - j' := by
  have hn0 : (0 : ℤ) ≤ n := by linarith
  rcases h with h | ⟨rfl, h⟩
  · nlinarith [mul_nonneg hn0 (by linarith : (0 : ℤ) ≤ v' - v - 1)]
  · linarith

/-- **Separation.** If `kᵢ(z) < kᵢ(z')` then `nᵢ(z) + b ≤ nᵢ(z')`. -/
theorem soriaGen_add_le_of_soriaGroup_lt {N : ℕ} (b : ℕ) (hN : 2 ≤ N) (z z' : ScaleIndex N)
    (i : Fin 4) (h : soriaGroup N z i < soriaGroup N z' i) :
    soriaGen b N z i + b ≤ soriaGen b N z' i := by
  have hu := z.1.is_lt
  have hv := z.2.1.is_lt
  have hj := z.2.2.is_lt
  have hu' := z'.1.is_lt
  have hv' := z'.2.1.is_lt
  have hj' := z'.2.2.is_lt
  obtain ⟨hu0, hu1⟩ := fin_cast_bounds z.1
  obtain ⟨hv0, hv1⟩ := fin_cast_bounds z.2.1
  obtain ⟨hj0, hj1⟩ := fin_cast_bounds z.2.2
  obtain ⟨hu0', hu1'⟩ := fin_cast_bounds z'.1
  obtain ⟨hv0', hv1'⟩ := fin_cast_bounds z'.2.1
  obtain ⟨hj0', hj1'⟩ := fin_cast_bounds z'.2.2
  have hn : (2 : ℤ) ≤ N := by exact_mod_cast hN
  have hb : (0 : ℤ) ≤ b := by positivity
  have key : ∀ c c' : ℤ, c + 1 ≤ c' → (b : ℤ) * c + b ≤ b * c' := fun c c' hc => by nlinarith
  fin_cases i
  · change (z.1 : ℕ) * N + (N - 1 - (z.2.1 : ℕ)) + 1 <
      (z'.1 : ℕ) * N + (N - 1 - (z'.2.1 : ℕ)) + 1 at h
    have hlex := (digit_lt_iff (N := N) (p := z.1) (q := N - 1 - z.2.1) (p' := z'.1)
      (q' := N - 1 - z'.2.1) (by omega) (by omega)).1 (by omega)
    have hlexZ : (z.1 : ℤ) < z'.1 ∨ ((z.1 : ℤ) = z'.1 ∧ (z'.2.1 : ℤ) < z.2.1) := by omega
    show (b : ℤ) * soriaA₁ N z + b ≤ b * soriaA₁ N z'
    apply key
    unfold soriaA₁ soriaA soriaL
    linarith [soria_sep_first hn hv0 hv1' hj1 hj0' hlexZ]
  · change (N - 1 - (z.1 : ℕ)) * N + (z.2.1 : ℕ) + 1 <
      (N - 1 - (z'.1 : ℕ)) * N + (z'.2.1 : ℕ) + 1 at h
    have hlex := (digit_lt_iff (p := N - 1 - z.1) (q := z.2.1) (p' := N - 1 - z'.1)
      (q' := z'.2.1) hv hv').1 (by omega)
    have hlexZ : (z'.1 : ℤ) < z.1 ∨ ((z.1 : ℤ) = z'.1 ∧ (z.2.1 : ℤ) < z'.2.1) := by omega
    show (b : ℤ) * soriaA₂ N z + b ≤ b * soriaA₂ N z'
    apply key
    unfold soriaA₂ soriaA soriaL
    linarith [soria_sep_second hn hv1 hv0' hj0 hj1' hlexZ]
  · change (z.1 : ℕ) * N + (z.2.2 : ℕ) + 1 < (z'.1 : ℕ) * N + (z'.2.2 : ℕ) + 1 at h
    have hlex := (digit_lt_iff (p := z.1) (q := z.2.2) (p' := z'.1) (q' := z'.2.2)
      hj hj').1 (by omega)
    have hlexZ : (z.1 : ℤ) < z'.1 ∨ ((z.1 : ℤ) = z'.1 ∧ (z.2.2 : ℤ) < z'.2.2) := by omega
    show (b : ℤ) * (soriaA₁ N z + soriaA₂ N z) + b ≤ b * (soriaA₁ N z' + soriaA₂ N z')
    apply key
    unfold soriaA₁ soriaA₂ soriaA soriaL
    linarith [soria_sep_third hn hj1 hj0' hlexZ]
  · change (z.2.1 : ℕ) * N + (N - 1 - (z.2.2 : ℕ)) + 1 <
      (z'.2.1 : ℕ) * N + (N - 1 - (z'.2.2 : ℕ)) + 1 at h
    have hlex := (digit_lt_iff (N := N) (p := z.2.1) (q := N - 1 - z.2.2) (p' := z'.2.1)
      (q' := N - 1 - z'.2.2) (by omega) (by omega)).1 (by omega)
    have hlexZ : (z.2.1 : ℤ) < z'.2.1 ∨ ((z.2.1 : ℤ) = z'.2.1 ∧ (z'.2.2 : ℤ) < z.2.2) := by
      omega
    show (b : ℤ) * (soriaA₁ N z + 2 * soriaA₂ N z) + b ≤ b * (soriaA₁ N z' + 2 * soriaA₂ N z')
    apply key
    unfold soriaA₁ soriaA₂ soriaA soriaL
    linarith [soria_sep_fourth hn hj0 hj1' hlexZ]

/-- Generations determine group positions monotonically: `nᵢ(z') ≤ nᵢ(z)` implies
`kᵢ(z') ≤ kᵢ(z)`. -/
theorem soriaGroup_le_of_soriaGen_le {N b : ℕ} (hN : 2 ≤ N) (hb : 1 ≤ b) {z z' : ScaleIndex N}
    {i : Fin 4} (h : soriaGen b N z' i ≤ soriaGen b N z i) :
    soriaGroup N z' i ≤ soriaGroup N z i := by
  by_contra hlt
  have := soriaGen_add_le_of_soriaGroup_lt b hN z z' i (not_le.1 hlt)
  have hb' : (1 : ℤ) ≤ b := by exact_mod_cast hb
  linarith

/-- **Incomparability.** For `z ≠ z'` some group position of `z` is smaller than that of
`z'`. If `(u, v)` changes, the first two positions move in opposite directions; if only
`j` changes, the last two do. -/
theorem exists_soriaGroup_lt {N : ℕ} {z z' : ScaleIndex N} (hne : z ≠ z') :
    ∃ i, soriaGroup N z i < soriaGroup N z' i := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨j, hj⟩⟩ := z
  obtain ⟨⟨u', hu'⟩, ⟨v', hv'⟩, ⟨j', hj'⟩⟩ := z'
  by_cases huv : u = u' ∧ v = v'
  · obtain ⟨rfl, rfl⟩ := huv
    have hjj : j ≠ j' := by
      rintro rfl
      exact hne rfl
    rcases lt_or_gt_of_ne hjj with h | h
    · exact ⟨2, show u * N + j + 1 < u * N + j' + 1 by omega⟩
    · exact ⟨3, show v * N + (N - 1 - j) + 1 < v * N + (N - 1 - j') + 1 by omega⟩
  · rcases lt_trichotomy (u * N + (N - 1 - v)) (u' * N + (N - 1 - v')) with h | h | h
    · exact ⟨0, show u * N + (N - 1 - v) + 1 < u' * N + (N - 1 - v') + 1 by omega⟩
    · have := (digit_eq_iff (by omega) (by omega)).1 h
      exact absurd ⟨this.1, by omega⟩ huv
    · have hlex := (digit_lt_iff (by omega) (by omega)).1 h
      have hlt : (N - 1 - u) * N + v < (N - 1 - u') * N + v' :=
        (digit_lt_iff hv hv').2 (by omega)
      exact ⟨1, show (N - 1 - u) * N + v + 1 < (N - 1 - u') * N + v' + 1 by omega⟩

/-- **The scale construction**. -/
theorem soriaScaleConstruction : SoriaScaleConstruction := fun N b hN _ =>
  ⟨fun z => ⟨one_le_soriaA₁ hN z, one_le_soriaA₂ hN z⟩,
    fun z i => le_soriaGen b hN z i,
    fun z => neg_soriaGen_mem_soriaScales b N z,
    fun z i => soriaGroup_mem_Icc z i,
    fun z z' i h => soriaGen_add_le_of_soriaGroup_lt b hN z z' i h,
    fun _ _ hne => exists_soriaGroup_lt hne⟩

/-- Every group position `g ∈ {1, …, N²}` occurs in every coordinate: write
`g - 1 = qN + r` with `q, r < N`. -/
theorem soriaGroup_surjective (N : ℕ) (hN : 1 ≤ N) (i : Fin 4) (g : ℕ) (hg1 : 1 ≤ g)
    (hg2 : g ≤ N ^ 2) : ∃ z : ScaleIndex N, soriaGroup N z i = g := by
  have hN0 : 0 < N := by omega
  have hq : (g - 1) / N < N := by
    rw [Nat.div_lt_iff_lt_mul hN0]
    rw [sq] at hg2
    omega
  have hr : (g - 1) % N < N := Nat.mod_lt _ hN0
  have hdm : (g - 1) / N * N + (g - 1) % N + 1 = g := by
    have := Nat.div_add_mod (g - 1) N
    rw [Nat.mul_comm] at this
    omega
  generalize (g - 1) / N = q at hq hdm
  generalize (g - 1) % N = r at hr hdm
  fin_cases i
  · refine ⟨(⟨q, hq⟩, ⟨N - 1 - r, by omega⟩, ⟨0, hN0⟩), ?_⟩
    show q * N + (N - 1 - (N - 1 - r)) + 1 = g
    rw [show N - 1 - (N - 1 - r) = r by omega]
    exact hdm
  · refine ⟨(⟨N - 1 - q, by omega⟩, ⟨r, hr⟩, ⟨0, hN0⟩), ?_⟩
    show (N - 1 - (N - 1 - q)) * N + r + 1 = g
    rw [show N - 1 - (N - 1 - q) = q by omega]
    exact hdm
  · exact ⟨(⟨q, hq⟩, ⟨0, hN0⟩, ⟨r, hr⟩), hdm⟩
  · refine ⟨(⟨0, hN0⟩, ⟨q, hq⟩, ⟨N - 1 - r, by omega⟩), ?_⟩
    show q * N + (N - 1 - (N - 1 - r)) + 1 = g
    rw [show N - 1 - (N - 1 - r) = r by omega]
    exact hdm

end ScaleConstruction

/-! ## The width lower bound

Set `b = 1`. The rectangle `R(z)` is the product of the standard dyadic
intervals with lower endpoint `0` and lengths `2^{-nᵢ(z)}`; all `N³` rectangles contain the
point `(2^{-M}, …, 2^{-M})` once `M` bounds every generation. The labels `N² - kᵢ(z)` are
nondecreasing under inclusion, and their `N³` vectors are pairwise incomparable. -/

section Width

open BoxIntegral

/-- The standard dyadic interval with lower endpoint `0` and length `2^{-n}`. -/
def cornerInterval (n : ℤ) : Box (Fin 1) where
  lower := fun _ => 0
  upper := fun _ => (2 : ℝ) ^ (-n)
  lower_lt_upper := fun _ => zpow_pos (by norm_num) _

theorem cornerInterval_lower (n : ℤ) (j : Fin 1) : (cornerInterval n).lower j = 0 := rfl

theorem cornerInterval_upper (n : ℤ) (j : Fin 1) :
    (cornerInterval n).upper j = (2 : ℝ) ^ (-n) := rfl

/-- The corner interval of generation `n` is a standard dyadic interval of scale `-n`. -/
theorem cornerInterval_mem_shiftedCubes (n : ℤ) :
    cornerInterval n ∈ shiftedCubes (fun _ => 0) (-n) :=
  ⟨fun _ => 0, fun _ => ⟨by simp [cornerInterval], by simp [cornerInterval]⟩⟩

/-- Inclusion of corner intervals reverses generations. -/
theorem le_of_cornerInterval_subset {n n' : ℤ}
    (h : (cornerInterval n : Set (Fin 1 → ℝ)) ⊆ cornerInterval n') : n' ≤ n := by
  rw [Box.coe_subset_coe, Box.le_iff_bounds] at h
  have h0 : (2 : ℝ) ^ (-n) ≤ (2 : ℝ) ^ (-n') := h.2 0
  rw [zpow_le_zpow_iff_right₀ (by norm_num)] at h0
  omega

/-- Distinct generations give distinct corner intervals. -/
theorem cornerInterval_injective : Function.Injective cornerInterval := by
  intro n n' h
  apply le_antisymm
  · exact le_of_cornerInterval_subset (n := n') (n' := n) (subset_of_eq (by rw [h]))
  · exact le_of_cornerInterval_subset (n := n) (n' := n') (subset_of_eq (by rw [h]))

/-- The rectangle `R(z)`: the product of the corner intervals of the generations `nᵢ(z)`. -/
def soriaCornerRect (b N : ℕ) (z : ScaleIndex N) : Rectangle scalarDims :=
  fun i => cornerInterval (soriaGen b N z i)

/-- `R(z)` belongs to Soria's standard dyadic family. -/
theorem soriaCornerRect_mem (b : ℕ) {N : ℕ} (z : ScaleIndex N) :
    soriaCornerRect b N z ∈ soriaStandardFamily :=
  ⟨fun i => -soriaGen b N z i, neg_soriaGen_mem_soriaScales b N z,
    fun i => cornerInterval_mem_shiftedCubes (soriaGen b N z i)⟩

/-- An explicit bound for all generations: before multiplication by `b`, each of
`a₁, a₂, a₁ + a₂, a₁ + 2a₂` is at most `4A = 64N³ + 4`. -/
theorem soriaGen_le (b N : ℕ) (z : ScaleIndex N) (i : Fin 4) :
    soriaGen b N z i ≤ ((b * (64 * N ^ 3 + 4) : ℕ) : ℤ) := by
  obtain ⟨hu0, hu1⟩ := fin_cast_bounds z.1
  obtain ⟨hv0, hv1⟩ := fin_cast_bounds z.2.1
  obtain ⟨hj0, hj1⟩ := fin_cast_bounds z.2.2
  have hn0 : (0 : ℤ) ≤ N := by positivity
  have hn1 : (0 : ℤ) ≤ N - 1 := by linarith
  have hb : (0 : ℤ) ≤ b := by positivity
  have key : ∀ c : ℤ, c ≤ 64 * (N : ℤ) ^ 3 + 4 →
      (b : ℤ) * c ≤ ((b * (64 * N ^ 3 + 4) : ℕ) : ℤ) := fun c hc => by
    push_cast
    exact mul_le_mul_of_nonneg_left hc hb
  have h1 := mul_nonneg (mul_nonneg hn0 hn0) (sub_nonneg.2 hu1)
  have h2 := mul_nonneg (mul_nonneg hn0 hn0) hu0
  have h3 := mul_nonneg hn0 (sub_nonneg.2 hv1)
  have h4 := mul_nonneg hn0 hv0
  have h5 := mul_nonneg (mul_nonneg hn0 hn0) hn1
  have h6 := mul_nonneg hn0 hn1
  fin_cases i
  · exact key (soriaA₁ N z) (by unfold soriaA₁ soriaA soriaL; nlinarith)
  · exact key (soriaA₂ N z) (by unfold soriaA₂ soriaA soriaL; nlinarith)
  · exact key (soriaA₁ N z + soriaA₂ N z) (by unfold soriaA₁ soriaA₂ soriaA soriaL; nlinarith)
  · exact key (soriaA₁ N z + 2 * soriaA₂ N z)
      (by unfold soriaA₁ soriaA₂ soriaA soriaL; nlinarith)

/-- The rectangles `R(z)` have a common point: `(2^{-M}, …, 2^{-M})` with `M` a bound for
all generations. -/
theorem exists_common_point (b N : ℕ) :
    ∃ x : Point scalarDims, ∀ z : ScaleIndex N, x ∈ rectangle (soriaCornerRect b N z) := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ z i, soriaGen b N z i ≤ M :=
    ⟨b * (64 * N ^ 3 + 4), soriaGen_le b N⟩
  refine ⟨fun _ => (2 : ℝ) ^ (-(M : ℤ)), fun z => ?_⟩
  intro i j
  constructor
  · rw [show (soriaCornerRect b N z i).lower j = 0 from cornerInterval_lower _ _]
    exact zpow_pos (by norm_num) _
  · rw [show (soriaCornerRect b N z i).upper j = (2 : ℝ) ^ (-soriaGen b N z i) from
      cornerInterval_upper _ _]
    exact (zpow_le_zpow_iff_right₀ (by norm_num)).2 (by linarith [hM z i])

open scoped Classical in
/-- The labels of the width construction: `rᵢ(Q) = N² - kᵢ(z)` if `Q` is the `i`-th factor of
some `R(z)` (with `b = 1`), and `0` otherwise. -/
def soriaLabel (N : ℕ) (i : Fin 4) (Q : Box (Fin (scalarDims i))) : Fin (N ^ 2 - 1 + 1) :=
  if h : ∃ z : ScaleIndex N, soriaCornerRect 1 N z i = Q then
    ⟨N ^ 2 - soriaGroup N h.choose i, by have := (soriaGroup_mem_Icc h.choose i).1; omega⟩
  else 0

/-- The label of the `i`-th factor of `R(z)` is `N² - kᵢ(z)`. It does not depend on the
choice of `z`: equal factors have equal generations, hence equal group positions. -/
theorem soriaLabel_cornerRect {N : ℕ} (hN : 2 ≤ N) (z : ScaleIndex N) (i : Fin 4) :
    (soriaLabel N i (soriaCornerRect 1 N z i) : ℕ) = N ^ 2 - soriaGroup N z i := by
  unfold soriaLabel
  split
  swap
  · rename_i h
    exact absurd ⟨z, rfl⟩ h
  rename_i h
  have hgen : soriaGen 1 N h.choose i = soriaGen 1 N z i :=
    cornerInterval_injective (h.choose_spec : cornerInterval (soriaGen 1 N h.choose i) =
      cornerInterval (soriaGen 1 N z i))
  have hk : soriaGroup N h.choose i = soriaGroup N z i :=
    le_antisymm (soriaGroup_le_of_soriaGen_le hN le_rfl hgen.le)
      (soriaGroup_le_of_soriaGen_le hN le_rfl hgen.ge)
  show N ^ 2 - soriaGroup N h.choose i = N ^ 2 - soriaGroup N z i
  rw [hk]

/-- **Width lower bound**: `W_ℰ(N² - 1) ≥ N³` on Soria's family. -/
theorem soriaWidthLower : SoriaWidthLower := by
  classical
  intro N hN
  -- The corner rectangles with the labels `N² - kᵢ(z)` form an admissible assignment.
  have hadm : AdmissibleLabels soriaStandardFamily (N ^ 2 - 1)
      (Finset.univ.image (soriaCornerRect 1 N)) (soriaLabel N) := by
    refine ⟨?_, ?_, ?_⟩
    · intro I hI
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hI)
      exact soriaCornerRect_mem 1 z
    · obtain ⟨x, hx⟩ := exists_common_point 1 N
      refine ⟨x, fun I hI => ?_⟩
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hI
      exact hx z
    · intro i I hI J hJ hsub
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hI
      obtain ⟨z', -, rfl⟩ := Finset.mem_image.1 hJ
      have hgen : soriaGen 1 N z' i ≤ soriaGen 1 N z i :=
        le_of_cornerInterval_subset (n := soriaGen 1 N z i) (n' := soriaGen 1 N z' i) hsub
      have hk := soriaGroup_le_of_soriaGen_le hN le_rfl hgen
      show (soriaLabel N i (soriaCornerRect 1 N z i) : ℕ) ≤
        (soriaLabel N i (soriaCornerRect 1 N z' i) : ℕ)
      rw [soriaLabel_cornerRect hN, soriaLabel_cornerRect hN]
      omega
  refine le_trans ?_ (width_labelImage_le_widthCount hadm)
  have hval : ∀ z i, ((labelVector (soriaLabel N) (soriaCornerRect 1 N z) i : Fin _) : ℕ) =
      N ^ 2 - soriaGroup N z i := fun z i => soriaLabel_cornerRect hN z i
  -- Distinct tuples give distinct label vectors.
  have hinj : Function.Injective fun z : ScaleIndex N =>
      labelVector (soriaLabel N) (soriaCornerRect 1 N z) := by
    intro z z' h
    by_contra hne
    obtain ⟨i, hi⟩ := exists_soriaGroup_lt hne
    have h1 := congrArg (fun v => ((v i : Fin _) : ℕ)) h
    simp only at h1
    have e1 := hval z i
    have e2 := hval z' i
    have b1 := (soriaGroup_mem_Icc z' i).2
    omega
  -- The label vectors are pairwise incomparable.
  have hanti : IsAntichain (· ≤ ·) (labelImage (soriaLabel N)
      (Finset.univ.image (soriaCornerRect 1 N)) : Set (Fin 4 → Fin (N ^ 2 - 1 + 1))) := by
    intro a ha c hc hne hac
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hc)
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hI
    obtain ⟨z', -, rfl⟩ := Finset.mem_image.1 hJ
    have hzz : z ≠ z' := fun h => hne (by rw [h])
    obtain ⟨i, hi⟩ := exists_soriaGroup_lt hzz
    have h1 : ((labelVector (soriaLabel N) (soriaCornerRect 1 N z) i : Fin _) : ℕ) ≤
        (labelVector (soriaLabel N) (soriaCornerRect 1 N z') i : ℕ) := hac i
    rw [hval, hval] at h1
    have b1 := (soriaGroup_mem_Icc z' i).2
    omega
  have hcard : (labelImage (soriaLabel N) (Finset.univ.image (soriaCornerRect 1 N))).card =
      N ^ 3 := by
    rw [labelImage, Finset.image_image,
      Finset.card_image_of_injective (f := labelVector (soriaLabel N) ∘ soriaCornerRect 1 N) _ hinj,
      Finset.card_univ,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    ring
  rw [← hcard]
  unfold _root_.Zygmund.IncomparableLabelVectors.width
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.2 ⟨Finset.mem_powerset_self _, hanti⟩)

end Width

end

end Zygmund.DyadicFamilies.Soria
