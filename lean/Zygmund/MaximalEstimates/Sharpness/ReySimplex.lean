module

public import Zygmund.Rectangles.Definitions
public import Zygmund.FixedFamily.Definitions
public import Zygmund.Continuous.FreeScaleLower
public import Zygmund.DyadicFamilies.SignedEstimates.VolumeOne

/-!
# Rey's simplex example in two parameters: the initial witness

Rey’s simplex example uses, for a large integer `N`, the dyadic
rectangles of volume one that contain the origin and have no side shorter than `2^{-N}`:
`R_a = ∏ [0, 2^{a_i})` with `∑ a_i = 0` and `a_i ≥ -N`. In two parameters with interval
factors these are `R_a = [0, 2^a) × [0, 2^{-a})`, `-N ≤ a ≤ N`.

In positive block dimensions `d₀, d₁` we take the cube factors
`[0, 2^{d₁ a})^{d₀}` and `[0, 2^{-d₀ a})^{d₁}`, which again have volume `2^{d₀ d₁ a} 2^{-d₀ d₁ a} = 1`.
For interval factors (`d₀ = d₁ = 1`) this is Rey's family.

The family `E_N` has the properties used in Rey's argument:
* its members are cubes of the standard dyadic grid `2^k ([0,1)^n + z)` in each block;
* it is an antichain: for `a < a'` the first factor of `R_a` is strictly smaller and the second
  strictly larger than those of `R_{a'}`;
* it is `2^{-m}`-sparse with `m = 2`, with the pairwise disjoint sets
  `(Q_a \ Q'_a) × (P_a \ P'_a)`, where `Q'_a, P'_a` are the dyadic children of the factors
  containing the origin; their measure is `(1 - 2^{-d₀})(1 - 2^{-d₁}) |R_a| ≥ |R_a|/4`;
* it has `2N + 1` members, each of volume one;
* every member contains the common rectangle `[0, 2^{-d₁ N})^{d₀} × [0, 2^{-d₀ N})^{d₁}` of
  volume `2^{-2 d₀ d₁ N}` (the square `[0, 2^{-N})²` for interval factors).

This family is only `1/4`-sparse. The half-sparse family needed in the sparse exponential overlap bound is
selected from it in `Zygmund.MaximalEstimates.Sharpness.Selection`.

Rectangles are corner data `R : Rectangle d`; the sets are the half-open products
`rectangleIco R`, and all measures are Lebesgue measure.
-/

open MeasureTheory BoxIntegral
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.HalfOpen.Witnesses

open Zygmund.RectangleGeometry Zygmund.DyadicFamilies.FixedFamily

noncomputable section

/-! ## The family -/

/-- The cube `[0, 2^k)ⁿ` of the standard dyadic grid, as corner data. -/
def reyCube (n : ℕ) (k : ℤ) : Box (Fin n) where
  lower := fun _ => 0
  upper := fun _ => (2 : ℝ) ^ k
  lower_lt_upper := fun _ => zpow_pos (by norm_num : (0 : ℝ) < 2) k

/-- The side-length exponents `(d₁ a, -d₀ a)` of the two factors of `R_a`. -/
def reyScale (d : Fin 2 → ℕ) (a : ℤ) : Fin 2 → ℤ :=
  ![(d 1 : ℤ) * a, -((d 0 : ℤ) * a)]

/-- Rey's rectangle `R_a = [0, 2^{d₁ a})^{d₀} × [0, 2^{-d₀ a})^{d₁}`, of volume one. -/
def reySimplexRectangle (d : Fin 2 → ℕ) (a : ℤ) : Rectangle d :=
  fun i => reyCube (d i) (reyScale d a i)

open Classical in
/-- Rey's simplex family `E_N = {R_a : -N ≤ a ≤ N}` in two parameters. -/
def reySimplexFamily (d : Fin 2 → ℕ) (N : ℕ) : Finset (Rectangle d) :=
  (Finset.Icc (-(N : ℤ)) N).image (reySimplexRectangle d)

/-- The side-length exponents `(-d₁ N, -d₀ N)` of the common rectangle. -/
def reyCommonScale (d : Fin 2 → ℕ) (N : ℕ) : Fin 2 → ℤ :=
  ![-((d 1 : ℤ) * N), -((d 0 : ℤ) * N)]

/-- The common rectangle `[0, 2^{-d₁ N})^{d₀} × [0, 2^{-d₀ N})^{d₁}` contained in every member
of `E_N`. -/
def reyCommonRectangle (d : Fin 2 → ℕ) (N : ℕ) : Rectangle d :=
  fun i => reyCube (d i) (reyCommonScale d N i)

/-! ## The statement -/

/-- **The initial two-parameter witness** (Rey's simplex example with `m = 2`). For positive
block dimensions `d₀, d₁` and every `N`, the family `E_N`
* consists of products of cubes of the standard dyadic grid (`shiftedCubes` with zero shift);
* is incomparable;
* is `1/4`-sparse, that is `2^{-m}`-sparse with `m = 2`;
* has `2N + 1` members, each of volume one;
* has all members containing the common rectangle, of volume `2^{-2 d₀ d₁ N}`. -/
def ReySimplexWitness : Prop :=
  ∀ d : Fin 2 → ℕ, (∀ i, 0 < d i) → ∀ N : ℕ,
    (∀ R ∈ reySimplexFamily d N, ∀ i, ∃ k : ℤ, R i ∈ shiftedCubes (fun _ => 0) k) ∧
    Incomparable (reySimplexFamily d N : Set (Rectangle d)) ∧
    SetSparse volume rectangleIco (1 / 4) (reySimplexFamily d N : Set (Rectangle d)) ∧
    (reySimplexFamily d N).card = 2 * N + 1 ∧
    (∀ R ∈ reySimplexFamily d N, volume (rectangleIco R) = 1) ∧
    (∀ R ∈ reySimplexFamily d N, rectangleIco (reyCommonRectangle d N) ⊆ rectangleIco R) ∧
    volume (rectangleIco (reyCommonRectangle d N)) =
      ENNReal.ofReal ((2 : ℝ) ^ (-(2 * (d 0 : ℤ) * d 1 * N)))

/-! ## Cubes at the origin -/

/-- The half-open cube with corners `Q` is the product of the intervals
`[lower_j, upper_j)`. -/
theorem cubeIco_eq_univ_pi_Ico {n : ℕ} (Q : Box (Fin n)) :
    cubeIco Q = Set.univ.pi fun j => Set.Ico (Q.lower j) (Q.upper j) := by
  ext x
  simp [cubeIco]

theorem measurableSet_cubeIco' {n : ℕ} (Q : Box (Fin n)) : MeasurableSet (cubeIco Q) := by
  rw [cubeIco_eq_univ_pi_Ico]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ico

/-- `[0, 2^k)ⁿ` has measure `2^{kn}`. -/
theorem volume_cubeIco_reyCube (n : ℕ) (k : ℤ) :
    volume (cubeIco (reyCube n k)) = ENNReal.ofReal ((2 : ℝ) ^ (k * n)) := by
  rw [cubeIco_eq_univ_pi_Ico, volume_pi_pi]
  simp only [reyCube, Real.volume_Ico, sub_zero, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (zpow_pos (by norm_num) k).le, ← zpow_natCast, ← zpow_mul]

/-- The cubes `[0, 2^k)ⁿ` increase with `k`. -/
theorem cubeIco_reyCube_mono (n : ℕ) {k l : ℤ} (h : k ≤ l) :
    cubeIco (reyCube n k) ⊆ cubeIco (reyCube n l) := by
  rw [cubeIco_eq_univ_pi_Ico, cubeIco_eq_univ_pi_Ico]
  exact Set.pi_mono fun _ _ =>
    Set.Ico_subset_Ico le_rfl (zpow_le_zpow_right₀ (by norm_num) h)

/-- The cube `[0, 2^k)ⁿ` belongs to the standard dyadic grid `2^k ([0,1)ⁿ + z)`, with
`z = 0`. -/
theorem reyCube_mem_shiftedCubes (n : ℕ) (k : ℤ) :
    reyCube n k ∈ shiftedCubes (fun _ => 0) k :=
  ⟨0, fun j => by simp [reyCube]⟩

/-- The dyadic child of a cube at its lower corner, `∏ [lower_j, (lower_j + upper_j)/2)`. -/
def lowerChild {n : ℕ} (Q : Box (Fin n)) : Box (Fin n) where
  lower := Q.lower
  upper := fun j => (Q.lower j + Q.upper j) / 2
  lower_lt_upper := fun j => by linarith [Q.lower_lt_upper j]

/-- The lower-corner child of `[0, 2^k)ⁿ` is `[0, 2^{k-1})ⁿ`. -/
theorem cubeIco_lowerChild_reyCube (n : ℕ) (k : ℤ) :
    cubeIco (lowerChild (reyCube n k)) = cubeIco (reyCube n (k - 1)) := by
  have h : ((0 : ℝ) + (2 : ℝ) ^ k) / 2 = (2 : ℝ) ^ (k - 1) := by
    rw [zero_add, zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  ext x
  show (∀ j, (0 : ℝ) ≤ x j ∧ x j < ((0 : ℝ) + (2 : ℝ) ^ k) / 2) ↔
    ∀ j, (0 : ℝ) ≤ x j ∧ x j < (2 : ℝ) ^ (k - 1)
  rw [h]

/-- For `n ≥ 1`, removing the lower-corner child of `[0, 2^k)ⁿ` leaves at least half of
its measure: `|Q \ Q'| = (1 - 2^{-n}) |Q| ≥ |Q|/2`. -/
theorem half_volume_le_volume_cubeIco_diff_lowerChild {n : ℕ} (hn : 0 < n) (k : ℤ) :
    ENNReal.ofReal (1 / 2) * volume (cubeIco (reyCube n k)) ≤
      volume (cubeIco (reyCube n k) \ cubeIco (lowerChild (reyCube n k))) := by
  rw [cubeIco_lowerChild_reyCube,
    measure_sdiff (cubeIco_reyCube_mono n (by linarith))
      (measurableSet_cubeIco' _).nullMeasurableSet
      (by rw [volume_cubeIco_reyCube]; exact ENNReal.ofReal_ne_top),
    volume_cubeIco_reyCube, volume_cubeIco_reyCube,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.ofReal_sub _ (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((k - 1) * (n : ℤ)))]
  apply ENNReal.ofReal_le_ofReal
  have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have h1 : (k - 1) * (n : ℤ) ≤ k * n - 1 := by
    have : (k - 1) * (n : ℤ) = k * n - n := by ring
    linarith
  have h2 : (2 : ℝ) ^ ((k - 1) * (n : ℤ)) ≤ 2 ^ (k * (n : ℤ) - 1) :=
    zpow_le_zpow_right₀ (by norm_num) h1
  rw [zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0)] at h2
  linarith

/-! ## Rectangles as products of cubes -/

section Blocks

variable {m : ℕ} {d : Fin m → ℕ}

/-- A point lies in the product set `∏ᵢ Bᵢ` exactly when its `i`th coordinate block lies in
`Bᵢ` for every `i`; read off from the product formula for the indicator. -/
theorem mem_blockProd_iff {B : ∀ i, Set (Fin (d i) → ℝ)} {x : Point d} :
    x ∈ Continuous.blockProd B ↔ ∀ i, (fun j => x (finSigmaFinEquiv ⟨i, j⟩)) ∈ B i := by
  have h := Continuous.indicator_blockProd B x
  constructor
  · intro hx i
    rw [Set.indicator_of_mem hx] at h
    by_contra hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)] at h
    exact one_ne_zero h
  · intro hx
    by_contra hnot
    rw [Set.indicator_of_notMem hnot,
      Finset.prod_eq_one fun i _ => Set.indicator_of_mem (hx i) _] at h
    exact zero_ne_one h

/-- A half-open rectangle is the product of the half-open cubes of its factors. -/
theorem rectangleIco_eq_blockProd_cubeIco (R : Rectangle d) :
    rectangleIco R = Continuous.blockProd fun i => cubeIco (R i) := by
  ext x
  rw [mem_blockProd_iff]
  simp only [rectangleIco, cubeIco, Set.mem_ofPred_eq]

/-- `|R| = ∏ᵢ |Rᵢ|` for the half-open factors. -/
theorem volume_rectangleIco_eq_prod (R : Rectangle d) :
    volume (rectangleIco R) = ∏ i, volume (cubeIco (R i)) := by
  rw [rectangleIco_eq_blockProd_cubeIco,
    Continuous.volume_blockProd fun i => measurableSet_cubeIco' (R i)]

/-- The sparse set of a rectangle: the points whose coordinate block in every factor lies in
the cube but outside its lower-corner child. -/
def cornerSparseSet (R : Rectangle d) : Set (Point d) :=
  Continuous.blockProd fun i => cubeIco (R i) \ cubeIco (lowerChild (R i))

theorem mem_cornerSparseSet {R : Rectangle d} {x : Point d} :
    x ∈ cornerSparseSet R ↔ ∀ i, (fun j => x (finSigmaFinEquiv ⟨i, j⟩)) ∈
      cubeIco (R i) \ cubeIco (lowerChild (R i)) :=
  mem_blockProd_iff

theorem measurableSet_cornerSparseSet (R : Rectangle d) :
    MeasurableSet (cornerSparseSet R) :=
  Continuous.measurableSet_blockProd fun _ =>
    (measurableSet_cubeIco' _).diff (measurableSet_cubeIco' _)

theorem cornerSparseSet_subset (R : Rectangle d) : cornerSparseSet R ⊆ rectangleIco R := by
  intro x hx
  rw [rectangleIco_eq_blockProd_cubeIco, mem_blockProd_iff]
  exact fun i => (mem_cornerSparseSet.1 hx i).1

end Blocks

/-! ## The members of `E_N` -/

section Family

variable {d : Fin 2 → ℕ}

theorem reyScale_zero (d : Fin 2 → ℕ) (a : ℤ) : reyScale d a 0 = (d 1 : ℤ) * a := rfl

theorem reyScale_one (d : Fin 2 → ℕ) (a : ℤ) : reyScale d a 1 = -((d 0 : ℤ) * a) := rfl

/-- `R_a` has volume `2^{d₁ a d₀} 2^{-d₀ a d₁} = 1`. -/
theorem volume_reySimplexRectangle (d : Fin 2 → ℕ) (a : ℤ) :
    volume (rectangleIco (reySimplexRectangle d a)) = 1 := by
  rw [volume_rectangleIco_eq_prod, Fin.prod_univ_two]
  simp only [reySimplexRectangle, reyScale_zero, reyScale_one, volume_cubeIco_reyCube]
  rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((d 1 : ℤ) * a * (d 0 : ℤ))),
    ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    show (d 1 : ℤ) * a * (d 0 : ℤ) + -((d 0 : ℤ) * a) * (d 1 : ℤ) = 0 by ring, zpow_zero,
    ENNReal.ofReal_one]

/-- **Antichain.** If `R_a ⊆ R_b`, then comparing the first sides gives `2^{d₁ a} ≤ 2^{d₁ b}`
and comparing the second sides gives `2^{-d₀ a} ≤ 2^{-d₀ b}`; hence `a = b`. -/
theorem eq_of_rectangle_reySimplexRectangle_subset (hd : ∀ i, 0 < d i) {a b : ℤ}
    (h : rectangle (reySimplexRectangle d a) ⊆ rectangle (reySimplexRectangle d b)) :
    a = b := by
  have h0 := (Signed.rectangle_subset_iff_bounds.1 h 0 ⟨0, hd 0⟩).1
  have h1 := (Signed.rectangle_subset_iff_bounds.1 h 1 ⟨0, hd 1⟩).1
  change (2 : ℝ) ^ ((d 1 : ℤ) * a) ≤ (2 : ℝ) ^ ((d 1 : ℤ) * b) at h0
  change (2 : ℝ) ^ (-((d 0 : ℤ) * a)) ≤ (2 : ℝ) ^ (-((d 0 : ℤ) * b)) at h1
  rw [zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)] at h0 h1
  have hd0 : (0 : ℤ) < d 0 := by exact_mod_cast hd 0
  have hd1 : (0 : ℤ) < d 1 := by exact_mod_cast hd 1
  exact le_antisymm (le_of_mul_le_mul_left h0 hd1)
    (le_of_mul_le_mul_left (by linarith) hd0)

/-- The sparse set of `R_a` has measure at least `|R_a|/4`: in each factor the cube minus its
lower-corner child keeps at least half of the cube. -/
theorem quarter_volume_le_cornerSparseSet (hd : ∀ i, 0 < d i) (a : ℤ) :
    ENNReal.ofReal (1 / 4) * volume (rectangleIco (reySimplexRectangle d a)) ≤
      volume (cornerSparseSet (reySimplexRectangle d a)) := by
  rw [volume_rectangleIco_eq_prod, cornerSparseSet,
    Continuous.volume_blockProd fun i =>
      (measurableSet_cubeIco' _).diff (measurableSet_cubeIco' _),
    Fin.prod_univ_two, Fin.prod_univ_two,
    show ENNReal.ofReal (1 / 4) = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2) by
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num,
    mul_mul_mul_comm]
  exact mul_le_mul' (half_volume_le_volume_cubeIco_diff_lowerChild (hd 0) _)
    (half_volume_le_volume_cubeIco_diff_lowerChild (hd 1) _)

/-- **Disjointness.** For `a < b` the first block of the sparse set of `R_a` lies in
`[0, 2^{d₁ a})^{d₀} ⊆ [0, 2^{d₁ b - 1})^{d₀}`, the lower-corner child of the first factor of
`R_b`, which the sparse set of `R_b` avoids. -/
theorem disjoint_cornerSparseSet (hd : ∀ i, 0 < d i) {a b : ℤ} (hab : a < b) :
    Disjoint (cornerSparseSet (reySimplexRectangle d a))
      (cornerSparseSet (reySimplexRectangle d b)) := by
  rw [Set.disjoint_left]
  intro x hxa hxb
  have hd1 : (1 : ℤ) ≤ d 1 := by exact_mod_cast hd 1
  have hscale : (d 1 : ℤ) * a ≤ (d 1 : ℤ) * b - 1 := by
    nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ d 1) (by omega : (0 : ℤ) ≤ b - a - 1)]
  have h1 : (fun j => x (finSigmaFinEquiv ⟨0, j⟩)) ∈ cubeIco (reyCube (d 0) ((d 1 : ℤ) * a)) :=
    (mem_cornerSparseSet.1 hxa 0).1
  have h2 : (fun j => x (finSigmaFinEquiv ⟨0, j⟩)) ∉
      cubeIco (lowerChild (reyCube (d 0) ((d 1 : ℤ) * b))) :=
    (mem_cornerSparseSet.1 hxb 0).2
  rw [cubeIco_lowerChild_reyCube] at h2
  exact h2 (cubeIco_reyCube_mono _ hscale h1)

/-- `a ↦ R_a` is injective. -/
theorem reySimplexRectangle_injective (hd : ∀ i, 0 < d i) :
    Function.Injective (reySimplexRectangle d) := fun a b hab =>
  eq_of_rectangle_reySimplexRectangle_subset hd (by rw [hab])

/-- Every member of `E_N` contains the common rectangle: `-d₁ N ≤ d₁ a` and
`-d₀ N ≤ -d₀ a` for `-N ≤ a ≤ N`. -/
theorem rectangleIco_reyCommonRectangle_subset {N : ℕ} {a : ℤ}
    (ha : a ∈ Finset.Icc (-(N : ℤ)) N) :
    rectangleIco (reyCommonRectangle d N) ⊆ rectangleIco (reySimplexRectangle d a) := by
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 ha
  have hd0 : (0 : ℤ) ≤ d 0 := Int.natCast_nonneg _
  have hd1 : (0 : ℤ) ≤ d 1 := Int.natCast_nonneg _
  rw [rectangleIco_eq_blockProd_cubeIco, rectangleIco_eq_blockProd_cubeIco]
  intro x hx
  rw [mem_blockProd_iff] at hx ⊢
  rw [Fin.forall_fin_two]
  refine ⟨cubeIco_reyCube_mono _ ?_ (hx 0), cubeIco_reyCube_mono _ ?_ (hx 1)⟩
  · change -((d 1 : ℤ) * N) ≤ (d 1 : ℤ) * a
    nlinarith
  · change -((d 0 : ℤ) * N) ≤ -((d 0 : ℤ) * a)
    nlinarith

/-- The common rectangle has volume `2^{-d₁ N d₀} 2^{-d₀ N d₁} = 2^{-2 d₀ d₁ N}`. -/
theorem volume_reyCommonRectangle (d : Fin 2 → ℕ) (N : ℕ) :
    volume (rectangleIco (reyCommonRectangle d N)) =
      ENNReal.ofReal ((2 : ℝ) ^ (-(2 * (d 0 : ℤ) * d 1 * N))) := by
  rw [volume_rectangleIco_eq_prod, Fin.prod_univ_two]
  change volume (cubeIco (reyCube (d 0) (-((d 1 : ℤ) * N)))) *
      volume (cubeIco (reyCube (d 1) (-((d 0 : ℤ) * N)))) = _
  rw [volume_cubeIco_reyCube, volume_cubeIco_reyCube,
    ← ENNReal.ofReal_mul
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-((d 1 : ℤ) * N) * (d 0 : ℤ))),
    ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    show -((d 1 : ℤ) * N) * (d 0 : ℤ) + -((d 0 : ℤ) * N) * (d 1 : ℤ) =
      -(2 * (d 0 : ℤ) * d 1 * N) by ring]

end Family

/-! ## The witness -/

/-- The members of `E_N` are the rectangles `R_a`, `-N ≤ a ≤ N`. -/
theorem mem_reySimplexFamily {d : Fin 2 → ℕ} {N : ℕ} {R : Rectangle d} :
    R ∈ reySimplexFamily d N ↔ ∃ a ∈ Finset.Icc (-(N : ℤ)) N, reySimplexRectangle d a = R := by
  simp only [reySimplexFamily, Finset.mem_image]

/-- The members of `E_N` are incomparable also for the half-open rectangles. -/
theorem incomparableIco_reySimplexFamily {d : Fin 2 → ℕ} (hd : ∀ i, 0 < d i) (N : ℕ) :
    ∀ R ∈ reySimplexFamily d N, ∀ S ∈ reySimplexFamily d N,
      rectangleIco R ⊆ rectangleIco S → R = S := by
  intro R hR S hS h
  obtain ⟨a, -, rfl⟩ := mem_reySimplexFamily.1 hR
  obtain ⟨b, -, rfl⟩ := mem_reySimplexFamily.1 hS
  rw [eq_of_rectangle_reySimplexRectangle_subset hd
    ((Signed.rectangle_subset_iff_rectangleIco_subset _ _).2 h)]

/-- `E_N` is `1/4`-sparse, with the pairwise disjoint sets `cornerSparseSet R_a`. -/
theorem setSparse_reySimplexFamily {d : Fin 2 → ℕ} (hd : ∀ i, 0 < d i) (N : ℕ) :
    SetSparse volume rectangleIco (1 / 4) (reySimplexFamily d N : Set (Rectangle d)) := by
  refine ⟨cornerSparseSet, fun R hR => ?_, ?_⟩
  · obtain ⟨a, -, rfl⟩ := mem_reySimplexFamily.1 (Finset.mem_coe.1 hR)
    exact ⟨(measurableSet_cornerSparseSet _).nullMeasurableSet, cornerSparseSet_subset _,
      quarter_volume_le_cornerSparseSet hd a⟩
  · intro R hR S hS hRS
    obtain ⟨a, -, rfl⟩ := mem_reySimplexFamily.1 (Finset.mem_coe.1 hR)
    obtain ⟨b, -, rfl⟩ := mem_reySimplexFamily.1 (Finset.mem_coe.1 hS)
    rcases lt_trichotomy a b with h | rfl | h
    · exact disjoint_cornerSparseSet hd h
    · exact absurd rfl hRS
    · exact (disjoint_cornerSparseSet hd h).symm

/-- `E_N` has `2N + 1` members. -/
theorem card_reySimplexFamily {d : Fin 2 → ℕ} (hd : ∀ i, 0 < d i) (N : ℕ) :
    (reySimplexFamily d N).card = 2 * N + 1 := by
  classical
  refine (Finset.card_image_of_injective _ (reySimplexRectangle_injective hd)).trans ?_
  rw [Int.card_Icc]
  omega

/-- **Rey's simplex example in two parameters**: the
initial `1/4`-sparse witness `E_N`. -/
theorem reySimplexWitness : ReySimplexWitness := by
  intro d hd N
  refine ⟨?_, ?_, setSparse_reySimplexFamily hd N, card_reySimplexFamily hd N, ?_, ?_,
    volume_reyCommonRectangle d N⟩
  · intro R hR i
    obtain ⟨a, -, rfl⟩ := mem_reySimplexFamily.1 hR
    exact ⟨reyScale d a i, reyCube_mem_shiftedCubes (d i) _⟩
  · intro R hR S hS h
    obtain ⟨a, -, rfl⟩ := mem_reySimplexFamily.1 (Finset.mem_coe.1 hR)
    obtain ⟨b, -, rfl⟩ := mem_reySimplexFamily.1 (Finset.mem_coe.1 hS)
    rw [eq_of_rectangle_reySimplexRectangle_subset hd h]
  · intro R hR
    obtain ⟨a, -, rfl⟩ := mem_reySimplexFamily.1 hR
    exact volume_reySimplexRectangle d a
  · intro R hR
    obtain ⟨a, ha, rfl⟩ := mem_reySimplexFamily.1 hR
    exact rectangleIco_reyCommonRectangle_subset ha

end

end Zygmund.DyadicFamilies.HalfOpen.Witnesses
