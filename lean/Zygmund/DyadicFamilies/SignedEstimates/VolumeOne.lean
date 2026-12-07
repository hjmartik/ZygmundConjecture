module

public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Zygmund.Rectangles.Definitions
public import Zygmund.Endpoint.Specification.RectangleAndWeightIdentities
public import Zygmund.Endpoint.ShiftedGrid

/-!
# The volume-one family requires endpoint power `m - 1`

For the volume-one example, take `m = n + 1 ≥ 2` scalar factors and the
standard dyadic grid of half-open intervals `[2^k z, 2^k (z + 1))`, given by
`shiftedCubes 0 k`. The dyadic graph of `Φ(k₁, …, kₙ) = -(k₁ + ⋯ + kₙ)` consists
of the dyadic rectangles of volume one. These rectangles are incomparable.

For an integer `J ≥ 1` let `f` be the indicator of `[0, 2^(-J))^m` and
`λ = 2^(-mJ-1)`. The rectangles `I_a = ∏ [0, 2^(a_i - J))`, `∑ a_i = mJ`,
`a_i ≥ 0`, have average `2^(-mJ) > λ`, and their disjoint upper corners give
`|{M f > λ}| ≥ 2^(-m) C(mJ + m - 1, m - 1)`, while
`∫ (f/λ) [log(e + f/λ)]^α = 2 [log(e + 2^(mJ+1))]^α`.
Letting `J` grow forces `α ≥ m - 1`. The interiors of the same rectangles
give the same conclusion for the continuous family of volume-one rectangles.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.Signed

open Zygmund.RectangleGeometry

noncomputable section

variable {n : ℕ}

/-- Scalar factors: every factor is one-dimensional. -/
abbrev scalarDims (n : ℕ) : Fin (n + 1) → ℕ := fun _ => 1

/-- The dyadic graph of `Φ(k) = -(k₁ + ⋯ + kₙ)` in the standard dyadic grid:
products of half-open dyadic intervals with side lengths
`(2^k₁, …, 2^kₙ, 2^(-(k₁ + ⋯ + kₙ)))`. -/
def volumeOneDyadic (n : ℕ) : Set (Rectangle (scalarDims n)) :=
  {R | ∃ k : Fin n → ℤ, ∀ i,
    R i ∈ shiftedCubes (fun _ => 0) ((Fin.snoc k (-∑ a, k a) : Fin (n + 1) → ℤ) i)}

/-- The continuous volume-one family: side lengths `(s₁, …, sₙ, (s₁ ⋯ sₙ)⁻¹)`. -/
def volumeOnePhi (n : ℕ) (s : Fin n → Set.Ioi (0 : ℝ)) : Set.Ioi (0 : ℝ) :=
  ⟨(∏ i, (s i).1)⁻¹, inv_pos.mpr (Finset.prod_pos fun i _ => (s i).2)⟩

/-- The indicator of the cube `[0, 2^(-J))^m`. -/
def smallCubeIndicator (n J : ℕ) : Point (scalarDims n) → ℝ :=
  Set.indicator {x | ∀ j, 0 ≤ x j ∧ x j < (2 : ℝ) ^ (-(J : ℤ))} (fun _ => 1)

/-- The level `λ = 2^(-mJ-1)` with `m = n + 1`. -/
def volumeOneLevel (n J : ℕ) : ℝ := (2 : ℝ) ^ (-(((n + 1) * J : ℕ) : ℤ) - 1)

/-- The logarithmic integral `∫ (|f|/λ) [log(e + |f|/λ)]^α` of the endpoint estimate. -/
def logIntegral {m : ℕ} {d : Fin m → ℕ} (α lam : ℝ) (f : Point d → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (|f x| / lam * Real.log (Real.exp 1 + |f x| / lam) ^ α)

/-- Stars and bars: the vectors `a ∈ ℕ^(n+1)` with `∑ a_i = N` number
`C(N + n, n)`. -/
theorem natCard_sum_eq (n N : ℕ) :
    Nat.card {a : Fin (n + 1) → ℕ // ∑ i, a i = N} = (N + n).choose n := by
  rw [← Nat.card_congr (Sym.equivNatSumOfFintype (Fin (n + 1)) N), Nat.card_eq_fintype_card,
    Sym.card_sym_eq_choose, Fintype.card_fin]
  have h : n + 1 + N - 1 = N + n := by omega
  rw [h, Nat.choose_symm_add]

/-! ### Coordinate descriptions of rectangles

A rectangle is the product over the scalar coordinates `k ↔ (i, j)` of its
coordinate intervals; `finSigmaFinEquiv.symm k = (i, j)` recovers the factor `i`
and the coordinate `j` inside that factor. -/

section Coordinates

variable {m : ℕ} {d : Fin m → ℕ}

/-- `rectangle R` is the product of the scalar intervals `(lower, upper]`. -/
theorem rectangle_eq_univ_pi (R : Rectangle d) :
    rectangle R = Set.univ.pi fun k =>
      Set.Ioc ((R (finSigmaFinEquiv.symm k).1).lower (finSigmaFinEquiv.symm k).2)
        ((R (finSigmaFinEquiv.symm k).1).upper (finSigmaFinEquiv.symm k).2) := by
  ext x
  simp only [rectangle, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioc]
  constructor
  · intro h k
    simpa using h (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2
  · intro h i j
    have := h (finSigmaFinEquiv ⟨i, j⟩)
    rw [Equiv.symm_apply_apply] at this
    exact this

/-- `rectangleIco R` is the product of the scalar intervals `[lower, upper)`. -/
theorem rectangleIco_eq_univ_pi (R : Rectangle d) :
    rectangleIco R = Set.univ.pi fun k =>
      Set.Ico ((R (finSigmaFinEquiv.symm k).1).lower (finSigmaFinEquiv.symm k).2)
        ((R (finSigmaFinEquiv.symm k).1).upper (finSigmaFinEquiv.symm k).2) := by
  ext x
  simp only [rectangleIco, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies,
    Set.mem_Ico]
  constructor
  · intro h k
    simpa using h (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2
  · intro h i j
    have := h (finSigmaFinEquiv ⟨i, j⟩)
    rw [Equiv.symm_apply_apply] at this
    exact this

/-- If `rectangle R ⊆ rectangle S`, then each coordinate interval of `R` lies in
the corresponding interval of `S`, since the factors are nonempty. -/
theorem bounds_of_rectangle_subset {R S : Rectangle d} (h : rectangle R ⊆ rectangle S)
    (i : Fin m) (j : Fin (d i)) :
    (R i).upper j ≤ (S i).upper j ∧ (S i).lower j ≤ (R i).lower j := by
  rw [rectangle_eq_univ_pi, rectangle_eq_univ_pi, Set.pi_subset_pi_iff] at h
  rcases h with h | h
  · have := h (finSigmaFinEquiv ⟨i, j⟩) (Set.mem_univ _)
    rw [Equiv.symm_apply_apply] at this
    exact (Set.Ioc_subset_Ioc_iff ((R i).lower_lt_upper j)).1 this
  · exfalso
    obtain ⟨k, hk⟩ := Set.univ_pi_eq_empty_iff.1 h
    exact (Set.nonempty_Ioc.2 ((R _).lower_lt_upper _)).ne_empty hk

end Coordinates

/-- Two boxes with the same corners are equal. -/
theorem box_eq_of_corners {ι : Type*} {I I' : BoxIntegral.Box ι} (hl : I.lower = I'.lower)
    (hu : I.upper = I'.upper) : I = I' := by
  cases I
  cases I'
  subst hl hu
  rfl

/-- A volume-one dyadic rectangle has factors of side `2^(K i)` with `∑ K i = 0`. -/
theorem exists_exponents_of_mem_volumeOneDyadic {R : Rectangle (scalarDims n)}
    (hR : R ∈ volumeOneDyadic n) :
    ∃ K : Fin (n + 1) → ℤ, ∑ i, K i = 0 ∧
      ∀ i j, (R i).upper j - (R i).lower j = (2 : ℝ) ^ K i := by
  obtain ⟨k, hk⟩ := hR
  refine ⟨(Fin.snoc k (-∑ a, k a) : Fin (n + 1) → ℤ), ?_, fun i j => ?_⟩
  · rw [Fin.sum_univ_castSucc]
    simp
  · obtain ⟨z, hz⟩ := hk i
    rw [(hz j).2]
    ring

/-- The volume-one rectangles are incomparable. If `R ⊆ S`, the side exponents
satisfy `K_R ≤ K_S` coordinatewise; both sum to zero, so they agree, and nested
intervals of equal length coincide. -/
theorem incomparable_volumeOneDyadic (n : ℕ) : Incomparable (volumeOneDyadic n) := by
  intro R hR S hS hRS
  obtain ⟨K, hK0, hK⟩ := exists_exponents_of_mem_volumeOneDyadic hR
  obtain ⟨L, hL0, hL⟩ := exists_exponents_of_mem_volumeOneDyadic hS
  have hb := bounds_of_rectangle_subset hRS
  have hKL : ∀ i, K i ≤ L i := fun i => by
    obtain ⟨h1, h2⟩ := hb i 0
    have h3 := hK i 0
    have h4 := hL i 0
    rw [← zpow_le_zpow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)]
    linarith
  have hEq : ∀ i, K i = L i := fun i =>
    (Finset.sum_eq_sum_iff_of_le fun i _ => hKL i).1 (hK0.trans hL0.symm) i
      (Finset.mem_univ i)
  funext i
  apply box_eq_of_corners <;> funext j
  · obtain ⟨h1, h2⟩ := hb i j
    have h3 := hK i j
    have h4 := hL i j
    rw [hEq i] at h3
    linarith
  · obtain ⟨h1, h2⟩ := hb i j
    have h3 := hK i j
    have h4 := hL i j
    rw [hEq i] at h3
    linarith

/-! ### Volumes of products of intervals in the scalar coordinates -/

/-- There are `m = n + 1` scalar coordinates. -/
theorem sum_scalarDims (n : ℕ) : ∑ i : Fin (n + 1), scalarDims n i = n + 1 := by
  simp

/-- For scalar factors, a product over the scalar coordinates of a quantity
depending only on the factor is the product over the factors. -/
theorem prod_scalarCoord {M : Type*} [CommMonoid M] (g : Fin (n + 1) → M) :
    ∏ k : Fin (∑ i, scalarDims n i), g (finSigmaFinEquiv.symm k).1 = ∏ i, g i := by
  refine (Equiv.prod_comp finSigmaFinEquiv.symm (fun p => g p.1)).trans ?_
  rw [Fintype.prod_sigma]
  simp

/-- `∏ 2^(e i) = 2^(∑ e i)` for integer exponents. -/
theorem prod_two_zpow {ι : Type*} (s : Finset ι) (e : ι → ℤ) :
    ∏ i ∈ s, (2 : ℝ) ^ e i = 2 ^ ∑ i ∈ s, e i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ two_ne_zero]

/-- The volume of a product of half-open intervals depending only on the factor. -/
theorem volume_pi_Ico_factor (lo up : Fin (n + 1) → ℝ) (h : ∀ i, lo i ≤ up i) :
    volume (Set.univ.pi fun k : Fin (∑ i, scalarDims n i) =>
      Set.Ico (lo (finSigmaFinEquiv.symm k).1) (up (finSigmaFinEquiv.symm k).1)) =
      ENNReal.ofReal (∏ i, (up i - lo i)) := by
  rw [Real.volume_pi_Ico]
  exact (prod_scalarCoord fun i => ENNReal.ofReal (up i - lo i)).trans
    (ENNReal.ofReal_prod_of_nonneg fun i _ => sub_nonneg.2 (h i)).symm

/-- The volume of a product of open intervals depending only on the factor. -/
theorem volume_pi_Ioo_factor (lo up : Fin (n + 1) → ℝ) (h : ∀ i, lo i ≤ up i) :
    volume (Set.univ.pi fun k : Fin (∑ i, scalarDims n i) =>
      Set.Ioo (lo (finSigmaFinEquiv.symm k).1) (up (finSigmaFinEquiv.symm k).1)) =
      ENNReal.ofReal (∏ i, (up i - lo i)) := by
  rw [Real.volume_pi_Ioo]
  exact (prod_scalarCoord fun i => ENNReal.ofReal (up i - lo i)).trans
    (ENNReal.ofReal_prod_of_nonneg fun i _ => sub_nonneg.2 (h i)).symm

/-- `(2^(-J))^m = 2^(-mJ)`. -/
theorem two_zpow_neg_pow (n J : ℕ) :
    ((2 : ℝ) ^ (-(J : ℤ))) ^ (n + 1) = 2 ^ (-(((n + 1) * J : ℕ) : ℤ)) := by
  rw [← zpow_natCast, ← zpow_mul]
  congr 1
  push_cast
  ring

/-- `log(e + t) ≥ 1` for `t ≥ 0`. -/
theorem one_le_log_exp_add {t : ℝ} (ht : 0 ≤ t) : 1 ≤ Real.log (Real.exp 1 + t) := by
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.exp 1 + t) :=
      Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right ht)

/-! ### The small cube and the level `λ` -/

/-- The small cube `[0, 2^(-J))^m` as a product of intervals. -/
theorem smallCubeIndicator_eq (n J : ℕ) :
    smallCubeIndicator n J =
      (Set.univ.pi fun _ : Fin (∑ i, scalarDims n i) =>
        Set.Ico (0 : ℝ) (2 ^ (-(J : ℤ)))).indicator (fun _ => 1) := by
  unfold smallCubeIndicator
  congr 1
  ext x
  simp [Set.mem_pi]

/-- The cube `[0, 2^(-J))^m` has measure `2^(-mJ)`. -/
theorem volume_smallCube (n J : ℕ) :
    volume (Set.univ.pi fun _ : Fin (∑ i, scalarDims n i) =>
      Set.Ico (0 : ℝ) (2 ^ (-(J : ℤ)))) =
      ENNReal.ofReal ((2 : ℝ) ^ (-(((n + 1) * J : ℕ) : ℤ))) := by
  rw [volume_pi_Ico_factor (fun _ => 0) (fun _ => 2 ^ (-(J : ℤ))) fun _ => by positivity]
  simp only [sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [two_zpow_neg_pow]

/-- The open cube `(0, 2^(-J))^m` has measure `2^(-mJ)`. -/
theorem volume_openSmallCube (n J : ℕ) :
    volume (Set.univ.pi fun _ : Fin (∑ i, scalarDims n i) =>
      Set.Ioo (0 : ℝ) (2 ^ (-(J : ℤ)))) =
      ENNReal.ofReal ((2 : ℝ) ^ (-(((n + 1) * J : ℕ) : ℤ))) := by
  rw [volume_pi_Ioo_factor (fun _ => 0) (fun _ => 2 ^ (-(J : ℤ))) fun _ => by positivity]
  simp only [sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [two_zpow_neg_pow]

/-- The level `λ = 2^(-mJ-1)` is positive. -/
theorem volumeOneLevel_pos (n J : ℕ) : 0 < volumeOneLevel n J := by
  unfold volumeOneLevel
  positivity

/-- `1/λ = 2^(mJ+1)`. -/
theorem inv_volumeOneLevel (n J : ℕ) :
    (volumeOneLevel n J)⁻¹ = (2 : ℝ) ^ ((n + 1) * J + 1) := by
  rw [volumeOneLevel, ← zpow_neg, ← zpow_natCast]
  congr 1
  push_cast
  ring

/-- The level `λ = 2^(-mJ-1)` lies below the average `2^(-mJ)`. -/
theorem ofReal_volumeOneLevel_lt (n J : ℕ) :
    ENNReal.ofReal (volumeOneLevel n J) <
      ENNReal.ofReal ((2 : ℝ) ^ (-(((n + 1) * J : ℕ) : ℤ))) := by
  rw [ENNReal.ofReal_lt_ofReal_iff (by positivity), volumeOneLevel,
    zpow_lt_zpow_iff_right₀ one_lt_two]
  exact sub_one_lt _

/-- The logarithmic integral of the small cube indicator at the level `λ`.
The integrand equals `2^(mJ+1) [log(e + 2^(mJ+1))]^α` on the cube of measure
`2^(-mJ)` and vanishes elsewhere. -/
theorem volumeOne_logIntegral (n J : ℕ) (α : ℝ) :
    logIntegral α (volumeOneLevel n J) (smallCubeIndicator n J) =
      ENNReal.ofReal (2 * Real.log (Real.exp 1 + 2 ^ ((n + 1) * J + 1)) ^ α) := by
  have hP : MeasurableSet (Set.univ.pi fun _ : Fin (∑ i, scalarDims n i) =>
      Set.Ico (0 : ℝ) (2 ^ (-(J : ℤ)))) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have h : (fun x => ENNReal.ofReal (|smallCubeIndicator n J x| / volumeOneLevel n J *
      Real.log (Real.exp 1 + |smallCubeIndicator n J x| / volumeOneLevel n J) ^ α)) =
      (Set.univ.pi fun _ : Fin (∑ i, scalarDims n i) =>
        Set.Ico (0 : ℝ) (2 ^ (-(J : ℤ)))).indicator (fun _ => ENNReal.ofReal
          (2 ^ ((n + 1) * J + 1) * Real.log (Real.exp 1 + 2 ^ ((n + 1) * J + 1)) ^ α)) := by
    funext x
    rw [smallCubeIndicator_eq]
    by_cases hx : x ∈ (Set.univ.pi fun _ : Fin (∑ i, scalarDims n i) =>
        Set.Ico (0 : ℝ) (2 ^ (-(J : ℤ))))
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, abs_one, one_div,
        inv_volumeOneLevel]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
      simp
  unfold logIntegral
  rw [h, lintegral_indicator_const hP, volume_smallCube,
    ← ENNReal.ofReal_mul (mul_nonneg (by positivity)
      (Real.rpow_nonneg (zero_le_one.trans (one_le_log_exp_add (by positivity))) _))]
  congr 1
  rw [zpow_neg, zpow_natCast, pow_succ]
  field_simp

/-- The small cube indicator is locally integrable. -/
theorem locallyIntegrable_smallCubeIndicator (n J : ℕ) :
    LocallyIntegrable (smallCubeIndicator n J) volume := by
  rw [smallCubeIndicator_eq]
  exact (locallyIntegrable_const 1).indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ico)

/-- An average of the small cube indicator over a set `B` of measure one that
contains the open cube `(0, 2^(-J))^m` exceeds the level `λ`: the integral of the
indicator over `B` is at least the measure `2^(-mJ)` of the open cube. -/
theorem lt_average_of_openSmallCube_subset {J : ℕ} {B : Set (Point (scalarDims n))}
    (hvol : volume B = 1)
    (hB : (Set.univ.pi fun _ : Fin (∑ i, scalarDims n i) =>
      Set.Ioo (0 : ℝ) (2 ^ (-(J : ℤ)))) ⊆ B) :
    ENNReal.ofReal (volumeOneLevel n J) <
      (∫⁻ y in B, ENNReal.ofReal |smallCubeIndicator n J y|) / volume B := by
  rw [hvol, div_one]
  refine (ofReal_volumeOneLevel_lt n J).trans_le ?_
  have hm : MeasurableSet (Set.univ.pi fun _ : Fin (∑ i, scalarDims n i) =>
      Set.Ioo (0 : ℝ) (2 ^ (-(J : ℤ)))) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  rw [← volume_openSmallCube n J, ← Set.inter_eq_left.2 hB, ← Measure.restrict_apply hm,
    ← lintegral_indicator_one hm]
  refine lintegral_mono fun y => ?_
  by_cases hy : y ∈ (Set.univ.pi fun _ : Fin (∑ i, scalarDims n i) =>
      Set.Ioo (0 : ℝ) (2 ^ (-(J : ℤ))))
  · have hy' : y ∈ (Set.univ.pi fun _ : Fin (∑ i, scalarDims n i) =>
        Set.Ico (0 : ℝ) (2 ^ (-(J : ℤ)))) :=
      Set.pi_mono (fun _ _ => Set.Ioo_subset_Ico_self) hy
    rw [Set.indicator_of_mem hy, smallCubeIndicator_eq, Set.indicator_of_mem hy']
    simp
  · rw [Set.indicator_of_notMem hy]
    exact zero_le

/-! ### The rectangles `I_a` and their upper corners -/

/-- The rectangle `I_a = ∏ [0, 2^(a_i - J))`, given by its corners. -/
def volumeOneBox (J : ℕ) (a : Fin (n + 1) → ℕ) : Rectangle (scalarDims n) := fun i =>
  ⟨fun _ => 0, fun _ => (2 : ℝ) ^ ((a i : ℤ) - J), fun _ => by positivity⟩

/-- The upper corner `Q_a = ∏ [2^(a_i - J - 1), 2^(a_i - J))` of `I_a`. -/
def upperCorner (J : ℕ) (a : Fin (n + 1) → ℕ) : Set (Point (scalarDims n)) :=
  Set.univ.pi fun k =>
    Set.Ico ((2 : ℝ) ^ ((a (finSigmaFinEquiv.symm k).1 : ℤ) - J - 1))
      ((2 : ℝ) ^ ((a (finSigmaFinEquiv.symm k).1 : ℤ) - J))

/-- If `∑ a_i = mJ`, the exponents `a_i - J` of `I_a` sum to zero. -/
theorem sum_exponents_eq_zero {J : ℕ} {a : Fin (n + 1) → ℕ} (ha : ∑ i, a i = (n + 1) * J) :
    ∑ i, ((a i : ℤ) - J) = 0 := by
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ha, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- `I_a` has volume one: `∏ 2^(a_i - J) = 2^(∑ a_i - mJ) = 1`. -/
theorem prod_sides_volumeOneBox {J : ℕ} {a : Fin (n + 1) → ℕ}
    (ha : ∑ i, a i = (n + 1) * J) : ∏ i, (2 : ℝ) ^ ((a i : ℤ) - J) = 1 := by
  rw [prod_two_zpow, sum_exponents_eq_zero ha, zpow_zero]

/-- `I_a` belongs to the volume-one dyadic family: its side exponents are
`k_i = a_i - J` for `i < m` and `-(k₁ + ⋯ + kₙ) = a_m - J`. -/
theorem volumeOneBox_mem {J : ℕ} {a : Fin (n + 1) → ℕ} (ha : ∑ i, a i = (n + 1) * J) :
    volumeOneBox J a ∈ volumeOneDyadic n := by
  have h0 := sum_exponents_eq_zero ha
  rw [Fin.sum_univ_castSucc] at h0
  have key : ∀ k : Fin n → ℤ,
      (∀ i, (Fin.snoc k (-∑ b, k b) : Fin (n + 1) → ℤ) i = (a i : ℤ) - J) →
      volumeOneBox J a ∈ volumeOneDyadic n := by
    intro k hk
    refine ⟨k, fun i => ?_⟩
    rw [hk i]
    exact ⟨0, fun j => ⟨by simp [volumeOneBox], by simp [volumeOneBox]⟩⟩
  refine key (fun j => (a j.castSucc : ℤ) - J) fun i => ?_
  rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
  · simp only [Fin.snoc_castSucc]
  · simp only [Fin.snoc_last]
    linarith

/-- `I_a = ∏ [0, 2^(a_i - J))` as a product over the scalar coordinates. -/
theorem rectangleIco_volumeOneBox (J : ℕ) (a : Fin (n + 1) → ℕ) :
    rectangleIco (volumeOneBox J a) = Set.univ.pi fun k =>
      Set.Ico (0 : ℝ) (2 ^ ((a (finSigmaFinEquiv.symm k).1 : ℤ) - J)) :=
  rectangleIco_eq_univ_pi _

/-- `|I_a| = 1`. -/
theorem volume_rectangleIco_volumeOneBox {J : ℕ} {a : Fin (n + 1) → ℕ}
    (ha : ∑ i, a i = (n + 1) * J) : volume (rectangleIco (volumeOneBox J a)) = 1 := by
  rw [rectangleIco_volumeOneBox, volume_pi_Ico_factor (fun _ => 0)
    (fun i => 2 ^ ((a i : ℤ) - J)) fun _ => by positivity]
  simp only [sub_zero]
  rw [prod_sides_volumeOneBox ha, ENNReal.ofReal_one]

/-- `I_a` contains the open cube `(0, 2^(-J))^m`, since `a_i ≥ 0`. -/
theorem openSmallCube_subset_rectangleIco (J : ℕ) (a : Fin (n + 1) → ℕ) :
    (Set.univ.pi fun _ : Fin (∑ i, scalarDims n i) => Set.Ioo (0 : ℝ) (2 ^ (-(J : ℤ)))) ⊆
      rectangleIco (volumeOneBox J a) := by
  rw [rectangleIco_volumeOneBox]
  exact Set.pi_mono fun k _ => Set.Ioo_subset_Ico_self.trans
    (Set.Ico_subset_Ico_right ((zpow_le_zpow_iff_right₀ one_lt_two).2 (by omega)))

/-- The upper corner `Q_a` lies in `I_a`. -/
theorem upperCorner_subset (J : ℕ) (a : Fin (n + 1) → ℕ) :
    upperCorner J a ⊆ rectangleIco (volumeOneBox J a) := by
  rw [rectangleIco_volumeOneBox]
  exact Set.pi_mono fun k _ => Set.Ico_subset_Ico_left (by positivity)

/-- The sides of `Q_a` are `2^(a_i - J - 1)`, with product `2^(-m)`. -/
theorem prod_sides_upperCorner {J : ℕ} {a : Fin (n + 1) → ℕ}
    (ha : ∑ i, a i = (n + 1) * J) :
    ENNReal.ofReal (∏ i, ((2 : ℝ) ^ ((a i : ℤ) - J) - 2 ^ ((a i : ℤ) - J - 1))) =
      ENNReal.ofReal ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) := by
  have h : ∀ i, (2 : ℝ) ^ ((a i : ℤ) - J) - 2 ^ ((a i : ℤ) - J - 1) =
      2 ^ ((a i : ℤ) - J - 1) := fun i => by
    rw [zpow_sub_one₀ two_ne_zero]
    ring
  simp only [h]
  rw [prod_two_zpow, Finset.sum_sub_distrib, sum_exponents_eq_zero ha]
  simp

/-- `|Q_a| = 2^(-m)`. -/
theorem volume_upperCorner {J : ℕ} {a : Fin (n + 1) → ℕ} (ha : ∑ i, a i = (n + 1) * J) :
    volume (upperCorner J a) = ENNReal.ofReal ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) := by
  rw [upperCorner, volume_pi_Ico_factor (fun i => 2 ^ ((a i : ℤ) - J - 1))
    (fun i => 2 ^ ((a i : ℤ) - J)) fun i => (zpow_le_zpow_iff_right₀ one_lt_two).2 (by omega)]
  exact prod_sides_upperCorner ha

/-- Distinct tuples give disjoint upper corners: if `a_i < b_i`, the `i`th
intervals `[2^(a_i - J - 1), 2^(a_i - J))` and `[2^(b_i - J - 1), 2^(b_i - J))`
are disjoint. -/
theorem disjoint_upperCorner {J : ℕ} {a b : Fin (n + 1) → ℕ} (hab : a ≠ b) :
    Disjoint (upperCorner J a) (upperCorner J b) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hab
  rw [Set.disjoint_left]
  intro x hxa hxb
  have ha := Set.mem_univ_pi.1 hxa (finSigmaFinEquiv (n := scalarDims n) ⟨i, 0⟩)
  have hb := Set.mem_univ_pi.1 hxb (finSigmaFinEquiv (n := scalarDims n) ⟨i, 0⟩)
  rw [Equiv.symm_apply_apply] at ha hb
  rcases lt_or_gt_of_ne hi with h | h
  · have h' : (2 : ℝ) ^ ((a i : ℤ) - J) ≤ 2 ^ ((b i : ℤ) - J - 1) :=
      (zpow_le_zpow_iff_right₀ one_lt_two).2 (by omega)
    exact lt_irrefl _ (ha.2.trans_le (h'.trans hb.1))
  · have h' : (2 : ℝ) ^ ((b i : ℤ) - J) ≤ 2 ^ ((a i : ℤ) - J - 1) :=
      (zpow_le_zpow_iff_right₀ one_lt_two).2 (by omega)
    exact lt_irrefl _ (hb.2.trans_le (h'.trans ha.1))

/-- Points of `Q_a` lie in `I_a`, where the average of `f` exceeds `λ`. -/
theorem lt_maximalIco_of_mem_upperCorner {J : ℕ} {a : Fin (n + 1) → ℕ}
    (ha : ∑ i, a i = (n + 1) * J) {x : Point (scalarDims n)} (hx : x ∈ upperCorner J a) :
    ENNReal.ofReal (volumeOneLevel n J) <
      maximalIco (volumeOneDyadic n) (smallCubeIndicator n J) x :=
  (lt_average_of_openSmallCube_subset (volume_rectangleIco_volumeOneBox ha)
    (openSmallCube_subset_rectangleIco J a)).trans_le
    (le_iSup₂_of_le (volumeOneBox J a) (volumeOneBox_mem ha)
      (le_iSup_of_le (upperCorner_subset J a hx) le_rfl))

/-- Counting the corners: if disjoint measurable sets `Q_a ⊆ E` of measure
`2^(-m)` are given for the `C(mJ + m - 1, m - 1)` tuples `a ∈ ℕ^m` with
`∑ a_i = mJ`, then `|E| ≥ 2^(-m) C(mJ + m - 1, m - 1)`. -/
theorem le_volume_of_corners (J : ℕ) {E : Set (Point (scalarDims n))}
    (Q : (Fin (n + 1) → ℕ) → Set (Point (scalarDims n)))
    (hm : ∀ a, MeasurableSet (Q a)) (hd : ∀ a b, a ≠ b → Disjoint (Q a) (Q b))
    (hv : ∀ a, ∑ i, a i = (n + 1) * J →
      volume (Q a) = ENNReal.ofReal ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))))
    (hE : ∀ a, ∑ i, a i = (n + 1) * J → Q a ⊆ E) :
    ENNReal.ofReal ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) * ((n + 1) * J + n).choose n) ≤
      volume E := by
  classical
  let A := {a : Fin (n + 1) → ℕ // ∑ i, a i = (n + 1) * J}
  let _ : Fintype A := Fintype.ofEquiv _ (Sym.equivNatSumOfFintype (Fin (n + 1)) ((n + 1) * J))
  have hcard : Fintype.card A = ((n + 1) * J + n).choose n := by
    rw [Fintype.card_eq_nat_card]
    exact natCard_sum_eq n ((n + 1) * J)
  have hdisj : Pairwise (Function.onFun Disjoint fun a : A => Q a.1) :=
    fun a b hab => hd a.1 b.1 fun h => hab (Subtype.ext h)
  have hsub : (⋃ a : A, Q a.1) ⊆ E := Set.iUnion_subset fun a => hE a.1 a.2
  calc ENNReal.ofReal ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) * ((n + 1) * J + n).choose n)
      = ∑ a : A, volume (Q a.1) := by
        rw [Finset.sum_congr rfl fun a _ => hv a.1 a.2, Finset.sum_const, Finset.card_univ,
          hcard, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
          mul_comm]
    _ = volume (⋃ a : A, Q a.1) :=
        ((measure_iUnion hdisj fun a => hm a.1).trans (tsum_fintype _)).symm
    _ ≤ volume E := measure_mono hsub

/-- Lower bound for the maximal level set of the small cube indicator. -/
theorem volumeOne_levelSet_lower (n J : ℕ) (_hJ : 1 ≤ J) :
    ENNReal.ofReal ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) *
        ((n + 1) * J + n).choose n) ≤
      volume {x | ENNReal.ofReal (volumeOneLevel n J) <
        maximalIco (volumeOneDyadic n) (smallCubeIndicator n J) x} :=
  le_volume_of_corners J (upperCorner J)
    (fun _ => MeasurableSet.univ_pi fun _ => measurableSet_Ico)
    (fun _ _ hab => disjoint_upperCorner hab) (fun _ ha => volume_upperCorner ha)
    (fun _ ha _ hx => lt_maximalIco_of_mem_upperCorner ha hx)

/-! ### Letting `J` grow -/

/-- `log(e + 2^(mJ+1)) ≤ (m + 3) J` for `J ≥ 1`, using `e < 3` and `log 2 < 1`. -/
theorem log_exp_add_two_pow_le (n J : ℕ) (hJ : 1 ≤ J) :
    Real.log (Real.exp 1 + 2 ^ ((n + 1) * J + 1)) ≤ ((n : ℝ) + 4) * J := by
  have he : Real.exp 1 < 3 := Real.exp_one_lt_three
  have h1 : (1 : ℝ) ≤ 2 ^ ((n + 1) * J + 1) := one_le_pow₀ one_le_two
  have h4 : (2 : ℝ) ^ ((n + 1) * J + 1 + 2) = 4 * 2 ^ ((n + 1) * J + 1) := by
    rw [pow_add]
    ring
  have h2 : Real.exp 1 + 2 ^ ((n + 1) * J + 1) ≤ 2 ^ ((n + 1) * J + 1 + 2) := by
    rw [h4]
    linarith
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hnJ : (0 : ℝ) ≤ n * J := by positivity
  calc Real.log (Real.exp 1 + 2 ^ ((n + 1) * J + 1))
      ≤ Real.log (2 ^ ((n + 1) * J + 1 + 2)) := Real.log_le_log (by positivity) h2
    _ = (((n + 1) * J + 1 + 2 : ℕ) : ℝ) * Real.log 2 := Real.log_pow _ _
    _ ≤ (((n + 1) * J + 1 + 2 : ℕ) : ℝ) * 1 := by
        gcongr
        have := Real.log_le_sub_one_of_pos (zero_lt_two : (0 : ℝ) < 2)
        linarith
    _ ≤ ((n : ℝ) + 4) * J := by
        push_cast
        nlinarith

/-- The asymptotic comparison of the volume-one rectangle example. If `c > 0` and
`c C(mJ + m - 1, m - 1) ≤ K [log(e + 2^(mJ+1))]^α` for all `J ≥ 1`, then
`α ≥ m - 1 = n`: the left side is at least `c J^n / n!`, while the right side
is at most `K (m + 3)^β J^β` with `β = max α 0`. -/
theorem le_of_choose_le_log_rpow (hn : 1 ≤ n) {c K α : ℝ} (hc : 0 < c)
    (h : ∀ J : ℕ, 1 ≤ J → c * (((n + 1) * J + n).choose n : ℝ) ≤
      K * Real.log (Real.exp 1 + 2 ^ ((n + 1) * J + 1)) ^ α) :
    (n : ℝ) ≤ α := by
  by_contra hα
  replace hα := not_le.1 hα
  set β := max α 0 with hβ
  have hβ0 : 0 ≤ β := le_max_right _ _
  have hαβ : α ≤ β := le_max_left _ _
  have hβn : β < n := max_lt hα (by exact_mod_cast hn)
  have hfact : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hK : 0 < K := by
    by_contra hK
    replace hK := not_lt.1 hK
    have h1 := h 1 le_rfl
    have hpos : 0 < c * (((n + 1) * 1 + n).choose n : ℝ) :=
      mul_pos hc (by exact_mod_cast Nat.choose_pos (by omega))
    have hnn : 0 ≤ Real.log (Real.exp 1 + 2 ^ ((n + 1) * 1 + 1)) ^ α :=
      Real.rpow_nonneg (zero_le_one.trans (one_le_log_exp_add (by positivity))) _
    nlinarith
  have key : ∀ J : ℕ, 1 ≤ J →
      (J : ℝ) ^ ((n : ℝ) - β) ≤ K * ((n : ℝ) + 4) ^ β * n.factorial / c := by
    intro J hJ
    have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
    have hJ0 : (0 : ℝ) < J := by linarith
    have hL1 : 1 ≤ Real.log (Real.exp 1 + 2 ^ ((n + 1) * J + 1)) :=
      one_le_log_exp_add (by positivity)
    have hL2 := log_exp_add_two_pow_le n J hJ
    have hch : (J : ℝ) ^ n / n.factorial ≤ (((n + 1) * J + n).choose n : ℝ) := by
      have hc' := Nat.pow_le_choose (α := ℝ) n ((n + 1) * J + n)
      have hsub : (n + 1) * J + n + 1 - n = (n + 1) * J + 1 :=
        Nat.sub_eq_of_eq_add (by ring)
      rw [hsub] at hc'
      refine le_trans ?_ hc'
      gcongr
      nlinarith
    have hLpow : Real.log (Real.exp 1 + 2 ^ ((n + 1) * J + 1)) ^ α ≤
        ((n : ℝ) + 4) ^ β * (J : ℝ) ^ β :=
      calc Real.log (Real.exp 1 + 2 ^ ((n + 1) * J + 1)) ^ α
          ≤ Real.log (Real.exp 1 + 2 ^ ((n + 1) * J + 1)) ^ β :=
            Real.rpow_le_rpow_of_exponent_le hL1 hαβ
        _ ≤ (((n : ℝ) + 4) * J) ^ β := Real.rpow_le_rpow (by linarith) hL2 hβ0
        _ = ((n : ℝ) + 4) ^ β * (J : ℝ) ^ β := Real.mul_rpow (by positivity) hJ0.le
    have h2 : c * ((J : ℝ) ^ n / n.factorial) ≤ K * (((n : ℝ) + 4) ^ β * (J : ℝ) ^ β) :=
      (mul_le_mul_of_nonneg_left hch hc.le).trans
        ((h J hJ).trans (mul_le_mul_of_nonneg_left hLpow hK.le))
    rw [← mul_div_assoc, div_le_iff₀ hfact] at h2
    rw [Real.rpow_sub hJ0, Real.rpow_natCast,
      div_le_div_iff₀ (Real.rpow_pos_of_pos hJ0 _) hc]
    calc (J : ℝ) ^ n * c = c * (J : ℝ) ^ n := mul_comm _ _
      _ ≤ K * (((n : ℝ) + 4) ^ β * (J : ℝ) ^ β) * n.factorial := h2
      _ = K * ((n : ℝ) + 4) ^ β * n.factorial * (J : ℝ) ^ β := by ring
  have hT := (tendsto_rpow_atTop (sub_pos.2 hβn)).comp tendsto_natCast_atTop_atTop
  obtain ⟨J, hJ1, hJ2⟩ := ((hT.eventually_gt_atTop
    (K * ((n : ℝ) + 4) ^ β * n.factorial / c)).and (Filter.eventually_ge_atTop 1)).exists
  exact absurd (key J hJ2) (not_le.2 hJ1)

/-- From `ofReal a ≤ ofReal C · ofReal b` with `b ≥ 0` follows `a ≤ max C 0 · b`. -/
theorem le_max_mul_of_ofReal_le {a C b : ℝ} (hb : 0 ≤ b)
    (h : ENNReal.ofReal a ≤ ENNReal.ofReal C * ENNReal.ofReal b) : a ≤ max C 0 * b := by
  have hC : ENNReal.ofReal C = ENNReal.ofReal (max C 0) := by
    rcases le_total C 0 with hC | hC
    · rw [max_eq_right hC, ENNReal.ofReal_of_nonpos hC, ENNReal.ofReal_zero]
    · rw [max_eq_left hC]
  rw [hC, ← ENNReal.ofReal_mul (le_max_right _ _),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (le_max_right _ _) hb)] at h
  exact h

/-- The common final step: a level-set lower bound of order `C(mJ + m - 1, m - 1)`
for the small cube indicators, together with an endpoint estimate with
logarithmic power `α` for the maximal operator `M`, forces `α ≥ m - 1`. -/
theorem endpointPower_ge_of_levelSet_lower (hn : 1 ≤ n) (α : ℝ)
    (M : (Point (scalarDims n) → ℝ) → Point (scalarDims n) → ℝ≥0∞)
    (hlower : ∀ J : ℕ, 1 ≤ J →
      ENNReal.ofReal ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) * ((n + 1) * J + n).choose n) ≤
        volume {x | ENNReal.ofReal (volumeOneLevel n J) < M (smallCubeIndicator n J) x})
    (h : ∃ C : ℝ, ∀ f : Point (scalarDims n) → ℝ, LocallyIntegrable f volume →
      ∀ lam : ℝ, 0 < lam →
        volume {x | ENNReal.ofReal lam < M f x} ≤ ENNReal.ofReal C * logIntegral α lam f) :
    (n : ℝ) ≤ α := by
  obtain ⟨C, hC⟩ := h
  refine le_of_choose_le_log_rpow hn (c := (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)))
    (K := max C 0 * 2) (by positivity) fun J hJ => ?_
  have h1 := (hlower J hJ).trans
    (hC _ (locallyIntegrable_smallCubeIndicator n J) _ (volumeOneLevel_pos n J))
  rw [volumeOne_logIntegral] at h1
  have h2 := le_max_mul_of_ofReal_le (mul_nonneg zero_le_two (Real.rpow_nonneg
    (zero_le_one.trans (one_le_log_exp_add (by positivity))) _)) h1
  exact h2.trans_eq (by ring)

/-- In the dyadic volume-one example, if the volume-one dyadic family
satisfies the endpoint estimate with logarithmic power `α`, then `α ≥ m - 1`. -/
theorem endpointPower_ge_of_volumeOneDyadic (hn : 1 ≤ n) (α : ℝ)
    (h : ∃ C : ℝ, ∀ f : Point (scalarDims n) → ℝ, LocallyIntegrable f volume →
      ∀ lam : ℝ, 0 < lam →
        volume {x | ENNReal.ofReal lam < maximalIco (volumeOneDyadic n) f x} ≤
          ENNReal.ofReal C * logIntegral α lam f) :
    (n : ℝ) ≤ α :=
  endpointPower_ge_of_levelSet_lower hn α (maximalIco (volumeOneDyadic n))
    (fun J hJ => volumeOne_levelSet_lower n J hJ) h

/-- The product of the open factors with the given corners. -/
def openRectangle {m : ℕ} {d : Fin m → ℕ} (R : Rectangle d) : Set (Point d) :=
  {x | ∀ i j, (R i).lower j < x (finSigmaFinEquiv (n := d) ⟨i, j⟩) ∧
    x (finSigmaFinEquiv (n := d) ⟨i, j⟩) < (R i).upper j}

/-- The Lebesgue maximal function over the open rectangles of `G`: the supremum
of the averages of `|f|` over the open rectangles containing `x`. -/
def openMaximal {m : ℕ} {d : Fin m → ℕ} (G : Set (Rectangle d))
    (f : Point d → ℝ) (x : Point d) : ℝ≥0∞ :=
  ⨆ R ∈ G, ⨆ (_ : x ∈ openRectangle R),
    (∫⁻ y in openRectangle R, ENNReal.ofReal |f y| ∂volume) /
      volume (openRectangle R)

/-! ### The open rectangles `I_a` -/

/-- `openRectangle R` is the product of the scalar intervals `(lower, upper)`. -/
theorem openRectangle_eq_univ_pi {m : ℕ} {d : Fin m → ℕ} (R : Rectangle d) :
    openRectangle R = Set.univ.pi fun k =>
      Set.Ioo ((R (finSigmaFinEquiv.symm k).1).lower (finSigmaFinEquiv.symm k).2)
        ((R (finSigmaFinEquiv.symm k).1).upper (finSigmaFinEquiv.symm k).2) := by
  ext x
  simp only [openRectangle, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies,
    Set.mem_Ioo]
  constructor
  · intro h k
    simpa using h (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2
  · intro h i j
    have := h (finSigmaFinEquiv ⟨i, j⟩)
    rw [Equiv.symm_apply_apply] at this
    exact this

/-- The open upper corner `∏ (2^(a_i - J - 1), 2^(a_i - J))`. -/
def openUpperCorner (J : ℕ) (a : Fin (n + 1) → ℕ) : Set (Point (scalarDims n)) :=
  Set.univ.pi fun k =>
    Set.Ioo ((2 : ℝ) ^ ((a (finSigmaFinEquiv.symm k).1 : ℤ) - J - 1))
      ((2 : ℝ) ^ ((a (finSigmaFinEquiv.symm k).1 : ℤ) - J))

/-- `I_a` is a continuous volume-one rectangle: its sides are
`s_i = 2^(a_i - J)` for `i < m` and `(s₁ ⋯ sₙ)⁻¹ = 2^(a_m - J)`. -/
theorem volumeOneBox_mem_zygmundRectangles {J : ℕ} {a : Fin (n + 1) → ℕ}
    (ha : ∑ i, a i = (n + 1) * J) :
    volumeOneBox J a ∈ zygmundRectangles (scalarDims n) (volumeOnePhi n) := by
  have h0 := sum_exponents_eq_zero ha
  rw [Fin.sum_univ_castSucc] at h0
  refine ⟨fun j => ⟨(2 : ℝ) ^ ((a j.castSucc : ℤ) - J), Set.mem_Ioi.2 (by positivity)⟩,
    fun i j => ?_⟩
  simp only [volumeOneBox, sub_zero]
  rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
  · simp only [Fin.snoc_castSucc]
  · simp only [Fin.snoc_last, volumeOnePhi]
    rw [prod_two_zpow, ← zpow_neg]
    congr 1
    linarith

/-- The open rectangle `∏ (0, 2^(a_i - J))` of `I_a`. -/
theorem openRectangle_volumeOneBox (J : ℕ) (a : Fin (n + 1) → ℕ) :
    openRectangle (volumeOneBox J a) = Set.univ.pi fun k =>
      Set.Ioo (0 : ℝ) (2 ^ ((a (finSigmaFinEquiv.symm k).1 : ℤ) - J)) :=
  openRectangle_eq_univ_pi _

/-- The open rectangle of `I_a` has measure one. -/
theorem volume_openRectangle_volumeOneBox {J : ℕ} {a : Fin (n + 1) → ℕ}
    (ha : ∑ i, a i = (n + 1) * J) : volume (openRectangle (volumeOneBox J a)) = 1 := by
  rw [openRectangle_volumeOneBox, volume_pi_Ioo_factor (fun _ => 0)
    (fun i => 2 ^ ((a i : ℤ) - J)) fun _ => by positivity]
  simp only [sub_zero]
  rw [prod_sides_volumeOneBox ha, ENNReal.ofReal_one]

/-- The open rectangle `I_a` contains the open cube `(0, 2^(-J))^m`. -/
theorem openSmallCube_subset_openRectangle (J : ℕ) (a : Fin (n + 1) → ℕ) :
    (Set.univ.pi fun _ : Fin (∑ i, scalarDims n i) => Set.Ioo (0 : ℝ) (2 ^ (-(J : ℤ)))) ⊆
      openRectangle (volumeOneBox J a) := by
  rw [openRectangle_volumeOneBox]
  exact Set.pi_mono fun k _ =>
    Set.Ioo_subset_Ioo_right ((zpow_le_zpow_iff_right₀ one_lt_two).2 (by omega))

/-- The open upper corner lies in the open rectangle of `I_a`. -/
theorem openUpperCorner_subset (J : ℕ) (a : Fin (n + 1) → ℕ) :
    openUpperCorner J a ⊆ openRectangle (volumeOneBox J a) := by
  rw [openRectangle_volumeOneBox]
  exact Set.pi_mono fun k _ => Set.Ioo_subset_Ioo_left (by positivity)

/-- The open upper corner has measure `2^(-m)`. -/
theorem volume_openUpperCorner {J : ℕ} {a : Fin (n + 1) → ℕ}
    (ha : ∑ i, a i = (n + 1) * J) :
    volume (openUpperCorner J a) = ENNReal.ofReal ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) := by
  rw [openUpperCorner, volume_pi_Ioo_factor (fun i => 2 ^ ((a i : ℤ) - J - 1))
    (fun i => 2 ^ ((a i : ℤ) - J)) fun i => (zpow_le_zpow_iff_right₀ one_lt_two).2 (by omega)]
  exact prod_sides_upperCorner ha

/-- Distinct tuples give disjoint open upper corners. -/
theorem disjoint_openUpperCorner {J : ℕ} {a b : Fin (n + 1) → ℕ} (hab : a ≠ b) :
    Disjoint (openUpperCorner J a) (openUpperCorner J b) :=
  (disjoint_upperCorner hab).mono (Set.pi_mono fun _ _ => Set.Ioo_subset_Ico_self)
    (Set.pi_mono fun _ _ => Set.Ioo_subset_Ico_self)

/-- Points of the open corner lie in the open rectangle `I_a`, where the average
of `f` exceeds `λ`. -/
theorem lt_openMaximal_of_mem_openUpperCorner {J : ℕ} {a : Fin (n + 1) → ℕ}
    (ha : ∑ i, a i = (n + 1) * J) {x : Point (scalarDims n)} (hx : x ∈ openUpperCorner J a) :
    ENNReal.ofReal (volumeOneLevel n J) <
      openMaximal (zygmundRectangles (scalarDims n) (volumeOnePhi n))
        (smallCubeIndicator n J) x :=
  (lt_average_of_openSmallCube_subset (volume_openRectangle_volumeOneBox ha)
    (openSmallCube_subset_openRectangle J a)).trans_le
    (le_iSup₂_of_le (volumeOneBox J a) (volumeOneBox_mem_zygmundRectangles ha)
      (le_iSup_of_le (openUpperCorner_subset J a hx) le_rfl))

/-- For the continuous family of all open
rectangles of volume one: the endpoint estimate with logarithmic power `α`
for this family forces `α ≥ m - 1`. -/
theorem endpointPower_ge_of_volumeOneContinuous (hn : 1 ≤ n) (α : ℝ)
    (h : ∃ C : ℝ, ∀ f : Point (scalarDims n) → ℝ, LocallyIntegrable f volume →
      ∀ lam : ℝ, 0 < lam →
        volume {x | ENNReal.ofReal lam <
          openMaximal (zygmundRectangles (scalarDims n) (volumeOnePhi n)) f x} ≤
          ENNReal.ofReal C * logIntegral α lam f) :
    (n : ℝ) ≤ α :=
  endpointPower_ge_of_levelSet_lower hn α
    (openMaximal (zygmundRectangles (scalarDims n) (volumeOnePhi n)))
    (fun J _ => le_volume_of_corners J (openUpperCorner J)
      (fun _ => MeasurableSet.univ_pi fun _ => measurableSet_Ioo)
      (fun _ _ hab => disjoint_openUpperCorner hab) (fun _ ha => volume_openUpperCorner ha)
      (fun _ ha _ hx => lt_openMaximal_of_mem_openUpperCorner ha hx)) h

/-! ### Identifications with the shared specification objects

The open rectangles, the two maximal functions and the logarithmic integral above
agree with the corresponding objects of `Zygmund.Endpoint.Specification`.
For containment, the `(lower, upper]` and `[lower, upper)` conventions agree: both
inclusions say that the corners are ordered coordinatewise. -/

section Identifications

variable {m : ℕ} {d : Fin m → ℕ}

/-- The open rectangle `∏ (lower, upper)` is the interior of `rectangle R`. -/
theorem openRectangle_eq_interior_rectangle (R : Rectangle d) :
    openRectangle R = interior (rectangle R) := by
  rw [openRectangle_eq_univ_pi, Endpoint.Specification.interior_rectangle]
  rfl

/-- The maximal function over open rectangles is the specification's set-average
maximal function for the sets `interior (rectangle R)` and Lebesgue measure. -/
theorem openMaximal_eq_setAverageMaximal (G : Set (Rectangle d)) (f : Point d → ℝ) :
    openMaximal G f =
      Endpoint.Specification.setAverageMaximal volume (fun R => interior (rectangle R)) G f := by
  funext x
  simp only [openMaximal, Endpoint.Specification.setAverageMaximal,
    openRectangle_eq_interior_rectangle]

/-- The maximal function over `[lower, upper)` rectangles is the specification's
set-average maximal function for the sets `rectangleIco R` and Lebesgue measure. -/
theorem maximalIco_eq_setAverageMaximal (G : Set (Rectangle d)) (f : Point d → ℝ) :
    maximalIco G f = Endpoint.Specification.setAverageMaximal volume rectangleIco G f :=
  rfl

/-- For a natural power `k`, the logarithmic integral is the integral of the Orlicz
function `u [log(e + u)]^k` at `u = |f|/λ`. -/
theorem logIntegral_natCast (k : ℕ) (lam : ℝ) (f : Point d → ℝ) :
    logIntegral (k : ℝ) lam f =
      ∫⁻ x, ENNReal.ofReal (Endpoint.Specification.logOrlicz k (|f x| / lam)) := by
  simp only [logIntegral, Endpoint.Specification.logOrlicz, Real.rpow_natCast]

/-- `rectangle R ⊆ rectangle S` exactly when the corners are ordered coordinatewise. -/
theorem rectangle_subset_iff_bounds {R S : Rectangle d} :
    rectangle R ⊆ rectangle S ↔
      ∀ i j, (R i).upper j ≤ (S i).upper j ∧ (S i).lower j ≤ (R i).lower j := by
  refine ⟨bounds_of_rectangle_subset, fun h => ?_⟩
  rw [rectangle_eq_univ_pi, rectangle_eq_univ_pi]
  exact Set.pi_mono fun k _ => Set.Ioc_subset_Ioc (h _ _).2 (h _ _).1

/-- `rectangleIco R ⊆ rectangleIco S` exactly when the corners are ordered
coordinatewise; the factors are nonempty. -/
theorem rectangleIco_subset_iff_bounds {R S : Rectangle d} :
    rectangleIco R ⊆ rectangleIco S ↔
      ∀ i j, (R i).upper j ≤ (S i).upper j ∧ (S i).lower j ≤ (R i).lower j := by
  refine ⟨fun h i j => ?_, fun h => ?_⟩
  · rw [rectangleIco_eq_univ_pi, rectangleIco_eq_univ_pi, Set.pi_subset_pi_iff] at h
    rcases h with h | h
    · have := h (finSigmaFinEquiv ⟨i, j⟩) (Set.mem_univ _)
      rw [Equiv.symm_apply_apply] at this
      exact ((Set.Ico_subset_Ico_iff ((R i).lower_lt_upper j)).1 this).symm
    · exfalso
      obtain ⟨k, hk⟩ := Set.univ_pi_eq_empty_iff.1 h
      exact (Set.nonempty_Ico.2 ((R _).lower_lt_upper _)).ne_empty hk
  · rw [rectangleIco_eq_univ_pi, rectangleIco_eq_univ_pi]
    exact Set.pi_mono fun k _ => Set.Ico_subset_Ico (h _ _).2 (h _ _).1

/-- Containment of rectangles does not depend on the boundary convention. -/
theorem rectangle_subset_iff_rectangleIco_subset (R S : Rectangle d) :
    rectangle R ⊆ rectangle S ↔ rectangleIco R ⊆ rectangleIco S :=
  rectangle_subset_iff_bounds.trans rectangleIco_subset_iff_bounds.symm

end Identifications

/-- The volume-one dyadic rectangles are incomparable also for the `[lower, upper)`
convention. -/
theorem incomparableIco_volumeOneDyadic (n : ℕ) :
    ∀ R ∈ volumeOneDyadic n, ∀ S ∈ volumeOneDyadic n,
      rectangleIco R ⊆ rectangleIco S → R = S :=
  fun R hR S hS h => incomparable_volumeOneDyadic n R hR S hS
    ((rectangle_subset_iff_rectangleIco_subset R S).2 h)

/-- The cubes `shiftedCubes 0 k` form a dyadic grid in each scalar factor, with
both boundary conventions: the standard grid `shiftedGrid 0`. -/
theorem icoGrid_standardGrid (n : ℕ) (i : Fin (n + 1)) :
    IcoGrid (Endpoint.shiftedGrid (d := scalarDims n i) (fun _ => 0)) :=
  Endpoint.icoGrid_shiftedGrid _

/-- The volume-one dyadic family is the dyadic `Φ`-Zygmund family of the
foundation, for `Φ(k) = -(k₁ + ⋯ + kₙ)` in the standard grid `shiftedGrid 0`. -/
theorem volumeOneDyadic_eq_dyadicZygmundRectangles (n : ℕ) :
    volumeOneDyadic n =
      dyadicZygmundRectangles (d := scalarDims n)
        (fun _ => Endpoint.shiftedGrid (fun _ => 0)) (fun k => -∑ a, k a) :=
  rfl

end

end Zygmund.DyadicFamilies.Signed
