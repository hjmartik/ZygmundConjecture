module

public import Zygmund.DependentSides.Soria.DigitConstruction.LocalScales
public import Zygmund.DependentSides.Soria.DigitConstruction.DigitCells
public import Zygmund.Continuous.FreeScaleLower
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Local sharpness of the power `3/2` on Soria's family (the local overlap lower bound for the Soria example)

For fixed `0 < ρ < 1` and arbitrarily large `K`, Soria's standard dyadic family contains
finite subfamilies `𝒢` of rectangles in `[0,1)⁴` with small mutual overlap
`|I ∩ sh(𝒢 ∖ {I})| ≤ ρ |I|` and sets `E` of positive measure with
`∑_{I ∈ 𝒢_K(E)} |E ∩ I| ≳_ρ K^{3/2} |E|`. Consequently, for `ξ > 2/3` and `c > 0`, the
averages of `exp(c h_𝒢^ξ)` over the shadows of such families are unbounded.

All measures here are Lebesgue measure. A rectangle lies in `[0,1)⁴` when all its corners
lie in `[0,1]`, so that its half-open product `[lower, upper)` is contained in `[0,1)⁴`.
As in `Zygmund.Counting.FiniteFamilies.Definitions`, shadows, overlaps and the small-overlap condition use
the `(lower, upper]` sets `rectangle I`; for Lebesgue measure the two boundary conventions
differ by null sets.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.Soria

open Zygmund.RectangleGeometry LabelCounting

noncomputable section

/-- The rectangle `I` lies in the unit cube: all its corners lie in `[0,1]`. -/
def InUnitCube (I : Rectangle scalarDims) : Prop :=
  ∀ i j, 0 ≤ (I i).lower j ∧ (I i).upper j ≤ 1

/-- **Local sharpness** (the local overlap lower bound for the Soria example, first part). For `0 < ρ < 1` there is
`c > 0` such that for arbitrarily large `K` some finite subfamily `𝒢` of Soria's standard
family, consisting of rectangles in `[0,1)⁴` and satisfying the small mutual overlap condition with `ρ`,
and some measurable set `E` of positive finite measure satisfy
`∑_{I ∈ 𝒢_K(E)} |E ∩ I| ≥ c K^{3/2} |E|`. -/
def SoriaLocalSharp : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∃ c : ℝ, 0 < c ∧ ∀ K₀ : ℝ, ∃ K : ℝ, K₀ ≤ K ∧
    ∃ G : Finset (Rectangle scalarDims), (G : Set (Rectangle scalarDims)) ⊆ soriaStandardFamily ∧
      (∀ I ∈ G, InUnitCube I) ∧ SmallOverlap ρ (G : Set (Rectangle scalarDims)) ∧
      ∃ E : Set (Point scalarDims), MeasurableSet E ∧ 0 < volume E ∧ volume E < ⊤ ∧
        ENNReal.ofReal (c * K ^ (3 / 2 : ℝ)) * volume E ≤
          ∑ I ∈ densityFamily volume E K G, volume (E ∩ rectangle I)

/-- **Unbounded exponential means** (the local overlap lower bound for the Soria example, second part). For
`0 < ρ < 1`, `ξ > 2/3` and `c > 0`, the averages of `exp(c h_𝒢^ξ)` over the shadows of
finite subfamilies `𝒢` of Soria's standard family in `[0,1)⁴` satisfying
the small mutual overlap condition with `ρ` are unbounded: they exceed every real `M`. -/
def SoriaExponentialUnbounded : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∀ ξ : ℝ, 2 / 3 < ξ → ∀ c : ℝ, 0 < c → ∀ M : ℝ,
    ∃ G : Finset (Rectangle scalarDims), (G : Set (Rectangle scalarDims)) ⊆ soriaStandardFamily ∧
      (∀ I ∈ G, InUnitCube I) ∧ SmallOverlap ρ (G : Set (Rectangle scalarDims)) ∧
      0 < volume (shadow (G : Set (Rectangle scalarDims))) ∧
      ENNReal.ofReal M * volume (shadow (G : Set (Rectangle scalarDims))) <
        ∫⁻ x in shadow (G : Set (Rectangle scalarDims)),
          exp (ENNReal.ofReal c * overlap (G : Set (Rectangle scalarDims)) x ^ ξ)

/-! ## Standard dyadic intervals and products of sets of the line -/

/-- The standard dyadic interval of generation `n` and index `q`, with corners `2^{-n} q` and
`2^{-n}(q + 1)`, as a box of `ℝ¹`. -/
def cellBox (n : ℕ) (q : ℤ) : BoxIntegral.Box (Fin 1) where
  lower := fun _ => (2 : ℝ) ^ (-(n : ℤ)) * q
  upper := fun _ => (2 : ℝ) ^ (-(n : ℤ)) * (q + 1)
  lower_lt_upper := fun _ => by
    have : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := zpow_pos (by norm_num) _
    nlinarith

/-- The rectangle whose `i`-th factor is the standard dyadic interval of generation `n i`
and index `q i`. -/
def cellRect (n : Fin 4 → ℕ) (q : Fin 4 → ℤ) : Rectangle scalarDims :=
  fun i => cellBox (n i) (q i)

/-- The product `S₁ × S₂ × S₃ × S₄ ⊆ ℝ⁴` of sets of the line. -/
def scalarProd (S : Fin 4 → Set ℝ) : Set (Point scalarDims) :=
  {x | ∀ i, x (finSigmaFinEquiv ⟨i, 0⟩) ∈ S i}

/-! ## Growth of the exponential means

For `ξ > 2/3` the exponent `c N^{3ξ}` eventually dominates `a N²` for every `a`, so
`2^{-4bN²} exp(c N^{3ξ}) → ∞`. -/

/-- For `c > 0` and `η > 2`, `c N^η - a N² → ∞` as `N → ∞`. -/
theorem tendsto_mul_rpow_sub_mul_sq {c a η : ℝ} (hc : 0 < c) (hη : 2 < η) :
    Filter.Tendsto (fun N : ℕ => c * (N : ℝ) ^ η - a * (N : ℝ) ^ 2)
      Filter.atTop Filter.atTop := by
  have hN : Filter.Tendsto (fun N : ℕ => (N : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have h1 : Filter.Tendsto (fun N : ℕ => c * (N : ℝ) ^ (η - 2) - a) Filter.atTop
      Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ _
      (((tendsto_rpow_atTop (by linarith)).comp hN).const_mul_atTop hc)
  have h2 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ 2) Filter.atTop Filter.atTop :=
    (Filter.tendsto_pow_atTop two_ne_zero).comp hN
  refine (h2.atTop_mul_atTop₀ h1).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with N hN0
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN0
  have : (N : ℝ) ^ η = (N : ℝ) ^ 2 * (N : ℝ) ^ (η - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hpos]
    norm_num
  rw [this]
  ring

/-! ## Standard dyadic intervals: membership, grid, injectivity -/

/-- The standard dyadic interval of generation `n` belongs to the standard grid of side
`2^{-n}` (the shifted cubes with zero shift). -/
theorem cellBox_mem_shiftedCubes (n : ℕ) (q : ℤ) :
    cellBox n q ∈ shiftedCubes (fun _ => 0) (-(n : ℤ)) := by
  refine ⟨fun _ => q, fun j => ⟨?_, ?_⟩⟩
  · simp [cellBox]
  · simp only [cellBox]
    ring

/-- `2^{-n} x = x / 2^n`. -/
theorem two_zpow_neg_mul (n : ℕ) (x : ℝ) : (2 : ℝ) ^ (-(n : ℤ)) * x = x / 2 ^ n := by
  rw [zpow_neg, zpow_natCast, inv_mul_eq_div]

/-- A point of the line lies in the standard dyadic interval of generation `n` and index `q`
exactly when it lies in `(q / 2^n, (q + 1) / 2^n]`. -/
theorem mem_cellBox_iff (n : ℕ) (q : ℤ) (y : Fin 1 → ℝ) :
    y ∈ cellBox n q ↔ y 0 ∈ Set.Ioc ((q : ℝ) / 2 ^ n) (((q : ℝ) + 1) / 2 ^ n) := by
  rw [BoxIntegral.Box.mem_def, Fin.forall_fin_one]
  simp only [cellBox, two_zpow_neg_mul]

/-- A point lies in the product set `∏ᵢ Bᵢ` exactly when each coordinate block lies in
the corresponding factor. -/
theorem mem_blockProd_iff {m : ℕ} {d : Fin m → ℕ} (B : ∀ i, Set (Fin (d i) → ℝ))
    (x : Point d) :
    x ∈ Continuous.blockProd B ↔ ∀ i, (fun j => x (finSigmaFinEquiv ⟨i, j⟩)) ∈ B i := by
  have h := Continuous.indicator_blockProd B x
  constructor
  · intro hx i
    by_contra hi
    rw [Set.indicator_of_mem hx,
      Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)] at h
    exact one_ne_zero h
  · intro hx
    by_contra hx'
    rw [Set.indicator_of_notMem hx',
      Finset.prod_eq_one fun i _ => Set.indicator_of_mem (hx i) _] at h
    exact zero_ne_one h

/-- In each coordinate, `(fun y => y 0)` identifies `ℝ¹` with `ℝ`; the product of sets of
the line is the product set of their preimages. -/
theorem scalarProd_eq_blockProd (S : Fin 4 → Set ℝ) :
    scalarProd S =
      Continuous.blockProd (d := scalarDims) fun i => (fun y : Fin 1 → ℝ => y 0) ⁻¹' S i := by
  ext x
  rw [mem_blockProd_iff]
  rfl

/-- The rectangle of standard dyadic intervals is the product of the intervals
`(q_i / 2^{n_i}, (q_i + 1) / 2^{n_i}]`. -/
theorem rectangle_cellRect (n : Fin 4 → ℕ) (q : Fin 4 → ℤ) :
    rectangle (cellRect n q) =
      scalarProd fun i => Set.Ioc ((q i : ℝ) / 2 ^ n i) (((q i : ℝ) + 1) / 2 ^ n i) := by
  ext x
  simp only [rectangle, scalarProd, Set.mem_ofPred_eq]
  refine forall_congr' fun i => ?_
  rw [Fin.forall_fin_one]
  simp only [cellRect, cellBox, two_zpow_neg_mul, Set.mem_Ioc]

/-- A rectangle of standard dyadic intervals with indices `0 ≤ q_i < 2^{n_i}` lies in the
unit cube. -/
theorem inUnitCube_cellRect {n : Fin 4 → ℕ} {q : Fin 4 → ℤ} (h0 : ∀ i, 0 ≤ q i)
    (h1 : ∀ i, q i < 2 ^ n i) : InUnitCube (cellRect n q) := by
  intro i j
  have hpos : (0 : ℝ) < 2 ^ n i := by positivity
  have hq : (q i : ℝ) + 1 ≤ 2 ^ n i := by
    have : q i + 1 ≤ 2 ^ n i := Int.lt_iff_add_one_le.mp (h1 i)
    exact_mod_cast this
  have hq0 : (0 : ℝ) ≤ q i := by exact_mod_cast h0 i
  simp only [cellRect, cellBox, two_zpow_neg_mul]
  exact ⟨div_nonneg hq0 hpos.le, (div_le_one hpos).2 hq⟩

/-- Distinct generations or indices give distinct rectangles of standard dyadic intervals. -/
theorem cellRect_inj {n n' : Fin 4 → ℕ} {q q' : Fin 4 → ℤ}
    (h : cellRect n q = cellRect n' q') : n = n' ∧ q = q' := by
  have key : ∀ i, n i = n' i ∧ q i = q' i := by
    intro i
    have hb : cellBox (n i) (q i) = cellBox (n' i) (q' i) := congrFun h i
    have hl : (cellBox (n i) (q i)).lower 0 = (cellBox (n' i) (q' i)).lower 0 := by rw [hb]
    have hu : (cellBox (n i) (q i)).upper 0 = (cellBox (n' i) (q' i)).upper 0 := by rw [hb]
    simp only [cellBox] at hl hu
    -- the side lengths `2^{-n}` agree, hence so do the generations
    have hs : (2 : ℝ) ^ (-(n i : ℤ)) = 2 ^ (-(n' i : ℤ)) := by linear_combination hu - hl
    have hn : n i = n' i := by
      have := zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hs
      omega
    refine ⟨hn, ?_⟩
    rw [hn] at hl
    have hpos : (0 : ℝ) < 2 ^ (-(n' i : ℤ)) := zpow_pos (by norm_num) _
    exact_mod_cast mul_left_cancel₀ hpos.ne' hl
  exact ⟨funext fun i => (key i).1, funext fun i => (key i).2⟩

/-! ## Products of sets of the line -/

/-- A product of Borel sets of the line is a Borel set of `ℝ⁴`. -/
theorem measurableSet_scalarProd {S : Fin 4 → Set ℝ} (hS : ∀ i, MeasurableSet (S i)) :
    MeasurableSet (scalarProd S) := by
  rw [scalarProd_eq_blockProd]
  exact Continuous.measurableSet_blockProd fun i => (hS i).preimage (measurable_pi_apply 0)

/-- `|S₁ × S₂ × S₃ × S₄| = |S₁| |S₂| |S₃| |S₄|`. -/
theorem volume_scalarProd {S : Fin 4 → Set ℝ} (hS : ∀ i, MeasurableSet (S i)) :
    volume (scalarProd S) = ∏ i, volume (S i) := by
  rw [scalarProd_eq_blockProd,
    Continuous.volume_blockProd fun i => (hS i).preimage (measurable_pi_apply 0)]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (volume_preserving_funUnique (Fin 1) ℝ).measure_preimage (hS i).nullMeasurableSet

/-- `(∏ᵢ Sᵢ) ∩ (∏ᵢ Tᵢ) = ∏ᵢ (Sᵢ ∩ Tᵢ)`. -/
theorem scalarProd_inter (S T : Fin 4 → Set ℝ) :
    scalarProd S ∩ scalarProd T = scalarProd fun i => S i ∩ T i := by
  ext x
  simp only [scalarProd, Set.mem_inter_iff, Set.mem_ofPred_eq, forall_and]

/-- Products are monotone in each factor. -/
theorem scalarProd_mono {S T : Fin 4 → Set ℝ} (h : ∀ i, S i ⊆ T i) :
    scalarProd S ⊆ scalarProd T :=
  fun _ hx i => h i (hx i)

/-- A product of subsets of `(0, 1]` has measure at most one. -/
theorem volume_scalarProd_le_one {S : Fin 4 → Set ℝ} (hS : ∀ i, MeasurableSet (S i))
    (h : ∀ i, S i ⊆ Set.Ioc 0 1) : volume (scalarProd S) ≤ 1 := by
  rw [volume_scalarProd hS]
  refine Finset.prod_le_one fun i _ => ?_
  calc volume (S i) ≤ volume (Set.Ioc (0 : ℝ) 1) := measure_mono (h i)
    _ = 1 := by simp [Real.volume_Ioc]

/-! ## Overlap of a finite family -/

open scoped Classical in
/-- For a finite family, the overlap at `x` is the number of its rectangles containing `x`. -/
theorem overlap_finset_eq_card (G : Finset (Rectangle scalarDims)) (x : Point scalarDims) :
    overlap (G : Set (Rectangle scalarDims)) x =
      ((G.filter fun I => x ∈ rectangle I).card : ℝ≥0∞) := by
  unfold overlap
  rw [Finset.tsum_subtype' G (fun I => (rectangle I).indicator (fun _ => (1 : ℝ≥0∞)) x)]
  simp only [Set.indicator_apply, Finset.sum_boole]

/-- Tonelli's theorem for the finite sum of indicators:
`∑_{I ∈ 𝒢} |E ∩ I| = ∫_E h_𝒢`. -/
theorem sum_volume_inter_eq_lintegral (G : Finset (Rectangle scalarDims))
    {E : Set (Point scalarDims)} (hE : MeasurableSet E) :
    ∑ I ∈ G, volume (E ∩ rectangle I) =
      ∫⁻ x in E, overlap (G : Set (Rectangle scalarDims)) x := by
  have hov : ∀ x, overlap (G : Set (Rectangle scalarDims)) x =
      ∑ I ∈ G, (rectangle I).indicator (fun _ => (1 : ℝ≥0∞)) x := fun x =>
    Finset.tsum_subtype' G (fun I => (rectangle I).indicator (fun _ => (1 : ℝ≥0∞)) x)
  simp_rw [hov]
  rw [lintegral_finsetSum _ fun I _ =>
    measurable_const.indicator (Continuous.measurableSet_rectangle I)]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [lintegral_indicator_const (Continuous.measurableSet_rectangle I), one_mul,
    Measure.restrict_apply' hE, Set.inter_comm]

/-! ## Arithmetic of the construction -/

/-- For `c ≥ 0` and `ξ > 0`, `exp(c n^ξ)` computed in `[0, ∞]` is the real exponential. -/
theorem exp_ofReal_mul_natCast_rpow {c ξ : ℝ} (hc : 0 ≤ c) (hξ : 0 < ξ) (n : ℕ) :
    exp (ENNReal.ofReal c * (n : ℝ≥0∞) ^ ξ) = ENNReal.ofReal (Real.exp (c * (n : ℝ) ^ ξ)) := by
  have hy : 0 ≤ (n : ℝ) ^ ξ := Real.rpow_nonneg (Nat.cast_nonneg n) ξ
  have hn : (n : ℝ≥0∞) ^ ξ = ENNReal.ofReal ((n : ℝ) ^ ξ) := by
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg n) hξ.le]
  rw [hn, ← ENNReal.ofReal_mul hc]
  unfold exp
  rw [EReal.coe_ennreal_ofReal, max_eq_left (mul_nonneg hc hy), EReal.exp_coe]

/-- There is a number `b ≥ 1` of marked digits with `4 · 2^{-b} ≤ ρ`. -/
theorem exists_mark_count {ρ : ℝ} (hρ : 0 < ρ) : ∃ b : ℕ, 1 ≤ b ∧ 4 * (2 : ℝ)⁻¹ ^ b ≤ ρ := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ρ / 4)
    (by norm_num : (2 : ℝ)⁻¹ < 1)
  refine ⟨n + 1, by omega, ?_⟩
  have h0 : 0 ≤ (2 : ℝ)⁻¹ ^ n := by positivity
  rw [pow_succ]
  linarith

/-- With `K = 4bN²`, `(4b)^{-3/2} K^{3/2} = N³`. -/
theorem three_halves_identity {b N : ℕ} (hb : 1 ≤ b) :
    ((4 * b : ℝ) ^ (3 / 2 : ℝ))⁻¹ * ((4 * b * N ^ 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ) = (N : ℝ) ^ 3 := by
  have hb' : (0 : ℝ) < 4 * b := by
    have : (1 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hsq : ((N : ℝ) ^ 2) ^ (3 / 2 : ℝ) = (N : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_mul hN,
      show ((2 : ℕ) : ℝ) * (3 / 2) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  push_cast
  rw [Real.mul_rpow hb'.le (by positivity), hsq, ← mul_assoc,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos hb' _).ne', one_mul]

/-! ## The kept rectangles and the set `E`

For each scale tuple `z`, keep every rectangle of that scale in `[0,1)⁴` whose marked
digits in the first `kᵢ(z)` groups vanish in all four coordinates. The set `E` consists of
the points of `(0,1]⁴` all of whose marked digits vanish. Cells and digits use the
`(lower, upper]` convention of `rectangle`. -/

open scoped Classical in
/-- The indices `q ∈ ∏ᵢ {0, …, 2^{nᵢ(z)} - 1}` of the kept rectangles of scale `z`: in each
coordinate the cell of generation `nᵢ(z)` and index `qᵢ` has vanishing marked digits at all
marked positions up to `nᵢ(z)`. -/
def keptIndices (b N : ℕ) (z : ScaleIndex N) : Finset (Fin 4 → ℤ) :=
  (Fintype.piFinset fun i => Finset.Ico (0 : ℤ) (2 ^ gen b N z i)).filter
    fun q => ∀ i, dyadicCell (gen b N z i) (q i) ⊆ digitZeroSet (lowMarks b N z i)

open scoped Classical in
/-- The kept family `𝒢`: the kept rectangles of all `N³` scales. -/
def keptFamily (b N : ℕ) : Finset (Rectangle scalarDims) :=
  Finset.univ.biUnion fun z : ScaleIndex N => (keptIndices b N z).image (cellRect (gen b N z))

/-- The set `E` of the points of `(0, 1]⁴` all of whose marked digits vanish. -/
def markedSet (b N : ℕ) : Set (Point scalarDims) :=
  scalarProd fun i => dyadicCell 0 0 ∩ digitZeroSet (marks b N i)

/-! ## Rectangles of dyadic cells -/

/-- The rectangle of standard dyadic intervals is the product of the dyadic cells
`(qᵢ 2^{-nᵢ}, (qᵢ + 1) 2^{-nᵢ}]`. -/
theorem rectangle_cellRect_eq (n : Fin 4 → ℕ) (q : Fin 4 → ℤ) :
    rectangle (cellRect n q) = scalarProd fun i => dyadicCell (n i) (q i) :=
  rectangle_cellRect n q

/-- A rectangle of dyadic cells of generations `nᵢ` has measure `∏ᵢ 2^{-nᵢ}`. -/
theorem volume_rectangle_cellRect (n : Fin 4 → ℕ) (q : Fin 4 → ℤ) :
    volume (rectangle (cellRect n q)) = ∏ i, (2⁻¹ : ℝ≥0∞) ^ n i := by
  rw [rectangle_cellRect_eq, volume_scalarProd fun i => measurableSet_dyadicCell _ _]
  simp only [volume_dyadicCell]

/-- The indices `⌈2^{nᵢ} xᵢ⌉ - 1` of the cells of generations `nᵢ` containing the
coordinates `xᵢ` of `x`. -/
def pointCellIndex (n : Fin 4 → ℕ) (x : Point scalarDims) : Fin 4 → ℤ :=
  fun i => cellIndex (n i) (x (finSigmaFinEquiv ⟨i, 0⟩))

/-- A point lies in the rectangle of cells of generations `n` and indices `q` exactly when
`q` are the indices of the cells of generations `n` containing its coordinates. Hence
rectangles of one scale are pairwise disjoint. -/
theorem mem_rectangle_cellRect_iff {n : Fin 4 → ℕ} {q : Fin 4 → ℤ} {x : Point scalarDims} :
    x ∈ rectangle (cellRect n q) ↔ pointCellIndex n x = q := by
  rw [rectangle_cellRect_eq, funext_iff]
  exact forall_congr' fun i => mem_dyadicCell_iff

/-- The points of the rectangle of cells `(nⱼ, qⱼ)` whose binary digits at the positions `P`
of the `i`-th coordinate vanish. -/
def cellRectDigitSet (n : Fin 4 → ℕ) (q : Fin 4 → ℤ) (i : Fin 4) (P : Finset ℕ) :
    Set (Point scalarDims) :=
  scalarProd fun j => dyadicCell (n j) (q j) ∩ if j = i then digitZeroSet P else Set.univ

/-- `2^{-K}` computed in `ℝ` and transferred to `[0, ∞]` is `(1/2)^K`. -/
theorem ofReal_two_rpow_neg (K : ℕ) :
    ENNReal.ofReal ((2 : ℝ) ^ (-(K : ℝ))) = (2⁻¹ : ℝ≥0∞) ^ K := by
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, ← inv_pow,
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

/-! ## The kept family  -/

section Kept

variable {b N : ℕ}

theorem mem_keptIndices {z : ScaleIndex N} {q : Fin 4 → ℤ} :
    q ∈ keptIndices b N z ↔ (∀ i, 0 ≤ q i ∧ q i < 2 ^ gen b N z i) ∧
      ∀ i, dyadicCell (gen b N z i) (q i) ⊆ digitZeroSet (lowMarks b N z i) := by
  unfold keptIndices
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Ico]

theorem mem_keptFamily {I : Rectangle scalarDims} :
    I ∈ keptFamily b N ↔
      ∃ z : ScaleIndex N, ∃ q ∈ keptIndices b N z, cellRect (gen b N z) q = I := by
  unfold keptFamily
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]

/-- The kept rectangles belong to Soria's standard family: a kept rectangle of scale `z`
is a product of standard dyadic intervals with the scale exponents `-nᵢ(z)`. -/
theorem keptFamily_subset (hN : 2 ≤ N) :
    (keptFamily b N : Set (Rectangle scalarDims)) ⊆ soriaStandardFamily := by
  intro I hI
  obtain ⟨z, q, -, rfl⟩ := mem_keptFamily.1 hI
  refine ⟨fun i => -soriaGen b N z i, neg_soriaGen_mem_soriaScales b N z, fun i => ?_⟩
  have h := cellBox_mem_shiftedCubes (gen b N z i) (q i)
  rw [gen_cast hN] at h
  exact h

/-- The kept rectangles lie in the unit cube. -/
theorem inUnitCube_of_mem_keptFamily {I : Rectangle scalarDims} (hI : I ∈ keptFamily b N) :
    InUnitCube I := by
  obtain ⟨z, q, hq, rfl⟩ := mem_keptFamily.1 hI
  have h := (mem_keptIndices.1 hq).1
  exact inUnitCube_cellRect (fun i => (h i).1) fun i => (h i).2

/-- A kept rectangle is contained in `(0, 1]⁴`. -/
theorem rectangle_subset_unit_of_mem_keptFamily {I : Rectangle scalarDims}
    (hI : I ∈ keptFamily b N) : rectangle I ⊆ scalarProd fun _ => Set.Ioc 0 1 := by
  obtain ⟨z, q, hq, rfl⟩ := mem_keptFamily.1 hI
  have h := (mem_keptIndices.1 hq).1
  rw [rectangle_cellRect_eq]
  exact scalarProd_mono fun i => dyadicCell_subset_unit (h i).1 (h i).2

/-! ## The set `E`  -/

theorem measurableSet_markedSet (b N : ℕ) : MeasurableSet (markedSet b N) :=
  measurableSet_scalarProd fun _ =>
    (measurableSet_dyadicCell 0 0).inter (measurableSet_digitZeroSet _)

/-- `|E| = 2^{-4bN²}`: in each coordinate the `bN²` marked digits vanish on a
set of measure `2^{-bN²}`. -/
theorem volume_markedSet (hN : 2 ≤ N) (hb : 1 ≤ b) :
    volume (markedSet b N) = (2⁻¹ : ℝ≥0∞) ^ (4 * (b * N ^ 2)) := by
  rw [markedSet, volume_scalarProd fun _ =>
    (measurableSet_dyadicCell 0 0).inter (measurableSet_digitZeroSet _)]
  simp only [volume_unit_inter_marks hN hb]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]

/-- `0 < |E|`. -/
theorem volume_markedSet_pos (hN : 2 ≤ N) (hb : 1 ≤ b) : 0 < volume (markedSet b N) := by
  rw [volume_markedSet hN hb]
  exact ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) _

/-- For `x ∈ E` and every scale `z`, the cells of generations `nᵢ(z)` containing the
coordinates of `x` form a kept rectangle: their marked digits in the first
`kᵢ(z)` groups are those of `x`. -/
theorem pointCellIndex_mem_keptIndices (hN : 2 ≤ N) (hb : 1 ≤ b) {x : Point scalarDims}
    (hx : x ∈ markedSet b N) (z : ScaleIndex N) :
    pointCellIndex (gen b N z) x ∈ keptIndices b N z := by
  refine mem_keptIndices.2 ⟨fun i => ?_, fun i => ?_⟩
  · have h1 : x (finSigmaFinEquiv ⟨i, 0⟩) ∈ Set.Ioc (0 : ℝ) 1 := by
      rw [← dyadicCell_zero_zero]
      exact (hx i).1
    exact cellIndex_mem_Ico h1
  · exact cell_subset_lowMarks_of_mem hN hb z i (hx i).2

/-- **Pointwise overlap on `E`**: every `x ∈ E` lies in exactly one kept
rectangle of each of the `N³` scales, so `h_𝒢(x) = N³`. Rectangles of one scale are
disjoint, and kept rectangles determine their scale. -/
theorem overlap_eq_on_markedSet (hN : 2 ≤ N) (hb : 1 ≤ b) {x : Point scalarDims}
    (hx : x ∈ markedSet b N) :
    overlap (keptFamily b N : Set (Rectangle scalarDims)) x = (N ^ 3 : ℕ) := by
  classical
  have hfilter : (keptFamily b N).filter (fun I => x ∈ rectangle I) =
      Finset.univ.image fun z : ScaleIndex N =>
        cellRect (gen b N z) (pointCellIndex (gen b N z) x) := by
    ext I
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hI, hxI⟩
      obtain ⟨z, q, -, rfl⟩ := mem_keptFamily.1 hI
      exact ⟨z, by rw [mem_rectangle_cellRect_iff.1 hxI]⟩
    · rintro ⟨z, rfl⟩
      exact ⟨mem_keptFamily.2 ⟨z, _, pointCellIndex_mem_keptIndices hN hb hx z, rfl⟩,
        mem_rectangle_cellRect_iff.2 rfl⟩
  have hinj : Function.Injective fun z : ScaleIndex N =>
      cellRect (gen b N z) (pointCellIndex (gen b N z) x) := fun z z' h =>
    gen_injective hN hb fun i => congrFun (cellRect_inj h).1 i
  rw [overlap_finset_eq_card, hfilter, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  congr 1
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

/-- **Density on a kept rectangle**: for a kept rectangle `I` of scale `z`,
`|E ∩ I| = 2^{-b ∑ᵢ (N² - kᵢ(z))} |I|`. -/
theorem volume_markedSet_inter_kept (hN : 2 ≤ N) (hb : 1 ≤ b) {z : ScaleIndex N}
    {q : Fin 4 → ℤ} (hq : q ∈ keptIndices b N z) :
    volume (markedSet b N ∩ rectangle (cellRect (gen b N z) q)) =
      (∏ i, (2⁻¹ : ℝ≥0∞) ^ (b * (N ^ 2 - soriaGroup N z i))) *
        volume (rectangle (cellRect (gen b N z) q)) := by
  obtain ⟨hq01, hqlow⟩ := mem_keptIndices.1 hq
  have hset : markedSet b N ∩ rectangle (cellRect (gen b N z) q) =
      scalarProd fun i => dyadicCell (gen b N z i) (q i) ∩ digitZeroSet (marks b N i) := by
    rw [rectangle_cellRect_eq, markedSet, scalarProd_inter]
    congr 1
    funext i
    rw [dyadicCell_zero_zero, Set.inter_comm, ← Set.inter_assoc,
      Set.inter_eq_left.2 (dyadicCell_subset_unit (hq01 i).1 (hq01 i).2)]
  rw [hset, volume_scalarProd fun i =>
      (measurableSet_dyadicCell _ _).inter (measurableSet_digitZeroSet _),
    volume_rectangle_cellRect, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => volume_keptCell_inter_marks hN hb z i (hqlow i)

/-- **Density lower bound**: `|E ∩ I| ≥ 2^{-4bN²} |I|` for every kept `I`. -/
theorem density_le (hN : 2 ≤ N) (hb : 1 ≤ b) {I : Rectangle scalarDims}
    (hI : I ∈ keptFamily b N) :
    ENNReal.ofReal ((2 : ℝ) ^ (-((4 * b * N ^ 2 : ℕ) : ℝ))) * volume (rectangle I) ≤
      volume (markedSet b N ∩ rectangle I) := by
  obtain ⟨z, q, hq, rfl⟩ := mem_keptFamily.1 hI
  rw [volume_markedSet_inter_kept hN hb hq, ofReal_two_rpow_neg, Finset.prod_pow_eq_pow_sum]
  refine mul_le_mul_of_nonneg_right
    (pow_le_pow_right_of_le_one' (ENNReal.inv_le_one.2 one_le_two) ?_) zero_le
  calc ∑ i, b * (N ^ 2 - soriaGroup N z i) ≤ ∑ _i : Fin 4, b * N ^ 2 :=
        Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = 4 * b * N ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]

/-- With `K = 4bN²`, every kept rectangle has density at least `2^{-K}` in `E`:
`𝒢_K(E) = 𝒢`. -/
theorem densityFamily_keptFamily (hN : 2 ≤ N) (hb : 1 ≤ b) :
    densityFamily volume (markedSet b N) ((4 * b * N ^ 2 : ℕ) : ℝ) (keptFamily b N) =
      keptFamily b N :=
  Finset.filter_true_of_mem fun _ hI => density_le hN hb hI

/-! ## Small mutual overlap  -/

/-- **The next block in one coordinate**: in a rectangle of cells of the
generations `nⱼ(z)`, the marked digits of the group `kᵢ(z) + 1` of coordinate `i` vanish on a
fraction `2^{-b}`. -/
theorem volume_cellRectDigitSet_nextBlock (hN : 2 ≤ N) (hb : 1 ≤ b) (z : ScaleIndex N)
    (q : Fin 4 → ℤ) {i : Fin 4} (hk : soriaGroup N z i < N ^ 2) :
    volume (cellRectDigitSet (gen b N z) q i (markBlock b N i (soriaGroup N z i + 1))) =
      (2⁻¹ : ℝ≥0∞) ^ b * volume (rectangle (cellRect (gen b N z) q)) := by
  have hmeas : ∀ j, MeasurableSet (dyadicCell (gen b N z j) (q j) ∩
      if j = i then digitZeroSet (markBlock b N i (soriaGroup N z i + 1)) else Set.univ) :=
    fun j => (measurableSet_dyadicCell _ _).inter (by
      split_ifs
      · exact measurableSet_digitZeroSet _
      · exact MeasurableSet.univ)
  have hfac : ∀ j, volume (dyadicCell (gen b N z j) (q j) ∩
      if j = i then digitZeroSet (markBlock b N i (soriaGroup N z i + 1)) else Set.univ) =
      (if j = i then (2⁻¹ : ℝ≥0∞) ^ b else 1) * (2⁻¹ : ℝ≥0∞) ^ gen b N z j := by
    intro j
    by_cases hj : j = i
    · subst hj
      simp only [ite_true]
      exact volume_cell_inter_nextBlock hN hb z _ hk (q _)
    · simp only [hj, ite_false, Set.inter_univ, one_mul, volume_dyadicCell]
  rw [cellRectDigitSet, volume_scalarProd hmeas, volume_rectangle_cellRect,
    Finset.prod_congr rfl fun j _ => hfac j, Finset.prod_mul_distrib]
  simp only [Finset.prod_ite_eq', Finset.mem_univ, ite_true]

/-- **Points of a kept rectangle covered by the other kept rectangles**.
For a kept `I` of scale `z`, a point of `I` lying in another kept rectangle `J` of scale
`z' ≠ z` has, in a coordinate `i` with `kᵢ(z) < kᵢ(z')`, vanishing marked digits in the
group `kᵢ(z) + 1 ≤ kᵢ(z')`, since these digits are fixed by `J`. Two kept rectangles of one
scale containing a common point coincide. -/
theorem rectangle_inter_shadow_subset (hN : 2 ≤ N) (hb : 1 ≤ b) {z : ScaleIndex N}
    {q : Fin 4 → ℤ} :
    rectangle (cellRect (gen b N z) q) ∩
        shadow ((keptFamily b N : Set (Rectangle scalarDims)) \ {cellRect (gen b N z) q}) ⊆
      ⋃ i ∈ Finset.univ.filter (fun i => soriaGroup N z i < N ^ 2),
        cellRectDigitSet (gen b N z) q i (markBlock b N i (soriaGroup N z i + 1)) := by
  rintro x ⟨hxI, hxS⟩
  obtain ⟨⟨J, hJ, hJI⟩, hxJ⟩ := Set.mem_iUnion.1 hxS
  obtain ⟨z', q', hq', rfl⟩ := mem_keptFamily.1 (Finset.mem_coe.1 hJ)
  have hqx := mem_rectangle_cellRect_iff.1 hxI
  have hq'x := mem_rectangle_cellRect_iff.1 hxJ
  have hzz : z ≠ z' := by
    rintro rfl
    apply hJI
    rw [Set.mem_singleton_iff, ← hqx, ← hq'x]
  obtain ⟨i, hi⟩ := exists_soriaGroup_lt hzz
  have hk' := (soriaGroup_mem_Icc z' i).2
  have hxI' := hxI
  have hxJ' := hxJ
  rw [rectangle_cellRect_eq] at hxI' hxJ'
  refine Set.mem_biUnion (x := i)
    (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩)) ?_
  intro j
  refine ⟨hxI' j, ?_⟩
  split_ifs with hj
  · subst hj
    exact digitZeroSet_antitone (markBlock_subset_lowMarks hN hb (Nat.succ_pos _) hi)
      ((mem_keptIndices.1 hq').2 _ (hxJ' _))
  · trivial

/-- **Small mutual overlap**: if `4 · 2^{-b} ≤ ρ` then
`|I ∩ sh(𝒢 ∖ {I})| ≤ ρ |I|` for every kept `I`. The union over the at most four coordinates
of the sets of the previous lemma has measure at most `4 · 2^{-b} |I|`. -/
theorem smallOverlap_keptFamily (hN : 2 ≤ N) (hb : 1 ≤ b) {ρ : ℝ}
    (hρ : 4 * (2 : ℝ)⁻¹ ^ b ≤ ρ) :
    SmallOverlap ρ (keptFamily b N : Set (Rectangle scalarDims)) := by
  intro I hI
  obtain ⟨z, q, -, rfl⟩ := mem_keptFamily.1 (Finset.mem_coe.1 hI)
  have h4 : (4 : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ b ≤ ENNReal.ofReal ρ := by
    have h : ENNReal.ofReal (4 * (2 : ℝ)⁻¹ ^ b) = 4 * (2⁻¹ : ℝ≥0∞) ^ b := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
    rw [← h]
    exact ENNReal.ofReal_le_ofReal hρ
  calc volume (rectangle (cellRect (gen b N z) q) ∩
        shadow ((keptFamily b N : Set (Rectangle scalarDims)) \ {cellRect (gen b N z) q}))
      ≤ volume (⋃ i ∈ Finset.univ.filter (fun i => soriaGroup N z i < N ^ 2),
          cellRectDigitSet (gen b N z) q i (markBlock b N i (soriaGroup N z i + 1))) :=
        measure_mono (rectangle_inter_shadow_subset hN hb)
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i => soriaGroup N z i < N ^ 2),
          volume (cellRectDigitSet (gen b N z) q i (markBlock b N i (soriaGroup N z i + 1))) :=
        measure_biUnion_finset_le _ _
    _ = ∑ i ∈ Finset.univ.filter (fun i => soriaGroup N z i < N ^ 2),
          (2⁻¹ : ℝ≥0∞) ^ b * volume (rectangle (cellRect (gen b N z) q)) :=
        Finset.sum_congr rfl fun i hi =>
          volume_cellRectDigitSet_nextBlock hN hb z q (Finset.mem_filter.1 hi).2
    _ ≤ ∑ _i : Fin 4, (2⁻¹ : ℝ≥0∞) ^ b * volume (rectangle (cellRect (gen b N z) q)) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = 4 * (2⁻¹ : ℝ≥0∞) ^ b * volume (rectangle (cellRect (gen b N z) q)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
        norm_num
    _ ≤ ENNReal.ofReal ρ * volume (rectangle (cellRect (gen b N z) q)) :=
        mul_le_mul_of_nonneg_right h4 zero_le

/-! ## The shadow  -/

/-- The shadow of the kept family lies in `(0, 1]⁴`. -/
theorem shadow_keptFamily_subset (b N : ℕ) :
    shadow (keptFamily b N : Set (Rectangle scalarDims)) ⊆ scalarProd fun _ => Set.Ioc 0 1 := by
  intro x hx
  obtain ⟨⟨I, hI⟩, hxI⟩ := Set.mem_iUnion.1 hx
  exact rectangle_subset_unit_of_mem_keptFamily (Finset.mem_coe.1 hI) hxI

/-- The shadow has measure at most one. -/
theorem volume_shadow_keptFamily_le_one (b N : ℕ) :
    volume (shadow (keptFamily b N : Set (Rectangle scalarDims))) ≤ 1 :=
  (measure_mono (shadow_keptFamily_subset b N)).trans
    (volume_scalarProd_le_one (fun _ => measurableSet_Ioc) fun _ => subset_rfl)

/-- `E ⊆ sh 𝒢`: every point of `E` lies in a kept rectangle of each scale. -/
theorem markedSet_subset_shadow (hN : 2 ≤ N) (hb : 1 ≤ b) :
    markedSet b N ⊆ shadow (keptFamily b N : Set (Rectangle scalarDims)) := by
  intro x hx
  let z : ScaleIndex N := (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)
  exact Set.mem_iUnion.2 ⟨⟨cellRect (gen b N z) (pointCellIndex (gen b N z) x),
    Finset.mem_coe.2 (mem_keptFamily.2 ⟨z, _, pointCellIndex_mem_keptIndices hN hb hx z, rfl⟩)⟩,
    mem_rectangle_cellRect_iff.2 rfl⟩

end Kept

/-! ## Local sharpness  -/

/-- **Local sharpness of the power `3/2`** (the local overlap lower bound for the Soria example, first part). Choose
`b ≥ 1` with `4 · 2^{-b} ≤ ρ` and `c = (4b)^{-3/2}`. For `N ≥ 2` and `K = 4bN²`, the kept
family `𝒢` and the set `E` satisfy `𝒢_K(E) = 𝒢` and
`∑_{I ∈ 𝒢} |E ∩ I| = ∫_E h_𝒢 = N³ |E| = c K^{3/2} |E|`. -/
theorem soriaLocalSharp : SoriaLocalSharp := by
  intro ρ hρ _hρ1
  obtain ⟨b, hb, hbρ⟩ := exists_mark_count hρ
  have hb' : (0 : ℝ) < 4 * b := by
    have : (1 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  refine ⟨((4 * b : ℝ) ^ (3 / 2 : ℝ))⁻¹, inv_pos.2 (Real.rpow_pos_of_pos hb' _), fun K₀ => ?_⟩
  obtain ⟨N, hN, hNK⟩ : ∃ N : ℕ, 2 ≤ N ∧ ⌈K₀⌉₊ ≤ N := ⟨max 2 ⌈K₀⌉₊, le_max_left _ _,
    le_max_right _ _⟩
  have hK : K₀ ≤ ((4 * b * N ^ 2 : ℕ) : ℝ) := by
    have h2 : ⌈K₀⌉₊ ≤ 4 * b * N ^ 2 :=
      calc ⌈K₀⌉₊ ≤ N := hNK
        _ ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
        _ ≤ 4 * b * N ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
    exact (Nat.le_ceil K₀).trans (by exact_mod_cast h2)
  have hE := measurableSet_markedSet b N
  refine ⟨_, hK, keptFamily b N, keptFamily_subset hN, fun I hI => inUnitCube_of_mem_keptFamily hI,
    smallOverlap_keptFamily hN hb hbρ, markedSet b N, hE, volume_markedSet_pos hN hb, ?_, ?_⟩
  · rw [volume_markedSet hN hb]
    exact ENNReal.pow_lt_top (ENNReal.inv_lt_top.2 two_pos)
  · refine le_of_eq ?_
    rw [densityFamily_keptFamily hN hb, sum_volume_inter_eq_lintegral _ hE,
      setLIntegral_congr_fun hE fun x hx => overlap_eq_on_markedSet hN hb hx,
      setLIntegral_const, three_halves_identity hb, ← Nat.cast_pow, ENNReal.ofReal_natCast]

/-- **Unbounded exponential means** (the local overlap lower bound for the Soria example, second part). For
`ξ > 2/3` and `c > 0`, the exponential integral of the kept family over its shadow is at
least `∫_E exp(c h_𝒢^ξ) = 2^{-4bN²} exp(c N^{3ξ})`, which tends to infinity, while
`|sh 𝒢| ≤ 1`. -/
theorem soriaExponentialUnbounded : SoriaExponentialUnbounded := by
  intro ρ hρ _hρ1 ξ hξ c hc M
  obtain ⟨b, hb, hbρ⟩ := exists_mark_count hρ
  have hξ0 : 0 < ξ := by linarith
  have hP : 0 < max M 0 + 1 := by
    have := le_max_right M 0
    linarith
  have htend := tendsto_mul_rpow_sub_mul_sq (a := 4 * b * Real.log 2) hc
    (show 2 < 3 * ξ by linarith)
  obtain ⟨N, hNbig, hN⟩ := ((htend.eventually_ge_atTop (Real.log (max M 0 + 1))).and
    (Filter.eventually_ge_atTop 2)).exists
  have hE := measurableSet_markedSet b N
  have hEsub := markedSet_subset_shadow hN hb
  refine ⟨keptFamily b N, keptFamily_subset hN, fun I hI => inUnitCube_of_mem_keptFamily hI,
    smallOverlap_keptFamily hN hb hbρ,
    (volume_markedSet_pos hN hb).trans_le (measure_mono hEsub), ?_⟩
  -- the exponential integral over `E` alone
  have hEq : ∀ x ∈ markedSet b N,
      exp (ENNReal.ofReal c * overlap (keptFamily b N : Set (Rectangle scalarDims)) x ^ ξ) =
        ENNReal.ofReal (Real.exp (c * ((N ^ 3 : ℕ) : ℝ) ^ ξ)) := fun x hx => by
    rw [overlap_eq_on_markedSet hN hb hx, exp_ofReal_mul_natCast_rpow hc.le hξ0]
  have hint : ENNReal.ofReal (Real.exp (c * ((N ^ 3 : ℕ) : ℝ) ^ ξ)) * volume (markedSet b N) ≤
      ∫⁻ x in shadow (keptFamily b N : Set (Rectangle scalarDims)),
        exp (ENNReal.ofReal c * overlap (keptFamily b N : Set (Rectangle scalarDims)) x ^ ξ) := by
    rw [← setLIntegral_const, ← setLIntegral_congr_fun hE hEq]
    exact lintegral_mono_set hEsub
  refine lt_of_lt_of_le ?_ hint
  have hpow : ((N ^ 3 : ℕ) : ℝ) ^ ξ = (N : ℝ) ^ (3 * ξ) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
    norm_num
  calc ENNReal.ofReal M * volume (shadow (keptFamily b N : Set (Rectangle scalarDims)))
      ≤ ENNReal.ofReal M * 1 :=
        mul_le_mul_of_nonneg_left (volume_shadow_keptFamily_le_one b N) zero_le
    _ ≤ ENNReal.ofReal (max M 0) := by
        rw [mul_one]
        exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
    _ < ENNReal.ofReal (max M 0 + 1) := (ENNReal.ofReal_lt_ofReal_iff hP).2 (by linarith)
    _ ≤ ENNReal.ofReal (Real.exp (c * ((N ^ 3 : ℕ) : ℝ) ^ ξ)) * volume (markedSet b N) := by
        rw [volume_markedSet hN hb, ← ofReal_two_rpow_neg,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Real.exp_log hP, Real.rpow_def_of_pos two_pos, ← Real.exp_add, Real.exp_le_exp,
          hpow]
        push_cast
        linarith

end

end Zygmund.DyadicFamilies.Soria
