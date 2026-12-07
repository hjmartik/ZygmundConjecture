module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Zygmund.Measures.Reflection
public import Zygmund.DyadicGeometry.StandardGrid
public import Mathlib.MeasureTheory.Group.MeasurableEquiv
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Zygmund.Measures.RationalMass
public import Zygmund.DyadicFamilies.EstimateImplications

public import Zygmund.Specification.WeaklyIncomparable

/-! # Fefferman’s atomic measure in the plane

The origin and one other atom lie in each test rectangle. The indicator of the
origin therefore has average one half on each rectangle, although it has finite
norm and its maximal function has infinite norm for every finite positive exponent.
-/

open MeasureTheory Filter
open scoped ENNReal Pointwise

@[expose] public section

namespace Zygmund.DyadicFamilies.HalfOpen.Measures

noncomputable section

open Zygmund.RectangleGeometry Zygmund.Weighted

variable {E : Type*} [MeasurableSpace E]

/-- **An unbounded maximal operator for a locally finite measure**: an existential consequence
of the example after the product-measure maximal estimate (`NonproductAtomicCounterexample`), stated for the
`(lower, upper]` rectangles of the common geometry. In the plane there are a locally finite
Borel measure `μ`, dyadic interval grids, an incomparable family `G` of products of grid
intervals and an indicator `f = 1_{{a}}` of a point with `‖f‖_{L^p(μ)} = 1` and
`‖M_{G,μ} f‖_{L^p(μ)} = ∞` for every `0 < p < ∞`. -/
def LocallyFiniteAtomicMaximalCounterexample : Prop :=
  ∃ (μ : Measure (Point fun _ : Fin 2 => 1)), IsLocallyFiniteMeasure μ ∧
    ∃ (grids : ∀ _ : Fin 2, CubeGrid 1) (G : Set (Rectangle fun _ : Fin 2 => 1)),
      G ⊆ gridRectangles grids ∧ Incomparable G ∧
      ∃ a : Point fun _ : Fin 2 => 1, ∀ p : ℝ, 0 < p →
        eLpNorm (({a} : Set _).indicator fun _ => (1 : ℝ)) (ENNReal.ofReal p) μ = 1 ∧
        eLpNorm (measureMaximal μ G (({a} : Set _).indicator fun _ => (1 : ℝ)))
          (ENNReal.ofReal p) μ = ⊤

/-! ## The nonproduct atomic measure

-/

/-- The side lengths `(2^j, 2^{-j})` of `R_j`. -/
def nonproductExampleSide (j : ℕ) (i : Fin 2) : ℝ :=
  if i = 0 then (2 : ℝ) ^ j else ((2 : ℝ) ^ j)⁻¹

theorem nonproductExampleSide_pos (j : ℕ) (i : Fin 2) : 0 < nonproductExampleSide j i := by
  unfold nonproductExampleSide
  split_ifs <;> positivity

/-- The box with corners `0` and `(2^j, 2^{-j})`; its `[lower, upper)` set is
`R_j = [0, 2^j) × [0, 2^{-j})`. -/
def nonproductExampleRectangle (j : ℕ) : Rectangle fun _ : Fin 2 => 1 :=
  fun i => ⟨fun _ => 0, fun _ => nonproductExampleSide j i, fun _ => nonproductExampleSide_pos j i⟩

/-- The atom `x_j = (3/4)(2^j, 2^{-j})`. -/
def nonproductExampleAtom (j : ℕ) : Point fun _ : Fin 2 => 1 :=
  blockPoint fun i _ => 3 / 4 * nonproductExampleSide j i

/-- The measure `μ = δ_0 + ∑_{j ≥ 1} δ_{x_j}`. -/
def nonproductExampleMeasure : Measure (Point fun _ : Fin 2 => 1) :=
  Measure.dirac 0 + Measure.sum fun j : ℕ => Measure.dirac (nonproductExampleAtom (j + 1))

/-- The family `𝒢 = {R_j : j ≥ 1}`. -/
def nonproductExampleFamily : Set (Rectangle fun _ : Fin 2 => 1) :=
  {R | ∃ j : ℕ, 1 ≤ j ∧ R = nonproductExampleRectangle j}

/-- **The example after the product-measure maximal estimate, on half-open rectangles** (after Fefferman). The measure `μ`
is locally finite; the `R_j` are products of `[lower, upper)` dyadic intervals and form an
incomparable family; `R_j` contains exactly the atoms `0` and `x_j`; and for `f = 1_{{0}}` and
`0 < p < ∞`, `‖f‖_{L^p(μ)} = 1`, `⟨f⟩^μ_{R_j} = 1/2` for every `j ≥ 1`, and
`‖M_{𝒢,μ} f‖_{L^p(μ)} = ∞`. -/
def NonproductAtomicCounterexample : Prop :=
  IsLocallyFiniteMeasure nonproductExampleMeasure ∧
    (∃ grids : ∀ _ : Fin 2, CubeGrid 1,
      (∀ i, IcoGrid (grids i)) ∧ nonproductExampleFamily ⊆ gridRectangles grids) ∧
    IncomparableIco nonproductExampleFamily ∧
    (∀ j, 1 ≤ j → 0 ∈ rectangleIco (nonproductExampleRectangle j) ∧
      ∀ k, 1 ≤ k → (nonproductExampleAtom k ∈ rectangleIco (nonproductExampleRectangle j) ↔ k = j)) ∧
    ∀ p : ℝ, 0 < p →
      eLpNorm (({0} : Set (Point fun _ : Fin 2 => 1)).indicator fun _ => (1 : ℝ))
          (ENNReal.ofReal p) nonproductExampleMeasure = 1 ∧
      (∀ j, 1 ≤ j →
        measureAverageIco nonproductExampleMeasure (nonproductExampleRectangle j)
          (fun y => ENNReal.ofReal
            |({0} : Set (Point fun _ : Fin 2 => 1)).indicator (fun _ => (1 : ℝ)) y|) = 2⁻¹) ∧
      eLpNorm (measureMaximalIco nonproductExampleMeasure nonproductExampleFamily
          (({0} : Set (Point fun _ : Fin 2 => 1)).indicator fun _ => (1 : ℝ)))
        (ENNReal.ofReal p) nonproductExampleMeasure = ⊤

/-! ## Local finiteness -/

section LocallyFinite

variable [TopologicalSpace E] [T2Space E] [OpensMeasurableSpace E]

/-- If the atoms `x_j` tend to infinity (leave every compact set), then
`δ_a + ∑_j δ_{x_j}` is finite on compact sets: a compact set `K` contains `x_j` only for the
finitely many `j` before the sequence leaves `K`. -/
theorem isFiniteMeasureOnCompacts_dirac_add_sum_dirac {a : E} {x : ℕ → E}
    (hx : Tendsto x atTop (cocompact E)) :
    IsFiniteMeasureOnCompacts (Measure.dirac a + Measure.sum fun j => Measure.dirac (x j)) := by
  refine ⟨fun K hK => ?_⟩
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  obtain ⟨N, hN⟩ := mem_atTop_sets.1 (hx hK.compl_mem_cocompact)
  rw [add_apply, Measure.sum_apply _ hKm]
  refine ENNReal.add_lt_top.2 ⟨measure_lt_top _ _, ?_⟩
  rw [tsum_eq_sum (s := Finset.range N) fun j hj => ?_]
  · exact ENNReal.sum_lt_top.2 fun j _ => measure_lt_top _ _
  · have hjK : x j ∉ K := hN j (by simpa using hj)
    rw [Measure.dirac_apply' _ hKm]
    simp [hjK]

/-- **Local finiteness.** If the atoms `x_j` tend to infinity in a locally compact Hausdorff
space, then `δ_a + ∑_j δ_{x_j}` is a locally finite measure. -/
theorem isLocallyFiniteMeasure_dirac_add_sum_dirac [WeaklyLocallyCompactSpace E] {a : E}
    {x : ℕ → E} (hx : Tendsto x atTop (cocompact E)) :
    IsLocallyFiniteMeasure (Measure.dirac a + Measure.sum fun j => Measure.dirac (x j)) := by
  have := isFiniteMeasureOnCompacts_dirac_add_sum_dirac (a := a) hx
  infer_instance

end LocallyFinite

/-! ## The point mass at `a`, averages and infinite norms -/

section Atoms

variable [MeasurableSingletonClass E] {a : E} {x : ℕ → E}

/-- If no `x_j` equals `a`, then `(δ_a + ∑_j δ_{x_j})({a}) = 1`. -/
theorem dirac_add_sum_dirac_singleton (hxa : ∀ j, x j ≠ a) :
    (Measure.dirac a + Measure.sum fun j => Measure.dirac (x j)) {a} = 1 := by
  rw [add_apply, Measure.sum_apply _ (measurableSet_singleton a)]
  simp [hxa]

/-- If no `x_j` equals `a`, then `‖1_{a}‖_{L^p(μ)} = μ({a})^{1/p} = 1` for `μ = δ_a + ∑_j δ_{x_j}`
and `0 < p < ∞`. -/
theorem eLpNorm_indicator_singleton_dirac_add_sum_dirac (hxa : ∀ j, x j ≠ a) {p : ℝ}
    (hp : 0 < p) :
    eLpNorm (({a} : Set E).indicator fun _ => (1 : ℝ)) (ENNReal.ofReal p)
      (Measure.dirac a + Measure.sum fun j => Measure.dirac (x j)) = 1 := by
  rw [eLpNorm_indicator_const (measurableSet_singleton a).nullMeasurableSet
    (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top, dirac_add_sum_dirac_singleton hxa]
  simp

omit [MeasurableSingletonClass E] in
/-- Let `S` be a measurable set containing `a` and containing `x_j` exactly for `j = j₀`. Then
`μ(S) = 2` for `μ = δ_a + ∑_j δ_{x_j}`. -/
theorem dirac_add_sum_dirac_apply_eq_two {S : Set E} (hS : MeasurableSet S) (haS : a ∈ S)
    {j₀ : ℕ} (hxS : ∀ j, x j ∈ S ↔ j = j₀) :
    (Measure.dirac a + Measure.sum fun j => Measure.dirac (x j)) S = 2 := by
  have hsum : (fun j => Measure.dirac (x j) S) = fun j => if j = j₀ then 1 else 0 := by
    funext j
    rw [Measure.dirac_apply' _ hS]
    by_cases h : j = j₀ <;> simp [h, hxS]
  rw [add_apply, Measure.sum_apply _ hS, Measure.dirac_apply' _ hS, hsum, tsum_ite_eq]
  simp [haS, one_add_one_eq_two]

/-- **The average over `S` is one half.** Let `S` be a measurable set containing `a` and
containing `x_j` exactly for `j = j₀`, where no `x_j` equals `a`. Then the
`μ`-average of `|1_{a}|` over `S` is `μ({a}) / μ(S) = 1/2`. -/
theorem setLIntegral_indicator_singleton_div_eq_half (hxa : ∀ j, x j ≠ a) {S : Set E}
    (hS : MeasurableSet S) (haS : a ∈ S) {j₀ : ℕ} (hxS : ∀ j, x j ∈ S ↔ j = j₀) :
    (∫⁻ y in S, ENNReal.ofReal |({a} : Set E).indicator (fun _ => (1 : ℝ)) y|
        ∂(Measure.dirac a + Measure.sum fun j => Measure.dirac (x j))) /
      (Measure.dirac a + Measure.sum fun j => Measure.dirac (x j)) S = 2⁻¹ := by
  have hf : (fun y => ENNReal.ofReal |({a} : Set E).indicator (fun _ => (1 : ℝ)) y|) =
      ({a} : Set E).indicator fun _ => (1 : ℝ≥0∞) := by
    funext y
    by_cases h : y = a <;> simp [h]
  rw [hf, lintegral_indicator_const (measurableSet_singleton a),
    Measure.restrict_apply (measurableSet_singleton a),
    Set.inter_eq_left.2 (Set.singleton_subset_iff.2 haS), dirac_add_sum_dirac_singleton hxa,
    dirac_add_sum_dirac_apply_eq_two hS haS hxS]
  simp

/-- Every function is almost everywhere strongly measurable for `δ_a + ∑_j δ_{x_j}`: almost
everywhere with respect to a point mass, a function equals its value at the point. -/
theorem aestronglyMeasurable_dirac_add_sum_dirac {F : E → ℝ≥0∞} :
    AEStronglyMeasurable F (Measure.dirac a + Measure.sum fun j => Measure.dirac (x j)) := by
  have hdirac : ∀ b : E, AEStronglyMeasurable F (Measure.dirac b) := fun b =>
    ⟨fun _ => F b, stronglyMeasurable_const, ae_eq_dirac F⟩
  exact (hdirac a).add_measure
    (aestronglyMeasurable_sum_measure_iff.2 fun j => hdirac (x j))

/-- **Infinite norm.** If `F ≥ 0` satisfies `F(x_j) ≥ c` for every `j` with `c > 0`, then
`∫ F^p dμ ≥ ∑_j c^p = ∞` and hence `‖F‖_{L^p(μ)} = ∞` for `μ = δ_a + ∑_j δ_{x_j}` and
`0 < p`. -/
theorem eLpNorm_eq_top_of_le_atoms {F : E → ℝ≥0∞} {c : ℝ≥0∞} (hc : 0 < c)
    (hF : ∀ j, c ≤ F (x j)) {p : ℝ} (hp : 0 < p) :
    eLpNorm F (ENNReal.ofReal p)
      (Measure.dirac a + Measure.sum fun j => Measure.dirac (x j)) = ⊤ := by
  have hcp : c ^ p ≠ 0 := by
    rw [Ne, ENNReal.rpow_eq_zero_iff]
    rintro (⟨h, _⟩ | ⟨_, h⟩)
    · exact hc.ne' h
    · exact lt_asymm hp h
  have hint : ∫⁻ y, ‖F y‖ₑ ^ p
      ∂(Measure.dirac a + Measure.sum fun j => Measure.dirac (x j)) = ⊤ := by
    refine eq_top_iff.2 ?_
    calc (⊤ : ℝ≥0∞) = ∑' _ : ℕ, c ^ p := (ENNReal.tsum_const_eq_top_of_ne_zero hcp).symm
      _ ≤ ∑' j, ‖F (x j)‖ₑ ^ p :=
          tsum_le_tsum fun j => by
            rw [eNorm_eq_self]
            exact ENNReal.rpow_le_rpow (hF j) hp.le
      _ = ∫⁻ y, ‖F y‖ₑ ^ p ∂(Measure.sum fun j => Measure.dirac (x j)) := by
          rw [lintegral_sum_measure]
          simp [lintegral_dirac]
      _ ≤ _ := by
          rw [lintegral_add_measure]
          exact le_add_self
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp).ne'
    ENNReal.ofReal_ne_top aestronglyMeasurable_dirac_add_sum_dirac, ENNReal.toReal_ofReal hp.le,
    hint]
  exact ENNReal.top_rpow_of_pos (by positivity)

/-- **Infinite norm from averages.** Suppose that no `x_j` equals `a` and that the measurable sets
`S_j` contain `a` and, among the `x_k`, exactly `x_j`. If `F(x_j)` dominates the `μ`-average of
`|1_{a}|` over `S_j`, which is `1/2`, then `‖F‖_{L^p(μ)} = ∞` for `μ = δ_a + ∑_j δ_{x_j}` and
`0 < p`. -/
theorem eLpNorm_eq_top_of_setAverage_le (hxa : ∀ j, x j ≠ a) {S : ℕ → Set E}
    (hS : ∀ j, MeasurableSet (S j)) (haS : ∀ j, a ∈ S j) (hxS : ∀ j k, x k ∈ S j ↔ k = j)
    {F : E → ℝ≥0∞}
    (hF : ∀ j, (∫⁻ y in S j, ENNReal.ofReal |({a} : Set E).indicator (fun _ => (1 : ℝ)) y|
        ∂(Measure.dirac a + Measure.sum fun j => Measure.dirac (x j))) /
      (Measure.dirac a + Measure.sum fun j => Measure.dirac (x j)) (S j) ≤ F (x j))
    {p : ℝ} (hp : 0 < p) :
    eLpNorm F (ENNReal.ofReal p)
      (Measure.dirac a + Measure.sum fun j => Measure.dirac (x j)) = ⊤ :=
  eLpNorm_eq_top_of_le_atoms (c := 2⁻¹) (by simp)
    (fun j => (setLIntegral_indicator_singleton_div_eq_half hxa (hS j) (haS j)
      (hxS j)).symm.le.trans (hF j)) hp

end Atoms

/-! ## The atoms of the example -/

/-- A sequence in `ℝ^ι` whose `i`-th coordinate tends to `±∞` in absolute value leaves every
compact set. -/
theorem tendsto_cocompact_of_tendsto_abs_apply {ι : Type*} [Fintype ι] {x : ℕ → ι → ℝ}
    (i : ι) (h : Tendsto (fun j => |x j i|) atTop atTop) :
    Tendsto x atTop (cocompact (ι → ℝ)) := by
  refine tendsto_cocompact_of_tendsto_dist_comp_atTop 0 (tendsto_atTop_mono (fun j => ?_) h)
  rw [dist_zero_right, ← Real.norm_eq_abs]
  exact norm_le_pi_norm (x j) i

/-- `(3/4) 2^j < 2^k` exactly when `j ≤ k`: the first side `(3/4) 2^j` of `x_j` fits in the
first side `2^k` of `R_k` exactly for `j ≤ k`. -/
theorem three_quarters_mul_two_pow_lt_two_pow_iff {j k : ℕ} :
    (3 / 4 : ℝ) * 2 ^ j < 2 ^ k ↔ j ≤ k := by
  have hj : (0 : ℝ) < 2 ^ j := by positivity
  constructor
  · intro h
    by_contra hkj
    have hle : (2 : ℝ) ^ (k + 1) ≤ 2 ^ j :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt (not_le.1 hkj))
    rw [pow_succ] at hle
    linarith
  · intro h
    calc (3 / 4 : ℝ) * 2 ^ j < 2 ^ j := by linarith
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) h

/-- `(3/4) 2^{-j} < 2^{-k}` exactly when `k ≤ j`: the second side `(3/4) 2^{-j}` of `x_j` fits
in the second side `2^{-k}` of `R_k` exactly for `k ≤ j`. -/
theorem three_quarters_mul_inv_two_pow_lt_inv_two_pow_iff {j k : ℕ} :
    (3 / 4 : ℝ) * ((2 : ℝ) ^ j)⁻¹ < ((2 : ℝ) ^ k)⁻¹ ↔ k ≤ j := by
  have hj : (0 : ℝ) < ((2 : ℝ) ^ j)⁻¹ := by positivity
  constructor
  · intro h
    by_contra hkj
    have hle : ((2 : ℝ) ^ k)⁻¹ ≤ ((2 : ℝ) ^ (j + 1))⁻¹ :=
      inv_anti₀ (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt (not_le.1 hkj)))
    rw [pow_succ, mul_inv] at hle
    linarith
  · intro h
    calc (3 / 4 : ℝ) * ((2 : ℝ) ^ j)⁻¹ < ((2 : ℝ) ^ j)⁻¹ := by linarith
      _ ≤ ((2 : ℝ) ^ k)⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) h)

/-- `(3/4) 2^a < 2^b` exactly when `a ≤ b`, for integer exponents `a, b`. This covers both
sides of the example at once: the side lengths are `2^{±j}`. -/
theorem three_quarters_mul_two_zpow_lt_two_zpow_iff {a b : ℤ} :
    (3 / 4 : ℝ) * 2 ^ a < 2 ^ b ↔ a ≤ b := by
  have ha : (0 : ℝ) < 2 ^ a := zpow_pos (by norm_num) a
  constructor
  · intro h
    by_contra hba
    have hle : (2 : ℝ) ^ (b + 1) ≤ 2 ^ a :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [zpow_add_one₀ (by norm_num)] at hle
    linarith
  · intro h
    calc (3 / 4 : ℝ) * 2 ^ a < 2 ^ a := by linarith
      _ ≤ 2 ^ b := zpow_le_zpow_right₀ (by norm_num) h

/-! ## Fefferman's example, reflected through the origin -/

section Example

open BoxIntegral Zygmund.RectangleGeometry Zygmund.Weighted Zygmund.Dyadic.Geometry

/-- The interval `(-2^{-n}, 0]` of the standard dyadic grid at generation `n`, of length
`2^{-n}`. -/
def leftInterval (n : ℤ) : Box (Fin 1) :=
  standardDyadicCube n fun _ => -1

theorem mem_leftInterval_iff (n : ℤ) (y : Fin 1 → ℝ) :
    y ∈ leftInterval n ↔ -(2 : ℝ) ^ (-n) < y 0 ∧ y 0 ≤ 0 := by
  have h : (leftInterval n).lower 0 = -(2 : ℝ) ^ (-n) ∧ (leftInterval n).upper 0 = 0 := by
    simp [leftInterval, standardDyadicCube, rootBox]
  rw [Box.mem_def, Fin.forall_fin_one, Set.mem_Ioc, h.1, h.2]

/-- The generations of the two sides of `R_j`: the sides have lengths `2^{j+1}` and
`2^{-(j+1)}`. -/
def exampleGeneration (j : ℕ) (i : Fin 2) : ℤ :=
  if i = 0 then -((j : ℤ) + 1) else (j : ℤ) + 1

theorem exampleGeneration_zero (j : ℕ) : exampleGeneration j 0 = -((j : ℤ) + 1) := by
  simp [exampleGeneration]

theorem exampleGeneration_one (j : ℕ) : exampleGeneration j 1 = (j : ℤ) + 1 := by
  simp [exampleGeneration]

/-- The rectangle `R_j = (-2^{j+1}, 0] × (-2^{-(j+1)}, 0]`, a product of standard dyadic
intervals. -/
def exampleRectangle (j : ℕ) : Rectangle fun _ : Fin 2 => 1 :=
  fun i => leftInterval (exampleGeneration j i)

/-- The atom `x_j = -(3/4) (2^{j+1}, 2^{-(j+1)})`. -/
def exampleAtom (j : ℕ) : Point fun _ : Fin 2 => 1 :=
  blockPoint fun i _ => -((3 / 4 : ℝ) * 2 ^ (-exampleGeneration j i))

/-- The origin of the plane. -/
def exampleOrigin : Point fun _ : Fin 2 => 1 :=
  blockPoint fun _ _ => 0

/-- Every `R_j` contains the origin. -/
theorem exampleOrigin_mem (j : ℕ) : exampleOrigin ∈ rectangle (exampleRectangle j) := by
  rw [exampleOrigin, blockPoint_mem_rectangle_iff]
  intro i
  exact (mem_leftInterval_iff _ _).2 ⟨neg_lt_zero.2 (zpow_pos (by norm_num) _), le_rfl⟩

/-- `x_k ∈ R_j` exactly when `k = j`: the first side gives `k ≤ j` and the second `j ≤ k`. -/
theorem exampleAtom_mem_iff (j k : ℕ) :
    exampleAtom k ∈ rectangle (exampleRectangle j) ↔ k = j := by
  have key : ∀ i, (fun _ : Fin 1 => -((3 / 4 : ℝ) * 2 ^ (-exampleGeneration k i))) ∈
      leftInterval (exampleGeneration j i) ↔ -exampleGeneration k i ≤ -exampleGeneration j i := by
    intro i
    have hpos : (0 : ℝ) < (3 / 4 : ℝ) * 2 ^ (-exampleGeneration k i) := by positivity
    rw [mem_leftInterval_iff]
    constructor
    · rintro ⟨h, -⟩
      exact three_quarters_mul_two_zpow_lt_two_zpow_iff.1 (neg_lt_neg_iff.1 h)
    · intro h
      exact ⟨neg_lt_neg_iff.2 (three_quarters_mul_two_zpow_lt_two_zpow_iff.2 h),
        neg_nonpos.2 hpos.le⟩
  rw [exampleAtom, blockPoint_mem_rectangle_iff, Fin.forall_fin_two]
  refine (and_congr (key 0) (key 1)).trans ?_
  constructor
  · rintro ⟨h0, h1⟩
    simp only [exampleGeneration_zero, exampleGeneration_one] at h0 h1
    omega
  · rintro rfl
    exact ⟨le_rfl, le_rfl⟩

theorem exampleAtom_ne_exampleOrigin (j : ℕ) : exampleAtom j ≠ exampleOrigin := by
  intro h
  have h1 := exampleOrigin_mem (j + 1)
  rw [← h, exampleAtom_mem_iff] at h1
  omega

/-- The first coordinate of `x_j` has absolute value `(3/4) 2^{j+1}`, so the atoms leave
every compact set. -/
theorem tendsto_exampleAtom_cocompact :
    Tendsto exampleAtom atTop (cocompact (Point fun _ : Fin 2 => 1)) := by
  refine tendsto_cocompact_of_tendsto_abs_apply
    (finSigmaFinEquiv (n := fun _ : Fin 2 => 1) ⟨0, 0⟩) ?_
  have h : ∀ k : ℕ, |exampleAtom k (finSigmaFinEquiv (n := fun _ : Fin 2 => 1) ⟨0, 0⟩)| =
      3 / 2 * 2 ^ k := by
    intro k
    simp only [exampleAtom, blockPoint_apply_finSigmaFinEquiv, exampleGeneration_zero, neg_neg]
    rw [zpow_add_one₀ two_ne_zero, zpow_natCast, abs_neg, abs_of_pos (by positivity)]
    ring
  simp only [h]
  exact Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

/-- **An unbounded maximal operator for a locally finite measure** (`LocallyFiniteAtomicMaximalCounterexample`,
an existential consequence of the example after the product-measure maximal estimate). The witness is
Fefferman’s example reflected through the origin: the rectangles
`R_j = (-2^j, 0] × (-2^{-j}, 0]`, the atoms `x_j = -(3/4)(2^j, 2^{-j})` for `j ≥ 1`, the measure
`μ = δ_0 + ∑_{j ≥ 1} δ_{x_j}` and `f = 1_{{0}}`. The reflection matches the `(lower, upper]`
sides of `rectangle`, so that each `R_j` is a product of standard dyadic intervals containing
the origin. Each `R_j` contains exactly the atoms `0` and `x_j`, so `⟨|f|⟩^μ_{R_j} = 1/2`, hence
`M_{G,μ} f(x_j) ≥ 1/2` for every `j` and `‖M_{G,μ} f‖_{L^p(μ)} = ∞`, while `‖f‖_{L^p(μ)} = 1`. -/
theorem locallyFiniteAtomicMaximalCounterexample : LocallyFiniteAtomicMaximalCounterexample := by
  have hxa : ∀ j, exampleAtom j ≠ exampleOrigin := exampleAtom_ne_exampleOrigin
  refine ⟨Measure.dirac exampleOrigin + Measure.sum fun j => Measure.dirac (exampleAtom j),
    isLocallyFiniteMeasure_dirac_add_sum_dirac tendsto_exampleAtom_cocompact,
    fun _ => standardDyadicGrid 1, Set.range exampleRectangle, ?_, ?_, exampleOrigin,
    fun p hp => ⟨eLpNorm_indicator_singleton_dirac_add_sum_dirac hxa hp, ?_⟩⟩
  · -- Each side of `R_j` is a standard dyadic interval.
    rintro _ ⟨j, rfl⟩
    simp only [gridRectangles, Set.mem_ofPred_eq]
    intro i
    refine ⟨-exampleGeneration j i, ?_⟩
    rw [← CubeGrid.cubesAtGeneration_neg, neg_neg, standardDyadicGrid_cubesAtGeneration]
    exact ⟨fun _ => -1, rfl⟩
  · -- `R_j ⊆ R_k` forces `x_j ∈ R_k`, hence `j = k`.
    rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hsub
    have hjk := (exampleAtom_mem_iff k j).1 (hsub ((exampleAtom_mem_iff j j).2 rfl))
    rw [hjk]
  · -- `M_{G,μ} f(x_j)` is at least the average over `R_j`, which is `1/2`.
    refine eLpNorm_eq_top_of_setAverage_le hxa (S := fun j => rectangle (exampleRectangle j))
      (fun j => measurableSet_rectangle _) exampleOrigin_mem
      (fun j k => exampleAtom_mem_iff j k) (fun j => ?_) hp
    unfold measureMaximal
    refine le_iSup₂_of_le (exampleRectangle j) ⟨j, rfl⟩ ?_
    refine le_iSup_of_le ((exampleAtom_mem_iff j j).2 rfl) ?_
    exact le_rfl

end Example

/-! ## The nonproduct example on half-open rectangles

The half-open family `R_j = [0, 2^j) × [0, 2^{-j})`, `x_j = (3/4)(2^j, 2^{-j})` is the reflection
of the example above: `reflectRect R_{j+1}` is the Lean `exampleRectangle j` and `-x_{j+1}` is
`exampleAtom j`. -/

section NonproductAtomicExample

open BoxIntegral Zygmund.RectangleGeometry Zygmund.Weighted Zygmund.Dyadic.Geometry

/-- The side lengths of the reflected example are those of the half-open family:
`2^{-g} = (2^{j+1}, 2^{-(j+1)})` for the generations `g` of `exampleGeneration j`. -/
theorem two_zpow_neg_exampleGeneration (j : ℕ) (i : Fin 2) :
    (2 : ℝ) ^ (-exampleGeneration j i) = nonproductExampleSide (j + 1) i := by
  have h : (2 : ℝ) ^ ((j : ℤ) + 1) = 2 ^ (j + 1) := by
    rw [zpow_add_one₀ two_ne_zero, zpow_natCast, pow_succ]
  fin_cases i
  · show (2 : ℝ) ^ (-exampleGeneration j 0) = nonproductExampleSide (j + 1) 0
    rw [exampleGeneration_zero, neg_neg, h]
    simp [nonproductExampleSide]
  · show (2 : ℝ) ^ (-exampleGeneration j 1) = nonproductExampleSide (j + 1) 1
    rw [exampleGeneration_one, zpow_neg, h]
    simp [nonproductExampleSide]

/-- The same identity in the form `2^{-g} = (2^g)⁻¹`. -/
theorem nonproductExampleSide_succ (j : ℕ) (i : Fin 2) :
    nonproductExampleSide (j + 1) i = ((2 : ℝ) ^ exampleGeneration j i)⁻¹ := by
  rw [← zpow_neg, two_zpow_neg_exampleGeneration]

theorem exampleOrigin_eq_zero : exampleOrigin = 0 :=
  rfl

/-- `-x_{j+1} = exampleAtom j`. -/
theorem neg_nonproductExampleAtom (j : ℕ) : -nonproductExampleAtom (j + 1) = exampleAtom j := by
  funext q
  simp only [nonproductExampleAtom, exampleAtom, blockPoint, Pi.neg_apply,
    two_zpow_neg_exampleGeneration]

/-- `reflectRect R_{j+1} = exampleRectangle j`. -/
theorem reflectRect_nonproductExampleRectangle (j : ℕ) :
    reflectRect (nonproductExampleRectangle (j + 1)) = exampleRectangle j := by
  funext i
  refine box_eq_of_lower_upper ?_ ?_ <;> funext a <;>
    simp [reflectRect, reflectBox, nonproductExampleRectangle, exampleRectangle, leftInterval,
      standardDyadicCube, rootBox, nonproductExampleSide_succ]

/-- Each side of `R_{j+1}` is a cube of the standard dyadic grid, with lower corner `0`. -/
theorem nonproductExampleRectangle_succ_apply (j : ℕ) (i : Fin 2) :
    nonproductExampleRectangle (j + 1) i = standardDyadicCube (exampleGeneration j i) 0 := by
  refine box_eq_of_lower_upper ?_ ?_ <;> funext a <;>
    simp [nonproductExampleRectangle, standardDyadicCube, rootBox, nonproductExampleSide_succ]

/-- `x ∈ R_{j+1}` exactly when `-x ∈ exampleRectangle j`. -/
theorem mem_rectangleIco_nonproductExampleRectangle_iff (j : ℕ) (x : Point fun _ : Fin 2 => 1) :
    x ∈ rectangleIco (nonproductExampleRectangle (j + 1)) ↔ -x ∈ rectangle (exampleRectangle j) := by
  rw [← reflectRect_nonproductExampleRectangle, mem_rectangle_reflectRect_iff, neg_neg]

/-- Every `R_j` contains the origin. -/
theorem zero_mem_rectangleIco_nonproductExampleRectangle (j : ℕ) :
    (0 : Point fun _ : Fin 2 => 1) ∈ rectangleIco (nonproductExampleRectangle (j + 1)) := by
  rw [mem_rectangleIco_nonproductExampleRectangle_iff, neg_zero, ← exampleOrigin_eq_zero]
  exact exampleOrigin_mem j

/-- `x_{k+1} ∈ R_{j+1}` exactly when `k = j`, by reflection of `exampleAtom_mem_iff`. -/
theorem nonproductExampleAtom_mem_iff (j k : ℕ) :
    nonproductExampleAtom (k + 1) ∈ rectangleIco (nonproductExampleRectangle (j + 1)) ↔ k = j := by
  rw [mem_rectangleIco_nonproductExampleRectangle_iff, neg_nonproductExampleAtom]
  exact exampleAtom_mem_iff j k

theorem nonproductExampleAtom_ne_zero (j : ℕ) : nonproductExampleAtom (j + 1) ≠ 0 := by
  intro h
  apply exampleAtom_ne_exampleOrigin j
  rw [← neg_nonproductExampleAtom, h, neg_zero, exampleOrigin_eq_zero]

/-- The atoms `x_{j+1} = -exampleAtom j` leave every compact set. -/
theorem tendsto_nonproductExampleAtom_cocompact :
    Tendsto (fun j : ℕ => nonproductExampleAtom (j + 1)) atTop
      (cocompact (Point fun _ : Fin 2 => 1)) := by
  have h : (fun j : ℕ => nonproductExampleAtom (j + 1)) = Neg.neg ∘ exampleAtom := by
    funext j
    rw [Function.comp_apply, ← neg_nonproductExampleAtom, neg_neg]
  have hneg : Tendsto (Neg.neg : Point (fun _ : Fin 2 => 1) → Point fun _ : Fin 2 => 1)
      (cocompact _) (cocompact _) :=
    Filter.tendsto_iff_comap.2 (Homeomorph.neg (Point fun _ : Fin 2 => 1)).comap_cocompact.ge
  rw [h]
  exact hneg.comp tendsto_exampleAtom_cocompact

/-- **The example after the product-measure maximal estimate, on half-open rectangles** (after Fefferman). The
geometry is the reflection of the example of `locallyFiniteAtomicMaximalCounterexample`; the averages and
norms follow from the facts about `δ_0 + ∑_j δ_{x_j}` above. The grids are the standard dyadic
grid in each coordinate, an `IcoGrid` by `icoGrid_standardDyadicGrid`. -/
theorem nonproductAtomicCounterexample : NonproductAtomicCounterexample := by
  have hxa : ∀ j : ℕ, nonproductExampleAtom (j + 1) ≠ 0 := nonproductExampleAtom_ne_zero
  refine ⟨isLocallyFiniteMeasure_dirac_add_sum_dirac tendsto_nonproductExampleAtom_cocompact,
    ⟨fun _ => standardDyadicGrid 1, fun _ => icoGrid_standardDyadicGrid 1, ?_⟩, ?_, ?_,
    fun p hp => ⟨eLpNorm_indicator_singleton_dirac_add_sum_dirac hxa hp, ?_, ?_⟩⟩
  · -- Each side of `R_{j+1}` is a standard dyadic interval.
    rintro _ ⟨j, hj, rfl⟩ i
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
    refine ⟨-exampleGeneration j i, ?_⟩
    rw [← CubeGrid.cubesAtGeneration_neg, neg_neg, standardDyadicGrid_cubesAtGeneration,
      nonproductExampleRectangle_succ_apply]
    exact ⟨0, rfl⟩
  · -- `R_{j+1} ⊆ R_{k+1}` forces `x_{j+1} ∈ R_{k+1}`, hence `j = k`.
    rintro _ ⟨j, hj, rfl⟩ _ ⟨k, hk, rfl⟩ hsub
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [(nonproductExampleAtom_mem_iff k j).1 (hsub ((nonproductExampleAtom_mem_iff j j).2 rfl))]
  · intro j hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
    refine ⟨zero_mem_rectangleIco_nonproductExampleRectangle j, fun k hk => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact (nonproductExampleAtom_mem_iff j k).trans (add_left_inj 1).symm
  · -- The average over `R_{j+1}` is `1/2`.
    intro j hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
    exact setLIntegral_indicator_singleton_div_eq_half hxa (measurableSet_rectangleIco _)
      (zero_mem_rectangleIco_nonproductExampleRectangle j) fun k => nonproductExampleAtom_mem_iff j k
  · -- `M_{G,μ} f(x_{j+1})` is at least the average over `R_{j+1}`, which is `1/2`.
    refine eLpNorm_eq_top_of_setAverage_le hxa
      (S := fun j => rectangleIco (nonproductExampleRectangle (j + 1)))
      (fun j => measurableSet_rectangleIco _) zero_mem_rectangleIco_nonproductExampleRectangle
      (fun j k => nonproductExampleAtom_mem_iff j k) (fun j => ?_) hp
    unfold measureMaximalIco
    refine le_iSup₂_of_le (nonproductExampleRectangle (j + 1)) ⟨j + 1, Nat.le_add_left 1 j, rfl⟩ ?_
    exact le_iSup_of_le ((nonproductExampleAtom_mem_iff j j).2 rfl) le_rfl

/-- **`LocallyFiniteAtomicMaximalCounterexample` from the half-open example.** Reflecting the measure, the grids
and the family of `NonproductAtomicCounterexample` through the origin gives the
`(lower, upper]` statement: `1_{{0}}` is unchanged by the reflection, and its norm and the norm
of its maximal function are carried over by the reflection identities. -/
theorem locallyFiniteAtomicMaximalCounterexample_of_halfOpen (h : NonproductAtomicCounterexample) :
    LocallyFiniteAtomicMaximalCounterexample := by
  obtain ⟨hloc, ⟨grids, hIco, hgrid⟩, hinc, -, hnorm⟩ := h
  have hind : (({0} : Set (Point fun _ : Fin 2 => 1)).indicator fun _ => (1 : ℝ)) ∘ Neg.neg =
      ({0} : Set (Point fun _ : Fin 2 => 1)).indicator fun _ => (1 : ℝ) := by
    funext x
    simp only [Function.comp_apply, Set.indicator_apply, Set.mem_singleton_iff, neg_eq_zero]
  refine ⟨nonproductExampleMeasure.map Neg.neg, isLocallyFiniteMeasure_map_neg _,
    fun i => reflectGrid (grids i) (hIco i), reflectRect '' nonproductExampleFamily,
    reflectRect_image_subset_gridRectangles hIco hgrid, incomparable_reflectRect_image hinc, 0,
    fun p hp => ?_⟩
  obtain ⟨h1, -, h3⟩ := hnorm p hp
  constructor
  · rw [← hind, eLpNorm_comp_neg_map_neg]
    exact h1
  · rw [← hind, measureMaximal_map_neg_comp_neg, eLpNorm_comp_neg_map_neg]
    exact h3

end NonproductAtomicExample

end

end Zygmund.DyadicFamilies.HalfOpen.Measures

namespace Zygmund.Examples

noncomputable section

open Zygmund.Specification Set BoxIntegral
open scoped BigOperators Classical

/-- The point at three quarters of each side of R_(j+1). -/
def atomicTestPoint (j : ℕ) : Point (fun _ : Fin 2 => 1) :=
  fun k => if ((finSigmaFinEquiv (n := fun _ : Fin 2 => 1)).symm k).1 = 0 then
    3 / 4 * (2 : ℝ) ^ (j + 1) else 3 / 4 * ((2 : ℝ) ^ (j + 1))⁻¹

/-- Fefferman's atomic measure from maximal estimates and sparse overlap, with the origin counted once. -/
def atomicTestMeasure : Measure (Point (fun _ : Fin 2 => 1)) :=
  Measure.dirac 0 + Measure.sum fun j => Measure.dirac (atomicTestPoint j)

/-- The rectangle with both left endpoints zero and sides 2^(j+1) and its reciprocal. -/
def atomicTestRectangle (j : ℕ) : Rectangle (fun _ : Fin 2 => 1) :=
  fun i => { lower := fun _ => 0
             upper := fun _ => if i = 0 then (2 : ℝ) ^ (j+1) else ((2 : ℝ) ^ (j+1))⁻¹
             lower_lt_upper := fun _ => by split <;> positivity }

/-- A locally finite measure and an incomparable family of half-open dyadic rectangles
whose maximal operator is unbounded at every finite positive exponent. -/
def AtomicMaximalCounterexample : Prop :=
  let μ := atomicTestMeasure
  let G := range atomicTestRectangle
  let f := ({0} : Set (Point (fun _ : Fin 2 => 1))).indicator fun _ => (1 : ℝ)
  IsLocallyFiniteMeasure μ ∧
    (∃ D : Fin 2 → HalfOpenGrid 1, G ⊆ halfOpenGridRectangles D) ∧
    Incomparable G ∧
    (∀ j, setAverage μ (rectangleIco (atomicTestRectangle j)) (fun x => ENNReal.ofReal (f x)) =
      (2 : ℝ≥0∞)⁻¹) ∧ ∀ p : ℝ, 0 < p →
      eLpNorm f (ENNReal.ofReal p) μ = 1 ∧
        eLpNorm (setAverageMaximal μ rectangleIco G f) (ENNReal.ofReal p) μ = ⊤

/-- Each test rectangle contains the origin and one other atom of the measure. -/
theorem atomicMaximalCounterexample : AtomicMaximalCounterexample := by
  let atom := Zygmund.DyadicFamilies.HalfOpen.Measures.nonproductExampleAtom
  let rect := Zygmund.DyadicFamilies.HalfOpen.Measures.nonproductExampleRectangle
  have hAtom (j : ℕ) : atomicTestPoint j = atom (j + 1) := by
    funext q
    change (if ((finSigmaFinEquiv (n := fun _ : Fin 2 => 1)).symm q).1 = 0 then _ else _) =
      3 / 4 * Zygmund.DyadicFamilies.HalfOpen.Measures.nonproductExampleSide (j + 1)
        ((finSigmaFinEquiv (n := fun _ : Fin 2 => 1)).symm q).1
    unfold Zygmund.DyadicFamilies.HalfOpen.Measures.nonproductExampleSide
    split <;> rfl
  have hR (j : ℕ) : atomicTestRectangle j = rect (j + 1) := by
    funext i
    exact Zygmund.DyadicFamilies.HalfOpen.Measures.box_eq_of_lower_upper rfl rfl
  have hμ : atomicTestMeasure = Zygmund.DyadicFamilies.HalfOpen.Measures.nonproductExampleMeasure := by
    unfold atomicTestMeasure Zygmund.DyadicFamilies.HalfOpen.Measures.nonproductExampleMeasure
    simp_rw [hAtom]
    rfl
  have hG : Set.range atomicTestRectangle =
      Zygmund.DyadicFamilies.HalfOpen.Measures.nonproductExampleFamily := by
    ext R
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨j + 1, by omega, hR j⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j - 1, (hR _).trans (congrArg rect (by omega))⟩
  have h := Zygmund.DyadicFamilies.HalfOpen.Measures.nonproductAtomicCounterexample
  dsimp only [AtomicMaximalCounterexample]
  rw [hμ, hG]
  have hgrid : ∃ D : Fin 2 → HalfOpenGrid 1,
      Zygmund.DyadicFamilies.HalfOpen.Measures.nonproductExampleFamily ⊆ halfOpenGridRectangles D := by
    obtain ⟨grids, hIco, hsub⟩ := h.2.1
    let D (i : Fin 2) : HalfOpenGrid 1 :=
      ⟨(grids i).cubes, (grids i).side_length,
        (hIco i).1, (hIco i).2.1, (hIco i).2.2⟩
    exact ⟨D, hsub⟩
  refine ⟨h.1, hgrid, h.2.2.1, ?_, fun p hp => ⟨(h.2.2.2.2 p hp).1, ?_⟩⟩
  · intro j
    rw [hR]
    have hnonneg (x : Point (fun _ : Fin 2 => 1)) :
        0 ≤ ({0} : Set (Point (fun _ : Fin 2 => 1))).indicator (fun _ => (1 : ℝ)) x :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) x
    have heq (x : Point (fun _ : Fin 2 => 1)) :
        |({0} : Set (Point (fun _ : Fin 2 => 1))).indicator (fun _ => (1 : ℝ)) x| =
          ({0} : Set (Point (fun _ : Fin 2 => 1))).indicator (fun _ => (1 : ℝ)) x :=
      abs_of_nonneg (hnonneg x)
    change Zygmund.DyadicFamilies.HalfOpen.Measures.measureAverageIco _ (rect (j + 1)) _ = _
    simpa only [heq] using (h.2.2.2.2 2 two_pos).2.1 (j + 1) (by omega)
  · exact (h.2.2.2.2 p hp).2.2

end

end Zygmund.Examples
