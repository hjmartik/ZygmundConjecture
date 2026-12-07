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
public import Zygmund.Measures.Constants
public import Zygmund.DyadicGeometry.StandardGrid
public import Mathlib.MeasureTheory.Group.MeasurableEquiv
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Zygmund.Measures.RationalMass
public import Zygmund.DyadicFamilies.EstimateImplications

/-! # Reflection of dyadic rectangles and product measures

Reflection through the origin exchanges the two half-open conventions and preserves
the corresponding averages and maximal estimates for the reflected measure.
-/

open MeasureTheory Filter
open scoped ENNReal Pointwise

@[expose] public section

namespace Zygmund.DyadicFamilies.HalfOpen.Measures

noncomputable section

variable {E : Type*} [MeasurableSpace E]

/-! ## Rectangles and block points -/

section Rectangles

open BoxIntegral Zygmund.RectangleGeometry

variable {m : ℕ} {d : Fin m → ℕ}

/-- The scalar coordinate of `(x^1, …, x^m)` with block index `i` and position `j` is
`x^i_j`. -/
theorem blockPoint_apply_finSigmaFinEquiv (y : ∀ i, Fin (d i) → ℝ) (i : Fin m)
    (j : Fin (d i)) : blockPoint y (finSigmaFinEquiv (n := d) ⟨i, j⟩) = y i j := by
  simp only [blockPoint]
  rw [Equiv.symm_apply_apply]

/-- `(x^1, …, x^m)` lies in the rectangle `R = R^1 × ⋯ × R^m` exactly when each block `x^i`
lies in the factor `R^i`. -/
theorem blockPoint_mem_rectangle_iff (R : Rectangle d) (y : ∀ i, Fin (d i) → ℝ) :
    blockPoint y ∈ rectangle R ↔ ∀ i, y i ∈ R i := by
  simp only [rectangle, Set.mem_ofPred_eq, blockPoint_apply_finSigmaFinEquiv, Box.mem_def,
    Set.mem_Ioc]

end Rectangles

/-! ## Reflection of boxes, rectangles and grids

For a box `Q` with corners `lower, upper`, `reflectBox Q` has corners `-upper, -lower`. Its
`(lower, upper]` set is the reflection of the `[lower, upper)` set of `Q`:
`reflectBox Q = -cubeIco Q`, and likewise `rectangle (reflectRect R) = -rectangleIco R`. -/

section ReflectionGeometry

open BoxIntegral Zygmund.RectangleGeometry Zygmund.Dyadic.Geometry

/-- Two boxes with the same corners are equal. -/
theorem box_eq_of_lower_upper {ι : Type*} {Q R : Box ι} (hl : Q.lower = R.lower)
    (hu : Q.upper = R.upper) : Q = R := by
  cases Q
  cases R
  cases hl
  cases hu
  rfl

/-- The box with corners `-upper` and `-lower`. -/
def reflectBox {n : ℕ} (Q : Box (Fin n)) : Box (Fin n) :=
  ⟨-Q.upper, -Q.lower, fun j => neg_lt_neg (Q.lower_lt_upper j)⟩

/-- `x` lies in the `(lower, upper]` box `reflectBox Q` exactly when `-x` lies in the
`[lower, upper)` cube of `Q`. -/
theorem mem_reflectBox_iff {n : ℕ} (Q : Box (Fin n)) (x : Fin n → ℝ) :
    x ∈ reflectBox Q ↔ -x ∈ cubeIco Q := by
  simp only [Box.mem_def, reflectBox, cubeIco, Set.mem_ofPred_eq, Set.mem_Ioc, Pi.neg_apply]
  refine forall_congr' fun j => ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem coe_reflectBox {n : ℕ} (Q : Box (Fin n)) :
    (reflectBox Q : Set (Fin n → ℝ)) = -cubeIco Q := by
  ext x
  rw [Box.mem_coe, mem_reflectBox_iff, Set.mem_neg]

/-- The rectangle whose factors are the reflected boxes `reflectBox (R i)`. -/
def reflectRect {m : ℕ} {d : Fin m → ℕ} (R : Rectangle d) : Rectangle d :=
  fun i => reflectBox (R i)

variable {m : ℕ} {d : Fin m → ℕ}

/-- `x ∈ rectangle (reflectRect R)` exactly when `-x ∈ rectangleIco R`: in each scalar
coordinate, `-upper < x ≤ -lower` means `lower ≤ -x < upper`. -/
theorem mem_rectangle_reflectRect_iff (R : Rectangle d) (x : Point d) :
    x ∈ rectangle (reflectRect R) ↔ -x ∈ rectangleIco R := by
  simp only [rectangle, rectangleIco, reflectRect, reflectBox, Set.mem_ofPred_eq, Pi.neg_apply]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- `rectangleIco R` is the preimage of `rectangle (reflectRect R)` under `x ↦ -x`. -/
theorem rectangleIco_eq_preimage_neg (R : Rectangle d) :
    rectangleIco R = Neg.neg ⁻¹' rectangle (reflectRect R) := by
  ext x
  rw [Set.mem_preimage, mem_rectangle_reflectRect_iff, neg_neg]

/-- `[lower, upper)` rectangles are Borel sets. -/
theorem measurableSet_rectangleIco (R : Rectangle d) : MeasurableSet (rectangleIco R) := by
  rw [rectangleIco_eq_preimage_neg]
  exact (measurableSet_rectangle _).preimage measurable_neg

/-- The reflected cubes of an `IcoGrid` form a dyadic cube grid of `(lower, upper]` cubes:
`x ↦ -x` carries the `[lower, upper)` partitions and nesting of `D` to `(lower, upper]` ones. -/
def reflectGrid {n : ℕ} (D : CubeGrid n) (hD : IcoGrid D) : CubeGrid n where
  cubes k := reflectBox '' D.cubes k
  side_length := by
    rintro k _ ⟨Q, hQ, rfl⟩ j
    have h := D.side_length k Q hQ j
    simp only [reflectBox, Pi.neg_apply]
    linarith
  pairwise_disjoint := by
    intro k
    rintro _ ⟨Q, hQ, rfl⟩ _ ⟨R, hR, rfl⟩ hne
    have hQR : Q ≠ R := fun h => hne (h ▸ rfl)
    have h := hD.1 k hQ hR hQR
    rw [coe_reflectBox, coe_reflectBox]
    exact Set.disjoint_left.2 fun x hxQ hxR => Set.disjoint_left.1 h hxQ hxR
  covers := by
    intro k x
    obtain ⟨Q, hQ, hx⟩ := hD.2.1 k (-x)
    exact ⟨reflectBox Q, ⟨Q, hQ, rfl⟩, (mem_reflectBox_iff Q x).2 hx⟩
  nested := by
    rintro k l _ _ ⟨Q, hQ, rfl⟩ ⟨R, hR, rfl⟩
    rw [coe_reflectBox, coe_reflectBox]
    rcases hD.2.2 k l Q R hQ hR with h | h | h
    · exact Or.inl (Set.disjoint_left.2 fun x hxQ hxR => Set.disjoint_left.1 h hxQ hxR)
    · exact Or.inr (Or.inl (Set.neg_subset_neg.2 h))
    · exact Or.inr (Or.inr (Set.neg_subset_neg.2 h))

theorem reflectGrid_cubes {n : ℕ} (D : CubeGrid n) (hD : IcoGrid D) (k : ℤ) :
    (reflectGrid D hD).cubes k = reflectBox '' D.cubes k :=
  rfl

/-- Reflecting the members of a family of products of `IcoGrid` cubes gives a family of
products of cubes of the reflected grids. -/
theorem reflectRect_image_subset_gridRectangles {grids : ∀ i, CubeGrid (d i)}
    (hIco : ∀ i, IcoGrid (grids i)) {G : Set (Rectangle d)} (hG : G ⊆ gridRectangles grids) :
    reflectRect '' G ⊆ gridRectangles fun i => reflectGrid (grids i) (hIco i) := by
  rintro _ ⟨R, hR, rfl⟩ i
  obtain ⟨k, hk⟩ := hG hR i
  exact ⟨k, R i, hk, rfl⟩

/-- Weak incomparability of `[lower, upper)` cubes passes to the reflected family, since
`x ↦ -x` preserves strict inclusion. -/
theorem weaklyIncomparable_reflectRect_image {G : Set (Rectangle d)}
    (hG : WeaklyIncomparableIco G) : WeaklyIncomparable (reflectRect '' G) := by
  rintro _ ⟨R, hR, rfl⟩ _ ⟨S, hS, rfl⟩ h
  refine hG R hR S hS fun i => ?_
  have hi := h i
  simp only [reflectRect, coe_reflectBox] at hi
  rw [ssubset_iff_subset_not_subset] at hi ⊢
  exact ⟨Set.neg_subset_neg.1 hi.1, fun h' => hi.2 (Set.neg_subset_neg.2 h')⟩

/-- Incomparability of `[lower, upper)` rectangles passes to the reflected family. -/
theorem incomparable_reflectRect_image {G : Set (Rectangle d)} (hG : IncomparableIco G) :
    Incomparable (reflectRect '' G) := by
  rintro _ ⟨R, hR, rfl⟩ _ ⟨S, hS, rfl⟩ h
  rw [hG R hR S hS fun x hx => ?_]
  have hx' : -x ∈ rectangle (reflectRect R) := by
    rw [mem_rectangle_reflectRect_iff, neg_neg]
    exact hx
  simpa only [mem_rectangle_reflectRect_iff, neg_neg] using h hx'

/-! ### `[lower, upper)` cubes of the standard dyadic grid

For boxes, inclusion and disjointness of the `(lower, upper]` sets are conditions on the
corners, so they hold equally for the `[lower, upper)` sets. -/

/-- Inclusion of `(lower, upper]` boxes gives inclusion of their `[lower, upper)` cubes. -/
theorem cubeIco_subset_of_coe_subset {n : ℕ} {Q R : Box (Fin n)}
    (h : (Q : Set (Fin n → ℝ)) ⊆ R) : cubeIco Q ⊆ cubeIco R := by
  have h' := Box.le_iff_bounds.1 (Box.coe_subset_coe.1 h)
  intro x hx
  simp only [cubeIco, Set.mem_ofPred_eq] at hx ⊢
  exact fun j => ⟨(h'.1 j).trans (hx j).1, (hx j).2.trans_le (h'.2 j)⟩

/-- Disjoint `(lower, upper]` boxes have disjoint `[lower, upper)` cubes: a common point `x` of
the cubes gives the common point `(x + min(upper_Q, upper_R)) / 2` of the boxes. -/
theorem disjoint_cubeIco_of_disjoint {n : ℕ} {Q R : Box (Fin n)}
    (h : Disjoint (Q : Set (Fin n → ℝ)) R) : Disjoint (cubeIco Q) (cubeIco R) := by
  refine Set.disjoint_left.2 fun x hxQ hxR => ?_
  simp only [cubeIco, Set.mem_ofPred_eq] at hxQ hxR
  have hm : ∀ j, x j < min (Q.upper j) (R.upper j) := fun j => lt_min (hxQ j).2 (hxR j).2
  have hyQ : (fun j => (x j + min (Q.upper j) (R.upper j)) / 2) ∈ (Q : Set (Fin n → ℝ)) := by
    rw [Box.mem_coe, Box.mem_def]
    intro j
    have h1 := hm j
    have h2 := min_le_left (Q.upper j) (R.upper j)
    have h3 := (hxQ j).1
    constructor <;> linarith
  have hyR : (fun j => (x j + min (Q.upper j) (R.upper j)) / 2) ∈ (R : Set (Fin n → ℝ)) := by
    rw [Box.mem_coe, Box.mem_def]
    intro j
    have h1 := hm j
    have h2 := min_le_right (Q.upper j) (R.upper j)
    have h3 := (hxR j).1
    constructor <;> linarith
  exact Set.disjoint_left.1 h hyQ hyR

/-- **The standard dyadic grid is an `IcoGrid`**: its `[lower, upper)` cubes also partition
`ℝ^n` at each scale (the owning index is `⌊x / 2^k⌋`) and nest. -/
theorem icoGrid_standardDyadicGrid (n : ℕ) : IcoGrid (standardDyadicGrid n) := by
  refine ⟨fun k => ?_, fun k x => ?_, fun k l Q R hQ hR => ?_⟩
  · intro Q hQ R hR hne
    exact disjoint_cubeIco_of_disjoint ((standardDyadicGrid n).pairwise_disjoint k hQ hR hne)
  · refine ⟨standardDyadicCube (-k) fun j => ⌊x j / (2 : ℝ) ^ k⌋, ?_, ?_⟩
    · rw [← CubeGrid.cubesAtGeneration_neg, standardDyadicGrid_cubesAtGeneration]
      exact ⟨_, rfl⟩
    · have hs : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
      simp only [cubeIco, Set.mem_ofPred_eq, standardDyadicCube, rootBox, neg_neg]
      intro j
      have h1 := Int.floor_le (x j / (2 : ℝ) ^ k)
      have h2 := Int.lt_floor_add_one (x j / (2 : ℝ) ^ k)
      rw [le_div_iff₀ hs] at h1
      rw [div_lt_iff₀ hs] at h2
      constructor <;> nlinarith
  · rcases (standardDyadicGrid n).nested k l Q R hQ hR with h | h | h
    · exact Or.inl (disjoint_cubeIco_of_disjoint h)
    · exact Or.inr (Or.inl (cubeIco_subset_of_coe_subset h))
    · exact Or.inr (Or.inr (cubeIco_subset_of_coe_subset h))

end ReflectionGeometry

/-! ## Reflection of measures, averages, maximal functions and norms

Write `ν.map Neg.neg` for the image of a measure `ν` under `x ↦ -x`, so that
`(ν.map Neg.neg)(A) = ν(-A)`. Since `x ↦ -x` is a measurable bijection, integrals, `L^p` norms
and membership in `L^p` transform without measurability assumptions on the integrands. -/

section ReflectionMeasures

open BoxIntegral Zygmund.RectangleGeometry Zygmund.Weighted

/-- The reflection `x ↦ -x` is a measurable embedding of `ℝ^n` (indeed a measurable
bijection, equal to its inverse). -/
theorem measurableEmbedding_neg {n : ℕ} :
    MeasurableEmbedding (Neg.neg : (Fin n → ℝ) → (Fin n → ℝ)) :=
  (MeasurableEquiv.neg (Fin n → ℝ)).measurableEmbedding

/-- The reflection of a locally finite measure is locally finite: a neighbourhood `s` of `-x`
of finite measure gives the neighbourhood `-s` of `x`, of the same reflected measure. -/
theorem isLocallyFiniteMeasure_map_neg {n : ℕ} (ν : Measure (Fin n → ℝ))
    [IsLocallyFiniteMeasure ν] : IsLocallyFiniteMeasure (ν.map Neg.neg) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨s, hs, hνs⟩ := ν.finiteAt_nhds (-x)
  refine ⟨Neg.neg ⁻¹' s, continuous_neg.continuousAt.preimage_mem_nhds hs, ?_⟩
  rw [measurableEmbedding_neg.map_apply, Set.preimage_preimage]
  simpa only [neg_neg, Set.preimage_id'] using hνs

/-- `L^p` norms are invariant under reflecting both the function and the measure:
`‖F(-·)‖_{L^p(ν ∘ (-·)⁻¹)} = ‖F‖_{L^p(ν)}`. -/
theorem eLpNorm_comp_neg_map_neg {n : ℕ} {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    (ν : Measure (Fin n → ℝ)) (F : (Fin n → ℝ) → ε) (p : ℝ≥0∞) :
    eLpNorm (F ∘ Neg.neg) p (ν.map Neg.neg) = eLpNorm F p ν := by
  have h : (F ∘ Neg.neg) ∘ Neg.neg = F := funext fun x => by simp
  rw [measurableEmbedding_neg.eLpNorm_map_measure, h]

/-- Membership in `L^p` is invariant under reflecting both the function and the measure. -/
theorem memLp_comp_neg_map_neg_iff {n : ℕ} {ε : Type*} [TopologicalSpace ε]
    [ContinuousENorm ε] (ν : Measure (Fin n → ℝ)) (F : (Fin n → ℝ) → ε) (p : ℝ≥0∞) :
    MemLp (F ∘ Neg.neg) p (ν.map Neg.neg) ↔ MemLp F p ν := by
  have h : (F ∘ Neg.neg) ∘ Neg.neg = F := funext fun x => by simp
  rw [measurableEmbedding_neg.memLp_map_measure_iff, h]

variable {m : ℕ} {d : Fin m → ℕ}

/-- **Reflection of a product measure.** `blockPoint` commutes with `x ↦ -x`, so the product of
the reflected factors is the reflection of the product:
`(μ^1 ∘ (-·)⁻¹) × ⋯ × (μ^m ∘ (-·)⁻¹) = (μ^1 × ⋯ × μ^m) ∘ (-·)⁻¹`. -/
theorem productMeasure_map_neg (μ : ∀ i, Measure (Fin (d i) → ℝ)) [∀ i, SigmaFinite (μ i)]
    [∀ i, SigmaFinite ((μ i).map Neg.neg)] :
    productMeasure (fun i => (μ i).map Neg.neg) = (productMeasure μ).map Neg.neg := by
  have hb : Measurable (blockPoint (d := d)) := by
    refine Measurable.of_eval fun j => ?_
    show Measurable fun x : (∀ i, Fin (d i) → ℝ) =>
      x (finSigmaFinEquiv.symm j).1 (finSigmaFinEquiv.symm j).2
    exact (measurable_pi_apply (finSigmaFinEquiv.symm j).2).comp
      (measurable_pi_apply (finSigmaFinEquiv.symm j).1)
  have hn : Measurable fun (x : ∀ i, Fin (d i) → ℝ) (i : Fin m) => -x i :=
    Measurable.of_eval fun i => (measurable_pi_apply i).neg
  unfold productMeasure
  rw [← Measure.pi_map_pi (f := fun _ => Neg.neg) (fun i => measurable_neg.aemeasurable),
    Measure.map_map hb hn, Measure.map_map measurable_neg hb]
  rfl

/-- **Reflection of averages.** The `μ`-average over the `[lower, upper)` rectangle of `R` is the
average of the reflected function over the `(lower, upper]` rectangle `reflectRect R` for the
reflected measure. -/
theorem measureAverageIco_eq_measureAverage_map_neg (ν : Measure (Point d)) (R : Rectangle d)
    (F : Point d → ℝ≥0∞) :
    measureAverageIco ν R F = measureAverage (ν.map Neg.neg) (reflectRect R) (F ∘ Neg.neg) := by
  have hpre : Neg.neg ⁻¹' rectangle (reflectRect R) = rectangleIco R :=
    (rectangleIco_eq_preimage_neg R).symm
  unfold measureAverageIco measureAverage
  rw [measurableEmbedding_neg.map_apply, measurableEmbedding_neg.restrict_map,
    measurableEmbedding_neg.lintegral_map, hpre]
  simp only [Function.comp_apply, neg_neg]

/-- **Reflection of maximal functions.** `M_{G,ν} f(x)` over the `[lower, upper)` rectangles of
`G` equals the maximal function of `f(-·)` over the reflected `(lower, upper]` family for the
reflected measure, evaluated at `-x`. -/
theorem measureMaximalIco_eq_measureMaximal_map_neg (ν : Measure (Point d))
    (G : Set (Rectangle d)) (f : Point d → ℝ) (x : Point d) :
    measureMaximalIco ν G f x =
      measureMaximal (ν.map Neg.neg) (reflectRect '' G) (f ∘ Neg.neg) (-x) := by
  unfold measureMaximalIco measureMaximal
  rw [iSup_image]
  refine iSup_congr fun R => iSup_congr fun _ => ?_
  refine iSup_congr_Prop (by rw [mem_rectangle_reflectRect_iff, neg_neg]) fun _ => ?_
  exact measureAverageIco_eq_measureAverage_map_neg ν R _

/-- The maximal function of a reflected function over the reflected family, for the reflected
measure, is the reflection of the `[lower, upper)` maximal function. -/
theorem measureMaximal_map_neg_comp_neg (ν : Measure (Point d)) (G : Set (Rectangle d))
    (f : Point d → ℝ) :
    measureMaximal (ν.map Neg.neg) (reflectRect '' G) (f ∘ Neg.neg) =
      measureMaximalIco ν G f ∘ Neg.neg := by
  funext y
  rw [Function.comp_apply, measureMaximalIco_eq_measureMaximal_map_neg, neg_neg]

end ReflectionMeasures

/-! ## The left-closed corollary from the `(lower, upper]` corollary -/

section LeftClosed

open Zygmund.RectangleGeometry Zygmund.Weighted

/-- **Product measures, left-closed cubes, from the `(lower, upper]` form.** Reflecting the
factor measures, the grids, the family and the function through the origin turns an instance
of `ProductMeasureMaximalIco` into an instance of `ProductMeasureMaximal` with the same norms
on both sides. -/
theorem productMeasureMaximalIco_of_productMeasureMaximal (h : ProductMeasureMaximal) :
    ProductMeasureMaximalIco := by
  intro m hm C hC d hd μ _ grids hIco G hG hW p hp f hf
  have : ∀ i, IsLocallyFiniteMeasure ((μ i).map Neg.neg) :=
    fun i => isLocallyFiniteMeasure_map_neg (μ i)
  have hprod := productMeasure_map_neg μ
  have hf' : MemLp (f ∘ Neg.neg) (ENNReal.ofReal p)
      (productMeasure fun i => (μ i).map Neg.neg) := by
    rw [hprod, memLp_comp_neg_map_neg_iff]
    exact hf
  have key := h m hm C hC d hd (fun i => (μ i).map Neg.neg)
    (fun i => reflectGrid (grids i) (hIco i)) (reflectRect '' G)
    (reflectRect_image_subset_gridRectangles hIco hG) (weaklyIncomparable_reflectRect_image hW)
    p hp (f ∘ Neg.neg) hf'
  rw [hprod, measureMaximal_map_neg_comp_neg, eLpNorm_comp_neg_map_neg,
    eLpNorm_comp_neg_map_neg] at key
  exact key

end LeftClosed

/-- **Product measures, left-closed cubes**: the reflection of `productMeasureMaximal`, for
`(lower, upper]` grids whose `[lower, upper)` cubes also partition and nest (`IcoGrid`). Every
grid of `[lower, upper)` cubes is of this kind; see `productMeasureMaximal_halfOpenGrid`. -/
theorem productMeasureMaximalIco : ProductMeasureMaximalIco :=
  productMeasureMaximalIco_of_productMeasureMaximal productMeasureMaximal

/-! ## Grids of `[lower, upper)` cubes

In a half-open dyadic grid, at each scale the cubes
`[lower, upper)` of side `2^k` partition the space, and intersecting cubes are nested
(`HalfOpenGrid`). The same boxes also form a `CubeGrid`, whose conditions concern the
`(lower, upper]` sets (`HalfOpenGrid.toCubeGrid`): disjointness and nesting are comparisons of
corners, and the covering follows from the points `x - δ𝟙`, `δ ↓ 0`, of which only finitely many
cubes of a given scale can contain any. With this, the product-measure maximal estimate holds for
every grid of `[lower, upper)` cubes. -/

section HalfOpenGrids

open Zygmund.DyadicFamilies Zygmund.RectangleGeometry Zygmund.Weighted

/-- **Product measures for grids of `[lower, upper)` cubes.** For `m ≥ 2`, locally finite factor measures `μ^i`, half-open dyadic grids
(`HalfOpenGrid`: the cubes `cubeIco Q` of each scale partition the space and intersecting cubes
are nested) and a weakly incomparable family `G` of products of their cubes,
`‖M_{G,μ} f‖_{L^p(μ)} ≤ C (p')^(m-1) ‖f‖_{L^p(μ)}` for `1 < p < ∞`, with `C` a constant of
the maximal estimate for weakly incomparable families for `m` interval factors. The same boxes form a `(lower, upper]` grid
(`HalfOpenGrid.toCubeGrid`), so this is `productMeasureMaximalIco` for those grids. -/
theorem productMeasureMaximal_halfOpenGrid {m : ℕ} (hm : 2 ≤ m) {C : ℝ}
    (hC : IntervalFactorBound m C) {d : Fin m → ℕ} (hd : ∀ i, 0 < d i)
    (μ : ∀ i, Measure (Fin (d i) → ℝ)) [∀ i, IsLocallyFiniteMeasure (μ i)]
    (grids : ∀ i, HalfOpenGrid (d i)) (G : Set (Rectangle d))
    (hG : G ⊆ halfOpenGridRectangles grids) (hW : WeaklyIncomparableIco G)
    {p : ℝ} (hp : 1 < p) (f : Point d → ℝ)
    (hf : MemLp f (ENNReal.ofReal p) (productMeasure μ)) :
    eLpNorm (measureMaximalIco (productMeasure μ) G f) (ENNReal.ofReal p) (productMeasure μ) ≤
      ENNReal.ofReal (C * (p / (p - 1)) ^ (m - 1)) *
        eLpNorm f (ENNReal.ofReal p) (productMeasure μ) :=
  productMeasureMaximalIco m hm C hC d hd μ (fun i => (grids i).toCubeGrid)
    (fun i => ⟨(grids i).pairwise_disjoint, (grids i).covers, (grids i).nested⟩) G
    (fun _ hR => hG hR) hW p hp f hf

end HalfOpenGrids

end

end Zygmund.DyadicFamilies.HalfOpen.Measures
