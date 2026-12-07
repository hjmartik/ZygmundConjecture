module

public import Zygmund.Weights.Specification.AverageAndSparsityIdentities

/-!
# Basic properties of rectangles, grids and maximal functions

Elementary facts about the common objects of `Zygmund.Rectangles.Definitions` and
the maximal function `measureMaximal` of the weighted specification:

* membership in and inclusion of rectangles, factor by factor;
* nesting and uniqueness of scales in a dyadic cube grid, and countability of the grid
  rectangles `𝒟`;
* measurability of shadows, overlaps and maximal functions over countable families;
* the elementary bounds `⟨|f|⟩^μ_R ≤ M_{G,μ} f(x)` for `x ∈ R ∈ G`, and monotonicity of
  `M_{G,μ}` in the family `G`.
-/

open MeasureTheory
open scoped ENNReal

public section

namespace Zygmund.Weighted

open Zygmund.RectangleGeometry

variable {m : ℕ} {d : Fin m → ℕ}

/-! ## Rectangles factor by factor -/

/-- A point lies in a rectangle exactly when each coordinate block lies in the
corresponding factor. -/
theorem mem_rectangle_iff {R : Rectangle d} {x : Point d} :
    x ∈ rectangle R ↔
      ∀ i, (fun j => x (finSigmaFinEquiv ⟨i, j⟩)) ∈ (R i : Set (Fin (d i) → ℝ)) := by
  simp only [rectangle, Set.mem_ofPred_eq, BoxIntegral.Box.mem_coe, BoxIntegral.Box.mem_def,
    Set.mem_Ioc]

/-- The point of `ℝ^{d₁+⋯+d_m}` with prescribed coordinate blocks. -/
private noncomputable def ofBlocks (z : ∀ i, Fin (d i) → ℝ) : Point d :=
  fun k => z (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2

private theorem ofBlocks_apply (z : ∀ i, Fin (d i) → ℝ) (i : Fin m) (j : Fin (d i)) :
    ofBlocks z (finSigmaFinEquiv ⟨i, j⟩) = z i j := by
  unfold ofBlocks
  rw [Equiv.symm_apply_apply]

private theorem ofBlocks_mem_rectangle_iff {R : Rectangle d} (z : ∀ i, Fin (d i) → ℝ) :
    ofBlocks z ∈ rectangle R ↔ ∀ i, z i ∈ (R i : Set (Fin (d i) → ℝ)) := by
  rw [mem_rectangle_iff]
  simp only [ofBlocks_apply]

/-- Inclusion of rectangles is inclusion of every factor. -/
theorem rectangle_subset_rectangle_iff {R S : Rectangle d} :
    rectangle R ⊆ rectangle S ↔
      ∀ i, (R i : Set (Fin (d i) → ℝ)) ⊆ (S i : Set (Fin (d i) → ℝ)) := by
  constructor
  · intro h i y hy
    -- Complete `y` by the upper corners of the other factors.
    classical
    let z : ∀ k, Fin (d k) → ℝ := Function.update (fun k => (R k).upper) i y
    have hz : ofBlocks z ∈ rectangle R := by
      rw [ofBlocks_mem_rectangle_iff]
      intro k
      by_cases hk : k = i
      · subst hk
        simpa [z] using hy
      · simp only [z, Function.update_of_ne hk]
        exact (BoxIntegral.Box.mem_coe _).2 (BoxIntegral.Box.upper_mem _)
    have := (ofBlocks_mem_rectangle_iff z).1 (h hz) i
    simpa [z] using this
  · intro h x hx
    rw [mem_rectangle_iff] at hx ⊢
    exact fun i => h i (hx i)

/-- A rectangle determines its factors. -/
theorem rectangle_injective : Function.Injective (rectangle : Rectangle d → Set (Point d)) := by
  intro R S h
  funext i
  apply BoxIntegral.Box.injective_coe
  exact subset_antisymm (rectangle_subset_rectangle_iff.1 h.le i)
    (rectangle_subset_rectangle_iff.1 h.ge i)

theorem rectangle_inj {R S : Rectangle d} : rectangle R = rectangle S ↔ R = S :=
  rectangle_injective.eq_iff

/-- A box `∏ⱼ (lowerⱼ, upperⱼ]` is a measurable set. -/
theorem measurableSet_box {k : ℕ} (Q : BoxIntegral.Box (Fin k)) :
    MeasurableSet (Q : Set (Fin k → ℝ)) := by
  rw [BoxIntegral.Box.coe_eq_pi]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc

/-! ## Dyadic cube grids -/

namespace CubeGrid

variable {n : ℕ} (D : CubeGrid n)

/-- Two intersecting grid cubes are nested: the cube of smaller scale lies in the other. -/
theorem subset_of_le {k l : ℤ} {Q Q' : BoxIntegral.Box (Fin n)} (hQ : Q ∈ D.cubes k)
    (hQ' : Q' ∈ D.cubes l) (hkl : k ≤ l)
    (h : ((Q : Set (Fin n → ℝ)) ∩ (Q' : Set (Fin n → ℝ))).Nonempty) :
    (Q : Set (Fin n → ℝ)) ⊆ Q' := by
  rcases D.nested k l Q Q' hQ hQ' with hd | hs | hs
  · exact absurd h (Set.not_nonempty_iff_eq_empty.2 (Set.disjoint_iff_inter_eq_empty.1 hd))
  · exact hs
  · -- `Q' ⊆ Q` and the side of `Q'` is at least the side of `Q`: the cubes coincide.
    have hle := BoxIntegral.Box.le_iff_bounds.1 (BoxIntegral.Box.coe_subset_coe.1 hs)
    have hpow : (2 : ℝ) ^ k ≤ 2 ^ l := zpow_le_zpow_right₀ (by norm_num) hkl
    refine BoxIntegral.Box.coe_subset_coe.2 (BoxIntegral.Box.le_iff_bounds.2 ⟨?_, ?_⟩)
    · intro j
      have h1 := D.side_length k Q hQ j
      have h2 := D.side_length l Q' hQ' j
      have h3 := hle.1 j
      have h4 := hle.2 j
      linarith
    · intro j
      have h1 := D.side_length k Q hQ j
      have h2 := D.side_length l Q' hQ' j
      have h3 := hle.1 j
      have h4 := hle.2 j
      linarith

/-- Intersecting cubes of the same scale are equal. -/
theorem eq_of_mem_of_nonempty {k : ℤ} {Q Q' : BoxIntegral.Box (Fin n)} (hQ : Q ∈ D.cubes k)
    (hQ' : Q' ∈ D.cubes k)
    (h : ((Q : Set (Fin n → ℝ)) ∩ (Q' : Set (Fin n → ℝ))).Nonempty) : Q = Q' := by
  by_contra hne
  exact absurd h (Set.not_nonempty_iff_eq_empty.2
    (Set.disjoint_iff_inter_eq_empty.1 (D.pairwise_disjoint k hQ hQ' hne)))

/-- In positive dimension the scale of a grid cube is determined by its side length. -/
theorem scale_unique (hn : 0 < n) {k l : ℤ} {Q : BoxIntegral.Box (Fin n)} (hk : Q ∈ D.cubes k)
    (hl : Q ∈ D.cubes l) : k = l := by
  have h1 := D.side_length k Q hk ⟨0, hn⟩
  have h2 := D.side_length l Q hl ⟨0, hn⟩
  exact zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) (h1.symm.trans h2)

/-- The cubes of one scale form a countable family. -/
theorem countable_cubes (k : ℤ) : (D.cubes k).Countable := by
  refine Set.PairwiseDisjoint.countable_of_isOpen (s := fun Q => BoxIntegral.Box.Ioo Q) ?_ ?_ ?_
  · intro Q hQ Q' hQ' hne
    exact (D.pairwise_disjoint k hQ hQ' hne).mono (BoxIntegral.Box.Ioo_subset_coe Q)
      (BoxIntegral.Box.Ioo_subset_coe Q')
  · intro Q _
    exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  · intro Q _
    refine ⟨fun j => ((Q.lower j) + (Q.upper j)) / 2, ?_⟩
    simp only [BoxIntegral.Box.Ioo]
    intro j _
    have := Q.lower_lt_upper j
    exact ⟨by linarith, by linarith⟩

/-- All cubes of a grid, at all scales, form a countable family. -/
theorem countable_iUnion_cubes : (⋃ k, D.cubes k).Countable :=
  Set.countable_iUnion (CubeGrid.countable_cubes D)

end CubeGrid

/-- The grid rectangles `𝒟` form a countable family. -/
theorem gridRectangles_countable (D : ∀ i, CubeGrid (d i)) : (gridRectangles D).Countable := by
  refine (Set.countable_pi fun i => CubeGrid.countable_iUnion_cubes (D i)).mono ?_
  intro R hR i
  obtain ⟨k, hk⟩ := hR i
  exact Set.mem_iUnion.2 ⟨k, hk⟩

/-! ## Shadows and overlaps -/

theorem mem_shadow_iff {G : Set (Rectangle d)} {x : Point d} :
    x ∈ shadow G ↔ ∃ R ∈ G, x ∈ rectangle R := by
  simp [shadow]

theorem shadow_eq_biUnion (G : Set (Rectangle d)) : shadow G = ⋃ R ∈ G, rectangle R := by
  ext x
  simp [mem_shadow_iff]

theorem rectangle_subset_shadow {G : Set (Rectangle d)} {R : Rectangle d} (hR : R ∈ G) :
    rectangle R ⊆ shadow G :=
  fun _ hx => mem_shadow_iff.2 ⟨R, hR, hx⟩

theorem shadow_mono {G H : Set (Rectangle d)} (hGH : G ⊆ H) : shadow G ⊆ shadow H := by
  intro x hx
  obtain ⟨R, hR, hx⟩ := mem_shadow_iff.1 hx
  exact mem_shadow_iff.2 ⟨R, hGH hR, hx⟩

theorem measurableSet_shadow {G : Set (Rectangle d)} (hG : G.Countable) :
    MeasurableSet (shadow G) := by
  rw [shadow_eq_biUnion]
  exact MeasurableSet.biUnion hG fun R _ => measurableSet_rectangle R

theorem measurable_overlap {G : Set (Rectangle d)} (hG : G.Countable) :
    Measurable (overlap G) := by
  have : Countable G := hG.to_subtype
  exact Measurable.tsum fun R => measurable_const.indicator (measurableSet_rectangle R.1)

theorem overlap_eq_zero_of_notMem_shadow {G : Set (Rectangle d)} {x : Point d}
    (hx : x ∉ shadow G) : overlap G x = 0 := by
  refine tsum_eq_zero_iff.2 fun R => Set.indicator_of_notMem ?_ _
  exact fun h => hx (rectangle_subset_shadow R.2 h)

/-! ## Maximal functions -/

/-- The restricted supremum `⨆ (_ : x ∈ R), c` is the indicator of `R` with value `c`. -/
private theorem iSup_mem_rectangle_eq_indicator (R : Rectangle d) (c : ℝ≥0∞) :
    (fun x => ⨆ (_ : x ∈ rectangle R), c) = (rectangle R).indicator fun _ => c := by
  funext x
  by_cases hx : x ∈ rectangle R <;> simp [hx]

/-- Over a countable family, `M_{G,μ} f` is a countable supremum of constant multiples of
rectangle indicators, hence measurable. -/
theorem measurable_measureMaximal (μ : Measure (Point d)) {G : Set (Rectangle d)}
    (hG : G.Countable) (f : Point d → ℝ) : Measurable (measureMaximal μ G f) := by
  unfold measureMaximal
  refine Measurable.biSup G hG fun R _ => ?_
  rw [iSup_mem_rectangle_eq_indicator]
  exact measurable_const.indicator (measurableSet_rectangle R)

theorem measurable_maximal {G : Set (Rectangle d)} (hG : G.Countable) (f : Point d → ℝ) :
    Measurable (maximal G f) :=
  measurable_measureMaximal volume hG f

/-- Each average over a member `R ∋ x` of `G` is at most `M_{G,μ} f(x)`. -/
theorem measureAverage_le_measureMaximal {μ : Measure (Point d)} {G : Set (Rectangle d)}
    {R : Rectangle d} (hR : R ∈ G) {x : Point d} (hx : x ∈ rectangle R) (f : Point d → ℝ) :
    measureAverage μ R (fun y => ENNReal.ofReal |f y|) ≤ measureMaximal μ G f x :=
  le_iSup₂_of_le R hR (le_iSup_of_le hx le_rfl)

theorem average_le_maximal {G : Set (Rectangle d)} {R : Rectangle d} (hR : R ∈ G)
    {x : Point d} (hx : x ∈ rectangle R) (f : Point d → ℝ) :
    (∫⁻ y in rectangle R, ENNReal.ofReal |f y| ∂volume) / volume (rectangle R) ≤
      maximal G f x :=
  measureAverage_le_measureMaximal (μ := volume) hR hx f

/-- `M_{G,μ} f` increases with the family `G`. -/
theorem measureMaximal_mono {μ : Measure (Point d)} {G H : Set (Rectangle d)} (hGH : G ⊆ H)
    (f : Point d → ℝ) (x : Point d) : measureMaximal μ G f x ≤ measureMaximal μ H f x :=
  iSup₂_le fun _ hR => iSup_le fun hx => measureAverage_le_measureMaximal (hGH hR) hx f

theorem maximal_mono {G H : Set (Rectangle d)} (hGH : G ⊆ H) (f : Point d → ℝ)
    (x : Point d) : maximal G f x ≤ maximal H f x :=
  measureMaximal_mono (μ := volume) hGH f x

/-- The integral of `1_S` over a rectangle is `|S ∩ R|`. -/
theorem lintegral_rectangle_indicator_one {S : Set (Point d)} (hS : MeasurableSet S)
    (R : Rectangle d) :
    ∫⁻ y in rectangle R, ENNReal.ofReal |S.indicator (fun _ => (1 : ℝ)) y| ∂volume =
      volume (S ∩ rectangle R) := by
  have : (fun y => ENNReal.ofReal |S.indicator (fun _ => (1 : ℝ)) y|) =
      S.indicator fun _ => (1 : ℝ≥0∞) := by
    funext y
    by_cases hy : y ∈ S <;> simp [hy]
  rw [this, lintegral_indicator_const hS, one_mul, Measure.restrict_apply hS]

/-- If `S` fills at least the fraction `c` of a member `R ∋ x` of `G`, then
`M_G 1_S(x) ≥ c`. -/
theorem le_maximal_indicator_of_le_volume_inter {G : Set (Rectangle d)} {R : Rectangle d}
    (hR : R ∈ G) {x : Point d} (hx : x ∈ rectangle R) {S : Set (Point d)}
    (hS : MeasurableSet S) {c : ℝ≥0∞} (h : c * volume (rectangle R) ≤ volume (S ∩ rectangle R)) :
    c ≤ maximal G (S.indicator fun _ => (1 : ℝ)) x := by
  refine le_trans ?_ (average_le_maximal hR hx _)
  rw [lintegral_rectangle_indicator_one hS,
    ENNReal.le_div_iff_mul_le (Or.inl (volume_rectangle_ne_zero R))
      (Or.inl (volume_rectangle_ne_top R))]
  exact h

/-- `M_{G,μ} f` vanishes outside the shadow of `G`. -/
theorem measureMaximal_eq_zero_of_notMem_shadow {μ : Measure (Point d)} {G : Set (Rectangle d)}
    {x : Point d} (hx : x ∉ shadow G) (f : Point d → ℝ) : measureMaximal μ G f x = 0 := by
  refine le_antisymm (iSup₂_le fun _ hR => iSup_le fun hxR => ?_) bot_le
  exact absurd (rectangle_subset_shadow hR hxR) hx

end Zygmund.Weighted
