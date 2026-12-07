module

public import Zygmund.Continuous.PrescribedCover
public import Zygmund.Endpoint.ShiftedGrid
public import Zygmund.Weights.Definitions
public import Zygmund.DyadicGeometry.Flatten
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Lower bounds from the free scales (the lower bound from the free sides)

The strong maximal operator of a `k`-parameter dyadic grid has `L^p` norm at least a
multiple of `(p')^k` for `1 < p ≤ 2`, as seen by testing tensor products of
one-parameter functions (`fixedFactorLower`, `strongMaximal_lower`). The proof of
the lower bound from the free sides  transfers this bound in four steps, each
stated separately at the end of the file:

* **(i)** for a finite family `𝓕` in the first `k` grids, completed by cubes of the
  prescribed sides inside a product `Q` of cubes in the remaining coordinates,
  `M_{𝓡(S)}(g ⊗ 1_Q) ≥ M_𝓕 g ⊗ 1_{½Q}` almost everywhere (`tensor_domination_open`,
  `tensor_domination_grid`);
* **(ii)** hence `‖M_{𝓡(S)}‖ ≥ 2^{-∑_{j>k} d_j/p} ‖M_𝓕‖` (`tensor_norm_comparison`);
* **(iii)** `‖M_{𝒟'}‖ ≤ sup_𝓕 ‖M_𝓕‖` over the finite subfamilies of the countable grid
  (`exhaustion_by_finite`);
* **(iv)** `‖M_{𝒟'}‖ ≥ c (p')^k` (`strongMaximal_lower`).

The background facts used along the way:

* **Tensor products.** The Lebesgue integral of `x ↦ ∏ᵢ Fᵢ(xᵢ)` over
  `ℝ^{d₁+⋯+d_m}`, with coordinate blocks `xᵢ = (x (finSigmaFinEquiv ⟨i, j⟩))ⱼ`, is the
  product of the integrals. In particular a product set `blockProd B = ∏ᵢ Bᵢ` has measure
  `∏ᵢ |Bᵢ|`, and the average of `1_{∏ Tᵢ}` over `∏ Bᵢ` is `∏ᵢ |Bᵢ ∩ Tᵢ| / |Bᵢ|`.
* **Nested cubes.** Let `A_0 ⊆ A_1 ⊆ ⋯` be cubes in `ℝⁿ` with `ℓ(A_l) = 2^l`; for
  instance the dyadic ancestors of a cube of scale `0`, or `(0, 2^l]^n`. The average of
  `1_{A_0}` over `A_l` is `2^{-ln}`.
* **One-parameter test.** If `G ≥ 2^{-ln}` on the interior of `A_l` for `l = 1, …, N`,
  then the shells `int A_l \ A_{l-1}`, of measure `2^{ln} - 2^{(l-1)n}`, give
  `∫ G^p ≥ (1 - 2^{-n}) ∑_{l=1}^N (2^{-ln})^{p-1}`. The full series is at least
  `2^{-(n+1)} p'`, so a finite `N`, depending only on `n` and `p`, gives
  `∫ G^p ≥ 2^{-(n+3)} p'`.
* **Tensor test.** If `M ≥ ∏_{i<k} 2^{-lᵢ dᵢ}` on `∏_{i<k} int A^i_{lᵢ} × ∏_{i≥k} Tᵢ`,
  then `∫ M^p ≥ c₀ (p')^k ∫ |f|^p` for `f = 1_{∏_{i<k} A^i_0 × ∏_{i≥k} Tᵢ}`. Hence
  `‖M‖_p ≤ B ‖f‖_p` forces `B ≥ c (p')^k`.
* **Splitting.** `ℝ^d = ℝ^{d'} × ℝ^{d''}` (first `k` and last `n` factors, `m = k + n`)
  preserves Lebesgue measure, so `‖G ⊗ 1_A‖_p = ‖G‖_p |A|^{1/p}` and averages of
  `|g ⊗ 1_B|` over `A' × A''` with `A'' ⊆ B` are averages of `|g|` over `A'`.
-/

open BoxIntegral MeasureTheory
open scoped ENNReal BigOperators

public section

namespace Zygmund.DyadicFamilies.Continuous

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification

/-! ## Integrals of tensor products -/

/-- Tonelli's theorem for a product of nonnegative functions of the separate
variables of a finite product: `∫ ∏ᵢ fᵢ(xᵢ) d(⊗ᵢ μᵢ) = ∏ᵢ ∫ fᵢ dμᵢ`. -/
theorem lintegral_pi_prod_eq_prod {n : ℕ} {E : Fin n → Type*} [∀ i, MeasurableSpace (E i)]
    (μ : ∀ i, Measure (E i)) [∀ i, SigmaFinite (μ i)] {f : ∀ i, E i → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ y, f i y ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- Split off the first factor and apply Tonelli's theorem for two factors.
    have e := (measurePreserving_piFinSuccAbove μ 0).symm
    rw [← e.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    have key : ∀ q : E 0 × (∀ j : Fin n, E (Fin.succAbove 0 j)),
        ∏ i, f i ((MeasurableEquiv.piFinSuccAbove E 0).symm q i) =
          f 0 q.1 * ∏ j : Fin n, f (Fin.succAbove 0 j) (q.2 j) := by
      intro q
      rw [Fin.prod_univ_succAbove _ 0]
      show f 0 (Fin.insertNth 0 q.1 q.2 0) *
          ∏ j : Fin n, f (Fin.succAbove 0 j) (Fin.insertNth 0 q.1 q.2 (Fin.succAbove 0 j)) = _
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    simp_rw [key]
    have hg : Measurable fun y : ∀ j : Fin n, E (Fin.succAbove 0 j) =>
        ∏ j : Fin n, f (Fin.succAbove 0 j) (y j) :=
      Finset.measurable_prod _ fun j _ => (hf (Fin.succAbove 0 j)).comp (measurable_pi_apply j)
    rw [lintegral_prod_mul (hf 0).aemeasurable hg.aemeasurable,
      ih (fun j => μ (Fin.succAbove 0 j)) (fun j => hf (Fin.succAbove 0 j)),
      Fin.prod_univ_succAbove (fun i => ∫⁻ y, f i y ∂μ i) 0]

/-- The integral of a tensor product of functions of the coordinate blocks of
`ℝ^{d₁+⋯+d_m}` is the product of their integrals. -/
theorem lintegral_prod_blocks {m : ℕ} {d : Fin m → ℕ} {F : ∀ i, (Fin (d i) → ℝ) → ℝ≥0∞}
    (hF : ∀ i, Measurable (F i)) :
    ∫⁻ x : Point d, ∏ i, F i (fun j => x (finSigmaFinEquiv ⟨i, j⟩)) =
      ∏ i, ∫⁻ y, F i y := by
  have e := _root_.Zygmund.Dyadic.Geometry.volume_preserving_flattenCoordinates d
  rw [← e.lintegral_comp_emb (_root_.Zygmund.Dyadic.Geometry.flattenCoordinates d).measurableEmbedding]
  simp_rw [_root_.Zygmund.Dyadic.Geometry.flattenCoordinates_apply]
  exact lintegral_pi_prod_eq_prod (fun i => (volume : Measure (Fin (d i) → ℝ))) hF

section Blocks

variable {m : ℕ} {d : Fin m → ℕ}

/-- The product set `∏ᵢ Bᵢ ⊆ ℝ^{d₁+⋯+d_m}`: the points whose `i`th coordinate block
lies in `Bᵢ` for every `i`. -/
def blockProd (B : ∀ i, Set (Fin (d i) → ℝ)) : Set (Point d) :=
  {x | ∀ i, (fun j => x (finSigmaFinEquiv ⟨i, j⟩)) ∈ B i}

theorem measurableSet_blockProd {B : ∀ i, Set (Fin (d i) → ℝ)}
    (hB : ∀ i, MeasurableSet (B i)) : MeasurableSet (blockProd B) := by
  have h : blockProd B =
      ⋂ i, (fun x : Point d => fun j => x (finSigmaFinEquiv ⟨i, j⟩)) ⁻¹' B i := by
    ext x
    simp [blockProd]
  rw [h]
  exact MeasurableSet.iInter fun i =>
    (hB i).preimage (measurable_pi_iff.2 fun j => measurable_pi_apply _)

/-- The indicator of a product set is the product of the indicators of the factors. -/
theorem indicator_blockProd (B : ∀ i, Set (Fin (d i) → ℝ)) (x : Point d) :
    (blockProd B).indicator (fun _ => (1 : ℝ≥0∞)) x =
      ∏ i, (B i).indicator (fun _ => (1 : ℝ≥0∞)) (fun j => x (finSigmaFinEquiv ⟨i, j⟩)) := by
  by_cases hx : x ∈ blockProd B
  · rw [Set.indicator_of_mem hx]
    exact (Finset.prod_eq_one fun i _ => Set.indicator_of_mem (hx i) _).symm
  · rw [Set.indicator_of_notMem hx]
    simp only [blockProd, Set.mem_ofPred_eq, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm

/-- `|∏ᵢ Bᵢ| = ∏ᵢ |Bᵢ|`. -/
theorem volume_blockProd {B : ∀ i, Set (Fin (d i) → ℝ)} (hB : ∀ i, MeasurableSet (B i)) :
    volume (blockProd B) = ∏ i, volume (B i) := by
  rw [← one_mul (volume (blockProd B)), ← lintegral_indicator_const (measurableSet_blockProd hB)]
  simp_rw [indicator_blockProd]
  rw [lintegral_prod_blocks fun i => measurable_const.indicator (hB i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [lintegral_indicator_const (hB i), one_mul]

theorem blockProd_inter (B T : ∀ i, Set (Fin (d i) → ℝ)) :
    blockProd B ∩ blockProd T = blockProd fun i => B i ∩ T i := by
  ext x
  simp [blockProd, forall_and]

/-- The average of `1_{∏ Tᵢ}` over `∏ Bᵢ` is at least `∏ᵢ vᵢ` when
`|Bᵢ ∩ Tᵢ| ≥ vᵢ |Bᵢ|` in every factor. -/
theorem prod_le_average_indicator {B T : ∀ i, Set (Fin (d i) → ℝ)}
    (hB : ∀ i, MeasurableSet (B i)) (hT : ∀ i, MeasurableSet (T i))
    (hB0 : ∀ i, volume (B i) ≠ 0) (hBtop : ∀ i, volume (B i) ≠ ∞) {v : Fin m → ℝ≥0∞}
    (hv : ∀ i, v i * volume (B i) ≤ volume (B i ∩ T i)) :
    ∏ i, v i ≤ (∫⁻ y in blockProd B,
        ENNReal.ofReal |(blockProd T).indicator (fun _ => (1 : ℝ)) y|) /
      volume (blockProd B) := by
  have hf : ∀ y, ENNReal.ofReal |(blockProd T).indicator (fun _ => (1 : ℝ)) y| =
      (blockProd T).indicator (fun _ => (1 : ℝ≥0∞)) y := by
    intro y
    by_cases hy : y ∈ blockProd T <;> simp [hy]
  simp_rw [hf]
  rw [lintegral_indicator_const (measurableSet_blockProd hT), one_mul,
    Measure.restrict_apply (measurableSet_blockProd hT), Set.inter_comm, blockProd_inter,
    volume_blockProd fun i => (hB i).inter (hT i), volume_blockProd hB,
    ENNReal.le_div_iff_mul_le (Or.inl (Finset.prod_ne_zero_iff.2 fun i _ => hB0 i))
      (Or.inl (ENNReal.prod_ne_top fun i _ => hBtop i)), ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod fun i _ => hv i

/-- The closed-open convention: `rectangle R` is the product of the boxes `(lower, upper]`. -/
theorem rectangle_eq_blockProd (R : Rectangle d) :
    rectangle R = blockProd fun i => (R i : Set (Fin (d i) → ℝ)) := by
  ext x
  simp only [rectangle, blockProd, Set.mem_ofPred_eq, Box.mem_coe, Box.mem_def, Set.mem_Ioc]

/-- Lower bound of a maximal function by one of its averages. -/
theorem le_setAverageMaximal {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)}
    {G : Set (Rectangle d)} {f : Point d → ℝ} {x : Point d} {R : Rectangle d} (hR : R ∈ G)
    (hx : x ∈ S R) :
    (∫⁻ y in S R, ENNReal.ofReal |f y| ∂μ) / μ (S R) ≤ setAverageMaximal μ S G f x :=
  le_iSup₂_of_le (f := fun R _ => ⨆ (_ : x ∈ S R),
    (∫⁻ y in S R, ENNReal.ofReal |f y| ∂μ) / μ (S R)) R hR (le_iSup_of_le hx le_rfl)

end Blocks

/-! ## Boxes -/

section Boxes

variable {n : ℕ}

theorem mem_box_Ioo {I : Box (Fin n)} {y : Fin n → ℝ} :
    y ∈ Box.Ioo I ↔ ∀ j, I.lower j < y j ∧ y j < I.upper j := by
  show y ∈ Set.pi Set.univ (fun j => Set.Ioo (I.lower j) (I.upper j)) ↔ _
  simp

theorem measurableSet_box_Ioo (I : Box (Fin n)) : MeasurableSet (Box.Ioo I) := by
  show MeasurableSet (Set.pi Set.univ (fun j => Set.Ioo (I.lower j) (I.upper j)))
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ioo

theorem volume_box (I : Box (Fin n)) :
    volume (I : Set (Fin n → ℝ)) = ∏ j, ENNReal.ofReal (I.upper j - I.lower j) := by
  rw [Box.coe_eq_pi, volume_pi_pi]
  simp only [Real.volume_Ioc]

theorem volume_box_Ioo (I : Box (Fin n)) :
    volume (Box.Ioo I) = ∏ j, ENNReal.ofReal (I.upper j - I.lower j) := by
  show volume (Set.pi Set.univ (fun j => Set.Ioo (I.lower j) (I.upper j))) = _
  rw [Real.volume_pi_Ioo]

theorem volume_box_ne_zero (I : Box (Fin n)) : volume (I : Set (Fin n → ℝ)) ≠ 0 := by
  rw [volume_box]
  exact Finset.prod_ne_zero_iff.2 fun j _ => (ENNReal.ofReal_pos.2 (sub_pos.2 (I.lower_lt_upper j))).ne'

theorem volume_box_ne_top (I : Box (Fin n)) : volume (I : Set (Fin n → ℝ)) ≠ ∞ := by
  rw [volume_box]
  exact ENNReal.prod_ne_top fun j _ => ENNReal.ofReal_ne_top

theorem volume_box_Ioo_ne_zero (I : Box (Fin n)) : volume (Box.Ioo I) ≠ 0 := by
  rw [volume_box_Ioo]
  exact Finset.prod_ne_zero_iff.2 fun j _ => (ENNReal.ofReal_pos.2 (sub_pos.2 (I.lower_lt_upper j))).ne'

theorem volume_box_Ioo_ne_top (I : Box (Fin n)) : volume (Box.Ioo I) ≠ ∞ := by
  rw [volume_box_Ioo]
  exact ENNReal.prod_ne_top fun j _ => ENNReal.ofReal_ne_top

/-- The cube `(0, 2^l]^n`. -/
def cornerCube (n l : ℕ) : Box (Fin n) :=
  ⟨fun _ => 0, fun _ => (2 : ℝ) ^ l, fun _ => by positivity⟩

theorem cornerCube_side (n l : ℕ) (j : Fin n) :
    (cornerCube n l).upper j - (cornerCube n l).lower j = (2 : ℝ) ^ l := by
  simp [cornerCube]

end Boxes

/-! ## Ancestors in a dyadic cube grid -/

section Ancestors

variable {n : ℕ} (D : CubeGrid n)

/-- The cube of scale `l` containing the upper corner of `Q`. When `Q` is a
grid cube of scale at most `l`, it is the unique cube of scale `l` containing
`Q` (`subset_ancestor`, `eq_ancestor`). -/
noncomputable def ancestor (Q : Box (Fin n)) (l : ℤ) : Box (Fin n) :=
  Classical.choose (D.covers l Q.upper)

theorem ancestor_mem (Q : Box (Fin n)) (l : ℤ) : ancestor D Q l ∈ D.cubes l :=
  (Classical.choose_spec (D.covers l Q.upper)).1

theorem upper_mem_ancestor (Q : Box (Fin n)) (l : ℤ) :
    Q.upper ∈ (ancestor D Q l : Set (Fin n → ℝ)) :=
  (Box.mem_coe _).2 (Classical.choose_spec (D.covers l Q.upper)).2

/-- A grid cube of scale `k ≤ l` lies in its ancestor of scale `l`. -/
theorem subset_ancestor {Q : Box (Fin n)} {k l : ℤ} (hQ : Q ∈ D.cubes k) (hkl : k ≤ l) :
    (Q : Set (Fin n → ℝ)) ⊆ ancestor D Q l :=
  Weighted.CubeGrid.subset_of_le D hQ (ancestor_mem D Q l) hkl
    ⟨Q.upper, (Box.mem_coe _).2 Q.upper_mem, upper_mem_ancestor D Q l⟩

/-- The ancestor of scale `l` is the only cube of scale `l` containing `Q`. -/
theorem eq_ancestor {Q A : Box (Fin n)} {l : ℤ} (hA : A ∈ D.cubes l)
    (hQA : (Q : Set (Fin n → ℝ)) ⊆ A) : A = ancestor D Q l :=
  Weighted.CubeGrid.eq_of_mem_of_nonempty D hA (ancestor_mem D Q l)
    ⟨Q.upper, hQA ((Box.mem_coe _).2 Q.upper_mem), upper_mem_ancestor D Q l⟩

/-- Ancestors increase with the scale. -/
theorem ancestor_mono (Q : Box (Fin n)) {l l' : ℤ} (hll' : l ≤ l') :
    (ancestor D Q l : Set (Fin n → ℝ)) ⊆ ancestor D Q l' :=
  Weighted.CubeGrid.subset_of_le D (ancestor_mem D Q l) (ancestor_mem D Q l') hll'
    ⟨Q.upper, upper_mem_ancestor D Q l, upper_mem_ancestor D Q l'⟩

/-- The ancestors of natural scales form a nested family of cubes. -/
theorem ancestor_monotone (Q : Box (Fin n)) : Monotone fun l : ℕ => ancestor D Q l :=
  fun _ _ h => Box.coe_subset_coe.1 (ancestor_mono D Q (by exact_mod_cast h))

/-- The ancestor of natural scale `l` has side length `2^l`. -/
theorem ancestor_side (Q : Box (Fin n)) (l : ℕ) (j : Fin n) :
    (ancestor D Q l).upper j - (ancestor D Q l).lower j = (2 : ℝ) ^ l := by
  rw [D.side_length _ _ (ancestor_mem D Q l) j, zpow_natCast]

/-- A cube of scale `k` in `ℝⁿ` has Lebesgue measure `(2^k)^n`. -/
theorem volume_cube {k : ℤ} {Q : Box (Fin n)} (hQ : Q ∈ D.cubes k) :
    volume (Q : Set (Fin n → ℝ)) = ENNReal.ofReal ((2 : ℝ) ^ k) ^ n := by
  rw [volume_box]
  simp only [D.side_length k Q hQ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end Ancestors

/-! ## The one-parameter test -/

section OneParameter

variable {n : ℕ}

/-- A cube of side `2^l` in `ℝⁿ`, closed-open or open, has measure `2^{ln}`. -/
theorem volume_of_side {I : Box (Fin n)} {l : ℕ}
    (h : ∀ j, I.upper j - I.lower j = (2 : ℝ) ^ l) :
    volume (I : Set (Fin n → ℝ)) = ENNReal.ofReal ((2 : ℝ) ^ (l * n)) ∧
      volume (Box.Ioo I) = ENNReal.ofReal ((2 : ℝ) ^ (l * n)) := by
  rw [volume_box, volume_box_Ioo]
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity), ← pow_mul]
  exact ⟨rfl, rfl⟩

/-- In a nested family `A_0 ⊆ A_1 ⊆ ⋯` with `ℓ(A_l) = 2^l`, a set `E` of measure `2^{ln}`
containing the interior of `A_0` meets `T ⊇ int A_0` in a proportion at least `2^{-ln}`:
`2^{-ln} |E| ≤ |E ∩ T|`. -/
theorem nested_factor_le {A : ℕ → Box (Fin n)}
    (hside : ∀ l j, (A l).upper j - (A l).lower j = (2 : ℝ) ^ l) (l : ℕ)
    {E T : Set (Fin n → ℝ)} (hE : volume E = ENNReal.ofReal ((2 : ℝ) ^ (l * n)))
    (hsub : Box.Ioo (A 0) ⊆ E ∩ T) :
    ENNReal.ofReal (((2 : ℝ) ^ (l * n))⁻¹) * volume E ≤ volume (E ∩ T) := by
  rw [hE, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
    ENNReal.ofReal_one]
  calc (1 : ℝ≥0∞) = volume (Box.Ioo (A 0)) := by
        rw [(volume_of_side (hside 0)).2]
        simp
    _ ≤ volume (E ∩ T) := measure_mono hsub

/-- The real identity behind one shell: with `a = 2^{(l+1)n}`,
`(a⁻¹)^p (a - 2^{ln}) = (1 - 2^{-n}) (a⁻¹)^{p-1}`. -/
theorem shell_identity (l : ℕ) (p : ℝ) :
    (((2 : ℝ) ^ ((l + 1) * n))⁻¹) ^ p * ((2 : ℝ) ^ ((l + 1) * n) - 2 ^ (l * n)) =
      (1 - ((2 : ℝ) ^ n)⁻¹) * (((2 : ℝ) ^ ((l + 1) * n))⁻¹) ^ (p - 1) := by
  have ha : (0 : ℝ) < (2 : ℝ) ^ ((l + 1) * n) := by positivity
  have hsplit : (((2 : ℝ) ^ ((l + 1) * n))⁻¹) ^ p =
      (((2 : ℝ) ^ ((l + 1) * n))⁻¹) ^ (p - 1) * ((2 : ℝ) ^ ((l + 1) * n))⁻¹ := by
    rw [← Real.rpow_add_one (inv_ne_zero ha.ne')]
    ring_nf
  have hb : (2 : ℝ) ^ ((l + 1) * n) = 2 ^ (l * n) * 2 ^ n := by
    rw [← pow_add]
    ring_nf
  rw [hsplit]
  generalize (((2 : ℝ) ^ ((l + 1) * n))⁻¹) ^ (p - 1) = r
  rw [hb]
  field_simp

/-- The one-parameter test. Let `A_0 ⊆ A_1 ⊆ ⋯` be nested cubes with `ℓ(A_l) = 2^l`, and
suppose `G ≥ 2^{-ln}` on the interior of `A_l` for `l = 1, …, N`. The shells
`int A_l \ A_{l-1}` are disjoint with measure at least `2^{ln} - 2^{(l-1)n}`, so
`∫ G^p ≥ ∑_{l=1}^N (1 - 2^{-n}) (2^{-ln})^{p-1}`; the summation index below is `l - 1`. -/
theorem sum_shell_le_lintegral_rpow {A : ℕ → Box (Fin n)} (hA : Monotone A)
    (hside : ∀ l j, (A l).upper j - (A l).lower j = (2 : ℝ) ^ l) {p : ℝ} (hp : 1 ≤ p)
    (N : ℕ) {G : (Fin n → ℝ) → ℝ≥0∞}
    (hG : ∀ l < N, ∀ x ∈ Box.Ioo (A (l + 1)),
      ENNReal.ofReal (((2 : ℝ) ^ ((l + 1) * n))⁻¹) ≤ G x) :
    ∑ l ∈ Finset.range N,
        ENNReal.ofReal ((1 - ((2 : ℝ) ^ n)⁻¹) * (((2 : ℝ) ^ ((l + 1) * n))⁻¹) ^ (p - 1)) ≤
      ∫⁻ x, G x ^ p := by
  set S : ℕ → Set (Fin n → ℝ) :=
    fun l => Box.Ioo (A (l + 1)) \ (A l : Set (Fin n → ℝ)) with hS
  have hSmeas : ∀ l, MeasurableSet (S l) := fun l =>
    (measurableSet_box_Ioo _).diff (Weighted.measurableSet_box _)
  have hAmono : ∀ {j l : ℕ}, j ≤ l → (A j : Set (Fin n → ℝ)) ⊆ A l := fun h =>
    Box.coe_subset_coe.2 (hA h)
  have hvolS : ∀ l : ℕ,
      ENNReal.ofReal ((2 : ℝ) ^ ((l + 1) * n) - 2 ^ (l * n)) ≤ volume (S l) := by
    intro l
    rw [ENNReal.ofReal_sub _ (by positivity), ← (volume_of_side (hside (l + 1))).2,
      ← (volume_of_side (hside l)).1]
    exact le_measure_sdiff
  -- Distinct shells are disjoint: `S j ⊆ A (j + 1) ⊆ A l` while `S l` avoids `A l`.
  have hdisj : ∀ j l, j ≠ l → Disjoint (S j) (S l) := by
    intro j l hjl
    rcases lt_or_gt_of_ne hjl with h | h
    · exact Set.disjoint_left.2 fun x hxj hxl =>
        hxl.2 (hAmono (Nat.succ_le_of_lt h) (Box.Ioo_subset_coe _ hxj.1))
    · exact Set.disjoint_left.2 fun x hxj hxl =>
        hxj.2 (hAmono (Nat.succ_le_of_lt h) (Box.Ioo_subset_coe _ hxl.1))
  let c : ℕ → ℝ≥0∞ := fun l => ENNReal.ofReal (((2 : ℝ) ^ ((l + 1) * n))⁻¹) ^ p
  -- Pointwise, the step function `∑ c_l 1_{S_l}` lies below `G^p`.
  have hpoint : ∀ x, ∑ l ∈ Finset.range N, (S l).indicator (fun _ => c l) x ≤ G x ^ p := by
    intro x
    by_cases hx : ∃ j ∈ Finset.range N, x ∈ S j
    · obtain ⟨j, hj, hxj⟩ := hx
      rw [Finset.sum_eq_single_of_mem j hj fun l _ hlj => Set.indicator_of_notMem
        (fun hxl => Set.disjoint_left.1 (hdisj j l (Ne.symm hlj)) hxj hxl) _,
        Set.indicator_of_mem hxj]
      exact ENNReal.rpow_le_rpow (hG j (Finset.mem_range.1 hj) x hxj.1) (by linarith)
    · simp only [not_exists, not_and] at hx
      rw [Finset.sum_eq_zero fun l hl => Set.indicator_of_notMem (hx l hl) _]
      exact zero_le
  calc ∑ l ∈ Finset.range N,
        ENNReal.ofReal ((1 - ((2 : ℝ) ^ n)⁻¹) * (((2 : ℝ) ^ ((l + 1) * n))⁻¹) ^ (p - 1))
      = ∑ l ∈ Finset.range N,
          c l * ENNReal.ofReal ((2 : ℝ) ^ ((l + 1) * n) - 2 ^ (l * n)) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [c]
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith),
          ← ENNReal.ofReal_mul (by positivity), shell_identity]
    _ ≤ ∑ l ∈ Finset.range N, c l * volume (S l) :=
        Finset.sum_le_sum fun l _ => by gcongr; exact hvolS l
    _ = ∫⁻ x, ∑ l ∈ Finset.range N, (S l).indicator (fun _ => c l) x := by
        rw [lintegral_finsetSum _ fun l _ => measurable_const.indicator (hSmeas l)]
        exact Finset.sum_congr rfl fun l _ => (lintegral_indicator_const (hSmeas l) _).symm
    _ ≤ ∫⁻ x, G x ^ p := lintegral_mono hpoint

/-! ### The geometric series -/

/-- The terms `(2^{-(l+1)n})^{p-1}` form the geometric sequence `r^{l+1}` with
`r = (2^{-n})^{p-1}`. -/
theorem shell_term_eq_pow (l : ℕ) (p : ℝ) :
    (((2 : ℝ) ^ ((l + 1) * n))⁻¹) ^ (p - 1) = ((((2 : ℝ) ^ n)⁻¹) ^ (p - 1)) ^ (l + 1) := by
  have hx : (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹ := by positivity
  rw [mul_comm, pow_mul, ← inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul hx, mul_comm,
    Real.rpow_mul hx, Real.rpow_natCast]

/-- For `n ≥ 1` and `1 < p ≤ 2` the series `∑_{l ≥ 1} (2^{-ln})^{p-1}` converges
and is at least `2^{-(n+1)} p'`, where `p' = p/(p-1)`. The bound uses Bernoulli's
inequality `(2^n)^{p-1} ≤ 1 + (p-1)(2^n - 1)`. -/
theorem summable_and_le_tsum_shell (hn : 1 ≤ n) {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    Summable (fun l : ℕ => (((2 : ℝ) ^ ((l + 1) * n))⁻¹) ^ (p - 1)) ∧
      ((2 : ℝ) ^ (n + 1))⁻¹ * (p / (p - 1)) ≤
        ∑' l : ℕ, (((2 : ℝ) ^ ((l + 1) * n))⁻¹) ^ (p - 1) := by
  set x : ℝ := ((2 : ℝ) ^ n)⁻¹ with hxdef
  set r : ℝ := x ^ (p - 1) with hrdef
  have h2n : (2 : ℝ) ≤ 2 ^ n := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hr0 : 0 < r := Real.rpow_pos_of_pos hx0 _
  have hr1 : r < 1 := Real.rpow_lt_one hx0.le hx1 (by linarith)
  have hterm : (fun l : ℕ => (((2 : ℝ) ^ ((l + 1) * n))⁻¹) ^ (p - 1)) =
      fun l : ℕ => r * r ^ l := by
    funext l
    rw [shell_term_eq_pow, pow_succ']
  have hsum : Summable (fun l : ℕ => r * r ^ l) :=
    (summable_geometric_of_lt_one hr0.le hr1).mul_left r
  refine ⟨hterm ▸ hsum, ?_⟩
  rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1]
  -- Bernoulli: `r⁻¹ = (2^n)^{p-1} ≤ 1 + (p-1)(2^n - 1) ≤ 1 + (p-1) 2^n`.
  have hrinv : r⁻¹ = ((2 : ℝ) ^ n) ^ (p - 1) := by
    rw [hrdef, hxdef, Real.inv_rpow (by positivity), inv_inv]
  have hbern : ((2 : ℝ) ^ n) ^ (p - 1) ≤ 1 + (p - 1) * (2 ^ n - 1) := by
    have := rpow_one_add_le_one_add_mul_self (s := (2 : ℝ) ^ n - 1) (by linarith)
      (p := p - 1) (by linarith) (by linarith)
    simpa using this
  have hkey : 1 - r ≤ r * ((p - 1) * 2 ^ n) := by
    have hle : r⁻¹ ≤ 1 + (p - 1) * 2 ^ n := by
      rw [hrinv]
      nlinarith
    have h2 : r * r⁻¹ ≤ r * (1 + (p - 1) * 2 ^ n) := mul_le_mul_of_nonneg_left hle hr0.le
    rw [mul_inv_cancel₀ hr0.ne'] at h2
    nlinarith
  have hp1' : 0 < p - 1 := by linarith
  have h1r : 0 < 1 - r := by linarith
  calc ((2 : ℝ) ^ (n + 1))⁻¹ * (p / (p - 1))
      = (p / 2) * ((p - 1) * 2 ^ n)⁻¹ := by
        rw [pow_succ]
        field_simp
    _ ≤ ((p - 1) * 2 ^ n)⁻¹ := mul_le_of_le_one_left (by positivity) (by linarith)
    _ ≤ r * (1 - r)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ h1r]
        calc ((p - 1) * 2 ^ n)⁻¹ * (1 - r)
            ≤ ((p - 1) * 2 ^ n)⁻¹ * (r * ((p - 1) * 2 ^ n)) :=
              mul_le_mul_of_nonneg_left hkey (by positivity)
          _ = r := by field_simp

/-- The shell series dominates `2^{-(n+2)} p'`:
`∑_{l ≥ 1} (1 - 2^{-n}) (2^{-ln})^{p-1} ≥ 2^{-(n+2)} p'`. -/
theorem ofReal_le_tsum_shell (hn : 1 ≤ n) {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    ENNReal.ofReal (((2 : ℝ) ^ (n + 2))⁻¹ * (p / (p - 1))) ≤
      ∑' l : ℕ,
        ENNReal.ofReal ((1 - ((2 : ℝ) ^ n)⁻¹) * (((2 : ℝ) ^ ((l + 1) * n))⁻¹) ^ (p - 1)) := by
  obtain ⟨hsum, hle⟩ := summable_and_le_tsum_shell hn hp1 hp2
  have h2n : (2 : ℝ) ≤ 2 ^ n := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hhalf : (1 : ℝ) / 2 ≤ 1 - ((2 : ℝ) ^ n)⁻¹ := by
    have : ((2 : ℝ) ^ n)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) h2n
    linarith
  have hreal : ((2 : ℝ) ^ (n + 2))⁻¹ * (p / (p - 1)) ≤
      ∑' l : ℕ, (1 - ((2 : ℝ) ^ n)⁻¹) * (((2 : ℝ) ^ ((l + 1) * n))⁻¹) ^ (p - 1) := by
    rw [tsum_mul_left]
    have hp1' : 0 < p - 1 := by linarith
    calc ((2 : ℝ) ^ (n + 2))⁻¹ * (p / (p - 1))
        = 1 / 2 * (((2 : ℝ) ^ (n + 1))⁻¹ * (p / (p - 1))) := by
          rw [pow_succ 2 (n + 1)]
          ring
      _ ≤ (1 - ((2 : ℝ) ^ n)⁻¹) * ∑' l : ℕ, (((2 : ℝ) ^ ((l + 1) * n))⁻¹) ^ (p - 1) :=
          mul_le_mul hhalf hle (by positivity) (by linarith)
  calc ENNReal.ofReal (((2 : ℝ) ^ (n + 2))⁻¹ * (p / (p - 1)))
      ≤ ENNReal.ofReal
          (∑' l : ℕ, (1 - ((2 : ℝ) ^ n)⁻¹) * (((2 : ℝ) ^ ((l + 1) * n))⁻¹) ^ (p - 1)) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = ∑' l : ℕ,
          ENNReal.ofReal ((1 - ((2 : ℝ) ^ n)⁻¹) * (((2 : ℝ) ^ ((l + 1) * n))⁻¹) ^ (p - 1)) :=
        ENNReal.ofReal_tsum_of_nonneg (fun l => mul_nonneg (by linarith) (by positivity))
          (hsum.mul_left _)

/-- Finitely many scales suffice: there is `N`, depending only on `n` and `p`, such that
`G ≥ 2^{-ln}` on the interiors of `A_1, …, A_N` already gives `∫ G^p ≥ 2^{-(n+3)} p'`. -/
theorem exists_lintegral_rpow_ge (hn : 1 ≤ n) {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    ∃ N : ℕ, ∀ A : ℕ → Box (Fin n), Monotone A →
      (∀ l j, (A l).upper j - (A l).lower j = (2 : ℝ) ^ l) →
      ∀ G : (Fin n → ℝ) → ℝ≥0∞, (∀ l < N, ∀ x ∈ Box.Ioo (A (l + 1)),
        ENNReal.ofReal (((2 : ℝ) ^ ((l + 1) * n))⁻¹) ≤ G x) →
      ENNReal.ofReal (((2 : ℝ) ^ (n + 3))⁻¹ * (p / (p - 1))) ≤ ∫⁻ x, G x ^ p := by
  have hq : 0 < p / (p - 1) := div_pos (by linarith) (by linarith)
  have hlt : ENNReal.ofReal (((2 : ℝ) ^ (n + 3))⁻¹ * (p / (p - 1))) <
      ENNReal.ofReal (((2 : ℝ) ^ (n + 2))⁻¹ * (p / (p - 1))) := by
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    refine mul_lt_mul_of_pos_right ?_ hq
    exact inv_strictAnti₀ (by positivity) (pow_lt_pow_right₀ (by norm_num) (by omega))
  have h := hlt.trans_le (ofReal_le_tsum_shell hn hp1 hp2)
  rw [ENNReal.tsum_eq_iSup_nat, lt_iSup_iff] at h
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun A hA hside G hG =>
    hN.le.trans (sum_shell_le_lintegral_rpow hA hside hp1.le N hG)⟩

end OneParameter

/-! ## From integrals to operator norms -/

/-- If `∫ M^p ≥ a ∫ |f|^p` with `0 < ∫ |f|^p < ∞` and `‖M‖_p ≤ B ‖f‖_p`, then
`a^{1/p} ≤ B`. A function `M` that is not almost everywhere strongly measurable has
`‖M‖_p = ∞`, which is excluded by the second hypothesis. -/
theorem rpow_le_of_lintegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {p a B : ℝ}
    (hp : 1 < p) (ha : 0 < a) {M : α → ℝ≥0∞} {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (hV0 : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ ≠ 0) (hVtop : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ ≠ ∞)
    (hlow : ENNReal.ofReal a * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ ≤ ∫⁻ x, M x ^ p ∂μ)
    (hB : eLpNorm M (ENNReal.ofReal p) μ ≤ ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal p) μ) :
    a ^ (1 / p) ≤ B := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    linarith
  have hpr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (by linarith)
  have hq : (0 : ℝ) < 1 / p := div_pos one_pos (by linarith)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hf, hpr] at hB
  have hV1 : (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p) ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.2 hV0) hVtop).ne'
  have hV2 : (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hq.le hVtop
  by_cases hM : AEStronglyMeasurable M μ
  · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hM, hpr] at hB
    simp only [eNorm_eq_self] at hB
    have h1 := (ENNReal.rpow_le_rpow hlow hq.le).trans hB
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.ofReal_rpow_of_nonneg ha.le hq.le] at h1
    have h2 := (ENNReal.mul_le_mul_iff_left hV1 hV2).1 h1
    rcases ENNReal.ofReal_le_ofReal_iff'.1 h2 with h | h
    · exact h
    · exact absurd h (not_le.2 (Real.rpow_pos_of_pos ha _))
  · rw [eLpNorm_of_not_aestronglyMeasurable hM, top_le_iff] at hB
    exact absurd hB (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV2)

/-- The `p`th root keeps a fixed fraction of `(p')^k`: for `0 < c₀ ≤ 1` and `p > 1`,
`(c₀ (p')^k)^{1/p} ≥ c₀ (p'/2)^k`, since `(p')^{1/p'} ≤ 2` by `p' ≤ 2^{p'}`. -/
theorem le_rpow_one_div {c₀ p : ℝ} (k : ℕ) (hc0 : 0 < c₀) (hc1 : c₀ ≤ 1) (hp : 1 < p) :
    c₀ / 2 ^ k * (p / (p - 1)) ^ k ≤ (c₀ * (p / (p - 1)) ^ k) ^ (1 / p) := by
  have hp1 : 0 < p - 1 := by linarith
  have hp0 : 0 < p := by linarith
  set q := p / (p - 1) with hqdef
  clear_value q
  have hq1 : 1 ≤ q := by
    rw [hqdef, le_div_iff₀ hp1]
    linarith
  have hq0 : 0 < q := by linarith
  have hinv : 1 / p + 1 / q = 1 := by
    rw [hqdef]
    field_simp
    ring
  -- Bernoulli's inequality `1 + q ≤ 2^q` gives `q^{1/q} ≤ 2`.
  have hbern : q ≤ (2 : ℝ) ^ q := by
    have := one_add_mul_self_le_rpow_one_add (s := 1) (by norm_num) hq1
    norm_num at this
    linarith
  have hroot : q ^ (1 / q) ≤ 2 := by
    calc q ^ (1 / q) ≤ ((2 : ℝ) ^ q) ^ (1 / q) :=
          Real.rpow_le_rpow hq0.le hbern (by positivity)
      _ = 2 := by
          rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hq0.ne', Real.rpow_one]
  have hhalf : q / 2 ≤ q ^ (1 / p) := by
    have hsplit : q = q ^ (1 / p) * q ^ (1 / q) := by
      rw [← Real.rpow_add hq0, hinv, Real.rpow_one]
    have hpos : 0 ≤ q ^ (1 / p) := Real.rpow_nonneg hq0.le _
    calc q / 2 = q ^ (1 / p) * q ^ (1 / q) / 2 := by rw [← hsplit]
      _ ≤ q ^ (1 / p) * 2 / 2 := by gcongr
      _ = q ^ (1 / p) := by ring
  have hc : c₀ ≤ c₀ ^ (1 / p) := by
    calc c₀ = c₀ ^ (1 : ℝ) := (Real.rpow_one c₀).symm
      _ ≤ c₀ ^ (1 / p) := Real.rpow_le_rpow_of_exponent_ge hc0 hc1
          (by rw [div_le_one hp0]; linarith)
  have hpow : (q ^ k) ^ (1 / p) = (q ^ (1 / p)) ^ k := by
    rw [← Real.rpow_natCast q k, ← Real.rpow_mul hq0.le, mul_comm (k : ℝ) (1 / p),
      Real.rpow_mul hq0.le, Real.rpow_natCast (q ^ (1 / p)) k]
  rw [Real.mul_rpow hc0.le (by positivity), hpow]
  calc c₀ / 2 ^ k * q ^ k = c₀ * (q / 2) ^ k := by
        rw [div_pow]
        ring
    _ ≤ c₀ ^ (1 / p) * (q ^ (1 / p)) ^ k := by gcongr

/-! ## The tensor test -/

/-- The tensor test: testing tensor products of one-parameter functions. Let
`A^i_0 ⊆ A^i_1 ⊆ ⋯` be nested cubes with `ℓ(A^i_l) = 2^l` in the first `k` factors, and let
`Tᵢ` (`i ≥ k`) be sets of finite positive measure. Put `f = 1_{∏ᵢ Tᵢ}` with `Tᵢ = A^i_0` for
`i < k`. If `M(x) ≥ ∏_{i<k} 2^{-lᵢ dᵢ}` whenever `xᵢ ∈ int A^i_{lᵢ}` (`1 ≤ lᵢ ≤ N + 1`) and
`xᵢ ∈ Tᵢ` (`i ≥ k`), then `‖M‖_p ≤ B ‖f‖_p` forces `B ≥ c (p')^k` with
`c = 2^{-k} ∏ᵢ 2^{-(dᵢ+3)}`. Here `N` depends only on `d`, `k` and `p`. -/
theorem tensor_test {m : ℕ} {d : Fin m → ℕ} (hd : ∀ i, 0 < d i) {k : ℕ} (hk : k ≤ m)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    ∃ N : ℕ, ∀ A : ∀ i, ℕ → Box (Fin (d i)), (∀ i, Monotone (A i)) →
      (∀ i l j, (A i l).upper j - (A i l).lower j = (2 : ℝ) ^ l) →
      ∀ T : ∀ i, Set (Fin (d i) → ℝ),
      (∀ i : Fin m, (i : ℕ) < k → T i = (A i 0 : Set (Fin (d i) → ℝ))) →
      (∀ i, MeasurableSet (T i)) →
      (∀ i, volume (T i) ≠ 0) → (∀ i, volume (T i) ≠ ∞) →
      ∀ M : Point d → ℝ≥0∞,
      (∀ (x : Point d) (c : Fin m → Fin (N + 1)),
        (∀ i : Fin m, (i : ℕ) < k →
          (fun j => x (finSigmaFinEquiv ⟨i, j⟩)) ∈ Box.Ioo (A i ((c i : ℕ) + 1))) →
        (∀ i : Fin m, k ≤ (i : ℕ) → (fun j => x (finSigmaFinEquiv ⟨i, j⟩)) ∈ T i) →
        ∏ i : Fin m, (if (i : ℕ) < k then
          ENNReal.ofReal (((2 : ℝ) ^ (((c i : ℕ) + 1) * d i))⁻¹) else 1) ≤ M x) →
      ∀ B : ℝ, eLpNorm M (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal B *
            eLpNorm ((blockProd T).indicator fun _ => (1 : ℝ)) (ENNReal.ofReal p) volume →
      (∏ i, ((2 : ℝ) ^ (d i + 3))⁻¹) / 2 ^ k * (p / (p - 1)) ^ k ≤ B := by
  choose Nf hNf using fun i => exists_lintegral_rpow_ge (hd i) hp1 hp2
  refine ⟨∑ i, Nf i, ?_⟩
  intro A hA hside T hTA hTm hT0 hTtop M hM B hB
  have hNi : ∀ i, Nf i ≤ ∑ i, Nf i := fun i =>
    Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  have hp0 : (0 : ℝ) < p := by linarith
  have hq : 0 < p / (p - 1) := div_pos hp0 (by linarith)
  -- The one-parameter factors: a supremum over the scales `1, …, N + 1` in the first `k`
  -- factors, and `1_{Tᵢ}` in the others.
  obtain ⟨term, hterm⟩ : ∃ term : ∀ i, Fin (∑ i, Nf i + 1) → (Fin (d i) → ℝ) → ℝ≥0∞,
      ∀ i l y, term i l y = if (i : ℕ) < k then
        (Box.Ioo (A i ((l : ℕ) + 1))).indicator
          (fun _ => ENNReal.ofReal (((2 : ℝ) ^ (((l : ℕ) + 1) * d i))⁻¹)) y
      else (T i).indicator (fun _ => 1) y := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ∀ i, (Fin (d i) → ℝ) → ℝ≥0∞, ∀ i y, F i y = ⨆ l, term i l y :=
    ⟨_, fun _ _ => rfl⟩
  have hFmeas : ∀ i, Measurable (F i) := by
    intro i
    have : F i = fun y => ⨆ l, term i l y := funext (hF i)
    rw [this]
    refine Measurable.iSup fun l => ?_
    have : term i l = fun y => term i l y := rfl
    rw [this]
    simp_rw [hterm]
    by_cases hi : (i : ℕ) < k
    · simp only [hi, ↓reduceIte]
      exact measurable_const.indicator (measurableSet_box_Ioo _)
    · simp only [hi, ↓reduceIte]
      exact measurable_const.indicator (hTm i)
  -- Pointwise `∏ᵢ Fᵢ(xᵢ) ≤ M(x)`: each supremum is attained at some scale.
  have hpoint : ∀ x : Point d, ∏ i, F i (fun j => x (finSigmaFinEquiv ⟨i, j⟩)) ≤ M x := by
    intro x
    have hex : ∀ i, ∃ l, term i l (fun j => x (finSigmaFinEquiv ⟨i, j⟩)) =
        ⨆ l, term i l (fun j => x (finSigmaFinEquiv ⟨i, j⟩)) :=
      fun i => exists_eq_ciSup_of_finite
    choose c hc using hex
    simp_rw [hF, ← hc]
    by_cases hall : (∀ i : Fin m, (i : ℕ) < k →
        (fun j => x (finSigmaFinEquiv ⟨i, j⟩)) ∈ Box.Ioo (A i ((c i : ℕ) + 1))) ∧
        (∀ i : Fin m, k ≤ (i : ℕ) → (fun j => x (finSigmaFinEquiv ⟨i, j⟩)) ∈ T i)
    · refine le_trans (le_of_eq (Finset.prod_congr rfl fun i _ => ?_)) (hM x c hall.1 hall.2)
      rw [hterm]
      by_cases hi : (i : ℕ) < k
      · simp only [hi, ↓reduceIte]
        exact Set.indicator_of_mem (hall.1 i hi) _
      · simp only [hi, ↓reduceIte]
        exact Set.indicator_of_mem (hall.2 i (not_lt.1 hi)) _
    · have hzero : ∃ i, term i (c i) (fun j => x (finSigmaFinEquiv ⟨i, j⟩)) = 0 := by
        rcases not_and_or.1 hall with h | h
        · simp only [not_forall] at h
          obtain ⟨i, hi, hx⟩ := h
          refine ⟨i, ?_⟩
          rw [hterm]
          simp only [hi, ↓reduceIte]
          exact Set.indicator_of_notMem hx _
        · simp only [not_forall] at h
          obtain ⟨i, hi, hx⟩ := h
          refine ⟨i, ?_⟩
          rw [hterm]
          simp only [not_lt.2 hi, ↓reduceIte]
          exact Set.indicator_of_notMem hx _
      obtain ⟨i, hi⟩ := hzero
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hi]
      exact zero_le
  -- Tonelli: `∏ᵢ ∫ Fᵢ^p ≤ ∫ M^p`.
  have hint : ∏ i, ∫⁻ y, F i y ^ p ≤ ∫⁻ x, M x ^ p := by
    have h := lintegral_prod_blocks (d := d) (F := fun i y => F i y ^ p)
      fun i => (hFmeas i).pow_const p
    beta_reduce at h
    rw [← h]
    refine lintegral_mono fun x => ?_
    rw [ENNReal.prod_rpow_of_nonneg hp0.le]
    exact ENNReal.rpow_le_rpow (hpoint x) hp0.le
  -- The factor bounds: the one-parameter test for `i < k`, and `∫ 1_{Tᵢ} = |Tᵢ|` otherwise.
  have hfac : ∀ i, ENNReal.ofReal (((2 : ℝ) ^ (d i + 3))⁻¹ *
      (if (i : ℕ) < k then p / (p - 1) else 1)) * volume (T i) ≤ ∫⁻ y, F i y ^ p := by
    intro i
    by_cases hi : (i : ℕ) < k
    · rw [hTA i hi, (volume_of_side (hside i 0)).1]
      simp only [hi, ↓reduceIte, zero_mul, pow_zero, ENNReal.ofReal_one, mul_one]
      refine hNf i (A i) (hA i) (hside i) (F i) fun l hl y hy => ?_
      rw [hF]
      refine le_iSup_of_le ⟨l, by have := hNi i; omega⟩ ?_
      rw [hterm]
      simp only [hi, ↓reduceIte]
      rw [Set.indicator_of_mem hy]
    · have hFi : ∀ y, F i y ^ p = (T i).indicator (fun _ => 1) y := by
        intro y
        rw [hF]
        simp_rw [hterm]
        simp only [hi, ↓reduceIte]
        rw [ciSup_const]
        by_cases hy : y ∈ T i
        · simp [hy]
        · simp [hy, ENNReal.zero_rpow_of_pos hp0]
      simp_rw [hFi]
      rw [lintegral_indicator_const (hTm i), one_mul]
      simp only [hi, ↓reduceIte, mul_one]
      exact mul_le_of_le_one_left zero_le
        (ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)))
  -- The lower bound for each free factor gives the product lower bound.
  have hprod : ENNReal.ofReal ((∏ i, ((2 : ℝ) ^ (d i + 3))⁻¹) * (p / (p - 1)) ^ k) *
      volume (blockProd T) ≤ ∫⁻ x, M x ^ p := by
    calc ENNReal.ofReal ((∏ i, ((2 : ℝ) ^ (d i + 3))⁻¹) * (p / (p - 1)) ^ k) *
          volume (blockProd T)
        = ∏ i, (ENNReal.ofReal (((2 : ℝ) ^ (d i + 3))⁻¹ *
            (if (i : ℕ) < k then p / (p - 1) else 1)) * volume (T i)) := by
          rw [Finset.prod_mul_distrib, volume_blockProd hTm, ← ENNReal.ofReal_prod_of_nonneg
            fun i _ => mul_nonneg (by positivity) (by split_ifs <;> positivity)]
          congr 2
          rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one,
            mul_one, Fin.card_filter_val_lt, min_eq_right hk]
      _ ≤ ∏ i, ∫⁻ y, F i y ^ p := Finset.prod_le_prod fun i _ => hfac i
      _ ≤ ∫⁻ x, M x ^ p := hint
  have hfint : ∫⁻ x, ‖(blockProd T).indicator (fun _ => (1 : ℝ)) x‖ₑ ^ p =
      volume (blockProd T) := by
    have h : ∀ x, ‖(blockProd T).indicator (fun _ => (1 : ℝ)) x‖ₑ ^ p =
        (blockProd T).indicator (fun _ => (1 : ℝ≥0∞)) x := by
      intro x
      by_cases hx : x ∈ blockProd T
      · simp [hx]
      · simp [hx, ENNReal.zero_rpow_of_pos hp0]
    simp_rw [h]
    rw [lintegral_indicator_const (measurableSet_blockProd hTm), one_mul]
  have hc0 : 0 < ∏ i, ((2 : ℝ) ^ (d i + 3))⁻¹ := Finset.prod_pos fun i _ => by positivity
  have hc1 : ∏ i, ((2 : ℝ) ^ (d i + 3))⁻¹ ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => by positivity)
      fun i _ => inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  have hroot := rpow_le_of_lintegral_le hp1 (mul_pos hc0 (pow_pos hq k))
    (measurable_const.indicator (measurableSet_blockProd hTm)).aestronglyMeasurable
    (by rw [hfint, volume_blockProd hTm]; exact Finset.prod_ne_zero_iff.2 fun i _ => hT0 i)
    (by rw [hfint, volume_blockProd hTm]; exact ENNReal.prod_ne_top fun i _ => hTtop i)
    (by rw [hfint]; exact hprod) hB
  exact (le_rpow_one_div k hc0 hc1 hp1).trans hroot

/-! ## Rectangles, boundaries and countable families -/

section Families

variable {m : ℕ} {d : Fin m → ℕ}

/-- The open convention: `openRectangle R` is the product of the open boxes. -/
theorem openRectangle_eq_blockProd (R : Rectangle d) :
    openRectangle R = blockProd fun i => Box.Ioo (R i) := by
  ext x
  simp only [openRectangle, blockProd, Set.mem_ofPred_eq, mem_box_Ioo]

theorem measurableSet_rectangle (R : Rectangle d) : MeasurableSet (rectangle R) := by
  rw [rectangle_eq_blockProd]
  exact measurableSet_blockProd fun i => Weighted.measurableSet_box _

theorem measurableSet_openRectangle (R : Rectangle d) : MeasurableSet (openRectangle R) := by
  rw [openRectangle_eq_blockProd]
  exact measurableSet_blockProd fun i => measurableSet_box_Ioo _

/-- `|R| = ∏ᵢ ∏ⱼ (upperᵢⱼ - lowerᵢⱼ)`. -/
theorem volume_rectangle_eq (R : Rectangle d) :
    volume (rectangle R) = ∏ i, ∏ j, ENNReal.ofReal ((R i).upper j - (R i).lower j) := by
  rw [rectangle_eq_blockProd, volume_blockProd fun i => Weighted.measurableSet_box _]
  simp only [volume_box]

theorem volume_rectangle_ne_zero (R : Rectangle d) : volume (rectangle R) ≠ 0 := by
  rw [rectangle_eq_blockProd, volume_blockProd fun i => Weighted.measurableSet_box _]
  exact Finset.prod_ne_zero_iff.2 fun i _ => volume_box_ne_zero _

theorem volume_rectangle_ne_top (R : Rectangle d) : volume (rectangle R) ≠ ∞ := by
  rw [rectangle_eq_blockProd, volume_blockProd fun i => Weighted.measurableSet_box _]
  exact ENNReal.prod_ne_top fun i _ => volume_box_ne_top _

theorem volume_openRectangle_ne_zero (R : Rectangle d) : volume (openRectangle R) ≠ 0 := by
  rw [openRectangle_eq_blockProd, volume_blockProd fun i => measurableSet_box_Ioo _]
  exact Finset.prod_ne_zero_iff.2 fun i _ => volume_box_Ioo_ne_zero _

theorem volume_openRectangle_ne_top (R : Rectangle d) : volume (openRectangle R) ≠ ∞ := by
  rw [openRectangle_eq_blockProd, volume_blockProd fun i => measurableSet_box_Ioo _]
  exact ENNReal.prod_ne_top fun i _ => volume_box_Ioo_ne_top _

/-- An open rectangle differs from the closed-open rectangle with the same boxes by a null
set, its boundary. -/
theorem openRectangle_ae_eq (R : Rectangle d) : openRectangle R =ᵐ[volume] rectangle R := by
  have hvol : volume (openRectangle R) = volume (rectangle R) := by
    rw [openRectangle_eq_blockProd, rectangle_eq_blockProd,
      volume_blockProd fun i => measurableSet_box_Ioo _,
      volume_blockProd fun i => Weighted.measurableSet_box _]
    exact Finset.prod_congr rfl fun i _ => by rw [volume_box_Ioo, volume_box]
  refine ae_eq_of_subset_of_measure_ge (fun x hx i j => ⟨(hx i j).1, (hx i j).2.le⟩) hvol.ge
    (measurableSet_openRectangle R).nullMeasurableSet (volume_rectangle_ne_top R)

/-- Averages over an open rectangle and over the closed-open rectangle agree. -/
theorem average_openRectangle (R : Rectangle d) (f : Point d → ℝ≥0∞) :
    (∫⁻ y in openRectangle R, f y) / volume (openRectangle R) =
      (∫⁻ y in rectangle R, f y) / volume (rectangle R) := by
  rw [setLIntegral_congr (openRectangle_ae_eq R), measure_congr (openRectangle_ae_eq R)]

/-- The maximal function of a countable family is measurable: it is a countable supremum of
multiples of indicators of measurable sets. -/
theorem measurable_setAverageMaximal {μ : Measure (Point d)}
    {S : Rectangle d → Set (Point d)} (hS : ∀ R, MeasurableSet (S R))
    {G : Set (Rectangle d)} (hG : G.Countable) (f : Point d → ℝ) :
    Measurable (setAverageMaximal μ S G f) := by
  have h : setAverageMaximal μ S G f = fun x => ⨆ R ∈ G,
      (S R).indicator (fun _ => (∫⁻ y in S R, ENNReal.ofReal |f y| ∂μ) / μ (S R)) x := by
    funext x
    unfold setAverageMaximal
    refine iSup_congr fun R => iSup_congr fun _ => ?_
    by_cases hx : x ∈ S R
    · rw [Set.indicator_of_mem hx, iSup_pos hx]
    · rw [Set.indicator_of_notMem hx, iSup_neg hx, bot_eq_zero]
  rw [h]
  exact Measurable.biSup _ hG fun R _ => measurable_const.indicator (hS R)

/-- The maximal function increases with the family. -/
theorem setAverageMaximal_mono {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)}
    {G G' : Set (Rectangle d)} (h : G ⊆ G') (f : Point d → ℝ) (x : Point d) :
    setAverageMaximal μ S G f x ≤ setAverageMaximal μ S G' f x :=
  biSup_mono fun _ hR => h hR

/-- The cubes of one scale of a grid are pairwise disjoint and have nonempty interiors, so
there are countably many of them. -/
theorem countable_cubes {n : ℕ} (D : CubeGrid n) (l : ℤ) : (D.cubes l).Countable := by
  refine Set.PairwiseDisjoint.countable_of_nonempty_interior
    (show (D.cubes l).PairwiseDisjoint (fun Q : Box (Fin n) => (Q : Set (Fin n → ℝ))) from
      D.pairwise_disjoint l) fun Q _ => ?_
  have hopen : IsOpen (Box.Ioo Q) := by
    show IsOpen (Set.pi Set.univ fun j => Set.Ioo (Q.lower j) (Q.upper j))
    exact isOpen_set_pi Set.finite_univ fun j _ => isOpen_Ioo
  refine ⟨fun j => (Q.lower j + Q.upper j) / 2,
    interior_maximal (Box.Ioo_subset_coe Q) hopen ?_⟩
  rw [mem_box_Ioo]
  intro j
  have := Q.lower_lt_upper j
  constructor <;> linarith

/-- A product of dyadic grids has countably many rectangles. -/
theorem countable_gridRectangles (D : ∀ i, CubeGrid (d i)) : (gridRectangles D).Countable := by
  have h : gridRectangles D = {R : Rectangle d | ∀ i, R i ∈ ⋃ l, (D i).cubes l} := by
    ext R
    simp only [gridRectangles, Set.mem_iUnion, Set.mem_ofPred_eq]
  rw [h]
  exact Set.countable_pi fun i => Set.countable_iUnion fun l => countable_cubes (D i) l

end Families

/-! ## Concentric halves and centred cubes -/

section Halves

/-- The concentric half `½Q` of a box `Q`: the same centre and half the side lengths. -/
noncomputable def halfBox {n : ℕ} (Q : Box (Fin n)) : Box (Fin n) :=
  ⟨fun l => (3 * Q.lower l + Q.upper l) / 4, fun l => (Q.lower l + 3 * Q.upper l) / 4,
    fun l => by have := Q.lower_lt_upper l; linarith⟩

/-- The cube of side `s` centred at `y`; its open box is `∏ₗ (yₗ - s/2, yₗ + s/2)`. -/
noncomputable def centredBox {n : ℕ} (y : Fin n → ℝ) {s : ℝ} (hs : 0 < s) : Box (Fin n) :=
  ⟨fun l => y l - s / 2, fun l => y l + s / 2, fun l => by linarith⟩

variable {m : ℕ} {d : Fin m → ℕ}

/-- The concentric half `½Q = ∏ᵢ ½Qᵢ` of a rectangle. -/
noncomputable def halfRect (Q : Rectangle d) : Rectangle d := fun i => halfBox (Q i)

theorem rectangle_halfRect_subset (Q : Rectangle d) :
    rectangle (halfRect Q) ⊆ rectangle Q := by
  intro x hx i j
  have h := hx i j
  have := (Q i).lower_lt_upper j
  simp only [halfRect, halfBox] at h
  constructor <;> linarith [h.1, h.2]

/-- `|Q| = 2^{d₁+⋯+d_m} |½Q|`. -/
theorem volume_rectangle_halfRect (Q : Rectangle d) :
    volume (rectangle Q) =
      ENNReal.ofReal ((2 : ℝ) ^ ∑ i, d i) * volume (rectangle (halfRect Q)) := by
  rw [volume_rectangle_eq, volume_rectangle_eq, ← Finset.prod_pow_eq_pow_sum,
    ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Fin.prod_const (d i) (2 : ℝ), ENNReal.ofReal_prod_of_nonneg fun _ _ => by norm_num,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  simp only [halfRect, halfBox]
  ring

end Halves

/-! ## The splitting `ℝ^d = ℝ^{d'} × ℝ^{d''}`

For `m = k + n` factors, `d'` lists the dimensions of the first `k` factors and `d''` those of
the remaining `n`. A point of `ℝ^d` is the pair `(x', y)` of its first `k` and its last `n`
coordinate blocks (`splitPoint`); this identification preserves Lebesgue measure. The
rectangle with factors `R'` followed by `R''` is `joinRect d R' R''`, and
`(G ⊗ H)(x', y) = G(x') H(y)` is `tensor d G H`. -/

section Split

variable {k n : ℕ}

/-- The dimensions `d'` of the first `k` factors. -/
abbrev firstDims (d : Fin (k + n) → ℕ) : Fin k → ℕ := fun i => d (Fin.castAdd n i)

/-- The dimensions `d''` of the remaining `n` factors. -/
abbrev lastDims (d : Fin (k + n) → ℕ) : Fin n → ℕ := fun j => d (Fin.natAdd k j)

theorem flattenCoordinates_symm_apply {m : ℕ} (d : Fin m → ℕ) (x : Point d) (i : Fin m)
    (j : Fin (d i)) :
    (_root_.Zygmund.Dyadic.Geometry.flattenCoordinates d).symm x i j = x (finSigmaFinEquiv ⟨i, j⟩) := by
  conv_rhs => rw [← (_root_.Zygmund.Dyadic.Geometry.flattenCoordinates d).apply_symm_apply x]
  rw [_root_.Zygmund.Dyadic.Geometry.flattenCoordinates_apply]

variable (d : Fin (k + n) → ℕ)

/-- The splitting `x ↦ (x', y)` of `ℝ^d` into its first `k` and its last `n` coordinate
blocks. -/
noncomputable def splitPoint : Point d ≃ᵐ Point (firstDims d) × Point (lastDims d) :=
  (_root_.Zygmund.Dyadic.Geometry.flattenCoordinates d).symm.trans <|
    (MeasurableEquiv.piCongrLeft (fun b : Fin (k + n) => Fin (d b) → ℝ)
      finSumFinEquiv).symm.trans <|
    (MeasurableEquiv.sumPiEquivProdPi
      (fun a : Fin k ⊕ Fin n => Fin (d (finSumFinEquiv a)) → ℝ)).trans <|
    MeasurableEquiv.prodCongr (_root_.Zygmund.Dyadic.Geometry.flattenCoordinates (firstDims d))
      (_root_.Zygmund.Dyadic.Geometry.flattenCoordinates (lastDims d))

/-- The splitting preserves Lebesgue measure: `|E| = (|·| ⊗ |·|)(E)` under `x ↦ (x', y)`. -/
theorem measurePreserving_splitPoint : MeasurePreserving (splitPoint d) volume volume := by
  unfold splitPoint
  simp only [MeasurableEquiv.coe_trans]
  refine MeasurePreserving.comp (μb := volume) ?_
    ((_root_.Zygmund.Dyadic.Geometry.volume_preserving_flattenCoordinates d).symm _)
  refine MeasurePreserving.comp (μb := volume) ?_
    ((volume_measurePreserving_piCongrLeft (fun b : Fin (k + n) => Fin (d b) → ℝ)
      finSumFinEquiv).symm _)
  refine MeasurePreserving.comp (μb := volume) ?_
    (measurePreserving_sumPiEquivProdPi (fun _ => volume))
  exact (_root_.Zygmund.Dyadic.Geometry.volume_preserving_flattenCoordinates _).prod
    (_root_.Zygmund.Dyadic.Geometry.volume_preserving_flattenCoordinates _)

variable {d}

/-- The coordinates of `x'`: the `i`th block of `x'` is the `i`th block of `x`. -/
theorem splitPoint_fst (x : Point d) (i : Fin k) (j : Fin (firstDims d i)) :
    (splitPoint d x).1 (finSigmaFinEquiv ⟨i, j⟩) =
      x (finSigmaFinEquiv ⟨Fin.castAdd n i, j⟩) := by
  change _root_.Zygmund.Dyadic.Geometry.flattenCoordinates (firstDims d)
    (fun i => (_root_.Zygmund.Dyadic.Geometry.flattenCoordinates d).symm x (Fin.castAdd n i))
    (finSigmaFinEquiv ⟨i, j⟩) = _
  rw [_root_.Zygmund.Dyadic.Geometry.flattenCoordinates_apply, flattenCoordinates_symm_apply]

/-- The coordinates of `y`: the `j`th block of `y` is the `(k + j)`th block of `x`. -/
theorem splitPoint_snd (x : Point d) (j : Fin n) (l : Fin (lastDims d j)) :
    (splitPoint d x).2 (finSigmaFinEquiv ⟨j, l⟩) =
      x (finSigmaFinEquiv ⟨Fin.natAdd k j, l⟩) := by
  change _root_.Zygmund.Dyadic.Geometry.flattenCoordinates (lastDims d)
    (fun j => (_root_.Zygmund.Dyadic.Geometry.flattenCoordinates d).symm x (Fin.natAdd k j))
    (finSigmaFinEquiv ⟨j, l⟩) = _
  rw [_root_.Zygmund.Dyadic.Geometry.flattenCoordinates_apply, flattenCoordinates_symm_apply]

variable (d)

/-- The rectangle `R' × R''` of `ℝ^d` with first factors `R'` and remaining factors `R''`. -/
def joinRect (R' : Rectangle (firstDims d)) (R'' : Rectangle (lastDims d)) : Rectangle d :=
  fun i => Fin.addCases (motive := fun i => Box (Fin (d i))) R' R'' i

/-- The tensor product `(G ⊗ H)(x', y) = G(x') H(y)`. -/
noncomputable def tensor {β : Type*} [Mul β] (G : Point (firstDims d) → β) (H : Point (lastDims d) → β)
    (x : Point d) : β :=
  G (splitPoint d x).1 * H (splitPoint d x).2

/-- Evaluate a tensor product at its two coordinate blocks. -/
theorem tensor_apply {β : Type*} [Mul β] (G : Point (firstDims d) → β)
    (H : Point (lastDims d) → β) (x : Point d) :
    tensor d G H x = G (splitPoint d x).1 * H (splitPoint d x).2 :=
  (rfl)

variable {d}

@[simp] theorem joinRect_castAdd (R' : Rectangle (firstDims d)) (R'' : Rectangle (lastDims d))
    (i : Fin k) : joinRect d R' R'' (Fin.castAdd n i) = R' i := by
  simp [joinRect]

@[simp] theorem joinRect_natAdd (R' : Rectangle (firstDims d)) (R'' : Rectangle (lastDims d))
    (j : Fin n) : joinRect d R' R'' (Fin.natAdd k j) = R'' j := by
  simp [joinRect]

/-- `R' × R''` with the closed-open convention is the preimage of `R' × R''` under the
splitting. -/
theorem rectangle_joinRect (R' : Rectangle (firstDims d)) (R'' : Rectangle (lastDims d)) :
    rectangle (joinRect d R' R'') =
      splitPoint d ⁻¹' (rectangle R' ×ˢ rectangle R'') := by
  ext x
  simp only [rectangle, Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq, splitPoint_fst,
    splitPoint_snd]
  constructor
  · intro h
    exact ⟨fun i j => by simpa only [joinRect_castAdd] using h (Fin.castAdd n i) j,
      fun i j => by simpa only [joinRect_natAdd] using h (Fin.natAdd k i) j⟩
  · rintro ⟨h1, h2⟩ i
    exact Fin.addCases (fun i j => by simpa only [joinRect_castAdd] using h1 i j)
      (fun i j => by simpa only [joinRect_natAdd] using h2 i j) i

/-- The open rectangle `R' × R''` is the preimage of the product of the open rectangles. -/
theorem openRectangle_joinRect (R' : Rectangle (firstDims d)) (R'' : Rectangle (lastDims d)) :
    openRectangle (joinRect d R' R'') =
      splitPoint d ⁻¹' (openRectangle R' ×ˢ openRectangle R'') := by
  ext x
  simp only [openRectangle, Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq, splitPoint_fst,
    splitPoint_snd]
  constructor
  · intro h
    exact ⟨fun i j => by simpa only [joinRect_castAdd] using h (Fin.castAdd n i) j,
      fun i j => by simpa only [joinRect_natAdd] using h (Fin.natAdd k i) j⟩
  · rintro ⟨h1, h2⟩ i
    exact Fin.addCases (fun i j => by simpa only [joinRect_castAdd] using h1 i j)
      (fun i j => by simpa only [joinRect_natAdd] using h2 i j) i

variable (d)

/-- `|{x : (x', y) ∈ A' × A''}| = |A'| |A''|`. -/
theorem volume_splitPoint_preimage (A' : Set (Point (firstDims d)))
    (A'' : Set (Point (lastDims d))) :
    volume (splitPoint d ⁻¹' (A' ×ˢ A'')) = volume A' * volume A'' := by
  rw [(measurePreserving_splitPoint d).measure_preimage_equiv, Measure.volume_eq_prod,
    Measure.prod_prod]

variable {d}

/-- Tonelli's theorem over `A' × A''`: `∫_{A' × A''} G ⊗ H = (∫_{A'} G)(∫_{A''} H)`. -/
theorem setLIntegral_tensor {A' : Set (Point (firstDims d))} {A'' : Set (Point (lastDims d))}
    {G : Point (firstDims d) → ℝ≥0∞} {H : Point (lastDims d) → ℝ≥0∞}
    (hG : AEMeasurable G (volume.restrict A')) (hH : AEMeasurable H (volume.restrict A'')) :
    ∫⁻ x in splitPoint d ⁻¹' (A' ×ˢ A''), tensor d G H x =
      (∫⁻ y in A', G y) * ∫⁻ z in A'', H z := by
  simp only [tensor]
  rw [(measurePreserving_splitPoint d).setLIntegral_comp_preimage_emb
      (splitPoint d).measurableEmbedding
      (fun w : Point (firstDims d) × Point (lastDims d) => G w.1 * H w.2),
    Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact lintegral_prod_mul hG hH

/-- The average of `|g ⊗ 1_B|` over `A' × A''`, for `A'' ⊆ B`, is the average of `|g|`
over `A'`. -/
theorem average_tensor_indicator {A' : Set (Point (firstDims d))}
    {A'' B : Set (Point (lastDims d))} (h0 : volume A'' ≠ 0)
    (htop : volume A'' ≠ ∞) (hB : MeasurableSet B) (hAB : A'' ⊆ B)
    {g : Point (firstDims d) → ℝ} (hg : AEMeasurable g volume) :
    (∫⁻ x in splitPoint d ⁻¹' (A' ×ˢ A''),
        ENNReal.ofReal |tensor d g (B.indicator fun _ => 1) x|) /
        volume (splitPoint d ⁻¹' (A' ×ˢ A'')) =
      (∫⁻ y in A', ENNReal.ofReal |g y|) / volume A' := by
  have hpt : ∀ x, ENNReal.ofReal |tensor d g (B.indicator fun _ => (1 : ℝ)) x| =
      tensor d (fun y => ENNReal.ofReal |g y|) (B.indicator fun _ => 1) x := by
    intro x
    simp only [tensor]
    by_cases hx : (splitPoint d x).2 ∈ B <;> simp [hx]
  simp_rw [hpt]
  have hG : AEMeasurable (fun y => ENNReal.ofReal |g y|) (volume.restrict A') :=
    (continuous_abs.measurable.comp_aemeasurable hg).ennreal_ofReal.restrict
  rw [setLIntegral_tensor hG (measurable_const.indicator hB).aemeasurable,
    lintegral_indicator_const hB, one_mul, Measure.restrict_apply hB, Set.inter_eq_right.2 hAB,
    volume_splitPoint_preimage, ENNReal.mul_div_mul_right _ _ h0 htop]

/-- `‖G ⊗ 1_A‖_p = ‖G‖_p |A|^{1/p}` for nonnegative `G`. -/
theorem eLpNorm_tensor_indicator {G : Point (firstDims d) → ℝ≥0∞} (hG : AEMeasurable G volume)
    {A : Set (Point (lastDims d))} (hA : MeasurableSet A) {p : ℝ} (hp : 0 < p) :
    eLpNorm (tensor d G (A.indicator fun _ => 1)) (ENNReal.ofReal p) volume =
      eLpNorm G (ENNReal.ofReal p) volume * volume A ^ (1 / p) := by
  have hP0 : ENNReal.ofReal p ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact hp
  have hPr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hprod : AEMeasurable (fun w : Point (firstDims d) × Point (lastDims d) =>
      G w.1 * A.indicator (fun _ => (1 : ℝ≥0∞)) w.2) volume := by
    rw [Measure.volume_eq_prod]
    exact (hG.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      ((measurable_const.indicator hA).comp measurable_snd).aemeasurable
  have hT : AEMeasurable (tensor d G (A.indicator fun _ => 1)) volume :=
    hprod.comp_quasiMeasurePreserving (measurePreserving_splitPoint d).quasiMeasurePreserving
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hP0 ENNReal.ofReal_ne_top hT.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hP0 ENNReal.ofReal_ne_top hG.aestronglyMeasurable,
    hPr]
  simp only [eNorm_eq_self]
  have hind : ∀ z, (A.indicator (fun _ => (1 : ℝ≥0∞)) z) ^ p = A.indicator (fun _ => 1) z := by
    intro z
    by_cases hz : z ∈ A <;> simp [hz, ENNReal.zero_rpow_of_pos hp]
  have h1 : ∫⁻ x, tensor d G (A.indicator fun _ => 1) x ^ p =
      ∫⁻ w : Point (firstDims d) × Point (lastDims d),
        G w.1 ^ p * A.indicator (fun _ => 1) w.2 := by
    rw [← (measurePreserving_splitPoint d).lintegral_comp_emb
      (splitPoint d).measurableEmbedding]
    refine lintegral_congr fun x => ?_
    simp only [tensor]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, hind]
  rw [h1, Measure.volume_eq_prod,
    lintegral_prod_mul (hG.pow_const p) (measurable_const.indicator hA).aemeasurable,
    lintegral_indicator_const hA, one_mul,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / p)]

/-- `g ⊗ 1_A` is almost everywhere strongly measurable when `g` is. -/
theorem aestronglyMeasurable_tensor_indicator {g : Point (firstDims d) → ℝ}
    (hg : AEStronglyMeasurable g volume) {A : Set (Point (lastDims d))} (hA : MeasurableSet A) :
    AEStronglyMeasurable (tensor d g (A.indicator fun _ => (1 : ℝ))) volume := by
  have hprod : AEStronglyMeasurable (fun w : Point (firstDims d) × Point (lastDims d) =>
      g w.1 * A.indicator (fun _ => (1 : ℝ)) w.2) volume := by
    rw [Measure.volume_eq_prod]
    exact (hg.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      ((measurable_const.indicator hA).comp measurable_snd).aestronglyMeasurable
  exact hprod.comp_measurePreserving (measurePreserving_splitPoint d)

/-- `‖g ⊗ 1_A‖_p = ‖g‖_p |A|^{1/p}`. -/
theorem eLpNorm_tensor_indicator_real {g : Point (firstDims d) → ℝ}
    (hg : AEStronglyMeasurable g volume) {A : Set (Point (lastDims d))} (hA : MeasurableSet A)
    {p : ℝ} (hp : 0 < p) :
    eLpNorm (tensor d g (A.indicator fun _ => (1 : ℝ))) (ENNReal.ofReal p) volume =
      eLpNorm g (ENNReal.ofReal p) volume * volume A ^ (1 / p) := by
  have h : (fun x => ‖tensor d g (A.indicator fun _ => (1 : ℝ)) x‖ₑ) =
      tensor d (fun y => ‖g y‖ₑ) (A.indicator fun _ => 1) := by
    funext x
    simp only [tensor]
    by_cases hx : (splitPoint d x).2 ∈ A <;> simp [hx]
  have hTs : AEStronglyMeasurable (tensor d g (A.indicator fun _ => (1 : ℝ))) volume :=
    aestronglyMeasurable_tensor_indicator hg hA
  rw [← eLpNorm_eNorm _ hTs, h, eLpNorm_tensor_indicator hg.eNorm hA hp, eLpNorm_eNorm _ hg]

end Split

/-! ## The lower bounds -/

section Lower

variable {m : ℕ} {d : Fin m → ℕ}

/-- The ancestors of `(0, 1]^{dᵢ}` in a grid form nested cubes of sides `2^l`. -/
theorem grid_nested (D : ∀ i, CubeGrid (d i)) {A : ∀ i, ℕ → Box (Fin (d i))}
    (hA : ∀ i l, A i l = ancestor (D i) (cornerCube (d i) 0) l) :
    (∀ i, Monotone (A i)) ∧ ∀ i l j, (A i l).upper j - (A i l).lower j = (2 : ℝ) ^ l := by
  refine ⟨fun i a b h => ?_, fun i l j => ?_⟩
  · rw [hA, hA]
    exact ancestor_monotone (D i) _ h
  · rw [hA]
    exact ancestor_side (D i) _ l j

/-- **Fixed factors** (the paragraph after the estimates for the dyadic classes). Fixing grid cubes `Qᵢ`,
`i ≥ k`, and letting the first `k` factors range over their full grids gives a maximal
operator of norm at least `c (p')^k`: test `f = 1_{∏_{i<k} A^i_0 × ∏_{i≥k} Qᵢ}` with
`A^i_0` a cube of scale `0`, and use the rectangles `∏_{i<k} A^i_{lᵢ} × ∏_{i≥k} Qᵢ`
of ancestors. -/
theorem fixedFactorLower : FixedFactorLower := by
  intro m d hd k hk1 hkm
  refine ⟨(∏ i, ((2 : ℝ) ^ (d i + 3))⁻¹) / 2 ^ k,
    div_pos (Finset.prod_pos fun i _ => by positivity) (by positivity), ?_⟩
  intro D Q hQ p hp1 hp2 B hB
  obtain ⟨N, hN⟩ := tensor_test hd hkm hp1 hp2
  obtain ⟨A, hA⟩ : ∃ A : ∀ i, ℕ → Box (Fin (d i)),
      ∀ i l, A i l = ancestor (D i) (cornerCube (d i) 0) l := ⟨_, fun _ _ => rfl⟩
  obtain ⟨hAmono, hAside⟩ := grid_nested D hA
  obtain ⟨T, hT⟩ : ∃ T : ∀ i, Set (Fin (d i) → ℝ), ∀ i, T i =
      if (i : ℕ) < k then (A i 0 : Set (Fin (d i) → ℝ)) else (Q i : Set (Fin (d i) → ℝ)) :=
    ⟨_, fun _ => rfl⟩
  have hTbox : ∀ i, ∃ I : Box (Fin (d i)), T i = I := fun i => by
    rw [hT]
    split_ifs
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
  have hTm : ∀ i, MeasurableSet (T i) := fun i => by
    obtain ⟨I, hI⟩ := hTbox i
    rw [hI]
    exact Weighted.measurableSet_box _
  have hT0 : ∀ i, volume (T i) ≠ 0 := fun i => by
    obtain ⟨I, hI⟩ := hTbox i
    rw [hI]
    exact volume_box_ne_zero I
  have hTtop : ∀ i, volume (T i) ≠ ∞ := fun i => by
    obtain ⟨I, hI⟩ := hTbox i
    rw [hI]
    exact volume_box_ne_top I
  have hfLp : MemLp ((blockProd T).indicator fun _ => (1 : ℝ)) (ENNReal.ofReal p) volume :=
    memLp_indicator_const _ (measurableSet_blockProd hTm).nullMeasurableSet 1
      (Or.inr (by rw [volume_blockProd hTm]; exact ENNReal.prod_ne_top fun i _ => hTtop i))
  refine hN A hAmono hAside T (fun i hi => by simp only [hT, hi, ↓reduceIte]) hTm hT0
    hTtop _ ?_ B (hB _ hfLp)
  intro x c hlo hhi
  -- The rectangle of ancestors and fixed factors containing `x`.
  obtain ⟨R, hR⟩ : ∃ R : Rectangle d, ∀ i, R i =
      if (i : ℕ) < k then A i ((c i : ℕ) + 1) else Q i := ⟨_, fun _ => rfl⟩
  have hRG : R ∈ {R | R ∈ gridRectangles D ∧ ∀ i : Fin m, k ≤ (i : ℕ) → R i = Q i} := by
    refine ⟨fun i => ?_, fun i hi => by simp only [hR, not_lt.2 hi, ↓reduceIte]⟩
    by_cases hi : (i : ℕ) < k
    · simp only [hR, hA, hi, ↓reduceIte]
      exact ⟨_, ancestor_mem _ _ _⟩
    · simp only [hR, hi, ↓reduceIte]
      exact hQ i (not_lt.1 hi)
  have hxR : x ∈ rectangle R := by
    rw [rectangle_eq_blockProd]
    intro i
    by_cases hi : (i : ℕ) < k
    · simp only [hR, hi, ↓reduceIte]
      exact Box.Ioo_subset_coe _ (hlo i hi)
    · have h := hhi i (not_lt.1 hi)
      simp only [hT, hi, ↓reduceIte] at h
      simpa only [hR, hi, ↓reduceIte] using h
  refine le_trans ?_ (le_setAverageMaximal hRG hxR)
  rw [rectangle_eq_blockProd]
  refine prod_le_average_indicator (fun i => Weighted.measurableSet_box _) hTm
    (fun i => volume_box_ne_zero _) (fun i => volume_box_ne_top _) fun i => ?_
  by_cases hi : (i : ℕ) < k
  · simp only [hR, hT, hi, ↓reduceIte]
    exact nested_factor_le (hAside i) _ (volume_of_side (hAside i _)).1
      (Set.subset_inter ((Box.Ioo_subset_coe _).trans
        (Box.coe_subset_coe.2 (hAmono i (Nat.zero_le _)))) (Box.Ioo_subset_coe _))
  · simp only [hR, hT, hi, ↓reduceIte, one_mul, Set.inter_self, le_refl]

/-! ### Step (iv): the `k`-parameter strong maximal operator -/

/-- **The `k`-parameter strong maximal operator** (the lower bound from the free sides, last sentence of the
proof). For any dyadic grids `𝒟'ᵢ` in the factors of
`ℝ^{d'} = ℝ^{d₁} × ⋯ × ℝ^{d_k}`, the maximal operator of the full product grid
`𝒟' = 𝒟'₁ × ⋯ × 𝒟'_k` has `‖M_{𝒟'}‖_{L^p → L^p} ≥ c (p')^k` for `1 < p ≤ 2`, with `c > 0`
depending only on `d'`. This is `fixedFactorLower` with no fixed factor: the test function is
the tensor product of the one-parameter functions `1_{A^i_0}`. -/
theorem strongMaximal_lower {k : ℕ} (d : Fin k → ℕ) (hd : ∀ i, 0 < d i) (hk : 1 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ (D : ∀ i, CubeGrid (d i)) (p : ℝ), 1 < p → p ≤ 2 →
      NormLowerBound volume rectangle (gridRectangles D) p (c * (p / (p - 1)) ^ k) := by
  obtain ⟨c, hc, h⟩ := fixedFactorLower k d hd k hk le_rfl
  refine ⟨c, hc, fun D p hp1 hp2 => ?_⟩
  have hset : {R | R ∈ gridRectangles D ∧
      ∀ i : Fin k, k ≤ (i : ℕ) → R i = cornerCube (d i) 0} = gridRectangles D := by
    ext R
    exact ⟨fun h => h.1, fun h => ⟨h, fun i hi => absurd i.2 (not_lt.2 hi)⟩⟩
  have h' := h D (fun i => cornerCube (d i) 0) (fun i hi => absurd i.2 (not_lt.2 hi)) p hp1 hp2
  rwa [hset] at h'

/-! ### Step (iii): exhaustion of the grid by finite families -/

/-- **Exhaustion by finite families** (the lower bound from the free sides, "Exhaust the
full `k`-parameter grid by finite families"): `‖M_{𝒟'}‖_{L^p → L^p} ≤ sup_𝓕 ‖M_𝓕‖_{L^p → L^p}`
over the finite subfamilies `𝓕` of the grid. The grid is countable; along an enumeration the
maximal functions of the initial segments increase to `M_{𝒟'} f`, and monotone convergence
passes the uniform bound to the limit. -/
theorem exhaustion_by_finite {k : ℕ} {d : Fin k → ℕ} (D : ∀ i, CubeGrid (d i)) {p C : ℝ}
    (hp : 0 < p)
    (hF : ∀ F ⊆ gridRectangles D, F.Finite → ∀ f : Point d → ℝ,
      MemLp f (ENNReal.ofReal p) volume →
        eLpNorm (setAverageMaximal volume rectangle F f) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume)
    (f : Point d → ℝ) (hf : MemLp f (ENNReal.ofReal p) volume) :
    eLpNorm (setAverageMaximal volume rectangle (gridRectangles D) f) (ENNReal.ofReal p)
        volume ≤ ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  have hne : (gridRectangles D).Nonempty := by
    choose Q hQ _ using fun i => (D i).covers 0 0
    exact ⟨Q, fun i => ⟨0, hQ i⟩⟩
  obtain ⟨e, he⟩ := (countable_gridRectangles D).exists_eq_range hne
  -- The initial segments `𝓕_N = {e 0, …, e (N - 1)}` of an enumeration of the grid.
  obtain ⟨F, hFdef⟩ : ∃ F : ℕ → Set (Rectangle d), ∀ N, F N = e '' Set.Iio N :=
    ⟨_, fun _ => rfl⟩
  have hFsub : ∀ N, F N ⊆ gridRectangles D := fun N => by
    rw [hFdef, he]
    exact Set.image_subset_range _ _
  have hFfin : ∀ N, (F N).Finite := fun N => by
    rw [hFdef]
    exact (Set.finite_Iio N).image e
  have hFmono : Monotone F := fun a b hab => by
    rw [hFdef, hFdef]
    exact Set.image_mono (Set.Iio_subset_Iio hab)
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ → Point d → ℝ≥0∞,
      ∀ N, M N = setAverageMaximal volume rectangle (F N) f := ⟨_, fun _ => rfl⟩
  have hMmeas : ∀ N, Measurable (M N) := fun N => by
    rw [hMdef]
    exact measurable_setAverageMaximal measurableSet_rectangle (hFfin N).countable f
  have hMmono : Monotone M := fun a b hab x => by
    rw [hMdef, hMdef]
    exact setAverageMaximal_mono (hFmono hab) f x
  -- `M_{𝒟'} f = sup_N M_{𝓕_N} f` pointwise.
  have hsup : setAverageMaximal volume rectangle (gridRectangles D) f = fun x => ⨆ N, M N x := by
    funext x
    refine le_antisymm ?_ (iSup_le fun N => by
      rw [hMdef]
      exact setAverageMaximal_mono (hFsub N) f x)
    unfold setAverageMaximal
    refine iSup₂_le fun R hR => ?_
    rw [he] at hR
    obtain ⟨j, rfl⟩ := hR
    refine le_iSup_of_le (j + 1) ?_
    rw [hMdef]
    exact le_iSup₂ (f := fun R (_ : R ∈ F (j + 1)) => ⨆ (_ : x ∈ rectangle R),
      (∫⁻ y in rectangle R, ENNReal.ofReal |f y|) / volume (rectangle R)) (e j)
      (by rw [hFdef]; exact ⟨j, Nat.lt_succ_self j, rfl⟩)
  have hP0 : ENNReal.ofReal p ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact hp
  have hPr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  rw [hsup, eLpNorm_eq_lintegral_rpow_eNorm_toReal hP0 ENNReal.ofReal_ne_top
    (Measurable.iSup hMmeas).aestronglyMeasurable, hPr]
  simp only [eNorm_eq_self]
  simp_rw [ENNReal.iSup_rpow_of_pos hp]
  rw [lintegral_iSup (fun N => (hMmeas N).pow_const p)
      (fun a b hab x => ENNReal.rpow_le_rpow (hMmono hab x) hp.le),
    ENNReal.iSup_rpow_of_pos (one_div_pos.2 hp)]
  refine iSup_le fun N => ?_
  have h := hF (F N) (hFsub N) (hFfin N) f hf
  rw [← hMdef, eLpNorm_eq_lintegral_rpow_eNorm_toReal hP0 ENNReal.ofReal_ne_top
    (hMmeas N).aestronglyMeasurable, hPr] at h
  simpa only [eNorm_eq_self] using h

end Lower

/-!
# Lower bounds from the free sides

Complete the free sides, fit a tensor test into the completed rectangles,
take norms, and exhaust the dyadic grids by finite subfamilies.
-/

section FreeScales

variable {k n : ℕ} {d : Fin (k + n) → ℕ}

/-- **Step (i), continuous completions** (the lower bound from the free sides). Let
`𝓕` be a finite family of rectangles of `ℝ^{d'}` and `Q` a product
of cubes of `ℝ^{d''}` of common side `L`. Suppose each `I' ∈ 𝓕` has a completion `s ∈ S` of its
side lengths with `2 sⱼ ≤ L` for `j > k`. For `y ∈ ½Q` complete the interior of `I'` by the
open cubes of the prescribed sides centred at `y`; they lie in `Q`, and the open testing
rectangle contains `(x', y)` when `x'` lies in the interior of `I'`. Hence, for every
measurable `g`,
`M_{𝓡(S)}(g ⊗ 1_Q)(x', y) ≥ M_𝓕 g(x') 1_{½Q}(y)` for almost every `(x', y)`: the exceptional
set is the union of the boundaries of the members of `𝓕`. -/
theorem tensor_domination_open {S : Set (Fin (k + n) → ℝ)} (hSpos : ∀ s ∈ S, ∀ i, 0 < s i)
    {F : Set (Rectangle (firstDims d))} (hF : F.Finite) {Q : Rectangle (lastDims d)}
    {L : ℝ} (hQ : ∀ j l, (Q j).upper l - (Q j).lower l = L)
    (hcomp : ∀ R' ∈ F, ∃ s ∈ S,
      (∀ i l, (R' i).upper l - (R' i).lower l = s (Fin.castAdd n i)) ∧
        ∀ j, 2 * s (Fin.natAdd k j) ≤ L)
    {g : Point (firstDims d) → ℝ} (hg : AEMeasurable g volume) :
    ∀ᵐ x ∂volume, setAverageMaximal volume rectangle F g (splitPoint d x).1 *
        (rectangle (halfRect Q)).indicator (fun _ => 1) (splitPoint d x).2 ≤
      setAverageMaximal volume openRectangle (scaleRectangles S)
        (tensor d g ((rectangle Q).indicator fun _ => 1)) x := by
  -- The boundaries of the members of `𝓕` form a null set `N'`, and so does `N' × ℝ^{d''}`.
  obtain ⟨N', hN'⟩ : ∃ N' : Set (Point (firstDims d)),
      N' = ⋃ R' ∈ F, rectangle R' \ openRectangle R' := ⟨_, rfl⟩
  have hN'0 : volume N' = 0 := by
    rw [hN']
    exact (measure_biUnion_null_iff hF.countable).2 fun R' _ => (ae_eq_set.1 (openRectangle_ae_eq R')).2
  have hae : ∀ᵐ x ∂(volume : Measure (Point d)), (splitPoint d x).1 ∉ N' := by
    rw [ae_iff]
    have hset : {x : Point d | ¬(splitPoint d x).1 ∉ N'} =
        splitPoint d ⁻¹' (N' ×ˢ Set.univ) := by
      ext x
      simp
    rw [hset, volume_splitPoint_preimage, hN'0, zero_mul]
  filter_upwards [hae] with x hx
  by_cases hy : (splitPoint d x).2 ∈ rectangle (halfRect Q)
  swap
  · rw [Set.indicator_of_notMem hy, mul_zero]
    exact zero_le
  rw [Set.indicator_of_mem hy, mul_one]
  refine iSup₂_le fun R' hR' => iSup_le fun hxR' => ?_
  have hxo : (splitPoint d x).1 ∈ openRectangle R' := by
    by_contra h
    exact hx (hN' ▸ Set.mem_biUnion hR' ⟨hxR', h⟩)
  obtain ⟨s, hsS, hs1, hs2⟩ := hcomp R' hR'
  have hspos := hSpos s hsS
  -- The open cubes of the prescribed sides `sⱼ`, `j > k`, centred at `y`.
  obtain ⟨C, hC⟩ : ∃ C : Rectangle (lastDims d), ∀ j, C j =
      centredBox (fun l => (splitPoint d x).2 (finSigmaFinEquiv ⟨j, l⟩))
        (hspos (Fin.natAdd k j)) := ⟨_, fun _ => rfl⟩
  -- They lie in `Q`, since `y ∈ ½Q` and `sⱼ ≤ L/2`.
  have hCQ : openRectangle C ⊆ rectangle Q := by
    intro z hz j l
    have h1 := hz j l
    have h2 := hy j l
    have h3 := hQ j l
    have h4 := hs2 j
    simp only [hC, centredBox, halfRect, halfBox] at h1 h2
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hyC : (splitPoint d x).2 ∈ openRectangle C := by
    intro j l
    have := hspos (Fin.natAdd k j)
    simp only [hC, centredBox]
    constructor <;> linarith
  have hRmem : joinRect d R' C ∈ scaleRectangles S := by
    refine ⟨s, hsS, fun i => ?_⟩
    refine Fin.addCases (fun i l => ?_) (fun j l => ?_) i
    · rw [joinRect_castAdd]
      exact hs1 i l
    · rw [joinRect_natAdd, hC]
      simp only [centredBox]
      ring
  have hxR : x ∈ openRectangle (joinRect d R' C) := by
    rw [openRectangle_joinRect]
    exact ⟨hxo, hyC⟩
  refine le_trans ?_ (le_setAverageMaximal hRmem hxR)
  rw [openRectangle_joinRect,
    average_tensor_indicator (volume_openRectangle_ne_zero C)
      (volume_openRectangle_ne_top C) (measurableSet_rectangle Q) hCQ hg,
    average_openRectangle]

/-- **Step (i), dyadic completions** (the lower bound from the free sides). With grids
`𝒟ᵢ` in every factor, let `𝓕` be a family of rectangles of the first `k` grids and `Q` a
product of cubes of the remaining grids, all of scale `K`. Suppose each `I' ∈ 𝓕` has a
completion with dyadic sides `2^{bᵢ}`, `(2^{bᵢ})ᵢ ∈ S`, and `b_j ≤ K` for `j > k`. For `y ∈ ½Q`
complete `I'` by the grid cubes of the prescribed scales containing `y`; they lie in `Q` by
nesting. Hence `M(g ⊗ 1_Q)(x', y) ≥ M_𝓕 g(x') 1_{½Q}(y)` everywhere, for the family of all
dyadic rectangles of the grids with sides in `S`. -/
theorem tensor_domination_grid (D : ∀ i, CubeGrid (d i)) {S : Set (Fin (k + n) → ℝ)}
    {F : Set (Rectangle (firstDims d))} {Q : Rectangle (lastDims d)} {K : ℤ}
    (hQ : ∀ j, Q j ∈ (D (Fin.natAdd k j)).cubes K)
    (hcomp : ∀ R' ∈ F, ∃ b : Fin (k + n) → ℤ, (fun i => (2 : ℝ) ^ b i) ∈ S ∧
      (∀ i, R' i ∈ (D (Fin.castAdd n i)).cubes (b (Fin.castAdd n i))) ∧
        ∀ j, b (Fin.natAdd k j) ≤ K)
    {g : Point (firstDims d) → ℝ} (hg : AEMeasurable g volume) (x : Point d) :
    setAverageMaximal volume rectangle F g (splitPoint d x).1 *
        (rectangle (halfRect Q)).indicator (fun _ => 1) (splitPoint d x).2 ≤
      setAverageMaximal volume rectangle (dyadicScaleRectangles D S)
        (tensor d g ((rectangle Q).indicator fun _ => 1)) x := by
  by_cases hy : (splitPoint d x).2 ∈ rectangle (halfRect Q)
  swap
  · rw [Set.indicator_of_notMem hy, mul_zero]
    exact zero_le
  rw [Set.indicator_of_mem hy, mul_one]
  refine iSup₂_le fun R' hR' => iSup_le fun hxR' => ?_
  obtain ⟨b, hbS, hb1, hb2⟩ := hcomp R' hR'
  have hyQ : (splitPoint d x).2 ∈ rectangle Q := rectangle_halfRect_subset Q hy
  rw [rectangle_eq_blockProd] at hyQ
  -- The grid cubes of the prescribed scales containing `y`.
  choose P hPmem hyP using fun j => (D (Fin.natAdd k j)).covers (b (Fin.natAdd k j))
    (fun l => (splitPoint d x).2 (finSigmaFinEquiv ⟨j, l⟩))
  -- They lie in `Q` by nesting.
  have hPQ : rectangle P ⊆ rectangle Q := by
    rw [rectangle_eq_blockProd, rectangle_eq_blockProd]
    intro z hz j
    exact Weighted.CubeGrid.subset_of_le _ (hPmem j) (hQ j) (hb2 j)
      ⟨_, (Box.mem_coe _).2 (hyP j), hyQ j⟩ (hz j)
  have hRmem : joinRect d R' P ∈ dyadicScaleRectangles D S := by
    refine ⟨fun i => ?_, _, hbS, fun i => ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [joinRect_castAdd]
        exact ⟨_, hb1 i⟩
      · rw [joinRect_natAdd]
        exact ⟨_, hPmem j⟩
    · refine Fin.addCases (fun i l => ?_) (fun j l => ?_) i
      · rw [joinRect_castAdd]
        exact (D _).side_length _ _ (hb1 i) l
      · rw [joinRect_natAdd]
        exact (D _).side_length _ _ (hPmem j) l
  have hxR : x ∈ rectangle (joinRect d R' P) := by
    rw [rectangle_joinRect]
    refine ⟨hxR', ?_⟩
    rw [rectangle_eq_blockProd]
    exact fun j => (Box.mem_coe _).2 (hyP j)
  refine le_trans ?_ (le_setAverageMaximal hRmem hxR)
  rw [rectangle_joinRect,
    average_tensor_indicator (volume_rectangle_ne_zero P)
      (volume_rectangle_ne_top P) (measurableSet_rectangle Q) hPQ hg]

/-- **Step (ii): comparison of operator norms** (the lower bound from the free sides). If `M_G(g ⊗ 1_Q) ≥ M_𝓕 g ⊗ 1_{½Q}` almost everywhere for every measurable `g`,
then every bound `‖M_G f‖_p ≤ B ‖f‖_p` on `L^p(ℝ^d)` gives
`‖M_𝓕 g‖_p ≤ 2^{∑_{j>k} d_j / p} B ‖g‖_p` on `L^p(ℝ^{d'})`; that is,
`‖M_G‖ ≥ 2^{-∑_{j>k} d_j / p} ‖M_𝓕‖`. The factor is `(|Q| / |½Q|)^{1/p}`.
-/
theorem tensor_norm_comparison {S : Rectangle d → Set (Point d)} {G : Set (Rectangle d)}
    {F : Set (Rectangle (firstDims d))} (hF : F.Finite) (Q : Rectangle (lastDims d))
    (hdom : ∀ g : Point (firstDims d) → ℝ, AEMeasurable g volume → ∀ᵐ x ∂volume,
      setAverageMaximal volume rectangle F g (splitPoint d x).1 *
          (rectangle (halfRect Q)).indicator (fun _ => 1) (splitPoint d x).2 ≤
        setAverageMaximal volume S G (tensor d g ((rectangle Q).indicator fun _ => 1)) x)
    {p B : ℝ} (hp : 1 < p)
    (hB : ∀ f : Point d → ℝ, MemLp f (ENNReal.ofReal p) volume →
      eLpNorm (setAverageMaximal volume S G f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal p) volume)
    (g : Point (firstDims d) → ℝ) (hg : MemLp g (ENNReal.ofReal p) volume) :
    eLpNorm (setAverageMaximal volume rectangle F g) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ((2 : ℝ) ^ (((∑ j, lastDims d j : ℕ) : ℝ) / p) * B) *
        eLpNorm g (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  have hMg : Measurable (setAverageMaximal volume rectangle F g) :=
    measurable_setAverageMaximal measurableSet_rectangle hF.countable g
  have hV0 := volume_rectangle_ne_zero (halfRect Q)
  have hVtop := volume_rectangle_ne_top (halfRect Q)
  have hV1 : volume (rectangle (halfRect Q)) ^ (1 / p) ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.2 hV0) hVtop).ne'
  have hV2 : volume (rectangle (halfRect Q)) ^ (1 / p) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hVtop
  -- `‖g ⊗ 1_Q‖_p = ‖g‖_p |Q|^{1/p}`, so `g ⊗ 1_Q ∈ L^p`.
  have hT := eLpNorm_tensor_indicator_real hg.aestronglyMeasurable (measurableSet_rectangle Q) hp0
  have hTmem : MemLp (tensor d g ((rectangle Q).indicator fun _ => 1)) (ENNReal.ofReal p)
      volume := by
    rw [memLp_iff, hT]
    exact ENNReal.mul_lt_top (memLp_iff.1 hg)
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) (volume_rectangle_ne_top Q))
  -- `‖M_𝓕 g‖_p |½Q|^{1/p} = ‖M_𝓕 g ⊗ 1_{½Q}‖_p ≤ ‖M_G(g ⊗ 1_Q)‖_p`.
  have hL : eLpNorm (setAverageMaximal volume rectangle F g) (ENNReal.ofReal p) volume *
        volume (rectangle (halfRect Q)) ^ (1 / p) ≤
      eLpNorm (setAverageMaximal volume S G (tensor d g ((rectangle Q).indicator fun _ => 1)))
        (ENNReal.ofReal p) volume := by
    rw [← eLpNorm_tensor_indicator hMg.aemeasurable (measurableSet_rectangle (halfRect Q)) hp0]
    refine eLpNorm_mono_eNorm_ae ?_ ?_
    · exact (((hMg.comp measurable_fst).mul ((measurable_const.indicator
        (measurableSet_rectangle (halfRect Q))).comp measurable_snd)).comp
          (splitPoint d).measurable).aestronglyMeasurable
    · filter_upwards [hdom g hg.aestronglyMeasurable.aemeasurable] with x hx
      simpa only [eNorm_eq_self, tensor] using hx
  -- `|Q|^{1/p} = 2^{∑_{j>k} d_j / p} |½Q|^{1/p}`.
  have hQV : volume (rectangle Q) ^ (1 / p) =
      ENNReal.ofReal ((2 : ℝ) ^ (((∑ j, lastDims d j : ℕ) : ℝ) / p)) *
        volume (rectangle (halfRect Q)) ^ (1 / p) := by
    rw [volume_rectangle_halfRect Q, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    congr 3
    ring
  have hchain := hL.trans (hB _ hTmem)
  rw [hT, hQV] at hchain
  refine (ENNReal.mul_le_mul_iff_left hV1 hV2).1 ?_
  calc eLpNorm (setAverageMaximal volume rectangle F g) (ENNReal.ofReal p) volume *
        volume (rectangle (halfRect Q)) ^ (1 / p)
      ≤ ENNReal.ofReal B * (eLpNorm g (ENNReal.ofReal p) volume *
          (ENNReal.ofReal ((2 : ℝ) ^ (((∑ j, lastDims d j : ℕ) : ℝ) / p)) *
            volume (rectangle (halfRect Q)) ^ (1 / p))) := hchain
    _ = ENNReal.ofReal ((2 : ℝ) ^ (((∑ j, lastDims d j : ℕ) : ℝ) / p) * B) *
          eLpNorm g (ENNReal.ofReal p) volume * volume (rectangle (halfRect Q)) ^ (1 / p) := by
        rw [ENNReal.ofReal_mul (by positivity)]
        ring

/-- Steps (ii)–(iv) combined: if for every finite family `𝓕` in the first `k` grids there is
a product `Q` with `M_G(g ⊗ 1_Q) ≥ M_𝓕 g ⊗ 1_{½Q}` almost everywhere, then a lower bound `c`
for the full `k`-parameter grid gives the lower bound `2^{-∑_{j>k} d_j} c` for `M_G`, since
`2^{-∑_{j>k} d_j / p} ≥ 2^{-∑_{j>k} d_j}`. -/
theorem normLowerBound_of_tensor_dominations {S : Rectangle d → Set (Point d)}
    {G : Set (Rectangle d)} (D' : ∀ i, CubeGrid (firstDims d i)) {p c : ℝ} (hp : 1 < p)
    (hc : 0 ≤ c) (hfull : NormLowerBound volume rectangle (gridRectangles D') p c)
    (hdom : ∀ F ⊆ gridRectangles D', F.Finite → ∃ Q : Rectangle (lastDims d),
      ∀ g : Point (firstDims d) → ℝ, AEMeasurable g volume → ∀ᵐ x ∂volume,
        setAverageMaximal volume rectangle F g (splitPoint d x).1 *
            (rectangle (halfRect Q)).indicator (fun _ => 1) (splitPoint d x).2 ≤
          setAverageMaximal volume S G (tensor d g ((rectangle Q).indicator fun _ => 1)) x) :
    NormLowerBound volume S G p (((2 : ℝ) ^ ∑ j, lastDims d j)⁻¹ * c) := by
  intro B hB
  have hp0 : 0 < p := by linarith
  have hcmp : c ≤ (2 : ℝ) ^ (((∑ j, lastDims d j : ℕ) : ℝ) / p) * B :=
    hfull _ (exhaustion_by_finite D' hp0 fun F hFsub hFfin g hg => by
      obtain ⟨Q, hQ⟩ := hdom F hFsub hFfin
      exact tensor_norm_comparison hFfin Q hQ hp hB g hg)
  have h2 : (2 : ℝ) ^ (((∑ j, lastDims d j : ℕ) : ℝ) / p) ≤ (2 : ℝ) ^ ∑ j, lastDims d j := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (div_le_self (Nat.cast_nonneg _) hp.le)
  have hpos : 0 < (2 : ℝ) ^ (((∑ j, lastDims d j : ℕ) : ℝ) / p) := by positivity
  calc ((2 : ℝ) ^ ∑ j, lastDims d j)⁻¹ * c
      ≤ ((2 : ℝ) ^ (((∑ j, lastDims d j : ℕ) : ℝ) / p))⁻¹ * c :=
        mul_le_mul_of_nonneg_right (inv_anti₀ hpos h2) hc
    _ ≤ ((2 : ℝ) ^ (((∑ j, lastDims d j : ℕ) : ℝ) / p))⁻¹ *
          ((2 : ℝ) ^ (((∑ j, lastDims d j : ℕ) : ℝ) / p) * B) :=
        mul_le_mul_of_nonneg_left hcmp (by positivity)
    _ = B := by field_simp

end FreeScales

/-- **The lower bound from the free sides, continuous case.** Write `m = k + n`. Take the first `k` grids to
be dyadic grids `𝒟'ᵢ`. For a finite family `𝓕` of their rectangles choose completions of the
side lengths in `S` and the dyadic cubes `Qⱼ = (0, 2^K]^{dⱼ}`, `j > k`, with `2^K` at least
twice every chosen completing side; step (i) gives the domination
`M_{𝓡(S)}(g ⊗ 1_Q) ≥ M_𝓕 g ⊗ 1_{½Q}` a.e., and steps (ii)–(iv) give
`‖M_{𝓡(S)}‖ ≥ 2^{-∑_{j>k} d_j} c (p')^k`. -/
theorem freeScaleLower : FreeScaleLower := by
  intro m d hd k hk1 hkm
  obtain ⟨n, rfl⟩ : ∃ n, m = k + n := ⟨m - k, by omega⟩
  obtain ⟨c, hc, hfull⟩ := strongMaximal_lower (firstDims d) (fun i => hd _) hk1
  refine ⟨((2 : ℝ) ^ ∑ j, lastDims d j)⁻¹ * c, by positivity, ?_⟩
  intro S hSpos hS p hp1 hp2
  have h := normLowerBound_of_tensor_dominations (S := openRectangle) (G := scaleRectangles S)
    (fun i => Endpoint.shiftedGrid fun _ => 0) hp1 (by positivity)
    (hfull (fun i => Endpoint.shiftedGrid fun _ => 0) p hp1 hp2) ?_
  · rw [mul_assoc]
    exact h
  intro F hFsub hFfin
  -- Completions of the side lengths of the members of `𝓕`.
  have hcomp0 : ∀ R' ∈ F, ∃ s ∈ S,
      ∀ i l, (R' i).upper l - (R' i).lower l = s (Fin.castAdd n i) := by
    intro R' hR'
    choose a ha using hFsub hR'
    obtain ⟨s, hsS, hs⟩ := hS (Fin.addCases a fun _ => 0)
    refine ⟨s, hsS, fun i l => ?_⟩
    rw [(Endpoint.shiftedGrid fun _ => 0).side_length _ _ (ha i) l,
      hs (Fin.castAdd n i) (by simp), Fin.addCases_left]
  choose! s hsS hs using hcomp0
  -- A dyadic side length `2^K` at least twice every completing side.
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ R' ∈ F, ∀ j, 2 * s R' (Fin.natAdd k j) ≤ (2 : ℝ) ^ K := by
    obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt
      (2 * ∑ R' ∈ hFfin.toFinset, ∑ j, |s R' (Fin.natAdd k j)|) (by norm_num : (1 : ℝ) < 2)
    refine ⟨K, fun R' hR' j => le_trans ?_ hK.le⟩
    have h1 := le_abs_self (s R' (Fin.natAdd k j))
    have h2 := Finset.single_le_sum (fun j _ => abs_nonneg (s R' (Fin.natAdd k j)))
      (Finset.mem_univ j)
    have h3 := Finset.single_le_sum (f := fun R' => ∑ j, |s R' (Fin.natAdd k j)|)
      (fun R' _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (hFfin.mem_toFinset.2 hR')
    beta_reduce at h3
    linarith
  exact ⟨fun j => cornerCube (lastDims d j) K, fun g hg =>
    tensor_domination_open hSpos hFfin (fun j l => cornerCube_side _ _ _)
      (fun R' hR' => ⟨s R', hsS R' hR', hs R' hR', hK R' hR'⟩) hg⟩

/-- **The lower bound from the free sides, dyadic case.** Write `m = k + n` and let `𝒟'ᵢ = 𝒟ᵢ`, `i ≤ k`. For a
finite family `𝓕` of rectangles of the first `k` grids choose dyadic completions of the side
lengths and grid cubes `Qⱼ` of a common scale `K` above every completing scale; step (i) gives
`M(g ⊗ 1_Q) ≥ M_𝓕 g ⊗ 1_{½Q}`, and steps (ii)–(iv) give the bound. -/
theorem freeScaleLowerDyadic : FreeScaleLowerDyadic := by
  intro m d hd k hk1 hkm
  obtain ⟨n, rfl⟩ : ∃ n, m = k + n := ⟨m - k, by omega⟩
  obtain ⟨c, hc, hfull⟩ := strongMaximal_lower (firstDims d) (fun i => hd _) hk1
  refine ⟨((2 : ℝ) ^ ∑ j, lastDims d j)⁻¹ * c, by positivity, ?_⟩
  intro S hS D p hp1 hp2
  have h := normLowerBound_of_tensor_dominations (S := rectangle)
    (G := dyadicScaleRectangles D S) (fun i => D (Fin.castAdd n i)) hp1 (by positivity)
    (hfull (fun i => D (Fin.castAdd n i)) p hp1 hp2) ?_
  · rw [mul_assoc]
    exact h
  intro F hFsub hFfin
  -- Dyadic completions of the side lengths of the members of `𝓕`.
  have hcomp0 : ∀ R' ∈ F, ∃ b : Fin (k + n) → ℤ, (fun i => (2 : ℝ) ^ b i) ∈ S ∧
      ∀ i, R' i ∈ (D (Fin.castAdd n i)).cubes (b (Fin.castAdd n i)) := by
    intro R' hR'
    choose a ha using hFsub hR'
    obtain ⟨b, hb, hbS⟩ := hS (Fin.addCases a fun _ => 0)
    refine ⟨b, hbS, fun i => ?_⟩
    rw [hb (Fin.castAdd n i) (by simp), Fin.addCases_left]
    exact ha i
  choose! b hbS hb using hcomp0
  -- A common scale `K` above every completing scale.
  obtain ⟨K, hK⟩ : ∃ K : ℤ, ∀ R' ∈ F, ∀ j, b R' (Fin.natAdd k j) ≤ K :=
    ⟨∑ R' ∈ hFfin.toFinset, ∑ j, |b R' (Fin.natAdd k j)|, fun R' hR' j =>
      (le_abs_self _).trans ((Finset.single_le_sum
        (fun j _ => abs_nonneg (b R' (Fin.natAdd k j))) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun R' => ∑ j, |b R' (Fin.natAdd k j)|)
            (fun R' _ => Finset.sum_nonneg fun j _ => abs_nonneg _)
            (hFfin.mem_toFinset.2 hR')))⟩
  choose Q hQ _ using fun j => (D (Fin.natAdd k j)).covers K 0
  exact ⟨Q, fun g hg => Filter.Eventually.of_forall fun x =>
    tensor_domination_grid D hQ (fun R' hR' => ⟨b R', hbS R' hR', hb R' hR', hK R' hR'⟩) hg x⟩

end Zygmund.DyadicFamilies.Continuous
