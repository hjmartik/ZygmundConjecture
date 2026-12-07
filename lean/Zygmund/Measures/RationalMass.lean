module

public import Zygmund.Measures.Constants
public import Zygmund.MaximalEstimates.Dyadic.Unweighted
public import Zygmund.Measures.FiniteTrees
public import Zygmund.Measures.Approximation
public import Zygmund.DyadicGeometry.StandardGrid

/-!
# Product measures: the interval-factor constant

The product-measure maximal estimate transfers the maximal estimate for weakly incomparable families for `m` interval factors to
products of locally finite measures, with the same constant. This file records the two
facts about that constant used by the corollary:

* the maximal estimate for weakly incomparable families (`Zygmund.DyadicFamilies.Maximal.maximalEstimate`) at block
  dimensions `d_i = 1` gives a constant `C > 0` with `IntervalFactorBound m C`;
* hence the corollary with the interval-factor constant (`ProductMeasureMaximal`) gives the
  corollary with a constant depending only on `m` (`ProductMeasureMaximalExists`).

It also proves that the regrouping `blockPoint : ∏_i ℝ^{d_i} → ℝ^{d_1+⋯+d_m}` is
measurable, so that `productMeasure μ`, the image of the product measure under it, has
`productMeasure μ E = (μ^1 × ⋯ × μ^m)(blockPoint⁻¹ E)` for measurable `E`.

The file also contains localization to pairwise disjoint
large cubes, for an arbitrary measure `ν`, used for the finite families of the corollary:

* `measureMaximal_eq_sum_indicator`: `M_{G,ν} f = ∑_k 1_{S_k} M_{G_k,ν}(f 1_{S_k})`;
* `eLpNorm_rpow_sum_indicator`: the `p`-th powers of the `L^p(ν)` norms add up;
* `eLpNorm_measureMaximal_le_of_localized`: the localized bounds give the bound for `G`.

Finally it proves the finite estimate at the core of the corollary, for product
measures on finite product trees: the cubes of side `> 2^{-k}` below `I_0^i` form the levels of
a tree in factor `i`, the cubes of `𝒬` are the products `J` of nodes at the bottom depth `L`,
and a rectangle of `𝒢(I_0)` is a product of nodes `Q_i` at depths `ℓ_i`, with cells
`{J : J_i lies below Q_i for every i}`.

* `finiteProductEstimate_of_dyadic`: the estimate when all child-to-parent mass ratios lie in
  `2^{-N} ℕ`, by simulating each tree with nested dyadic intervals and applying
  the maximal estimate for weakly incomparable families in `m` interval factors to the lifted family `𝒢̃`;
* `finiteProductEstimate`: the estimate for arbitrary masses, by dyadic approximation of the
  child ratios with the same zero set.

The remaining sections realize these trees by cubes and prove the product-measure maximal estimate:

* `productMeasure_rectangle`: `μ(R_1 × ⋯ × R_m) = ∏_i μ^i(R_i)`;
* `cellAverageValue_rpow_mul_le`: Jensen's inequality on a cell, used for the norm half of
  replacement by averages on the smallest cubes inside `localizedProductEstimate` (the function `cellAverage` and its
  lemmas `measureMaximal_cellAverage`, `eLpNorm_cellAverage_le` state replacement by averages on the smallest cubes for a
  cell-average function, but the corollary's proof works with the cell averages directly);
* the tree of factor `i` below a rectangle `T`: the boxes of `level (T i) ℓ`, with masses
  `μ^i(Q)` (`descMass_add`), and the cells `J_1 × ⋯ × J_m` at depth `L`;
* `measureMaximal_eq_sum_leafRect`: on each cell, `M_{G,μ} f` is the finite maximal function of
  the cell averages;
* `localizedProductEstimate`: the estimate on one large rectangle `I_0`, from
  `finiteProductEstimate`;
* `productMeasureMaximal_finset`: finite families, by localization to disjoint large rectangles, after
  identifying the grid cubes below a grid cube `I_0^i` with the boxes of `level (I_0^i) ℓ`;
* `eLpNorm_measureMaximal_le_of_finite`: exhaustion of the countable family `G` by finite
  subfamilies (the reduction to finite families);
* `productMeasureMaximal`, `productMeasureMaximalExists` and
  `productMeasureMaximal_standardDyadicGrid`.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.HalfOpen.Measures

open Zygmund.RectangleGeometry Zygmund.Weighted

noncomputable section

variable {m : ℕ} {d : Fin m → ℕ}

/-- The regrouping `(x^1, …, x^m) ↦ (x^1, …, x^m)` of block coordinates into scalar
coordinates is measurable: each scalar coordinate is a coordinate of one block. -/
theorem measurable_blockPoint : Measurable (blockPoint (d := d)) := by
  refine Measurable.of_eval fun j => ?_
  show Measurable fun x : (∀ i, Fin (d i) → ℝ) =>
    x (finSigmaFinEquiv.symm j).1 (finSigmaFinEquiv.symm j).2
  exact (measurable_pi_apply (finSigmaFinEquiv.symm j).2).comp
    (measurable_pi_apply (finSigmaFinEquiv.symm j).1)

/-- The product measure evaluated on a measurable set: the product of the factors applied
to its preimage under the regrouping. -/
theorem productMeasure_apply (μ : ∀ i, Measure (Fin (d i) → ℝ)) [∀ i, SigmaFinite (μ i)]
    {E : Set (Point d)} (hE : MeasurableSet E) :
    productMeasure μ E = Measure.pi μ (blockPoint ⁻¹' E) :=
  Measure.map_apply measurable_blockPoint hE

/-- The maximal estimate for weakly incomparable families for `m ≥ 2` interval factors: there is a constant `C > 0` with
`IntervalFactorBound m C`. This is the constant of the product-measure maximal estimate. -/
theorem exists_intervalFactorBound (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ IntervalFactorBound m C := by
  obtain ⟨C, hC, h⟩ :=
    Zygmund.DyadicFamilies.Maximal.maximalEstimate m (∑ _ : Fin m, 1) hm
  exact ⟨C, hC, fun grids G hG hW p hp f hf =>
    h (fun _ => 1) (fun _ => Nat.one_pos) rfl grids G hG hW p hp f hf⟩

/-- The product-measure maximal estimate with the interval-factor constant gives the corollary
with a constant depending only on `m`, by choosing the constant of the maximal estimate for weakly incomparable families for
`m` interval factors. -/
theorem productMeasureMaximalExists_of_productMeasureMaximal (h : ProductMeasureMaximal) :
    ProductMeasureMaximalExists := by
  intro m hm
  obtain ⟨C, hC, hB⟩ := exists_intervalFactorBound hm
  refine ⟨C, hC, ?_⟩
  intro d hd μ _ grids G hG hW p hp f hf
  exact h m hm C hB d hd μ grids G hG hW p hp f hf

/-! ## Replacing the input by its cell averages: the averaging identity

Replacement by `ν`-averages on a finite partition: if `Q` is a finite family of pairwise disjoint measurable cells `J`,
the function `f̃ = ∑_{J ∈ Q} 1_J ⟨|f|⟩^ν_J` has the same `ν`-average as `|f|` on every union of
cells, hence `M_{G,ν} f̃ = M_{G,ν} f`. The norm half `‖f̃‖_{L^p(ν)} ≤ ‖f 1_{⋃ J}‖_{L^p(ν)}` is
`eLpNorm_cellAverage_le` below. A cell of `ν`-measure zero contributes zero to both integrals,
whatever value the zero-average convention gives to `⟨|f|⟩^ν_J` there. These statements about
the function `f̃` are not used by `productMeasureMaximal`, which identifies the averages and norms
cell by cell (`measureMaximal_eq_sum_leafRect`) and applies Jensen on each cell. -/

section CellAverage

variable {α ι : Type*} [MeasurableSpace α]

/-- The `ν`-average `⟨|f|⟩^ν_J = ν(J)⁻¹ ∫_J |f| dν` of `|f|` over a cell `J`. -/
def cellAverageValue (ν : Measure α) (J : Set α) (f : α → ℝ) : ℝ≥0∞ :=
  (∫⁻ y in J, ENNReal.ofReal |f y| ∂ν) / ν J

/-- The cell averages `f̃ = ∑_{J ∈ Q} 1_J ⟨|f|⟩^ν_J` of replacement by averages on the smallest cubes. -/
def cellAverage (ν : Measure α) (Q : Finset ι) (J : ι → Set α) (f : α → ℝ) : α → ℝ :=
  fun x => ∑ i ∈ Q, (J i).indicator (fun _ => (cellAverageValue ν (J i) f).toReal) x

/-- The average over a cell of finite `|f|`-integral is finite; on a null cell it is `0`. -/
theorem cellAverageValue_ne_top {ν : Measure α} {J : Set α} {f : α → ℝ}
    (hint : ∫⁻ y in J, ENNReal.ofReal |f y| ∂ν ≠ ∞) : cellAverageValue ν J f ≠ ∞ := by
  unfold cellAverageValue
  by_cases h0 : ν J = 0
  · rw [setLIntegral_measure_zero _ _ h0, ENNReal.zero_div]
    exact ENNReal.zero_ne_top
  · exact ENNReal.div_ne_top hint h0

/-- The cell mass identity `ν(J) ⟨|f|⟩^ν_J = ∫_J |f| dν` for a cell of finite measure. A null
cell gives `0` on both sides. -/
theorem cellAverageValue_mul_measure {ν : Measure α} {J : Set α} (f : α → ℝ)
    (hfin : ν J ≠ ∞) :
    cellAverageValue ν J f * ν J = ∫⁻ y in J, ENNReal.ofReal |f y| ∂ν := by
  unfold cellAverageValue
  by_cases h0 : ν J = 0
  · rw [h0, mul_zero, setLIntegral_measure_zero _ _ h0]
  · exact ENNReal.div_mul_cancel h0 hfin

variable {ν : Measure α} {Q : Finset ι} {J : ι → Set α} {f : α → ℝ}

/-- On the cell `J_i`, the function `f̃` takes the constant value `⟨|f|⟩^ν_{J_i}`. -/
theorem ofReal_abs_cellAverage_of_mem (hJd : Set.PairwiseDisjoint (↑Q) J)
    (hint : ∀ i ∈ Q, ∫⁻ y in J i, ENNReal.ofReal |f y| ∂ν ≠ ∞)
    {i : ι} (hi : i ∈ Q) {x : α} (hx : x ∈ J i) :
    ENNReal.ofReal |cellAverage ν Q J f x| = cellAverageValue ν (J i) f := by
  have hsum : cellAverage ν Q J f x = (cellAverageValue ν (J i) f).toReal := by
    unfold cellAverage
    rw [Finset.sum_eq_single i]
    · exact Set.indicator_of_mem hx _
    · intro k hk hki
      have hdisj : Disjoint (J k) (J i) := hJd hk hi hki
      exact Set.indicator_of_notMem (Set.disjoint_right.mp hdisj hx) _
    · intro hiQ
      exact absurd hi hiQ
  rw [hsum, abs_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (cellAverageValue_ne_top (hint i hi))]

/-- Replacement by averages on the smallest cubes on a single cell: `∫_{J_i} |f̃| dν = ∫_{J_i} |f| dν`. -/
theorem setLIntegral_cellAverage_cell (hJm : ∀ i ∈ Q, MeasurableSet (J i))
    (hJd : Set.PairwiseDisjoint (↑Q) J) (hfin : ∀ i ∈ Q, ν (J i) ≠ ∞)
    (hint : ∀ i ∈ Q, ∫⁻ y in J i, ENNReal.ofReal |f y| ∂ν ≠ ∞) {i : ι} (hi : i ∈ Q) :
    ∫⁻ y in J i, ENNReal.ofReal |cellAverage ν Q J f y| ∂ν =
      ∫⁻ y in J i, ENNReal.ofReal |f y| ∂ν := by
  calc ∫⁻ y in J i, ENNReal.ofReal |cellAverage ν Q J f y| ∂ν
      = ∫⁻ _ in J i, cellAverageValue ν (J i) f ∂ν :=
        setLIntegral_congr_fun (hJm i hi) fun x hx =>
          ofReal_abs_cellAverage_of_mem hJd hint hi hx
    _ = cellAverageValue ν (J i) f * ν (J i) := setLIntegral_const _ _
    _ = ∫⁻ y in J i, ENNReal.ofReal |f y| ∂ν := cellAverageValue_mul_measure f (hfin i hi)

/-- Replacement by averages on the smallest cubes on a union of cells: `∫_S |f̃| dν = ∫_S |f| dν` for
`S = ⋃_{i ∈ s} J_i`, `s ⊆ Q`. -/
theorem setLIntegral_cellAverage_biUnion (hJm : ∀ i ∈ Q, MeasurableSet (J i))
    (hJd : Set.PairwiseDisjoint (↑Q) J) (hfin : ∀ i ∈ Q, ν (J i) ≠ ∞)
    (hint : ∀ i ∈ Q, ∫⁻ y in J i, ENNReal.ofReal |f y| ∂ν ≠ ∞) {s : Finset ι} (hs : s ⊆ Q) :
    ∫⁻ y in ⋃ i ∈ s, J i, ENNReal.ofReal |cellAverage ν Q J f y| ∂ν =
      ∫⁻ y in ⋃ i ∈ s, J i, ENNReal.ofReal |f y| ∂ν := by
  have hds : Set.PairwiseDisjoint (↑s) J := hJd.subset (by exact_mod_cast hs)
  have hms : ∀ i ∈ s, MeasurableSet (J i) := fun i hi => hJm i (hs hi)
  rw [lintegral_biUnion_finset hds hms, lintegral_biUnion_finset hds hms]
  exact Finset.sum_congr rfl fun i hi =>
    setLIntegral_cellAverage_cell hJm hJd hfin hint (hs hi)

end CellAverage

section MeasureAverage

variable {ι : Type*} {ν : Measure (Point d)} {Q : Finset ι} {J : ι → Set (Point d)}
  {f : Point d → ℝ}

/-- Replacement by averages on the smallest cubes with `ν`-averages: on a rectangle `R` which is a union of cells of
`Q`, the `ν`-averages of `|f̃|` and `|f|` coincide. -/
theorem measureAverage_cellAverage (hJm : ∀ i ∈ Q, MeasurableSet (J i))
    (hJd : Set.PairwiseDisjoint (↑Q) J) (hfin : ∀ i ∈ Q, ν (J i) ≠ ∞)
    (hint : ∀ i ∈ Q, ∫⁻ y in J i, ENNReal.ofReal |f y| ∂ν ≠ ∞)
    {R : Rectangle d} {s : Finset ι} (hs : s ⊆ Q) (hR : rectangle R = ⋃ i ∈ s, J i) :
    measureAverage ν R (fun y => ENNReal.ofReal |cellAverage ν Q J f y|) =
      measureAverage ν R (fun y => ENNReal.ofReal |f y|) := by
  unfold measureAverage
  rw [hR, setLIntegral_cellAverage_biUnion hJm hJd hfin hint hs]

/-- Replacement by averages on the smallest cubes for the maximal function: if every rectangle of `G` is a union of
cells of `Q`, then `M_{G,ν} f̃ = M_{G,ν} f` pointwise. -/
theorem measureMaximal_cellAverage (hJm : ∀ i ∈ Q, MeasurableSet (J i))
    (hJd : Set.PairwiseDisjoint (↑Q) J) (hfin : ∀ i ∈ Q, ν (J i) ≠ ∞)
    (hint : ∀ i ∈ Q, ∫⁻ y in J i, ENNReal.ofReal |f y| ∂ν ≠ ∞) {G : Set (Rectangle d)}
    (hG : ∀ R ∈ G, ∃ s : Finset ι, s ⊆ Q ∧ rectangle R = ⋃ i ∈ s, J i) :
    measureMaximal ν G (cellAverage ν Q J f) = measureMaximal ν G f := by
  funext x
  unfold measureMaximal
  refine iSup_congr fun R => iSup_congr fun hR => ?_
  obtain ⟨s, hs, hRs⟩ := hG R hR
  rw [measureAverage_cellAverage hJm hJd hfin hint hs hRs]

end MeasureAverage

/-! ## Localization to disjoint large cubes

Suppose `G` splits into finitely many subfamilies `G_k` whose rectangles lie in pairwise
disjoint measurable sets `S_k`. In the application these are dyadic cubes `I_0` of a fixed
large side and `G_k = G(I_0)`. Then
`M_{G,ν} f = ∑_k 1_{S_k} M_{G_k,ν}(f 1_{S_k})` and the `p`-th powers of the `L^p(ν)` norms
add up. Here `ν` is an arbitrary measure on `Point d`. Recall that `eLpNorm` assigns the value
`∞` to a function that is not almost everywhere strongly measurable; the measurability
hypotheses below record exactly what is needed for the norm identities. -/

section Localization

open MeasureTheory Zygmund.RectangleGeometry Zygmund.Weighted
open scoped ENNReal

variable {κ : Type*}

/-- At a point of `S_k`, a sum `∑_j 1_{S_j} F_j` over pairwise disjoint sets reduces to the
single term `F_k`. -/
theorem sum_indicator_apply_of_mem {α M : Type*} [AddCommMonoid M] {s : Finset κ}
    {S : κ → Set α} (hdisj : (s : Set κ).PairwiseDisjoint S) (F : κ → α → M) {k : κ}
    (hk : k ∈ s) {x : α} (hx : x ∈ S k) :
    (∑ j ∈ s, (S j).indicator (F j)) x = F k x := by
  classical
  rw [Finset.sum_apply, Finset.sum_eq_single k, Set.indicator_of_mem hx]
  · intro j hj hjk
    have hxj : x ∉ S j := fun hxj => Set.disjoint_left.mp (hdisj hj hk hjk) hxj hx
    simp [hxj]
  · intro hk'
    exact absurd hk hk'

/-- Outside every `S_k`, a sum `∑_j 1_{S_j} F_j` vanishes. -/
theorem sum_indicator_apply_of_forall_notMem {α M : Type*} [AddCommMonoid M] {s : Finset κ}
    {S : κ → Set α} (F : κ → α → M) {x : α} (hx : ∀ k ∈ s, x ∉ S k) :
    (∑ j ∈ s, (S j).indicator (F j)) x = 0 := by
  classical
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun j hj => by simp [hx j hj]

/-- A `ν`-average over a rectangle contained in a measurable set `S` does not see the values
of `f` outside `S`: `⟨|f 1_S|⟩^ν_R = ⟨|f|⟩^ν_R` when `R ⊆ S`. -/
theorem measureAverage_indicator_of_subset (ν : Measure (Point d)) {S : Set (Point d)}
    (hS : MeasurableSet S) {R : Rectangle d} (hR : rectangle R ⊆ S) (f : Point d → ℝ) :
    measureAverage ν R (fun y => ENNReal.ofReal |S.indicator f y|) =
      measureAverage ν R (fun y => ENNReal.ofReal |f y|) := by
  classical
  have hfun : (fun y => ENNReal.ofReal |S.indicator f y|) =
      S.indicator (fun y => ENNReal.ofReal |f y|) := by
    funext y
    by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
    · simp [hy]
  unfold measureAverage
  rw [hfun, lintegral_indicator hS, Measure.restrict_restrict hS, Set.inter_eq_right.mpr hR]

/-- **Localization, pointwise** (localization to disjoint large rectangles). If `G = ⋃_{k ∈ s} G_k`, the
sets `S_k` are measurable and pairwise disjoint, and every rectangle of `G_k` lies in `S_k`,
then `M_{G,ν} f = ∑_{k ∈ s} 1_{S_k} M_{G_k,ν}(f 1_{S_k})`. A point of `S_k` lies only in
rectangles of `G_k`, and a point outside every `S_k` lies in no rectangle of `G`. -/
theorem measureMaximal_eq_sum_indicator (ν : Measure (Point d)) {G : Set (Rectangle d)}
    {s : Finset κ} {Gk : κ → Set (Rectangle d)} {S : κ → Set (Point d)}
    (hG : G = ⋃ k ∈ s, Gk k) (hS : ∀ k ∈ s, MeasurableSet (S k))
    (hsub : ∀ k ∈ s, ∀ R ∈ Gk k, rectangle R ⊆ S k)
    (hdisj : (s : Set κ).PairwiseDisjoint S) (f : Point d → ℝ) :
    measureMaximal ν G f =
      ∑ k ∈ s, (S k).indicator (measureMaximal ν (Gk k) ((S k).indicator f)) := by
  funext x
  have hmemG : ∀ R ∈ G, ∃ j ∈ s, R ∈ Gk j := by
    intro R hR
    rw [hG] at hR
    simpa using hR
  by_cases hx : ∃ k ∈ s, x ∈ S k
  · obtain ⟨k, hk, hxk⟩ := hx
    rw [sum_indicator_apply_of_mem hdisj _ hk hxk]
    unfold measureMaximal
    apply le_antisymm
    · refine iSup₂_le fun R hR => iSup_le fun hxR => ?_
      obtain ⟨j, hj, hRj⟩ := hmemG R hR
      have hjk : j = k := by
        by_contra hne
        exact Set.disjoint_left.mp (hdisj hj hk hne) (hsub j hj R hRj hxR) hxk
      subst hjk
      rw [← measureAverage_indicator_of_subset ν (hS j hj) (hsub j hj R hRj) f]
      exact le_iSup₂_of_le R hRj (le_iSup_of_le hxR le_rfl)
    · refine iSup₂_le fun R hR => iSup_le fun hxR => ?_
      have hRG : R ∈ G := by
        rw [hG]
        exact Set.mem_iUnion₂.mpr ⟨k, hk, hR⟩
      rw [measureAverage_indicator_of_subset ν (hS k hk) (hsub k hk R hR) f]
      exact le_iSup₂_of_le R hRG (le_iSup_of_le hxR le_rfl)
  · have hx' : ∀ k ∈ s, x ∉ S k := fun k hk hxk => hx ⟨k, hk, hxk⟩
    rw [sum_indicator_apply_of_forall_notMem _ hx']
    refine le_antisymm ?_ zero_le
    unfold measureMaximal
    refine iSup₂_le fun R hR => iSup_le fun hxR => ?_
    obtain ⟨j, hj, hRj⟩ := hmemG R hR
    exact absurd (hsub j hj R hRj hxR) (hx' j hj)

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} {p : ℝ≥0∞}

/-- A finite sum of almost everywhere strongly measurable `[0, ∞]`-valued functions is almost
everywhere strongly measurable. -/
theorem aestronglyMeasurable_finset_sum_ennreal {s : Finset κ} {F : κ → α → ℝ≥0∞}
    (hF : ∀ k ∈ s, AEStronglyMeasurable (F k) ν) :
    AEStronglyMeasurable (∑ k ∈ s, F k) ν :=
  Finset.sum_induction F (fun g => AEStronglyMeasurable g ν) (fun _ _ ha hb => ha.add hb)
    aestronglyMeasurable_const hF

/-- For `0 < p < ∞` and measurable `g`, `‖g‖_{L^p(ν)}^p = ∫ |g|^p dν`. -/
theorem eLpNorm_rpow_toReal_eq_lintegral (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    {ε : Type*} [TopologicalSpace ε] [ESeminormedAddMonoid ε] {g : α → ε}
    (hg : AEStronglyMeasurable g ν) :
    eLpNorm g p ν ^ p.toReal = ∫⁻ x, ‖g x‖ₑ ^ p.toReal ∂ν := by
  have hq : p.toReal ≠ 0 := (ENNReal.toReal_pos hp0 hptop).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hg, ← ENNReal.rpow_mul,
    one_div_mul_cancel hq, ENNReal.rpow_one]

/-- For `0 < p < ∞`, measurable `S` and measurable `g 1_S`,
`‖g 1_S‖_{L^p(ν)}^p = ∫_S |g|^p dν`. -/
theorem eLpNorm_indicator_rpow_toReal (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    {ε : Type*} [TopologicalSpace ε] [ESeminormedAddMonoid ε] {S : Set α}
    (hS : MeasurableSet S) {g : α → ε} (hg : AEStronglyMeasurable (S.indicator g) ν) :
    eLpNorm (S.indicator g) p ν ^ p.toReal = ∫⁻ x in S, ‖g x‖ₑ ^ p.toReal ∂ν := by
  classical
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  rw [eLpNorm_rpow_toReal_eq_lintegral hp0 hptop hg, ← lintegral_indicator hS]
  congr 1
  funext x
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
  · simp [hx, ENNReal.zero_rpow_of_pos hq]

/-- An integral over a finite disjoint union: if `H` vanishes outside the pairwise disjoint
measurable sets `S_k`, then `∫ H dν = ∑_k ∫_{S_k} H dν`. -/
theorem lintegral_eq_sum_setLIntegral {s : Finset κ} {S : κ → Set α}
    (hS : ∀ k ∈ s, MeasurableSet (S k)) (hdisj : (s : Set κ).PairwiseDisjoint S)
    {H : α → ℝ≥0∞} (hH : ∀ x, (∀ k ∈ s, x ∉ S k) → H x = 0) :
    ∫⁻ x, H x ∂ν = ∑ k ∈ s, ∫⁻ x in S k, H x ∂ν := by
  classical
  have hU : MeasurableSet (⋃ k ∈ s, S k) := Finset.measurableSet_biUnion s hS
  have hind : H = (⋃ k ∈ s, S k).indicator H := by
    funext x
    by_cases hx : x ∈ ⋃ k ∈ s, S k
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_apply_eq_zero.mpr fun h => absurd h hx]
      exact hH x fun k hk hxk => hx (Set.mem_iUnion₂.mpr ⟨k, hk, hxk⟩)
  rw [hind, lintegral_indicator hU, lintegral_biUnion_finset hdisj hS]
  refine Finset.sum_congr rfl fun k hk => ?_
  refine setLIntegral_congr_fun (hS k hk) ?_
  intro x hx
  have hxU : x ∈ ⋃ k ∈ s, S k := Set.mem_iUnion₂.mpr ⟨k, hk, hx⟩
  rw [Set.indicator_of_mem hxU]

/-- **Localization, norms** (second identity of localization to disjoint large rectangles). For pairwise
disjoint measurable `S_k`, measurable `1_{S_k} F_k` and `0 < p < ∞`,
`‖∑_k 1_{S_k} F_k‖_{L^p(ν)}^p = ∑_k ‖1_{S_k} F_k‖_{L^p(ν)}^p`. -/
theorem eLpNorm_rpow_sum_indicator (hp0 : p ≠ 0) (hptop : p ≠ ⊤) {s : Finset κ}
    {S : κ → Set α} (hS : ∀ k ∈ s, MeasurableSet (S k))
    (hdisj : (s : Set κ).PairwiseDisjoint S) {F : κ → α → ℝ≥0∞}
    (hF : ∀ k ∈ s, AEStronglyMeasurable ((S k).indicator (F k)) ν) :
    eLpNorm (∑ k ∈ s, (S k).indicator (F k)) p ν ^ p.toReal =
      ∑ k ∈ s, eLpNorm ((S k).indicator (F k)) p ν ^ p.toReal := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  rw [eLpNorm_rpow_toReal_eq_lintegral hp0 hptop (aestronglyMeasurable_finset_sum_ennreal hF),
    lintegral_eq_sum_setLIntegral hS hdisj]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [eLpNorm_indicator_rpow_toReal hp0 hptop (hS k hk) (hF k hk)]
    refine setLIntegral_congr_fun (hS k hk) ?_
    intro x hx
    dsimp only
    rw [sum_indicator_apply_of_mem hdisj F hk hx]
  · intro x hx
    rw [sum_indicator_apply_of_forall_notMem F hx, eNorm_zero, ENNReal.zero_rpow_of_pos hq]

/-- For pairwise disjoint measurable `S_k`, measurable `g` and `0 < p < ∞`,
`∑_k ‖g 1_{S_k}‖_{L^p(ν)}^p ≤ ‖g‖_{L^p(ν)}^p`. -/
theorem sum_eLpNorm_indicator_rpow_le (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    {ε : Type*} [TopologicalSpace ε] [ESeminormedAddMonoid ε] {s : Finset κ}
    {S : κ → Set α} (hS : ∀ k ∈ s, MeasurableSet (S k))
    (hdisj : (s : Set κ).PairwiseDisjoint S) {g : α → ε} (hg : AEStronglyMeasurable g ν) :
    ∑ k ∈ s, eLpNorm ((S k).indicator g) p ν ^ p.toReal ≤ eLpNorm g p ν ^ p.toReal := by
  rw [Finset.sum_congr rfl fun k hk =>
      eLpNorm_indicator_rpow_toReal hp0 hptop (hS k hk) (hg.indicator (hS k hk)),
    ← lintegral_biUnion_finset hdisj hS, eLpNorm_rpow_toReal_eq_lintegral hp0 hptop hg]
  exact setLIntegral_le_lintegral _ _

/-- **Localization of the norm estimate** for an arbitrary measure `ν`.
If `G = ⋃_{k ∈ s} G_k` with the
rectangles of `G_k` inside pairwise disjoint measurable sets `S_k`, and each localized
estimate `‖M_{G_k,ν}(f 1_{S_k})‖_{L^p(ν)} ≤ B ‖f 1_{S_k}‖_{L^p(ν)}` holds, then
`‖M_{G,ν} f‖_{L^p(ν)} ≤ B ‖f‖_{L^p(ν)}` for `0 < p < ∞` and measurable `f`. -/
theorem eLpNorm_measureMaximal_le_of_localized {ν : Measure (Point d)} (hp0 : p ≠ 0)
    (hptop : p ≠ ⊤) {G : Set (Rectangle d)} {s : Finset κ} {Gk : κ → Set (Rectangle d)}
    {S : κ → Set (Point d)} (hG : G = ⋃ k ∈ s, Gk k) (hS : ∀ k ∈ s, MeasurableSet (S k))
    (hsub : ∀ k ∈ s, ∀ R ∈ Gk k, rectangle R ⊆ S k)
    (hdisj : (s : Set κ).PairwiseDisjoint S) {f : Point d → ℝ}
    (hf : AEStronglyMeasurable f ν) (B : ℝ≥0∞)
    (hB : ∀ k ∈ s, eLpNorm (measureMaximal ν (Gk k) ((S k).indicator f)) p ν ≤
      B * eLpNorm ((S k).indicator f) p ν) :
    eLpNorm (measureMaximal ν G f) p ν ≤ B * eLpNorm f p ν := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hloc := measureMaximal_eq_sum_indicator ν hG hS hsub hdisj f
  by_cases hM : AEStronglyMeasurable (measureMaximal ν G f) ν
  · -- Each localized piece `1_{S_k} M_{G_k,ν}(f 1_{S_k}) = 1_{S_k} M_{G,ν} f` is measurable.
    have hF : ∀ k ∈ s, AEStronglyMeasurable
        ((S k).indicator (measureMaximal ν (Gk k) ((S k).indicator f))) ν := by
      intro k hk
      have hpiece : (S k).indicator (measureMaximal ν (Gk k) ((S k).indicator f)) =
          (S k).indicator (measureMaximal ν G f) := by
        classical
        funext x
        by_cases hx : x ∈ S k
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, hloc,
            sum_indicator_apply_of_mem hdisj _ hk hx]
        · simp [hx]
      rw [hpiece]
      exact hM.indicator (hS k hk)
    rw [← ENNReal.rpow_le_rpow_iff hq, ENNReal.mul_rpow_of_nonneg _ _ hq.le, hloc,
      eLpNorm_rpow_sum_indicator hp0 hptop hS hdisj hF]
    calc ∑ k ∈ s, eLpNorm ((S k).indicator
            (measureMaximal ν (Gk k) ((S k).indicator f))) p ν ^ p.toReal
        ≤ ∑ k ∈ s, B ^ p.toReal * eLpNorm ((S k).indicator f) p ν ^ p.toReal := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [← ENNReal.mul_rpow_of_nonneg _ _ hq.le]
          refine ENNReal.rpow_le_rpow ?_ hq.le
          exact (eLpNorm_indicator_le _ (hS k hk).nullMeasurableSet).trans (hB k hk)
      _ = B ^ p.toReal * ∑ k ∈ s, eLpNorm ((S k).indicator f) p ν ^ p.toReal :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ B ^ p.toReal * eLpNorm f p ν ^ p.toReal := by
          gcongr
          exact sum_eLpNorm_indicator_rpow_le hp0 hptop hS hdisj hf
  · -- Otherwise some `M_{G_k,ν}(f 1_{S_k})` is not measurable, so its localized bound
    -- forces `B ‖f‖_{L^p(ν)} = ∞`.
    have hex : ∃ k ∈ s,
        ¬ AEStronglyMeasurable (measureMaximal ν (Gk k) ((S k).indicator f)) ν := by
      by_contra hall
      simp only [not_exists, not_and, not_not] at hall
      apply hM
      rw [hloc]
      exact aestronglyMeasurable_finset_sum_ennreal fun k hk => (hall k hk).indicator (hS k hk)
    obtain ⟨k, hk, hnot⟩ := hex
    have htop : B * eLpNorm ((S k).indicator f) p ν = ⊤ := by
      have := hB k hk
      rw [eLpNorm_of_not_aestronglyMeasurable hnot, top_le_iff] at this
      exact this
    have hle : B * eLpNorm ((S k).indicator f) p ν ≤ B * eLpNorm f p ν := by
      gcongr
      exact eLpNorm_indicator_le _ (hS k hk).nullMeasurableSet
    rw [htop, top_le_iff] at hle
    rw [hle]
    exact le_top

/-- For `0 < p < ∞` and measurable `g`, `‖g‖_{L^p(ν)}^p = ∫ |g|^p dν`, with the exponent
given as a real number. -/
theorem eLpNorm_ofReal_rpow_eq_lintegral {p : ℝ} (hp : 0 < p)
    {ε : Type*} [TopologicalSpace ε] [ESeminormedAddMonoid ε] {g : α → ε}
    (hg : AEStronglyMeasurable g ν) :
    eLpNorm g (ENNReal.ofReal p) ν ^ p = ∫⁻ x, ‖g x‖ₑ ^ p ∂ν := by
  have h := eLpNorm_rpow_toReal_eq_lintegral (ENNReal.ofReal_pos.2 hp).ne'
    ENNReal.ofReal_ne_top hg
  rwa [ENNReal.toReal_ofReal hp.le] at h

end Localization

/-! ## Ancestors in a finite tree

In a tree with nodes `Node ℓ` at depth `ℓ` and parent maps `up ℓ`, `upTo up h J` is the ancestor
at depth `ℓ` of a node `J` at depth `L = ℓ + n`. Ancestors compose, and the ancestors of the
nodes attached to the constructed intervals are attached to the ancestor intervals. -/

section TreeAncestors

variable {Node : ℕ → Type*}

/-- Transporting a node along an equality of depths commutes with the parent map. -/
theorem up_cast (up : ∀ ℓ, Node (ℓ + 1) → Node ℓ) {x y : ℕ} (hxy : x = y)
    (h : Node (x + 1) = Node (y + 1)) (h' : Node x = Node y) (J : Node (x + 1)) :
    up y (cast h J) = cast h' (up x J) := by
  subst hxy
  rfl

/-- Going up `a + n` levels is going up `n` levels and then `a` levels. -/
theorem upIter_add (up : ∀ ℓ, Node (ℓ + 1) → Node ℓ) (ℓ a : ℕ) :
    ∀ (n : ℕ) (J : Node (ℓ + a + n)),
      upIter up ℓ (a + n) (cast (congrArg Node (Nat.add_assoc ℓ a n)) J) =
        upIter up ℓ a (upIter up (ℓ + a) n J)
  | 0, _ => rfl
  | n + 1, J => by
    have hup : up (ℓ + (a + n)) (cast (congrArg Node (Nat.add_assoc ℓ a (n + 1))) J) =
        cast (congrArg Node (Nat.add_assoc ℓ a n)) (up (ℓ + a + n) J) :=
      up_cast up (Nat.add_assoc ℓ a n) _ _ J
    exact (congrArg (upIter up ℓ (a + n)) hup).trans (upIter_add up ℓ a n (up (ℓ + a + n) J))

/-- **Ancestors compose.** For `ℓ' ≤ ℓ ≤ L`, the ancestor at depth `ℓ'` of a node at depth `L`
is the ancestor at depth `ℓ'` of its ancestor at depth `ℓ`. -/
theorem upTo_upTo (up : ∀ ℓ, Node (ℓ + 1) → Node ℓ) {ℓ' a ℓ n n' L : ℕ} (h₁ : ℓ' + a = ℓ)
    (h₂ : ℓ + n = L) (h₃ : ℓ' + n' = L) (J : Node L) :
    upTo up h₁ (upTo up h₂ J) = upTo up h₃ J := by
  subst h₁ h₂
  obtain rfl : n' = a + n := by omega
  exact (upIter_add up ℓ' a n J).symm

variable [∀ ℓ, DecidableEq (Node ℓ)]

/-- **Ancestors of attached nodes.** In a tree simulation, the ancestor at depth `ℓ'` of the
node attached to the interval `t` at depth `ℓ = ℓ' + a` is the node attached to the interval
`⌊t / 2^(N a)⌋` at depth `ℓ'`, the interval containing `t`. -/
theorem TreeSimulation.upTo_A_eq {up : ∀ ℓ, Node (ℓ + 1) → Node ℓ} {ν : ∀ ℓ, Node ℓ → ℝ}
    {L N : ℕ} {root : Node 0} (S : TreeSimulation up ν L N root) {ℓ' a ℓ : ℕ}
    (h : ℓ' + a = ℓ) (hℓ : ℓ ≤ L) (t : Fin (2 ^ (N * ℓ))) (t' : Fin (2 ^ (N * ℓ')))
    (ht : (t : ℕ) / 2 ^ (N * a) = t') :
    upTo up h (S.A ℓ t) = S.A ℓ' t' := by
  subst h
  obtain rfl : t' = ancestorIndex N ℓ' a t := Fin.ext ht.symm
  exact S.upIter_A hℓ t

end TreeAncestors

/-! ## The finite estimate for product trees

In each factor `i` there is a finite tree with nodes `Node i ℓ`, parent maps `up i ℓ`, a single
root and masses `ν i ℓ`, additive to depth `L`. The cells are the products `J` of nodes at
depth `L`, with product mass `μ(J) = ∏_i ν_i(J_i)` (`productWeight`). A rectangle of the family
is a product of nodes `Q_i` at depths `ℓ_i`; its cells are those `J` with `J_i` below `Q_i` for
every `i` (`productCellsBelow`). -/

section ProductTrees

open Set BoxIntegral
open scoped NNReal

variable {m L N : ℕ} {Node : Fin m → ℕ → Type*} [∀ i ℓ, Fintype (Node i ℓ)]
  [∀ i ℓ, DecidableEq (Node i ℓ)] {up : ∀ i ℓ, Node i (ℓ + 1) → Node i ℓ}
  {ν : ∀ i ℓ, Node i ℓ → ℝ} {root : ∀ i, Node i 0} {κ : Type*}

/-- The cells of the product `Q_1 × ⋯ × Q_m` of nodes at depths `ℓ_i` (`ℓ_i + n_i = L`): the
products `J` of nodes at depth `L` with `J_i` below `Q_i` for every `i`. -/
def productCellsBelow (up : ∀ i ℓ, Node i (ℓ + 1) → Node i ℓ) {ℓ n : Fin m → ℕ}
    (hL : ∀ i, ℓ i + n i = L) (Q : ∀ i, Node i (ℓ i)) : Finset (∀ i, Node i L) :=
  Finset.univ.filter fun J => ∀ i, upTo (up i) (hL i) (J i) = Q i

/-- The product mass `μ(J) = ∏_i ν_i(J_i)` of a cell. -/
def productWeight (ν : ∀ i ℓ, Node i ℓ → ℝ) (J : ∀ i, Node i L) : ℝ≥0 :=
  ∏ i, (ν i L (J i)).toNNReal

/-- The map `π` of the proof: the product of the nodes attached to the bottom intervals
containing the coordinates of `x`. -/
def simProj (S : ∀ i, TreeSimulation (up i) (ν i) L N (root i)) (x : Point (intervalDims m)) :
    ∀ i, Node i L :=
  fun i => (S i).A L (cellIndex (N * L) (x (factorCoord i)))

/-- The lifted family `𝒢̃`: for each member `k` of the family, the products `∏_i K_i` of
constructed intervals at the depths of `k` whose attached nodes are the nodes of `k`. -/
def liftedFamily (S : ∀ i, TreeSimulation (up i) (ν i) L N (root i)) (T : Finset κ)
    (depth : κ → Fin m → ℕ) (node : ∀ k i, Node i (depth k i)) :
    Set (Rectangle (intervalDims m)) :=
  {R | ∃ k ∈ T, ∃ t : ∀ i, Fin (2 ^ (N * depth k i)),
    (∀ i, (S i).A (depth k i) (t i) = node k i) ∧ R = simRect N (depth k) t}

section Lift

variable (S : ∀ i, TreeSimulation (up i) (ν i) L N (root i))

omit [∀ i ℓ, Fintype (Node i ℓ)] in
theorem simLift_of_mem (h : (∀ i, Node i L) → ℝ) {x : Point (intervalDims m)}
    (hx : x ∈ unitCube m) : simLift S h x = h (simProj S x) :=
  Set.indicator_of_mem hx _

omit [∀ i ℓ, Fintype (Node i ℓ)] in
theorem simLift_of_notMem (h : (∀ i, Node i L) → ℝ) {x : Point (intervalDims m)}
    (hx : x ∉ unitCube m) : simLift S h x = 0 :=
  Set.indicator_of_notMem hx _

omit [∀ i ℓ, Fintype (Node i ℓ)] in
/-- The lift is the sum of its constant values on the products of bottom intervals. -/
theorem simLift_apply_eq_sum (h : (∀ i, Node i L) → ℝ) (y : Point (intervalDims m)) :
    simLift S h y = ∑ s : Fin m → Fin (2 ^ (N * L)),
      (rectangle (simRect N (fun _ => L) s)).indicator (fun _ => h fun i => (S i).A L (s i)) y := by
  by_cases hy : y ∈ unitCube m
  · rw [Finset.sum_eq_single (fun i => cellIndex (N * L) (y (factorCoord i)))]
    · rw [Set.indicator_of_mem ((mem_rectangle_simRect_bottom_iff _ y).2 ⟨hy, fun _ => rfl⟩)]
      exact simLift_of_mem S h hy
    · intro s _ hs
      refine Set.indicator_of_notMem (fun hmem => hs ?_) _
      exact funext fun i => (((mem_rectangle_simRect_bottom_iff s y).1 hmem).2 i).symm
    · intro hs
      exact absurd (Finset.mem_univ _) hs
  · rw [simLift_of_notMem S h hy]
    exact (Finset.sum_eq_zero fun s _ => Set.indicator_of_notMem
      (fun hmem => hy ((mem_rectangle_simRect_bottom_iff s y).1 hmem).1) _).symm

omit [∀ i ℓ, Fintype (Node i ℓ)] in
theorem measurable_simLift (h : (∀ i, Node i L) → ℝ) : Measurable (simLift S h) := by
  have hsum : simLift S h = fun y => ∑ s : Fin m → Fin (2 ^ (N * L)),
      (rectangle (simRect N (fun _ => L) s)).indicator (fun _ => h fun i => (S i).A L (s i)) y :=
    funext (simLift_apply_eq_sum S h)
  rw [hsum]
  exact Finset.measurable_sum _ fun s _ => measurable_const.indicator (measurableSet_rectangle _)

/-- **Membership in the lifted rectangles.** A point `x` of `(0, 1]^m` lies in a lifted
rectangle of the member with nodes `Q_i` exactly when `π(x)` is a cell of `Q_1 × ⋯ × Q_m`. -/
theorem simProj_mem_productCellsBelow_iff {ℓ n : Fin m → ℕ} (hL : ∀ i, ℓ i + n i = L)
    (Q : ∀ i, Node i (ℓ i)) {x : Point (intervalDims m)} (hx : x ∈ unitCube m) :
    simProj S x ∈ productCellsBelow up hL Q ↔
      ∃ t : ∀ i, Fin (2 ^ (N * ℓ i)),
        (∀ i, (S i).A (ℓ i) (t i) = Q i) ∧ x ∈ rectangle (simRect N ℓ t) := by
  simp only [productCellsBelow, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hJ
    refine ⟨fun i => ⟨(cellIndex (N * L) (x (factorCoord i)) : ℕ) / 2 ^ (N * n i), ?_⟩,
      fun i => ?_, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, ← Nat.mul_add, hL i]
      exact (cellIndex _ _).isLt
    · rw [← hJ i]
      exact ((S i).upTo_A_eq (hL i) le_rfl _ _ rfl).symm
    · exact (mem_rectangle_simRect_iff hL _ x).2 ⟨hx, fun i => rfl⟩
  · rintro ⟨t, ht, hxt⟩ i
    rw [← ht i]
    exact (S i).upTo_A_eq (hL i) le_rfl _ _ (((mem_rectangle_simRect_iff hL t x).1 hxt).2 i)

variable (hν0 : ∀ i ℓ Q, 0 ≤ ν i ℓ Q)
  (hadd : ∀ i, ∀ ℓ < L, ∀ Q : Node i ℓ,
    ν i ℓ Q = ∑ J ∈ Finset.univ.filter (fun J => up i ℓ J = Q), ν i (ℓ + 1) J)
include hν0 hadd

/-- **Averages over a lifted rectangle.** If the constructed intervals `t_i`
at depths `ℓ_i` carry the nodes `Q_i`, the average of `|g ∘ π|` over their product is
`∑_{J ⊂ Q} |g(J)| μ(J) / ∏_i ν_i(Q_i)`. -/
theorem setLIntegral_simLift_div_volume_of_node (h : (∀ i, Node i L) → ℝ) {ℓ n : Fin m → ℕ}
    (hL : ∀ i, ℓ i + n i = L) (Q : ∀ i, Node i (ℓ i)) (t : ∀ i, Fin (2 ^ (N * ℓ i)))
    (ht : ∀ i, (S i).A (ℓ i) (t i) = Q i) :
    (∫⁻ y in rectangle (simRect N ℓ t), ENNReal.ofReal |simLift S h y|) /
        volume (rectangle (simRect N ℓ t)) =
      ENNReal.ofReal ((∑ J ∈ productCellsBelow up hL Q, |h J| * productWeight ν J) /
        ∏ i, ν i (ℓ i) (Q i)) := by
  rw [setLIntegral_simLift_div_volume S hν0 hadd h hL t]
  congr 1
  simp only [ht]
  rw [Finset.sum_div, productCellsBelow, Finset.sum_filter]
  refine Finset.sum_congr rfl fun J _ => ?_
  by_cases hJ : ∀ i, upTo (up i) (hL i) (J i) = Q i
  · rw [ite_eq_left hJ, mul_div_assoc]
    congr 1
    rw [productWeight, NNReal.coe_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ite_eq_left (hJ i), Real.coe_toNNReal _ (hν0 i L (J i))]
  · obtain ⟨i, hi⟩ := not_forall.1 hJ
    rw [ite_eq_right hJ, Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), mul_zero]

/-- **The mass of a product of nodes.** If the constructed intervals `t_i` carry the nodes
`Q_i`, then `∑_{J ⊂ Q} μ(J) = ∏_i ν_i(Q_i)`: the average of the constant `1` over the lifted
rectangle is `1`. -/
theorem sum_productWeight_eq_prod {ℓ n : Fin m → ℕ} (hL : ∀ i, ℓ i + n i = L)
    (Q : ∀ i, Node i (ℓ i)) (t : ∀ i, Fin (2 ^ (N * ℓ i)))
    (ht : ∀ i, (S i).A (ℓ i) (t i) = Q i) :
    ∑ J ∈ productCellsBelow up hL Q, (productWeight ν J : ℝ) = ∏ i, ν i (ℓ i) (Q i) := by
  have hP : 0 < ∏ i, ν i (ℓ i) (Q i) := Finset.prod_pos fun i _ => by
    rw [← ht i]
    exact (S i).pos (ℓ i) (by have := hL i; omega) (t i)
  have hvol0 : volume (rectangle (simRect N ℓ t)) ≠ 0 := by
    rw [volume_rectangle_simRect]
    exact (ENNReal.ofReal_pos.2 (Finset.prod_pos fun i _ => by positivity)).ne'
  have hvoltop : volume (rectangle (simRect N ℓ t)) ≠ ⊤ := by
    rw [volume_rectangle_simRect]
    exact ENNReal.ofReal_ne_top
  have hconst : ∀ y ∈ rectangle (simRect N ℓ t),
      ENNReal.ofReal |simLift S (fun _ => (1 : ℝ)) y| = 1 := by
    intro y hy
    rw [simLift_of_mem S _ ((mem_rectangle_simRect_iff hL t y).1 hy).1, abs_one,
      ENNReal.ofReal_one]
  have hone : (∫⁻ y in rectangle (simRect N ℓ t), ENNReal.ofReal |simLift S (fun _ => (1 : ℝ)) y|) /
      volume (rectangle (simRect N ℓ t)) = 1 := by
    rw [setLIntegral_congr_fun (measurableSet_rectangle _) hconst, setLIntegral_const, one_mul,
      ENNReal.div_self hvol0 hvoltop]
  rw [setLIntegral_simLift_div_volume_of_node S hν0 hadd _ hL Q t ht] at hone
  simp only [abs_one, one_mul] at hone
  exact (div_eq_one_iff_eq hP.ne').1 (ENNReal.ofReal_eq_one.1 hone)

/-- The average of `g ∘ π` over a lifted rectangle is the `μ`-average of `g` over the cells of
the corresponding product of nodes. -/
theorem setLIntegral_simLift_div_volume_eq_finiteAverage (g : (∀ i, Node i L) → ℝ≥0)
    {ℓ n : Fin m → ℕ} (hL : ∀ i, ℓ i + n i = L) (Q : ∀ i, Node i (ℓ i))
    (t : ∀ i, Fin (2 ^ (N * ℓ i))) (ht : ∀ i, (S i).A (ℓ i) (t i) = Q i) :
    (∫⁻ y in rectangle (simRect N ℓ t), ENNReal.ofReal |simLift S (fun J => (g J : ℝ)) y|) /
        volume (rectangle (simRect N ℓ t)) =
      finiteAverage (productWeight ν) (productCellsBelow up hL Q) g := by
  rw [setLIntegral_simLift_div_volume_of_node S hν0 hadd _ hL Q t ht,
    ← sum_productWeight_eq_prod S hν0 hadd hL Q t ht, ← ENNReal.ofReal_coe_nnreal]
  congr 1
  simp only [finiteAverage, NNReal.coe_div, NNReal.coe_sum, NNReal.coe_mul, NNReal.abs_eq]

/-- **The lifted maximal function.** `M_{𝒢̃}(g ∘ π) = (M_{𝒢,μ} g) ∘ π`: on
`(0, 1]^m` a point lies in exactly one lifted rectangle for each member whose cells contain
`π(x)`, and the lifted averages are the `μ`-averages; outside `(0, 1]^m` both sides vanish. -/
theorem maximal_liftedFamily (T : Finset κ) (depth n : κ → Fin m → ℕ)
    (hdn : ∀ k i, depth k i + n k i = L) (node : ∀ k i, Node i (depth k i))
    (g : (∀ i, Node i L) → ℝ≥0) :
    maximal (liftedFamily S T depth node) (simLift S fun J => (g J : ℝ)) =
      fun y => ENNReal.ofReal |simLift S (fun J => (finiteMaximal (productWeight ν) T
        (fun k => productCellsBelow up (hdn k) (node k)) g J : ℝ)) y| := by
  funext x
  by_cases hx : x ∈ unitCube m
  · rw [simLift_of_mem S _ hx, NNReal.abs_eq, ENNReal.ofReal_coe_nnreal]
    unfold maximal
    apply le_antisymm
    · refine iSup₂_le fun R hR => iSup_le fun hxR => ?_
      obtain ⟨k, hk, t, ht, rfl⟩ := hR
      rw [setLIntegral_simLift_div_volume_eq_finiteAverage S hν0 hadd g (hdn k) (node k) t ht]
      exact ENNReal.coe_le_coe.2 (Finset.le_sup
        (f := fun k => finiteAverage (productWeight ν) (productCellsBelow up (hdn k) (node k)) g)
        (Finset.mem_filter.2
          ⟨hk, (simProj_mem_productCellsBelow_iff S (hdn k) (node k) hx).2 ⟨t, ht, hxR⟩⟩))
    · rcases (T.filter fun k => simProj S x ∈ productCellsBelow up (hdn k) (node k)).eq_empty_or_nonempty
        with he | hne
      · have h0 : finiteMaximal (productWeight ν) T
            (fun k => productCellsBelow up (hdn k) (node k)) g (simProj S x) = 0 := by
          rw [finiteMaximal, he, Finset.sup_empty, bot_eq_zero]
        rw [h0, ENNReal.coe_zero]
        exact zero_le
      · obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_sup _ hne
          (fun k => finiteAverage (productWeight ν) (productCellsBelow up (hdn k) (node k)) g)
        rw [Finset.mem_filter] at hk
        obtain ⟨t, ht, hxt⟩ := (simProj_mem_productCellsBelow_iff S (hdn k) (node k) hx).1 hk.2
        have hmax : finiteMaximal (productWeight ν) T
            (fun k => productCellsBelow up (hdn k) (node k)) g (simProj S x) =
              finiteAverage (productWeight ν) (productCellsBelow up (hdn k) (node k)) g :=
          hkeq
        rw [hmax, ← setLIntegral_simLift_div_volume_eq_finiteAverage S hν0 hadd g (hdn k) (node k)
          t ht]
        exact le_iSup₂_of_le (simRect N (depth k) t) ⟨k, hk.1, t, ht, rfl⟩
          (le_iSup_of_le hxt le_rfl)
  · rw [simLift_of_notMem S _ hx, abs_zero, ENNReal.ofReal_zero]
    unfold maximal
    refine le_antisymm (iSup₂_le fun R hR => iSup_le fun hxR => ?_) zero_le
    obtain ⟨k, -, t, -, rfl⟩ := hR
    exact absurd ((mem_rectangle_simRect_iff (hdn k) t x).1 hxR).1 hx

variable (hroot : ∀ i (Q : Node i 0), Q = root i)
include hroot

/-- **Norms of the lift.** For `p > 0`,
`∫ |h ∘ π|^p = ∑_J h(J)^p μ(J) / ∏_i ν_i(root_i)`. -/
theorem lintegral_simLift_nnreal (h : (∀ i, Node i L) → ℝ≥0) {p : ℝ} (hp : 0 < p) :
    ∫⁻ y, ENNReal.ofReal |simLift S (fun J => (h J : ℝ)) y| ^ p =
      ((∑ J, h J ^ p * productWeight ν J) / ∏ i, (ν i 0 (root i)).toNNReal : ℝ≥0) := by
  rw [lintegral_simLift_ofReal_rpow S hν0 hadd _ hp, ← ENNReal.ofReal_coe_nnreal]
  congr 1
  rw [NNReal.coe_div, NNReal.coe_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [NNReal.coe_mul, NNReal.coe_rpow, NNReal.abs_eq, mul_div_assoc, productWeight,
    NNReal.coe_prod, NNReal.coe_prod, ← Finset.prod_div_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ite_eq_left (hroot i _), Real.coe_toNNReal _ (hν0 _ _ _), Real.coe_toNNReal _ (hν0 _ _ _)]

/-- The lift of a nonnegative function of the cells lies in every `L^p`, `0 < p < ∞`. -/
theorem memLp_simLift (h : (∀ i, Node i L) → ℝ≥0) {p : ℝ} (hp : 0 < p) :
    MemLp (simLift S fun J => (h J : ℝ)) (ENNReal.ofReal p) volume := by
  have hmeas := (measurable_simLift S fun J => (h J : ℝ)).aestronglyMeasurable (μ := volume)
  have h1 := eLpNorm_ofReal_rpow_eq_lintegral hp hmeas
  simp only [Real.eNorm_eq_ofReal_abs] at h1
  rw [lintegral_simLift_nnreal S hν0 hadd hroot h hp] at h1
  have h2 : eLpNorm (simLift S fun J => (h J : ℝ)) (ENNReal.ofReal p) volume ^ p < ⊤ := by
    rw [h1]
    exact ENNReal.coe_lt_top
  exact (ENNReal.rpow_lt_top_iff_of_pos hp).1 h2

end Lift

/-- The constructed interval `(t 2^{-M}, (t + 1) 2^{-M}]`, `M = N ℓ`, is the standard dyadic
interval of generation `M` with index `t`. -/
theorem intervalBox_eq_standardDyadicCube (N ℓ : ℕ) (t : Fin (2 ^ (N * ℓ))) :
    intervalBox N ℓ t =
      Zygmund.Dyadic.Geometry.standardDyadicCube ((N * ℓ : ℕ) : ℤ) fun _ => ((t : ℕ) : ℤ) := by
  have hz : (2 : ℝ) ^ (-((N * ℓ : ℕ) : ℤ)) = ((2 : ℝ) ^ (N * ℓ))⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  have hl : (intervalBox N ℓ t).lower = (Zygmund.Dyadic.Geometry.standardDyadicCube
      ((N * ℓ : ℕ) : ℤ) fun _ => ((t : ℕ) : ℤ)).lower := by
    funext j
    simp only [intervalBox, Zygmund.Dyadic.Geometry.standardDyadicCube,
      Zygmund.Dyadic.Geometry.rootBox, hz, Int.cast_natCast]
    ring
  have hu : (intervalBox N ℓ t).upper = (Zygmund.Dyadic.Geometry.standardDyadicCube
      ((N * ℓ : ℕ) : ℤ) fun _ => ((t : ℕ) : ℤ)).upper := by
    funext j
    simp only [intervalBox, Zygmund.Dyadic.Geometry.standardDyadicCube,
      Zygmund.Dyadic.Geometry.rootBox, hz, Int.cast_natCast]
    ring
  ext x
  simp only [Box.mem_def, hl, hu]

/-- Every constructed interval is a cube of the standard dyadic grid of `ℝ`. -/
theorem intervalBox_mem_standardDyadicGrid (N ℓ : ℕ) (t : Fin (2 ^ (N * ℓ))) :
    ∃ k : ℤ, intervalBox N ℓ t ∈ (Zygmund.Dyadic.Geometry.standardDyadicGrid 1).cubes k := by
  refine ⟨-((N * ℓ : ℕ) : ℤ), ?_⟩
  rw [← CubeGrid.cubesAtGeneration_neg, neg_neg,
    Zygmund.Dyadic.Geometry.standardDyadicGrid_cubesAtGeneration,
    intervalBox_eq_standardDyadicCube]
  exact ⟨_, rfl⟩

omit [∀ i ℓ, Fintype (Node i ℓ)] in
/-- The lifted family consists of products of standard dyadic intervals. -/
theorem liftedFamily_subset_gridRectangles (S : ∀ i, TreeSimulation (up i) (ν i) L N (root i))
    (T : Finset κ) (depth : κ → Fin m → ℕ) (node : ∀ k i, Node i (depth k i)) :
    liftedFamily S T depth node ⊆
      gridRectangles fun _ : Fin m => Zygmund.Dyadic.Geometry.standardDyadicGrid 1 := by
  rintro R ⟨k, -, t, -, rfl⟩ i
  exact intervalBox_mem_standardDyadicGrid N (depth k i) (t i)

/-- **The lifted family is weakly incomparable.** If a lifted rectangle of `k`
lies strictly inside one of `k'` in every factor, then in every factor the depth of `k'` is
smaller and its interval is an ancestor, so the cells of `k` lie below the nodes of `k'`. -/
theorem weaklyIncomparable_liftedFamily (S : ∀ i, TreeSimulation (up i) (ν i) L N (root i))
    (hN : 1 ≤ N) (T : Finset κ) (depth n : κ → Fin m → ℕ) (hdn : ∀ k i, depth k i + n k i = L)
    (node : ∀ k i, Node i (depth k i))
    (hinc : ∀ k ∈ T, ∀ k' ∈ T, ¬ ∀ i, depth k' i < depth k i ∧
      Finset.univ.filter (fun c => upTo (up i) (hdn k i) c = node k i) ⊆
        Finset.univ.filter (fun c => upTo (up i) (hdn k' i) c = node k' i)) :
    WeaklyIncomparable (liftedFamily S T depth node) := by
  rintro R ⟨k, hk, t, ht, rfl⟩ R' ⟨k', hk', t', ht', rfl⟩ hall
  refine hinc k hk k' hk' fun i => ?_
  have hss : (intervalBox N (depth k i) (t i) : Set (Fin 1 → ℝ)) ⊂
      intervalBox N (depth k' i) (t' i) := hall i
  have hlt := lt_of_coe_intervalBox_ssubset hN (t i) (t' i) hss
  have hdiv := ((coe_intervalBox_subset_iff hN (t i) (t' i)).1 hss.1).2
  have hle : depth k i ≤ L := by have := hdn k i; omega
  have h₁ : depth k' i + (depth k i - depth k' i) = depth k i := by omega
  refine ⟨hlt, fun c hc => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  rw [← upTo_upTo (up i) h₁ (hdn k i) (hdn k' i), hc, ← ht i,
    (S i).upTo_A_eq h₁ hle (t i) (t' i) hdiv, ht' i]

/-- **Finite product estimate, dyadic rational masses** (the product-measure maximal estimate). Let each factor carry a finite tree with a single root of positive mass and
additive nonnegative masses to depth `L`, whose child-to-parent ratios are multiples of
`2^{-N}`, `N ≥ 1`. Let a finite family of products of nodes be weakly incomparable: no member
has, in every factor, a strictly deeper node whose cells lie below the node of another member.
Then for `1 < p < ∞` and `C` a constant of the maximal estimate for weakly incomparable families for `m` interval factors,
`∑_J (M_{𝒢,μ} g)(J)^p μ(J) ≤ (C (p')^(m-1))^p ∑_J g(J)^p μ(J)`.
-/
theorem finiteProductEstimate_of_dyadic {C : ℝ} (hC : IntervalFactorBound m C)
    (hne : ∀ i ℓ, Nonempty (Node i ℓ)) (hν0 : ∀ i ℓ Q, 0 ≤ ν i ℓ Q)
    (hadd : ∀ i, ∀ ℓ < L, ∀ Q : Node i ℓ,
      ν i ℓ Q = ∑ J ∈ Finset.univ.filter (fun J => up i ℓ J = Q), ν i (ℓ + 1) J)
    (hroot : ∀ i (Q : Node i 0), Q = root i) (hroot_pos : ∀ i, 0 < ν i 0 (root i))
    (hN : 1 ≤ N)
    (hdy : ∀ i, ∀ ℓ < L, ∀ J : Node i (ℓ + 1), 0 < ν i ℓ (up i ℓ J) →
      ∃ c : ℕ, (2 : ℝ) ^ N * ν i (ℓ + 1) J = c * ν i ℓ (up i ℓ J))
    (T : Finset κ) (depth n : κ → Fin m → ℕ) (hdn : ∀ k i, depth k i + n k i = L)
    (node : ∀ k i, Node i (depth k i))
    (hinc : ∀ k ∈ T, ∀ k' ∈ T, ¬ ∀ i, depth k' i < depth k i ∧
      Finset.univ.filter (fun c => upTo (up i) (hdn k i) c = node k i) ⊆
        Finset.univ.filter (fun c => upTo (up i) (hdn k' i) c = node k' i))
    {p : ℝ} (hp : 1 < p) (g : (∀ i, Node i L) → ℝ≥0) :
    ∑ J, finiteMaximal (productWeight ν) T (fun k => productCellsBelow up (hdn k) (node k)) g J ^ p *
        productWeight ν J ≤
      (C * (p / (p - 1)) ^ (m - 1)).toNNReal ^ p * ∑ J, g J ^ p * productWeight ν J := by
  have hp0 : 0 < p := by linarith
  -- Simulate each factor by nested dyadic intervals.
  obtain ⟨S⟩ : Nonempty (∀ i, TreeSimulation (up i) (ν i) L N (root i)) :=
    ⟨fun i => (exists_treeSimulation (up i) (ν i) L N (hne i) (hadd i) (root i) (hroot_pos i)
      (hdy i)).some⟩
  -- The maximal estimate for weakly incomparable families for the lifted family and the lifted function.
  have key := hC _ (liftedFamily S T depth node)
    (liftedFamily_subset_gridRectangles S T depth node)
    (weaklyIncomparable_liftedFamily S hN T depth n hdn node hinc) p hp _
    (memLp_simLift S hν0 hadd hroot g hp0)
  rw [maximal_liftedFamily S hν0 hadd T depth n hdn node g] at key
  -- Both norms are the weighted sums, divided by the root masses.
  have hmeasM : AEStronglyMeasurable (fun y => ENNReal.ofReal |simLift S (fun J =>
      (finiteMaximal (productWeight ν) T (fun k => productCellsBelow up (hdn k) (node k)) g J :
        ℝ)) y|) volume :=
    (ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp (measurable_simLift S _))).aestronglyMeasurable
  have hLeft := eLpNorm_ofReal_rpow_eq_lintegral hp0 hmeasM
  have hRight := eLpNorm_ofReal_rpow_eq_lintegral hp0
    ((measurable_simLift S fun J => (g J : ℝ)).aestronglyMeasurable (μ := volume))
  simp only [eNorm_eq_self] at hLeft
  simp only [Real.eNorm_eq_ofReal_abs] at hRight
  rw [lintegral_simLift_nnreal S hν0 hadd hroot _ hp0] at hLeft
  rw [lintegral_simLift_nnreal S hν0 hadd hroot g hp0] at hRight
  have key' := ENNReal.rpow_le_rpow key hp0.le
  have hb : ENNReal.ofReal (C * (p / (p - 1)) ^ (m - 1)) =
      ((C * (p / (p - 1)) ^ (m - 1)).toNNReal : ℝ≥0∞) := rfl
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, hLeft, hRight, hb,
    ← ENNReal.coe_rpow_of_nonneg _ hp0.le, ← ENNReal.coe_mul, ENNReal.coe_le_coe] at key'
  -- Clear the common factor `∏_i ν_i(root_i)`.
  have hP0 : 0 < ∏ i, (ν i 0 (root i)).toNNReal :=
    Finset.prod_pos fun i _ => Real.toNNReal_pos.2 (hroot_pos i)
  calc _ = (∑ J, finiteMaximal (productWeight ν) T (fun k => productCellsBelow up (hdn k) (node k))
          g J ^ p * productWeight ν J) / (∏ i, (ν i 0 (root i)).toNNReal) *
          ∏ i, (ν i 0 (root i)).toNNReal := (div_mul_cancel₀ _ hP0.ne').symm
    _ ≤ (C * (p / (p - 1)) ^ (m - 1)).toNNReal ^ p *
          ((∑ J, g J ^ p * productWeight ν J) / ∏ i, (ν i 0 (root i)).toNNReal) *
          ∏ i, (ν i 0 (root i)).toNNReal := by gcongr
    _ = (C * (p / (p - 1)) ^ (m - 1)).toNNReal ^ p * ∑ J, g J ^ p * productWeight ν J := by
      rw [mul_assoc, div_mul_cancel₀ _ hP0.ne']

/-- **Finite product estimate** (the product-measure maximal estimate). The estimate
of `finiteProductEstimate_of_dyadic` for arbitrary additive nonnegative masses: approximate the
child ratios in every factor by dyadic probability vectors with the same support, apply the
dyadic case to the resulting product masses `μ_n` and pass to the limit. The cells of the
family and its weak incomparability do not involve the masses. -/
theorem finiteProductEstimate {C : ℝ} (hC : IntervalFactorBound m C)
    (hne : ∀ i ℓ, Nonempty (Node i ℓ)) (hν0 : ∀ i ℓ Q, 0 ≤ ν i ℓ Q)
    (hadd : ∀ i, ∀ ℓ < L, ∀ Q : Node i ℓ,
      ν i ℓ Q = ∑ J ∈ Finset.univ.filter (fun J => up i ℓ J = Q), ν i (ℓ + 1) J)
    (hroot : ∀ i (Q : Node i 0), Q = root i) (hroot_pos : ∀ i, 0 < ν i 0 (root i))
    (T : Finset κ) (depth n : κ → Fin m → ℕ) (hdn : ∀ k i, depth k i + n k i = L)
    (node : ∀ k i, Node i (depth k i))
    (hinc : ∀ k ∈ T, ∀ k' ∈ T, ¬ ∀ i, depth k' i < depth k i ∧
      Finset.univ.filter (fun c => upTo (up i) (hdn k i) c = node k i) ⊆
        Finset.univ.filter (fun c => upTo (up i) (hdn k' i) c = node k' i))
    {p : ℝ} (hp : 1 < p) (g : (∀ i, Node i L) → ℝ≥0) :
    ∑ J, finiteMaximal (productWeight ν) T (fun k => productCellsBelow up (hdn k) (node k)) g J ^ p *
        productWeight ν J ≤
      (C * (p / (p - 1)) ^ (m - 1)).toNNReal ^ p * ∑ J, g J ^ p * productWeight ν J := by
  have hp0 : 0 < p := by linarith
  -- Dyadic approximations `ν' i n` of the masses in each factor.
  choose ν' hν'0 hν'add hν'root hν'zero hν'dy hν'lim using
    fun i => exists_dyadic_tree_approx (up i) (ν i) L (hν0 i) (hadd i)
  -- One dyadic level `M n ≥ 1` for all factors.
  have hlev : ∀ k : ℕ, ∃ M : ℕ, 1 ≤ M ∧ ∀ i, ∀ ℓ < L, ∀ J : Node i (ℓ + 1),
      0 < ν' i k ℓ (up i ℓ J) →
        ∃ c : ℕ, (2 : ℝ) ^ M * ν' i k (ℓ + 1) J = c * ν' i k ℓ (up i ℓ J) := by
    intro k
    choose M hM using fun i => hν'dy i k
    refine ⟨Finset.univ.sup M + 1, by omega, fun i ℓ hℓ J hJ => ?_⟩
    obtain ⟨c, hc⟩ := hM i ℓ hℓ J hJ
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le
      ((Finset.le_sup (f := M) (Finset.mem_univ i)).trans (Nat.le_add_right _ 1))
    refine ⟨2 ^ e * c, ?_⟩
    rw [he, pow_add, mul_comm ((2 : ℝ) ^ M i), mul_assoc, hc]
    push_cast
    ring
  choose M hM1 hMdy using hlev
  refine finiteMaximal_inequality_of_tendsto T _ g hp0 _ (productWeight ν)
    (fun k => productWeight fun i => ν' i k) ?_ ?_ ?_
  · -- `μ_n(J) → μ(J)`.
    intro J
    exact tendsto_finsetProd _ fun i _ =>
      (continuous_real_toNNReal.tendsto _).comp (hν'lim i L le_rfl (J i))
  · -- `μ_n(J) = 0` exactly when `μ(J) = 0`.
    intro k J
    simp only [productWeight, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
      Real.toNNReal_eq_zero]
    refine exists_congr fun i => ?_
    have hzero := hν'zero i k L le_rfl (J i)
    exact ⟨fun h => (hzero.1 (le_antisymm h (hν'0 i k L (J i)))).le,
      fun h => (hzero.2 (le_antisymm h (hν0 i L (J i)))).le⟩
  · -- The dyadic case for each `μ_n`.
    intro k
    exact finiteProductEstimate_of_dyadic (ν := fun i => ν' i k) (N := M k) hC hne
      (fun i => hν'0 i k) (fun i => hν'add i k) hroot
      (fun i => lt_of_lt_of_eq (hroot_pos i) (hν'root i k (root i)).symm) (hM1 k)
      (fun i => hMdy k i)
      T depth n hdn node hinc hp g

end ProductTrees

/-! ## The product measure of a rectangle

A point `x ∈ ℝ^{d_1+⋯+d_m}` has blocks `x^i ∈ ℝ^{d_i}`, and `x ∈ R = R_1 × ⋯ × R_m` exactly when
`x^i ∈ R_i` for every `i`. Hence the preimage of `R` under `blockPoint` is the product set
`∏_i R_i`, and `μ(R) = ∏_i μ^i(R_i)` for the product measure. -/

section ProductRectangle

/-- The block `x^i ∈ ℝ^{d_i}` of a point `x ∈ ℝ^{d_1+⋯+d_m}`. -/
def blockCoord (x : Point d) (i : Fin m) : Fin (d i) → ℝ :=
  fun j => x (finSigmaFinEquiv (n := d) ⟨i, j⟩)

theorem blockCoord_blockPoint (x : ∀ i, Fin (d i) → ℝ) (i : Fin m) :
    blockCoord (blockPoint x) i = x i := by
  funext j
  show x (finSigmaFinEquiv.symm (finSigmaFinEquiv (n := d) ⟨i, j⟩)).1
    (finSigmaFinEquiv.symm (finSigmaFinEquiv (n := d) ⟨i, j⟩)).2 = x i j
  rw [Equiv.symm_apply_apply]

/-- `x ∈ R_1 × ⋯ × R_m` exactly when `x^i ∈ R_i` for every `i`. -/
theorem mem_rectangle_iff_blockCoord {R : Rectangle d} {x : Point d} :
    x ∈ rectangle R ↔ ∀ i, blockCoord x i ∈ R i := by
  simp only [rectangle, Set.mem_ofPred_eq, BoxIntegral.Box.mem_def, Set.mem_Ioc, blockCoord]

theorem blockPoint_preimage_rectangle (R : Rectangle d) :
    blockPoint ⁻¹' rectangle R = Set.univ.pi fun i => (R i : Set (Fin (d i) → ℝ)) := by
  ext x
  simp only [Set.mem_preimage, mem_rectangle_iff_blockCoord, blockCoord_blockPoint,
    Set.mem_univ_pi, BoxIntegral.Box.mem_coe]

/-- **The product measure of a rectangle**: `μ(R_1 × ⋯ × R_m) = ∏_i μ^i(R_i)`. -/
theorem productMeasure_rectangle (μ : ∀ i, Measure (Fin (d i) → ℝ)) [∀ i, SigmaFinite (μ i)]
    (R : Rectangle d) : productMeasure μ (rectangle R) = ∏ i, μ i (R i) := by
  rw [productMeasure_apply μ (measurableSet_rectangle R), blockPoint_preimage_rectangle,
    Measure.pi_pi]

/-- For locally finite factors, a rectangle has finite product measure. -/
theorem productMeasure_rectangle_ne_top (μ : ∀ i, Measure (Fin (d i) → ℝ))
    [∀ i, IsLocallyFiniteMeasure (μ i)] (R : Rectangle d) :
    productMeasure μ (rectangle R) ≠ ∞ := by
  rw [productMeasure_rectangle]
  exact ENNReal.prod_ne_top fun i _ => ((R i).measure_coe_lt_top (μ i)).ne

end ProductRectangle

/-! ## Jensen's inequality on a cell

The norm half of replacement by averages on the smallest cubes: for `1 ≤ p`, a cell `J` of finite measure satisfies
`(⟨|f|⟩^ν_J)^p ν(J) ≤ ∫_J |f|^p dν`. For `ν(J) > 0` this follows from Hölder's inequality
`∫_J |f| dν ≤ ‖f‖_{L^p(J,ν)} ν(J)^{1 - 1/p}`; a null cell contributes `0`. -/

section CellJensen

variable {α : Type*} [MeasurableSpace α]

theorem cellAverageValue_rpow_mul_le {ν : Measure α} {J : Set α} {f : α → ℝ}
    (hf : AEStronglyMeasurable f (ν.restrict J)) (hfin : ν J ≠ ∞) {p : ℝ} (hp : 1 ≤ p) :
    cellAverageValue ν J f ^ p * ν J ≤ ∫⁻ y in J, ENNReal.ofReal |f y| ^ p ∂ν := by
  have hp0 : 0 < p := by linarith
  by_cases h0 : ν J = 0
  · rw [h0, mul_zero]
    exact zero_le
  -- Hölder: `A ≤ E ν(J)^{1 - 1/p}` with `A = ∫_J |f|`, `E = ‖f‖_{L^p(J,ν)}`.
  have hH := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (p := 1) (q := ENNReal.ofReal p) (ENNReal.one_le_ofReal.2 hp) hf
  rw [eLpNorm_one_eq_lintegral_eNorm hf, Measure.restrict_apply_univ, ENNReal.toReal_one,
    ENNReal.toReal_ofReal hp0.le, div_one] at hH
  have hE := eLpNorm_ofReal_rpow_eq_lintegral hp0 hf
  simp only [Real.eNorm_eq_ofReal_abs] at hH hE
  set E := eLpNorm f (ENNReal.ofReal p) (ν.restrict J)
  set V := ν J
  unfold cellAverageValue
  calc ((∫⁻ y in J, ENNReal.ofReal |f y| ∂ν) / V) ^ p * V
      ≤ (E * V ^ (1 - 1 / p) / V) ^ p * V := by gcongr
    _ = E ^ p := by
      have hsplit : V ^ (1 - 1 / p) / V = V ^ (-(1 / p)) := by
        rw [div_eq_mul_inv, ← ENNReal.rpow_neg_one, ← ENNReal.rpow_add _ _ h0 hfin]
        congr 1
        ring
      have hcancel : (V ^ (-(1 / p))) ^ p * V = 1 := by
        rw [← ENNReal.rpow_mul, show -(1 / p) * p = -1 by field_simp, ENNReal.rpow_neg_one,
          ENNReal.inv_mul_cancel h0 hfin]
      rw [mul_div_assoc, hsplit, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, mul_assoc, hcancel,
        mul_one]
    _ = ∫⁻ y in J, ENNReal.ofReal |f y| ^ p ∂ν := hE

/-- A function in `L^p(ν)`, `1 ≤ p < ∞`, has finite integral of `|f|` over a cell of finite
measure. -/
theorem setLIntegral_ofReal_abs_ne_top_of_memLp {ν : Measure α} {J : Set α} {f : α → ℝ}
    {p : ℝ} (hp : 1 ≤ p) (hf : MemLp f (ENNReal.ofReal p) ν) (hfin : ν J ≠ ∞) :
    ∫⁻ y in J, ENNReal.ofReal |f y| ∂ν ≠ ∞ := by
  have : IsFiniteMeasure (ν.restrict J) := isFiniteMeasure_restrict.2 hfin
  have hI := ((hf.restrict J).integrable (ENNReal.one_le_ofReal.2 hp)).2
  simp only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs] at hI
  exact hI.ne

/-- **The norm half of replacement by averages on the smallest cubes** with `ν`-averages: for pairwise disjoint measurable
cells `J_i`, `i ∈ Q`, of finite measure and `1 ≤ p < ∞`, the cell averages
`f̃ = ∑_{i ∈ Q} 1_{J_i} ⟨|f|⟩^ν_{J_i}` satisfy `‖f̃‖_{L^p(ν)} ≤ ‖f 1_{⋃ J_i}‖_{L^p(ν)}`, by Jensen's
inequality on each cell. -/
theorem eLpNorm_cellAverage_le {ι : Type*} {ν : Measure α} {Q : Finset ι} {J : ι → Set α}
    {f : α → ℝ} (hJm : ∀ i ∈ Q, MeasurableSet (J i)) (hJd : Set.PairwiseDisjoint (↑Q) J)
    (hfin : ∀ i ∈ Q, ν (J i) ≠ ∞)
    (hint : ∀ i ∈ Q, ∫⁻ y in J i, ENNReal.ofReal |f y| ∂ν ≠ ∞)
    (hf : AEStronglyMeasurable f ν) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (cellAverage ν Q J f) (ENNReal.ofReal p) ν ≤
      eLpNorm ((⋃ i ∈ Q, J i).indicator f) (ENNReal.ofReal p) ν := by
  have hp0 : 0 < p := by linarith
  have hU : MeasurableSet (⋃ i ∈ Q, J i) := Finset.measurableSet_biUnion Q hJm
  have hmeas : Measurable (cellAverage ν Q J f) :=
    Finset.measurable_sum _ fun i hi => measurable_const.indicator (hJm i hi)
  rw [← ENNReal.rpow_le_rpow_iff hp0,
    eLpNorm_ofReal_rpow_eq_lintegral hp0 hmeas.aestronglyMeasurable,
    eLpNorm_ofReal_rpow_eq_lintegral hp0 (hf.indicator hU)]
  simp only [Real.eNorm_eq_ofReal_abs]
  rw [lintegral_eq_sum_setLIntegral hJm hJd]
  · calc ∑ i ∈ Q, ∫⁻ x in J i, ENNReal.ofReal |cellAverage ν Q J f x| ^ p ∂ν
        = ∑ i ∈ Q, cellAverageValue ν (J i) f ^ p * ν (J i) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [setLIntegral_congr_fun (g := fun _ => cellAverageValue ν (J i) f ^ p) (hJm i hi)
            (fun x hx => by rw [ofReal_abs_cellAverage_of_mem hJd hint hi hx]),
            setLIntegral_const]
      _ ≤ ∑ i ∈ Q, ∫⁻ x in J i, ENNReal.ofReal |f x| ^ p ∂ν :=
          Finset.sum_le_sum fun i hi => cellAverageValue_rpow_mul_le hf.restrict (hfin i hi) hp
      _ = ∫⁻ x in ⋃ i ∈ Q, J i, ENNReal.ofReal |f x| ^ p ∂ν :=
          (lintegral_biUnion_finset hJd hJm _).symm
      _ = ∫⁻ x, ENNReal.ofReal |(⋃ i ∈ Q, J i).indicator f x| ^ p ∂ν := by
          rw [← lintegral_indicator hU]
          congr 1
          funext x
          by_cases hx : x ∈ ⋃ i ∈ Q, J i
          · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
          · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, abs_zero,
              ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hp0]
  · intro x hx
    have h0 : cellAverage ν Q J f x = 0 := by
      unfold cellAverage
      exact Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem (hx i hi) _
    rw [h0, abs_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hp0]

end CellJensen

/-! ## The dyadic descendants of a rectangle as a product tree

For a rectangle `T = T_1 × ⋯ × T_m`, the tree in factor `i` has as nodes at depth `ℓ` the boxes
of `level (T i) ℓ`, obtained from `T_i` by `ℓ` bisections of every side; the parent of a node is
the box of the previous level containing it, and the mass of a node `Q` is `μ^i(Q)`. Masses are
additive because the children of `Q` partition `Q`, and the root is `T_i`. For grid cubes `T_i`
these are the grid cubes below `T_i`. -/

section DescendantTrees

open Zygmund.Dyadic.Geometry BoxIntegral
open scoped Classical

variable (T : Rectangle d)

/-- The nodes at depth `ℓ` of the tree of factor `i`: the boxes of `level (T i) ℓ`. -/
abbrev DescNode (i : Fin m) (ℓ : ℕ) : Type := ↥(level (T i) ℓ).boxes

/-- The parent of a node: the box of the previous level containing it. -/
def descUp (i : Fin m) (ℓ : ℕ) (J : DescNode T i (ℓ + 1)) : DescNode T i ℓ :=
  ⟨(level (T i) ℓ).biUnionIndex Prepartition.splitCenter J.1,
    (level (T i) ℓ).biUnionIndex_mem (by exact J.2)⟩

/-- The root `T_i` of the tree of factor `i`. -/
def descRoot (i : Fin m) : DescNode T i 0 :=
  ⟨T i, Prepartition.mem_top.2 rfl⟩

variable {T}

theorem descRoot_unique {i : Fin m} (Q : DescNode T i 0) : Q = descRoot T i :=
  Subtype.ext (Prepartition.mem_top.1 Q.2)

theorem descNode_nonempty (i : Fin m) (ℓ : ℕ) : Nonempty (DescNode T i ℓ) := by
  obtain ⟨J, hJ, -⟩ := level_isPartition (T i) ℓ (T i).upper (T i).upper_mem
  exact ⟨⟨J, hJ⟩⟩

theorem le_descUp {i : Fin m} {ℓ : ℕ} (J : DescNode T i (ℓ + 1)) : J.1 ≤ (descUp T i ℓ J).1 :=
  (level (T i) ℓ).le_biUnionIndex (by exact J.2)

/-- A node lies in each of its ancestors. -/
theorem le_upIter_descUp {i : Fin m} (ℓ : ℕ) :
    ∀ (n : ℕ) (J : DescNode T i (ℓ + n)), J.1 ≤ (upIter (descUp T i) ℓ n J).1
  | 0, _ => le_rfl
  | n + 1, J => (le_descUp J).trans (le_upIter_descUp ℓ n (descUp T i (ℓ + n) J))

theorem le_upTo_descUp {i : Fin m} {ℓ n L : ℕ} (h : ℓ + n = L) (J : DescNode T i L) :
    J.1 ≤ (upTo (descUp T i) h J).1 := by
  subst h
  exact le_upIter_descUp ℓ n J

/-- **Ancestors are the containing boxes.** The ancestor at depth `ℓ` of a node `J` is the node
`Q` at depth `ℓ` exactly when `J ⊆ Q`. -/
theorem upTo_descUp_eq_iff {i : Fin m} {ℓ n L : ℕ} (h : ℓ + n = L) (J : DescNode T i L)
    (Q : DescNode T i ℓ) : upTo (descUp T i) h J = Q ↔ J.1 ≤ Q.1 := by
  constructor
  · rintro rfl
    exact le_upTo_descUp h J
  · intro hle
    exact Subtype.ext ((level (T i) ℓ).eq_of_le_of_le (upTo (descUp T i) h J).2 Q.2
      (le_upTo_descUp h J) hle)

/-- **Additivity of the masses**: `μ^i(Q) = ∑_{J ∈ ch(Q)} μ^i(J)`, since the children of `Q`
partition `Q`. -/
theorem descMass_add (i : Fin m) (μi : Measure (Fin (d i) → ℝ)) [IsLocallyFiniteMeasure μi]
    (ℓ : ℕ) (Q : DescNode T i ℓ) :
    (μi Q.1).toReal =
      ∑ J ∈ Finset.univ.filter (fun J => descUp T i ℓ J = Q), (μi J.1).toReal := by
  have hpart := Prepartition.isPartition_splitCenter Q.1
  have h := Prepartition.measure_iUnion_toReal (Prepartition.splitCenter Q.1) μi
  rw [hpart.iUnion_eq] at h
  simp only [Measure.real_def] at h
  rw [h]
  symm
  refine Finset.sum_bij (fun J _ => J.1) ?_ ?_ ?_ ?_
  · intro J hJ
    have hJ' : (level (T i) ℓ).biUnionIndex Prepartition.splitCenter J.1 = Q.1 :=
      congrArg Subtype.val (Finset.mem_filter.1 hJ).2
    have hmem : J.1 ∈ Prepartition.splitCenter
        ((level (T i) ℓ).biUnionIndex Prepartition.splitCenter J.1) :=
      (level (T i) ℓ).mem_biUnionIndex (by exact J.2)
    rw [hJ'] at hmem
    exact hmem
  · intro a _ b _ h
    exact Subtype.ext h
  · intro b hb
    have hb' : b ∈ level (T i) (ℓ + 1) := (level (T i) ℓ).mem_biUnion.2 ⟨Q.1, Q.2, hb⟩
    exact ⟨⟨b, hb'⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      Subtype.ext ((level (T i) ℓ).biUnionIndex_of_mem Q.2 hb)⟩, rfl⟩
  · intro _ _
    rfl

/-- Below a node at depth `ℓ ≤ L` there is a node at depth `L`. -/
theorem exists_leaf_le {i : Fin m} {ℓ L : ℕ} (hℓ : ℓ ≤ L) (Q : DescNode T i ℓ) :
    ∃ c : DescNode T i L, c.1 ≤ Q.1 := by
  obtain ⟨J, hJ, -⟩ := level_isPartition Q.1 (L - ℓ) Q.1.upper Q.1.upper_mem
  have h := (mem_level_local Q.2).1 hJ
  rw [Nat.add_sub_cancel' hℓ] at h
  exact ⟨⟨J, h.1⟩, h.2⟩

/-- **Strict containment from the tree.** If every node at depth `L` below `Q` (depth `ℓ ≤ L`)
lies below `Q'` (depth `ℓ' < ℓ`), then `Q ⊊ Q'`. -/
theorem coe_ssubset_of_leaves {i : Fin m} [Nonempty (Fin (d i))] {ℓ ℓ' L : ℕ} (hℓ : ℓ ≤ L)
    (hlt : ℓ' < ℓ) (Q : DescNode T i ℓ) (Q' : DescNode T i ℓ')
    (hsub : ∀ c : DescNode T i L, c.1 ≤ Q.1 → c.1 ≤ Q'.1) :
    (Q.1 : Set (Fin (d i) → ℝ)) ⊂ Q'.1 := by
  obtain ⟨c, hc⟩ := exists_leaf_le hℓ Q
  have hc' := hsub c hc
  rcases level_nested_or_disjoint Q.2 Q'.2 with h | h | h
  · refine Set.ssubset_iff_subset_ne.2 ⟨Box.coe_subset_coe.2 h, fun heq => ?_⟩
    have hQQ : Q.1 = Q'.1 := Box.coe_inj.1 heq
    have := level_index_unique (n := ℓ') Q.2 (by rw [hQQ]; exact Q'.2)
    omega
  · have := level_depth_le_of_le Q'.2 Q.2 h
    omega
  · exact (Set.disjoint_left.1 h (hc c.1.upper_mem) (hc' c.1.upper_mem)).elim

/-- The cells of a product of nodes are the products of the nodes at depth `L` below them. -/
theorem productCellsBelow_descUp {L : ℕ} {ℓ n : Fin m → ℕ} (hL : ∀ i, ℓ i + n i = L)
    (Q : ∀ i, DescNode T i (ℓ i)) :
    productCellsBelow (descUp T) hL Q =
      Finset.univ.filter fun J : ∀ i, DescNode T i L => ∀ i, (J i).1 ≤ (Q i).1 := by
  unfold productCellsBelow
  exact Finset.filter_congr fun J _ => forall_congr' fun i =>
    upTo_descUp_eq_iff (hL i) (J i) (Q i)

end DescendantTrees

/-! ## Cells and the finite maximal function

The cells `J = J_1 × ⋯ × J_m` (the set `𝒬` of the proof) are the products of nodes at depth
`L`; they partition `T`. A product `R` of nodes at depths `≤ L` is the union of the cells below
it, so its `μ`-average of `|f|` is the `μ`-weighted average of the cell averages
`⟨|f|⟩^μ_J`, and `M_{G,μ} f` is constant on each cell, equal to the finite maximal function of the
cell averages. This is the identification of functions on `T` that are constant on the cells
with functions on `𝒬`. -/

section Cells

open Zygmund.Dyadic.Geometry BoxIntegral
open scoped Classical NNReal

/-- The mass `μ^i(Q)` of a node of the tree of factor `i`. -/
def descMass (μ : ∀ i, Measure (Fin (d i) → ℝ)) (T : Rectangle d) (i : Fin m) (ℓ : ℕ)
    (Q : DescNode T i ℓ) : ℝ :=
  (μ i Q.1).toReal

variable {T : Rectangle d} {L : ℕ}

/-- The cell `J_1 × ⋯ × J_m` of a product of nodes at depth `L`. -/
def leafRect (J : ∀ i, DescNode T i L) : Rectangle d := fun i => (J i).1

theorem mem_leafRect_iff {J : ∀ i, DescNode T i L} {x : Point d} :
    x ∈ rectangle (leafRect J) ↔ ∀ i, blockCoord x i ∈ (J i).1 :=
  mem_rectangle_iff_blockCoord

theorem rectangle_subset_of_le {R S : Rectangle d} (h : ∀ i, R i ≤ S i) :
    rectangle R ⊆ rectangle S := fun _ hx =>
  mem_rectangle_iff_blockCoord.2 fun i => h i (mem_rectangle_iff_blockCoord.1 hx i)

theorem leafRect_subset (J : ∀ i, DescNode T i L) : rectangle (leafRect J) ⊆ rectangle T :=
  rectangle_subset_of_le fun i => (level (T i) L).le_of_mem (J i).2

/-- The cells cover `T`. -/
theorem exists_mem_leafRect {x : Point d} (hx : x ∈ rectangle T) :
    ∃ J : ∀ i, DescNode T i L, x ∈ rectangle (leafRect J) := by
  have h : ∀ i, ∃ Q ∈ level (T i) L, blockCoord x i ∈ Q := fun i =>
    level_isPartition (T i) L _ (mem_rectangle_iff_blockCoord.1 hx i)
  choose Q hQ hxQ using h
  exact ⟨fun i => ⟨Q i, hQ i⟩, mem_leafRect_iff.2 hxQ⟩

/-- A point lies in at most one cell. -/
theorem eq_of_mem_leafRect {J J' : ∀ i, DescNode T i L} {x : Point d}
    (hx : x ∈ rectangle (leafRect J)) (hx' : x ∈ rectangle (leafRect J')) : J = J' := by
  funext i
  by_contra hne
  have hne' : (J i).1 ≠ (J' i).1 := fun h => hne (Subtype.ext h)
  exact Set.disjoint_left.1 ((level (T i) L).disjoint_coe_of_mem (J i).2 (J' i).2 hne')
    (mem_leafRect_iff.1 hx i) (mem_leafRect_iff.1 hx' i)

theorem pairwiseDisjoint_leafRect :
    ((Finset.univ : Finset (∀ i, DescNode T i L)) : Set (∀ i, DescNode T i L)).PairwiseDisjoint
      fun J => rectangle (leafRect J) := by
  intro J _ J' _ hne
  exact Set.disjoint_left.2 fun _ hx hx' => hne (eq_of_mem_leafRect hx hx')

/-- For a product `R` of nodes at depths `≤ L`, a point of the cell `J` lies in `R` exactly when
`J_i ⊆ R_i` for every `i`. -/
theorem mem_rectangle_iff_of_mem_leafRect {R : Rectangle d} {ℓ : Fin m → ℕ}
    (hℓ : ∀ i, ℓ i ≤ L) (hR : ∀ i, R i ∈ level (T i) (ℓ i)) {J : ∀ i, DescNode T i L}
    {x : Point d} (hx : x ∈ rectangle (leafRect J)) :
    x ∈ rectangle R ↔ ∀ i, (J i).1 ≤ R i := by
  constructor
  · intro hxR i
    rcases level_le_or_disjoint (hℓ i) (J i).2 (hR i) with h | h
    · exact h
    · exact (Set.disjoint_left.1 h (mem_leafRect_iff.1 hx i)
        (mem_rectangle_iff_blockCoord.1 hxR i)).elim
  · intro h
    exact rectangle_subset_of_le h hx

/-- A product `R` of nodes at depths `≤ L` is the union of the cells below it. -/
theorem rectangle_eq_biUnion_leafRect {R : Rectangle d} {ℓ : Fin m → ℕ}
    (hℓ : ∀ i, ℓ i ≤ L) (hR : ∀ i, R i ∈ level (T i) (ℓ i)) :
    rectangle R = ⋃ J ∈ Finset.univ.filter
      (fun J : ∀ i, DescNode T i L => ∀ i, (J i).1 ≤ R i), rectangle (leafRect J) := by
  ext x
  simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
  constructor
  · intro hxR
    obtain ⟨J, hJ⟩ := exists_mem_leafRect (L := L) (rectangle_subset_of_le
      (fun i => (level (T i) (ℓ i)).le_of_mem (hR i)) hxR)
    exact ⟨J, (mem_rectangle_iff_of_mem_leafRect hℓ hR hJ).1 hxR, hJ⟩
  · rintro ⟨J, hJR, hJ⟩
    exact rectangle_subset_of_le hJR hJ

variable (μ : ∀ i, Measure (Fin (d i) → ℝ)) [∀ i, IsLocallyFiniteMeasure (μ i)]

/-- **The mass of a cell**: `μ(J) = ∏_i μ^i(J_i)` is the product weight of the cell. -/
theorem coe_productWeight_descMass (J : ∀ i, DescNode T i L) :
    (productWeight (descMass μ T) J : ℝ≥0∞) = productMeasure μ (rectangle (leafRect J)) := by
  rw [productMeasure_rectangle, productWeight]
  push_cast
  refine Finset.prod_congr rfl fun i _ => ?_
  exact ENNReal.ofReal_toReal ((J i).1.measure_coe_lt_top (μ i)).ne

/-- **Averages over unions of cells** (replacement by averages on the smallest cubes with `μ`-averages): if `R` is the
union of the cells `J ∈ s`, then `⟨|f|⟩^μ_R = ∑_{J ∈ s} ⟨|f|⟩^μ_J μ(J) / ∑_{J ∈ s} μ(J)`. -/
theorem measureAverage_eq_finiteAverage {f : Point d → ℝ}
    (hint : ∀ J : ∀ i, DescNode T i L,
      ∫⁻ y in rectangle (leafRect J), ENNReal.ofReal |f y| ∂productMeasure μ ≠ ∞)
    {R : Rectangle d} {s : Finset (∀ i, DescNode T i L)}
    (hR : rectangle R = ⋃ J ∈ s, rectangle (leafRect J)) :
    measureAverage (productMeasure μ) R (fun y => ENNReal.ofReal |f y|) =
      (finiteAverage (productWeight (descMass μ T)) s
        (fun J => (cellAverageValue (productMeasure μ) (rectangle (leafRect J)) f).toNNReal) :
          ℝ≥0∞) := by
  have hds : (s : Set (∀ i, DescNode T i L)).PairwiseDisjoint fun J => rectangle (leafRect J) :=
    pairwiseDisjoint_leafRect.subset (Finset.coe_subset.2 (Finset.subset_univ _))
  have hms : ∀ J ∈ s, MeasurableSet (rectangle (leafRect J)) :=
    fun J _ => measurableSet_rectangle _
  have hcell : ∀ J : ∀ i, DescNode T i L,
      ((cellAverageValue (productMeasure μ) (rectangle (leafRect J)) f).toNNReal : ℝ≥0∞) *
        (productWeight (descMass μ T) J : ℝ≥0∞) =
      ∫⁻ y in rectangle (leafRect J), ENNReal.ofReal |f y| ∂productMeasure μ := by
    intro J
    rw [ENNReal.coe_toNNReal (cellAverageValue_ne_top (hint J)), coe_productWeight_descMass]
    exact cellAverageValue_mul_measure f (productMeasure_rectangle_ne_top μ _)
  have hnum : ∫⁻ y in rectangle R, ENNReal.ofReal |f y| ∂productMeasure μ =
      ((∑ J ∈ s, (cellAverageValue (productMeasure μ) (rectangle (leafRect J)) f).toNNReal *
        productWeight (descMass μ T) J : ℝ≥0) : ℝ≥0∞) := by
    rw [hR, lintegral_biUnion_finset hds hms]
    push_cast
    exact Finset.sum_congr rfl fun J _ => (hcell J).symm
  have hden : productMeasure μ (rectangle R) =
      ((∑ J ∈ s, productWeight (descMass μ T) J : ℝ≥0) : ℝ≥0∞) := by
    rw [hR, measure_biUnion_finset hds hms]
    push_cast
    exact Finset.sum_congr rfl fun J _ => (coe_productWeight_descMass μ J).symm
  unfold measureAverage finiteAverage
  rw [hnum, hden]
  by_cases h0 : ∑ J ∈ s, productWeight (descMass μ T) J = 0
  · have hw : ∀ J ∈ s, productWeight (descMass μ T) J = 0 := Finset.sum_eq_zero_iff.1 h0
    have hnum0 : ∑ J ∈ s, (cellAverageValue (productMeasure μ) (rectangle (leafRect J)) f).toNNReal *
        productWeight (descMass μ T) J = 0 :=
      Finset.sum_eq_zero fun J hJ => by rw [hw J hJ, mul_zero]
    rw [h0, hnum0, div_zero, ENNReal.coe_zero, ENNReal.zero_div]
  · rw [ENNReal.coe_div h0]

/-- **The maximal function on the cells**. For a finite family `G` of products of
nodes at depths `≤ L`, `M_{G,μ} f` is constant on each cell `J`, equal to the finite maximal
function of the cell averages `⟨|f|⟩^μ_J` with the cell masses `μ(J)`, and vanishes outside
`T`. -/
theorem measureMaximal_eq_sum_leafRect {f : Point d → ℝ}
    (hint : ∀ J : ∀ i, DescNode T i L,
      ∫⁻ y in rectangle (leafRect J), ENNReal.ofReal |f y| ∂productMeasure μ ≠ ∞)
    (G : Finset (Rectangle d)) (depth : ↥G → Fin m → ℕ) (hdL : ∀ k i, depth k i ≤ L)
    (hdepth : ∀ (k : ↥G) i, k.1 i ∈ level (T i) (depth k i)) :
    measureMaximal (productMeasure μ) (G : Set (Rectangle d)) f =
      ∑ J : (∀ i, DescNode T i L), (rectangle (leafRect J)).indicator fun _ =>
        ((finiteMaximal (productWeight (descMass μ T)) Finset.univ
          (fun k : ↥G => Finset.univ.filter fun J : ∀ i, DescNode T i L => ∀ i, (J i).1 ≤ k.1 i)
          (fun J => (cellAverageValue (productMeasure μ) (rectangle (leafRect J)) f).toNNReal) J :
            ℝ≥0) : ℝ≥0∞) := by
  have havg : ∀ k : ↥G,
      measureAverage (productMeasure μ) k.1 (fun y => ENNReal.ofReal |f y|) =
        (finiteAverage (productWeight (descMass μ T))
          (Finset.univ.filter fun J : ∀ i, DescNode T i L => ∀ i, (J i).1 ≤ k.1 i)
          (fun J => (cellAverageValue (productMeasure μ) (rectangle (leafRect J)) f).toNNReal) :
            ℝ≥0∞) :=
    fun k => measureAverage_eq_finiteAverage μ hint
      (rectangle_eq_biUnion_leafRect (hdL k) (hdepth k))
  funext x
  by_cases hx : x ∈ rectangle T
  · obtain ⟨J, hJ⟩ := exists_mem_leafRect (L := L) hx
    rw [sum_indicator_apply_of_mem pairwiseDisjoint_leafRect _ (Finset.mem_univ J) hJ]
    unfold measureMaximal
    apply le_antisymm
    · refine iSup₂_le fun R hR => iSup_le fun hxR => ?_
      let k : ↥G := ⟨R, Finset.mem_coe.1 hR⟩
      refine (havg k).trans_le ?_
      have hk : k ∈ Finset.univ.filter fun k : ↥G =>
          J ∈ Finset.univ.filter fun J : ∀ i, DescNode T i L => ∀ i, (J i).1 ≤ k.1 i := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (mem_rectangle_iff_of_mem_leafRect (hdL k) (hdepth k) hJ).1 hxR
      exact ENNReal.coe_le_coe.2 (Finset.le_sup (f := fun k : ↥G =>
        finiteAverage (productWeight (descMass μ T))
          (Finset.univ.filter fun J : ∀ i, DescNode T i L => ∀ i, (J i).1 ≤ k.1 i)
          (fun J => (cellAverageValue (productMeasure μ) (rectangle (leafRect J)) f).toNNReal))
        hk)
    · rcases (Finset.univ.filter fun k : ↥G =>
          J ∈ Finset.univ.filter fun J : ∀ i, DescNode T i L => ∀ i, (J i).1 ≤ k.1 i)
          |>.eq_empty_or_nonempty with he | hne
      · rw [finiteMaximal, he, Finset.sup_empty, bot_eq_zero, ENNReal.coe_zero]
        exact zero_le
      · obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_sup _ hne fun k : ↥G =>
          finiteAverage (productWeight (descMass μ T))
            (Finset.univ.filter fun J : ∀ i, DescNode T i L => ∀ i, (J i).1 ≤ k.1 i)
            (fun J => (cellAverageValue (productMeasure μ) (rectangle (leafRect J)) f).toNNReal)
        rw [finiteMaximal, hkeq]
        have hJk : ∀ i, (J i).1 ≤ k.1 i := by simpa using (Finset.mem_filter.1 hk).2
        have hxk : x ∈ rectangle k.1 :=
          (mem_rectangle_iff_of_mem_leafRect (hdL k) (hdepth k) hJ).2 hJk
        exact (havg k).symm.trans_le
          (le_iSup₂_of_le k.1 (Finset.mem_coe.2 k.2) (le_iSup_of_le hxk le_rfl))
  · have hx' : ∀ J ∈ (Finset.univ : Finset (∀ i, DescNode T i L)),
        x ∉ rectangle (leafRect J) :=
      fun J _ hxJ => hx (leafRect_subset J hxJ)
    rw [sum_indicator_apply_of_forall_notMem _ hx']
    unfold measureMaximal
    refine le_antisymm (iSup₂_le fun R hR => iSup_le fun hxR => ?_) zero_le
    let k : ↥G := ⟨R, Finset.mem_coe.1 hR⟩
    exact absurd (rectangle_subset_of_le (fun i => (level (T i) (depth k i)).le_of_mem
      (hdepth k i)) hxR) hx

/-- `∫ (∑_J c_J 1_J)^p dν = ∑_J c_J^p ν(J)` for the cells `J`, `p > 0`. -/
theorem lintegral_sum_indicator_leafRect_rpow {ν : Measure (Point d)}
    (c : (∀ i, DescNode T i L) → ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, (∑ J, (rectangle (leafRect J)).indicator (fun _ => c J)) x ^ p ∂ν =
      ∑ J, c J ^ p * ν (rectangle (leafRect J)) := by
  rw [lintegral_eq_sum_setLIntegral (s := Finset.univ) (S := fun J => rectangle (leafRect J))
    (fun J _ => measurableSet_rectangle _) pairwiseDisjoint_leafRect]
  · refine Finset.sum_congr rfl fun J hJ => ?_
    rw [setLIntegral_congr_fun (g := fun _ => c J ^ p) (measurableSet_rectangle _)
      (fun x hx => by rw [sum_indicator_apply_of_mem pairwiseDisjoint_leafRect _ hJ hx]),
      setLIntegral_const]
  · intro x hx
    rw [sum_indicator_apply_of_forall_notMem _ hx, ENNReal.zero_rpow_of_pos hp]

end Cells

/-! ## Measurability of the maximal function

`M_{G,ν} f = sup_{R ∈ G} 1_R ⟨|f|⟩^ν_R`; for a countable family this is a countable supremum of
measurable functions. -/

section MaximalMeasurability

/-- `M_{G,ν} f = sup_{R ∈ G} 1_R ⟨|f|⟩^ν_R`. -/
theorem measureMaximal_eq_iSup_indicator (ν : Measure (Point d)) (G : Set (Rectangle d))
    (f : Point d → ℝ) :
    measureMaximal ν G f = fun x => ⨆ R : G, (rectangle R.1).indicator
      (fun _ => measureAverage ν R.1 fun y => ENNReal.ofReal |f y|) x := by
  funext x
  unfold measureMaximal
  rw [iSup_subtype']
  refine iSup_congr fun R => ?_
  by_cases hx : x ∈ rectangle R.1
  · rw [Set.indicator_of_mem hx, iSup_pos hx]
  · rw [Set.indicator_of_notMem hx, iSup_neg hx, bot_eq_zero]

/-- The maximal function of a countable family is measurable. -/
theorem measurable_measureMaximal {ν : Measure (Point d)} {G : Set (Rectangle d)}
    (hG : G.Countable) (f : Point d → ℝ) : Measurable (measureMaximal ν G f) := by
  have := hG.to_subtype
  rw [measureMaximal_eq_iSup_indicator]
  exact Measurable.iSup fun R => measurable_const.indicator (measurableSet_rectangle _)

theorem measureMaximal_mono {ν : Measure (Point d)} {G G' : Set (Rectangle d)} (h : G ⊆ G')
    (f : Point d → ℝ) (x : Point d) : measureMaximal ν G f x ≤ measureMaximal ν G' f x := by
  unfold measureMaximal
  exact iSup₂_le fun R hR => le_iSup₂_of_le R (h hR) le_rfl

end MaximalMeasurability

/-! ## The localized estimate on one large rectangle

For a fixed cube `I_0 = T`, consider a finite weakly incomparable
family `G(I_0)` of products of dyadic
descendants of the factors `T_i`, with all depths at most `L`,
`‖M_{G(I_0),μ}(f 1_{I_0})‖_{L^p(μ)} ≤ C (p')^(m-1) ‖f 1_{I_0}‖_{L^p(μ)}`. If `μ(I_0) = 0`, every
average vanishes. Otherwise the factor trees have roots of positive mass; the maximal function is
the finite maximal function of the cell averages (`measureMaximal_eq_sum_leafRect`), its norm is
the corresponding leaf sum, Jensen's inequality on each cell bounds the leaf sum of the cell
averages by `‖f 1_{I_0}‖_{L^p(μ)}^p`, and `finiteProductEstimate` compares the two leaf sums.
The estimate is homogeneous in each factor measure, so no normalization of `μ^i` is needed. -/

section Localized

open Zygmund.Dyadic.Geometry BoxIntegral
open scoped Classical NNReal

theorem localizedProductEstimate {C : ℝ} (hC : IntervalFactorBound m C) (hd : ∀ i, 0 < d i)
    (μ : ∀ i, Measure (Fin (d i) → ℝ)) [∀ i, IsLocallyFiniteMeasure (μ i)]
    (T : Rectangle d) (L : ℕ) (G : Finset (Rectangle d))
    (hG : ∀ R ∈ G, ∀ i, ∃ ℓ, ℓ ≤ L ∧ R i ∈ level (T i) ℓ)
    (hW : WeaklyIncomparable (G : Set (Rectangle d)))
    {p : ℝ} (hp : 1 < p) {f : Point d → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) (productMeasure μ)) :
    eLpNorm (measureMaximal (productMeasure μ) G ((rectangle T).indicator f))
        (ENNReal.ofReal p) (productMeasure μ) ≤
      ENNReal.ofReal (C * (p / (p - 1)) ^ (m - 1)) *
        eLpNorm ((rectangle T).indicator f) (ENNReal.ofReal p) (productMeasure μ) := by
  have hp0 : 0 < p := by linarith
  have hf' : MemLp ((rectangle T).indicator f) (ENNReal.ofReal p) (productMeasure μ) :=
    hf.indicator (measurableSet_rectangle T).nullMeasurableSet
  have hsubT : ∀ R ∈ G, rectangle R ⊆ rectangle T := fun R hR =>
    rectangle_subset_of_le fun i => by
      obtain ⟨ℓ, -, h⟩ := hG R hR i
      exact (level (T i) ℓ).le_of_mem h
  -- If `μ(T) = 0`, all the averages vanish.
  by_cases hroot0 : ∃ i, μ i (T i) = 0
  · have hT0 : productMeasure μ (rectangle T) = 0 := by
      rw [productMeasure_rectangle]
      obtain ⟨i, hi⟩ := hroot0
      exact Finset.prod_eq_zero (Finset.mem_univ i) hi
    have hM0 : measureMaximal (productMeasure μ) G ((rectangle T).indicator f) = 0 := by
      funext x
      show measureMaximal (productMeasure μ) G ((rectangle T).indicator f) x = 0
      refine le_antisymm (iSup₂_le fun R hR => iSup_le fun _ => ?_) zero_le
      have hR0 : productMeasure μ (rectangle R) = 0 :=
        measure_mono_null (hsubT R (Finset.mem_coe.1 hR)) hT0
      unfold measureAverage
      rw [setLIntegral_measure_zero _ _ hR0, ENNReal.zero_div]
    rw [hM0, eLpNorm_zero]
    exact zero_le
  push Not at hroot0
  -- The factor trees and the members of `G` as products of nodes.
  have hroot_pos : ∀ i, 0 < descMass μ T i 0 (descRoot T i) := fun i =>
    ENNReal.toReal_pos (hroot0 i) ((T i).measure_coe_lt_top (μ i)).ne
  have : ∀ i, Nonempty (Fin (d i)) := fun i => ⟨⟨0, hd i⟩⟩
  choose depth hdL hdepth using fun (k : ↥G) i => hG k.1 k.2 i
  let node : ∀ (k : ↥G) i, DescNode T i (depth k i) := fun k i => ⟨k.1 i, hdepth k i⟩
  let n : ↥G → Fin m → ℕ := fun k i => L - depth k i
  have hdn : ∀ k i, depth k i + n k i = L := fun k i => Nat.add_sub_cancel' (hdL k i)
  have hint : ∀ J : ∀ i, DescNode T i L, ∫⁻ y in rectangle (leafRect J),
      ENNReal.ofReal |(rectangle T).indicator f y| ∂productMeasure μ ≠ ∞ :=
    fun J => setLIntegral_ofReal_abs_ne_top_of_memLp hp.le hf'
      (productMeasure_rectangle_ne_top μ _)
  -- Weak incomparability of `G` in tree form.
  have hinc : ∀ k ∈ (Finset.univ : Finset ↥G), ∀ k' ∈ (Finset.univ : Finset ↥G),
      ¬ ∀ i, depth k' i < depth k i ∧
        Finset.univ.filter (fun c => upTo (descUp T i) (hdn k i) c = node k i) ⊆
          Finset.univ.filter (fun c => upTo (descUp T i) (hdn k' i) c = node k' i) := by
    intro k _ k' _ hall
    refine hW k.1 (Finset.mem_coe.2 k.2) k'.1 (Finset.mem_coe.2 k'.2) fun i => ?_
    obtain ⟨hlt, hsub⟩ := hall i
    refine coe_ssubset_of_leaves (hdL k i) hlt (node k i) (node k' i) fun c hc => ?_
    have hc' := hsub (Finset.mem_filter.2
      ⟨Finset.mem_univ c, (upTo_descUp_eq_iff (hdn k i) c (node k i)).2 hc⟩)
    exact (upTo_descUp_eq_iff (hdn k' i) c (node k' i)).1 (Finset.mem_filter.1 hc').2
  -- The finite product estimate for the cell averages.
  have key := finiteProductEstimate (Node := DescNode T) (up := descUp T) (ν := descMass μ T)
    (root := descRoot T) hC (fun i ℓ => descNode_nonempty i ℓ)
    (fun i ℓ Q => ENNReal.toReal_nonneg) (fun i ℓ _ Q => descMass_add i (μ i) ℓ Q)
    (fun i Q => descRoot_unique Q) hroot_pos Finset.univ depth n hdn node hinc hp
    (fun J => (cellAverageValue (productMeasure μ) (rectangle (leafRect J))
      ((rectangle T).indicator f)).toNNReal)
  simp only [productCellsBelow_descUp] at key
  -- The norm of the maximal function is the leaf sum of the finite maximal function.
  have hM := measureMaximal_eq_sum_leafRect μ hint G depth hdL hdepth
  have hMmeas : AEStronglyMeasurable (measureMaximal (productMeasure μ) G
      ((rectangle T).indicator f)) (productMeasure μ) :=
    (measurable_measureMaximal G.countable_toSet _).aestronglyMeasurable
  have hlhs := eLpNorm_ofReal_rpow_eq_lintegral hp0 hMmeas
  simp only [eNorm_eq_self] at hlhs
  conv at hlhs => rhs; rw [hM]
  rw [lintegral_sum_indicator_leafRect_rpow _ hp0] at hlhs
  -- Jensen's inequality on each cell.
  have hrhs : ∑ J : ∀ i, DescNode T i L,
      ((cellAverageValue (productMeasure μ) (rectangle (leafRect J))
        ((rectangle T).indicator f)).toNNReal : ℝ≥0∞) ^ p *
          productMeasure μ (rectangle (leafRect J)) ≤
      eLpNorm ((rectangle T).indicator f) (ENNReal.ofReal p) (productMeasure μ) ^ p := by
    rw [eLpNorm_ofReal_rpow_eq_lintegral hp0 hf'.aestronglyMeasurable]
    simp only [Real.eNorm_eq_ofReal_abs]
    calc ∑ J : ∀ i, DescNode T i L,
          ((cellAverageValue (productMeasure μ) (rectangle (leafRect J))
            ((rectangle T).indicator f)).toNNReal : ℝ≥0∞) ^ p *
              productMeasure μ (rectangle (leafRect J))
        ≤ ∑ J : ∀ i, DescNode T i L, ∫⁻ y in rectangle (leafRect J),
            ENNReal.ofReal |(rectangle T).indicator f y| ^ p ∂productMeasure μ := by
          refine Finset.sum_le_sum fun J _ => ?_
          rw [ENNReal.coe_toNNReal (cellAverageValue_ne_top (hint J))]
          exact cellAverageValue_rpow_mul_le hf'.aestronglyMeasurable.restrict
            (productMeasure_rectangle_ne_top μ _) hp.le
      _ = ∫⁻ y in ⋃ J ∈ (Finset.univ : Finset (∀ i, DescNode T i L)), rectangle (leafRect J),
            ENNReal.ofReal |(rectangle T).indicator f y| ^ p ∂productMeasure μ :=
          (lintegral_biUnion_finset pairwiseDisjoint_leafRect
            (fun J _ => measurableSet_rectangle _) _).symm
      _ ≤ ∫⁻ y, ENNReal.ofReal |(rectangle T).indicator f y| ^ p ∂productMeasure μ :=
          setLIntegral_le_lintegral _ _
  -- Convert the finite estimate to `[0, ∞]` and combine.
  have hkey := ENNReal.coe_le_coe.2 key
  push_cast [ENNReal.coe_rpow_of_nonneg _ hp0.le] at hkey
  simp only [coe_productWeight_descMass] at hkey
  rw [← ENNReal.rpow_le_rpow_iff hp0, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, hlhs]
  exact hkey.trans (mul_le_mul' le_rfl hrhs)

end Localized

/-! ## Grid cubes below a large cube

For a grid cube `Q` of side `2^a`, the boxes of `level Q ℓ` are the grid cubes of side `2^{a-ℓ}`
contained in `Q`. A grid cube meeting a grid cube of at least its side lies inside it. The cubes
of one generation are pairwise disjoint boxes, each containing a rational point, so a grid has
countably many cubes and `gridRectangles` is countable. -/

section GridDescendants

open Zygmund.Dyadic.Geometry BoxIntegral

variable {n : ℕ} (D : CubeGrid n)

theorem mem_cubes_of_mem_level {a : ℤ} {Q : Box (Fin n)} (hQ : Q ∈ D.cubes a) (ℓ : ℕ) :
    ∀ {P : Box (Fin n)}, P ∈ level Q ℓ → P ∈ D.cubes (a - ℓ) := by
  induction ℓ with
  | zero =>
    intro P hP
    rw [Prepartition.mem_top.1 hP]
    simpa using hQ
  | succ ℓ ih =>
    intro P hP
    rw [level_succ] at hP
    obtain ⟨P', hP', hPP'⟩ := (level Q ℓ).mem_biUnion.1 hP
    have h := D.child_mem (ih hP') hPP'
    rwa [show a - ((ℓ + 1 : ℕ) : ℤ) = a - (ℓ : ℤ) - 1 by push_cast; ring]

/-- A grid cube of side `2^{a-ℓ}` inside the grid cube `Q` of side `2^a` is a box of
`level Q ℓ`. -/
theorem mem_level_of_mem_cubes {a : ℤ} {Q R : Box (Fin n)} {ℓ : ℕ} (hQ : Q ∈ D.cubes a)
    (hR : R ∈ D.cubes (a - ℓ)) (hRQ : R ≤ Q) : R ∈ level Q ℓ := by
  obtain ⟨P, hP, hxP⟩ := level_isPartition Q ℓ R.upper (hRQ R.upper_mem)
  have hPc := mem_cubes_of_mem_level D hQ ℓ hP
  by_cases hPR : P = R
  · exact hPR ▸ hP
  · exact (Set.disjoint_left.1 (D.pairwise_disjoint (a - ℓ) hPc hR hPR) hxP
      R.upper_mem).elim

/-- A grid cube meeting a grid cube of larger or equal side is contained in it. -/
theorem le_of_mem_cubes_of_le {a k : ℤ} {Q R : Box (Fin n)} (hQ : Q ∈ D.cubes a)
    (hR : R ∈ D.cubes k) (hka : k ≤ a) {x : Fin n → ℝ} (hxQ : x ∈ Q) (hxR : x ∈ R) :
    R ≤ Q := by
  rcases D.nested a k Q R hQ hR with h | h | h
  · exact (Set.disjoint_left.1 h hxQ hxR).elim
  · -- `Q ⊆ R` and `ℓ(R) ≤ ℓ(Q)`: the two boxes have the same corners.
    have hb := Box.le_iff_bounds.1 (Box.coe_subset_coe.1 h)
    have hpow : (2 : ℝ) ^ k ≤ 2 ^ a := zpow_le_zpow_right₀ (by norm_num) hka
    refine Box.le_iff_bounds.2 ⟨fun j => ?_, fun j => ?_⟩
    · have h1 := D.side_length a Q hQ j
      have h2 := D.side_length k R hR j
      linarith [hb.1 j, hb.2 j]
    · have h1 := D.side_length a Q hQ j
      have h2 := D.side_length k R hR j
      linarith [hb.1 j, hb.2 j]
  · exact Box.coe_subset_coe.1 h

/-- Each generation of a grid has countably many cubes. -/
theorem countable_cubes (k : ℤ) : (D.cubes k).Countable := by
  have hq : ∀ Q : D.cubes k, ∃ q : Fin n → ℚ, (fun j => (q j : ℝ)) ∈ (Q : Box (Fin n)) := by
    intro Q
    have h : ∀ j, ∃ r : ℚ, Q.1.lower j < r ∧ (r : ℝ) < Q.1.upper j :=
      fun j => exists_rat_btwn (Q.1.lower_lt_upper j)
    choose q hq using h
    exact ⟨q, (Box.mem_def _).2 fun j => ⟨(hq j).1, (hq j).2.le⟩⟩
  choose q hq using hq
  have hinj : Function.Injective q := by
    intro Q Q' h
    by_contra hne
    have hne' : Q.1 ≠ Q'.1 := fun h' => hne (Subtype.ext h')
    exact Set.disjoint_left.1 (D.pairwise_disjoint k Q.2 Q'.2 hne') (hq Q)
      (by rw [h]; exact hq Q')
  exact Set.countable_coe_iff.1 hinj.countable

/-- The products of grid cubes form a countable family. -/
theorem countable_gridRectangles (D : ∀ i, CubeGrid (d i)) : (gridRectangles D).Countable := by
  have h : gridRectangles D =
      ⋃ k : Fin m → ℤ, {R : Rectangle d | ∀ i, R i ∈ (D i).cubes (k i)} := by
    ext R
    simp only [gridRectangles, Set.mem_ofPred_eq, Set.mem_iUnion]
    exact Classical.skolem
  rw [h]
  exact Set.countable_iUnion fun k => Set.countable_pi fun i => countable_cubes (D i) (k i)

end GridDescendants

/-! ## Exhaustion by finite families

The reduction to finite families for a countable family: if `G = {e_0, e_1, …}` and
`F_n = {e_0, …, e_n}`, then `M_{F_n,μ} f ↑ M_{G,μ} f` pointwise, and monotone convergence passes
a uniform bound for the finite subfamilies to `G`. The maximal function of a countable family is
the supremum of countably many functions `1_R ⟨|f|⟩^μ_R`, hence measurable. -/

section Exhaustion

open scoped Classical

/-- **Reduction to finite families** (the reduction to finite families, countable case). A bound
`‖M_{F,ν} f‖_{L^p(ν)} ≤ B` for every finite `F ⊆ G` gives `‖M_{G,ν} f‖_{L^p(ν)} ≤ B` for a
countable family `G`, `0 < p < ∞`. -/
theorem eLpNorm_measureMaximal_le_of_finite {ν : Measure (Point d)} {G : Set (Rectangle d)}
    (hG : G.Countable) {p : ℝ} (hp : 0 < p) (f : Point d → ℝ) (B : ℝ≥0∞)
    (hfin : ∀ F : Finset (Rectangle d), (F : Set (Rectangle d)) ⊆ G →
      eLpNorm (measureMaximal ν F f) (ENNReal.ofReal p) ν ≤ B) :
    eLpNorm (measureMaximal ν G f) (ENNReal.ofReal p) ν ≤ B := by
  rcases G.eq_empty_or_nonempty with hG0 | hne
  · have h := hfin ∅ (by simp)
    rwa [Finset.coe_empty, ← hG0] at h
  obtain ⟨e, rfl⟩ := hG.exists_eq_range hne
  -- The finite initial families `F_n = {e_0, …, e_n}`.
  let F : ℕ → Finset (Rectangle d) := fun n => (Finset.range (n + 1)).image e
  have hFsub : ∀ n, (F n : Set (Rectangle d)) ⊆ Set.range e := by
    intro n R hR
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hR)
    exact ⟨j, rfl⟩
  have hFmono : ∀ {a b : ℕ}, a ≤ b → (F a : Set (Rectangle d)) ⊆ F b := by
    intro a b hab
    exact Finset.coe_subset.2 (Finset.image_subset_image (Finset.range_mono (by omega)))
  -- `M_{F_n,ν} f ↑ M_{G,ν} f`.
  have hsup : ∀ x, measureMaximal ν (Set.range e) f x =
      ⨆ n, measureMaximal ν (F n : Set (Rectangle d)) f x := by
    intro x
    refine le_antisymm ?_ (iSup_le fun n => measureMaximal_mono (hFsub n) f x)
    unfold measureMaximal
    refine iSup₂_le fun R hR => ?_
    obtain ⟨j, rfl⟩ := hR
    refine le_iSup_of_le j ?_
    have hj : e j ∈ (F j : Set (Rectangle d)) := Finset.mem_coe.2 (Finset.mem_image.2
      ⟨j, Finset.mem_range.2 (Nat.lt_succ_self j), rfl⟩)
    exact le_iSup₂_of_le (e j) hj le_rfl
  have hmeas : ∀ n, Measurable (measureMaximal ν (F n : Set (Rectangle d)) f) := fun n =>
    measurable_measureMaximal (F n).countable_toSet f
  have hmeasG : Measurable (measureMaximal ν (Set.range e) f) := measurable_measureMaximal hG f
  -- Monotone convergence for the `p`-th powers.
  have hpow : ∀ x, measureMaximal ν (Set.range e) f x ^ p =
      ⨆ n, measureMaximal ν (F n : Set (Rectangle d)) f x ^ p := by
    intro x
    rw [hsup x]
    have h := (ENNReal.orderIsoRpow p hp).map_iSup
      (fun n => measureMaximal ν (F n : Set (Rectangle d)) f x)
    simp only [ENNReal.orderIsoRpow_apply] at h
    exact h
  rw [← ENNReal.rpow_le_rpow_iff hp,
    eLpNorm_ofReal_rpow_eq_lintegral hp hmeasG.aestronglyMeasurable]
  simp only [eNorm_eq_self, hpow]
  rw [lintegral_iSup (f := fun n x => measureMaximal ν (F n : Set (Rectangle d)) f x ^ p)
    (fun n => (hmeas n).pow_const p)
    (fun a b hab x => ENNReal.rpow_le_rpow (measureMaximal_mono (hFmono hab) f x) hp.le)]
  refine iSup_le fun n => ?_
  have h := eLpNorm_ofReal_rpow_eq_lintegral hp (hmeas n).aestronglyMeasurable (ν := ν)
  simp only [eNorm_eq_self] at h
  rw [← h]
  exact ENNReal.rpow_le_rpow (hfin (F n) (hFsub n)) hp.le

end Exhaustion

/-! ## The product-measure maximal estimate

For a finite family `G`, choose `a` above and `a - L` below all side exponents.
Each member lies in a unique grid cube of side `2^a`; these large cubes are pairwise disjoint,
the members inside the large cube `I_0` are products of dyadic descendants of the factors of
`I_0` at depths `≤ L`, and the localized estimates combine by localization to disjoint large rectangles. A
countable family is then exhausted by finite subfamilies. -/

section Corollary

open Zygmund.Dyadic.Geometry BoxIntegral
open scoped Classical

/-- The product-measure maximal estimate for finite families. -/
theorem productMeasureMaximal_finset {C : ℝ} (hC : IntervalFactorBound m C)
    (hd : ∀ i, 0 < d i) (μ : ∀ i, Measure (Fin (d i) → ℝ)) [∀ i, IsLocallyFiniteMeasure (μ i)]
    (grids : ∀ i, CubeGrid (d i)) (G : Finset (Rectangle d))
    (hG : (G : Set (Rectangle d)) ⊆ gridRectangles grids)
    (hW : WeaklyIncomparable (G : Set (Rectangle d))) {p : ℝ} (hp : 1 < p) {f : Point d → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) (productMeasure μ)) :
    eLpNorm (measureMaximal (productMeasure μ) G f) (ENNReal.ofReal p) (productMeasure μ) ≤
      ENNReal.ofReal (C * (p / (p - 1)) ^ (m - 1)) *
        eLpNorm f (ENNReal.ofReal p) (productMeasure μ) := by
  have hp0 : 0 < p := by linarith
  -- Side exponents `gen R i` of the members, with `b ≤ gen ≤ a`.
  have hex : ∀ (R : Rectangle d) (i : Fin m), ∃ k : ℤ, R ∈ G → R i ∈ (grids i).cubes k := by
    intro R i
    by_cases hR : R ∈ G
    · obtain ⟨k, hk⟩ := hG (Finset.mem_coe.2 hR) i
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => absurd h hR⟩
  choose gen hgen using hex
  have hgen_mem : ∀ R ∈ G, ∀ i, gen R i ∈ G.biUnion fun R => Finset.univ.image (gen R) :=
    fun R hR i => Finset.mem_biUnion.2 ⟨R, hR, Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩⟩
  obtain ⟨a, ha⟩ := (G.biUnion fun R => Finset.univ.image (gen R)).bddAbove
  obtain ⟨b, hb⟩ := (G.biUnion fun R => Finset.univ.image (gen R)).bddBelow
  have hga : ∀ R ∈ G, ∀ i, gen R i ≤ a := fun R hR i => ha (hgen_mem R hR i)
  have hgb : ∀ R ∈ G, ∀ i, b ≤ gen R i := fun R hR i => hb (hgen_mem R hR i)
  -- The cubes of side `2^a` containing the members.
  choose top htop hup using fun (R : Rectangle d) (i : Fin m) => (grids i).covers a (R i).upper
  have hle : ∀ R ∈ G, ∀ i, R i ≤ top R i := fun R hR i =>
    le_of_mem_cubes_of_le (grids i) (htop R i) (hgen R i hR) (hga R hR i) (hup R i)
      (R i).upper_mem
  have hlevel : ∀ R ∈ G, ∀ i, ∃ ℓ, ℓ ≤ (a - b).toNat ∧ R i ∈ level (top R i) ℓ := by
    intro R hR i
    refine ⟨(a - gen R i).toNat, Int.toNat_le_toNat (by linarith [hgb R hR i]),
      mem_level_of_mem_cubes (grids i) (htop R i) ?_ (hle R hR i)⟩
    rw [Int.toNat_of_nonneg (by linarith [hga R hR i]), sub_sub_cancel]
    exact hgen R i hR
  -- Localization to the large cubes.
  let topR : Rectangle d → Rectangle d := fun R i => top R i
  let tops : Finset (Rectangle d) := G.image topR
  have hGeq : (G : Set (Rectangle d)) =
      ⋃ I ∈ tops, ((G.filter fun R => topR R = I : Finset (Rectangle d)) : Set (Rectangle d)) := by
    ext R
    simp only [Finset.mem_coe, Set.mem_iUnion, Finset.mem_filter, exists_prop, tops,
      Finset.mem_image]
    constructor
    · intro hR
      exact ⟨topR R, ⟨R, hR, rfl⟩, hR, rfl⟩
    · rintro ⟨I, -, hR, -⟩
      exact hR
  have htopsub : ∀ I ∈ tops, ∀ R ∈ ((G.filter fun R => topR R = I : Finset (Rectangle d)) :
      Set (Rectangle d)), rectangle R ⊆ rectangle I := by
    intro I _ R hR
    obtain ⟨hRG, rfl⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hR)
    exact rectangle_subset_of_le (hle R hRG)
  have hdisj : (tops : Set (Rectangle d)).PairwiseDisjoint rectangle := by
    intro I hI I' hI' hne
    obtain ⟨R, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hI)
    obtain ⟨R', -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hI')
    obtain ⟨i, hi⟩ : ∃ i, top R i ≠ top R' i := by
      by_contra h
      push Not at h
      exact hne (funext h)
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    exact Set.disjoint_left.1 ((grids i).pairwise_disjoint a (htop R i) (htop R' i) hi)
      (mem_rectangle_iff_blockCoord.1 hx i) (mem_rectangle_iff_blockCoord.1 hx' i)
  refine eLpNorm_measureMaximal_le_of_localized (ENNReal.ofReal_pos.2 hp0).ne'
    ENNReal.ofReal_ne_top (s := tops)
    (Gk := fun I => ((G.filter fun R => topR R = I : Finset (Rectangle d)) : Set (Rectangle d)))
    (S := rectangle) hGeq (fun I _ => measurableSet_rectangle I) htopsub hdisj
    hf.aestronglyMeasurable _ ?_
  intro I _
  refine localizedProductEstimate hC hd μ I (a - b).toNat _ ?_ ?_ hp hf
  · intro R hR i
    obtain ⟨hRG, rfl⟩ := Finset.mem_filter.1 hR
    exact hlevel R hRG i
  · intro R hR S hS
    exact hW R (Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hR)).1) S
      (Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hS)).1)

/-- **Product measures** (the product-measure maximal estimate). For `m` factors, a constant `C` of
the maximal estimate for weakly incomparable families for `m` interval factors, locally finite Borel measures `μ^i` on `ℝ^{d_i}`
and a weakly incomparable family `G` of products of grid cubes,
`‖M_{G,μ} f‖_{L^p(μ)} ≤ C (p')^(m-1) ‖f‖_{L^p(μ)}` for `1 < p < ∞`. -/
theorem productMeasureMaximal : ProductMeasureMaximal := by
  intro m _ C hC d hd μ _ grids G hG hW p hp f hf
  exact eLpNorm_measureMaximal_le_of_finite ((countable_gridRectangles grids).mono hG)
    (by linarith) f _ fun F hF => productMeasureMaximal_finset hC hd μ grids F (hF.trans hG)
      (fun R hR S hS => hW R (hF hR) S (hF hS)) hp hf

/-- **Product measures, with a constant depending only on `m`.** -/
theorem productMeasureMaximalExists : ProductMeasureMaximalExists :=
  productMeasureMaximalExists_of_productMeasureMaximal productMeasureMaximal

/-- **The corollary for the standard dyadic grids.** For `m ≥ 2` there is a constant `C > 0`
with `IntervalFactorBound m C` (the maximal estimate for weakly incomparable families for interval factors), and the estimate of
the product-measure maximal estimate holds with this `C` for weakly incomparable families of products
of standard dyadic cubes. -/
theorem productMeasureMaximal_standardDyadicGrid (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ IntervalFactorBound m C ∧
      ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) →
      ∀ (μ : ∀ i, Measure (Fin (d i) → ℝ)) [∀ i, IsLocallyFiniteMeasure (μ i)]
        (G : Set (Rectangle d)),
        G ⊆ gridRectangles (fun i => standardDyadicGrid (d i)) → WeaklyIncomparable G →
        ∀ (p : ℝ), 1 < p → ∀ f : Point d → ℝ, MemLp f (ENNReal.ofReal p) (productMeasure μ) →
          eLpNorm (measureMaximal (productMeasure μ) G f) (ENNReal.ofReal p)
              (productMeasure μ) ≤
            ENNReal.ofReal (C * (p / (p - 1)) ^ (m - 1)) *
              eLpNorm f (ENNReal.ofReal p) (productMeasure μ) := by
  obtain ⟨C, hC, hB⟩ := exists_intervalFactorBound hm
  refine ⟨C, hC, hB, fun d hd μ _ G hG hW p hp f hf => ?_⟩
  exact productMeasureMaximal m hm C hB d hd μ (fun i => standardDyadicGrid (d i)) G hG hW p hp
    f hf

end Corollary

end

end Zygmund.DyadicFamilies.HalfOpen.Measures
