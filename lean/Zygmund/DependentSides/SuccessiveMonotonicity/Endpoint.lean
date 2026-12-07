module

public import Zygmund.DependentSides.SuccessiveMonotonicity.CommonPattern
public import Zygmund.DependentSides.SuccessiveMonotonicity.SuccessiveChain
import Zygmund.Counting.WidthEndpoint
import Zygmund.Counting.DistinctGrowth
import Zygmund.Weights.Specification.AverageAndSparsityIdentities

/-!
# Endpoint and strong estimates from the two counts

Dyadic maximal estimates for successive monotone dependence.

* For two distinguished coordinates (`dyadicSoriaUniform`, `dyadicSoria`), the
  incomparable-vector count gives `W_ℰ(T) ≲_m (1 + T)^{m - 5/2}`. The counting principle
  then gives the endpoint power `m - 5/2`.
* The paragraphs after the common exclusion for successive monotone dependence, for `𝒟_Γ` with `k = a + 1` free and `r = b + 1`
  dependent sides:
  - the common exclusion for successive monotone dependence gives an exclusion on every set of `k + 1` coordinates, so
    the label count under exclusions on every set of k + 1 coordinates gives `W ≤ N ≲ (1 + T)^k` (`coupledGraphDistinctCount`) and
    the power and logarithmic bounds for the counts (2) the strong power `k` (`coupledGraphStrongUniform`);
  - for `r ≥ 2`, whichever coordinate is omitted, a pair realizing `(+, …, +, -, +)` on the
    remaining coordinates realizes it on the last `k + 1` of them
    (`coupledGraphCommonPattern`);
  - for `r = 2`, the common excluded pattern distinguishes `c₁, c₂` and the endpoint with two distinguished coordinates gives the
    endpoint power `m - 5/2 = k - 1/2` (`coupledGraphEndpointUniform`); for `k = 2` this is the
    power `3/2` of the dyadic Soria family;
  - for every `r`, `W ≤ N ≲ (1 + T)^k` and the power and logarithmic bounds for the counts (1) give the endpoint power `k`
    (`coupledGraphEndpointPowerUniform`); for `r > 2`, `k < m - 5/2`.

The label-growth estimates use the count bound at every real `T ≥ 0`, through `⌊T⌋`; the
counts are bounded at integer `T`, and `1 + ⌊T⌋ ≤ 1 + T` passes from one to the other.
-/

open MeasureTheory

namespace Zygmund.SuccessiveMonotonicity

open Zygmund.RectangleGeometry Zygmund.Weighted Zygmund.DyadicFamilies
open Zygmund.DyadicFamilies.FixedFamily
open Zygmund.DyadicFamilies.HalfOpen.Chains.Definitions
open Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection
open Zygmund.DyadicFamilies.HalfOpen.Exhaustion.StrongRange

/-! ## The power and logarithmic bounds for the counts for counts bounded at integer `T` -/

/-- The power and logarithmic bounds for the counts (1) with `θ = 0`: a width bound `W_ℰ(T) ≤ B (1 + T)^α` at every integer
`T ≥ 0` gives the endpoint estimate with power `α` and constant `C B`, with `C` uniform in the
weight data. The bound at real `T ≥ 0` follows from the one at `⌊T⌋`. -/
theorem endpointUniform_of_widthBound {n : ℕ} (d : Fin (n + 1) → ℕ) (hn : 1 ≤ n)
    (hd : ∀ i, 0 < d i) {s A α : ℝ} (hs : 1 < s) (hα : 0 ≤ α) :
    ∃ C : ℝ, 0 < C ∧
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d)), E ⊆ halfOpenGridRectangles D →
    ∀ B : ℝ, 0 < B → (∀ T : ℕ, (pairwiseWidthCount E T : ℝ) ≤ B * (1 + (T : ℝ)) ^ α) →
      EndpointEstimate (weightedMeasure w) rectangleIco E α (C * B) := by
  obtain ⟨C, hC, h⟩ := _root_.Zygmund.HalfOpen.labelCountLogarithmicEndpoint d (by omega) hd (A := A)
    (α := α) (θ := 0) hs hα le_rfl
  refine ⟨C, hC, fun w hw hA D E hE B hB hW => ?_⟩
  have hWreal : ∀ T : ℝ, 0 ≤ T → (pairwiseWidthCount E ⌊T⌋₊ : ℝ) ≤
      B * (1 + T) ^ α * Real.log (Real.exp 1 + T) ^ (0 : ℝ) := by
    intro T hT
    rw [Real.rpow_zero, mul_one]
    refine (hW ⌊T⌋₊).trans (mul_le_mul_of_nonneg_left ?_ hB.le)
    exact Real.rpow_le_rpow (by positivity) (by linarith [Nat.floor_le hT]) hα
  intro f hf lam hlam
  have he := h w hw hA D E hE B hB hWreal f hf lam hlam
  simp only [Real.rpow_zero, mul_one] at he
  exact he

/-- The power and logarithmic bounds for the counts (2) with `θ = 0`: a distinct-label bound `N_ℰ(T) ≤ B (1 + T)^β` at every
integer `T ≥ 0` gives the strong estimate with power `β` and constant `C B`, with `C`
uniform in the weight data. -/
theorem strongUniform_of_distinctBound {n : ℕ} (d : Fin (n + 1) → ℕ) (hn : 1 ≤ n)
    (hd : ∀ i, 0 < d i) {s A β : ℝ} (hs : 1 < s) (hβ : 0 ≤ β) :
    ∃ C : ℝ, 0 < C ∧
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d)), E ⊆ halfOpenGridRectangles D →
    ∀ B : ℝ, 0 < B → (∀ T : ℕ, (pairwiseDistinctCount E T : ℝ) ≤ B * (1 + (T : ℝ)) ^ β) →
      FullStrongEstimate (weightedMeasure w) rectangleIco E β (C * B) := by
  obtain ⟨C, hC, h⟩ := _root_.Zygmund.HalfOpen.Density.labelCountLogarithmicStrong d (by omega) hd (A := A)
    (β := β) hs hβ
  refine ⟨C, hC, fun w hw hA D E hE B hB hN => ?_⟩
  have hNreal : ∀ T : ℝ, 0 ≤ T → (pairwiseDistinctCount E ⌊T⌋₊ : ℝ) ≤
      B * (1 + T) ^ β * Real.log (Real.exp 1 + T) ^ (0 : ℝ) := by
    intro T hT
    rw [Real.rpow_zero, mul_one]
    refine (hN ⌊T⌋₊).trans (mul_le_mul_of_nonneg_left ?_ hB.le)
    exact Real.rpow_le_rpow (by positivity) (by linarith [Nat.floor_le hT]) hβ
  intro p hp
  simpa only [Real.rpow_zero, mul_one] using h B 0 hB le_rfl w hw hA D E hE hNreal p hp

/-! ## The endpoint with two distinguished coordinates -/

/-- **Endpoint with two distinguished coordinates**, with the constant
uniform in the weight data. -/
public theorem dyadicSoriaUniform : DyadicSoriaUniformStatement := by
  intro m hm d hd s A hs
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨B, hB, hW⟩ := soriaWidthCount (n + 1) hm
  have hm' : (4 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hm
  obtain ⟨C, hC, h⟩ := endpointUniform_of_widthBound d (by omega) hd (A := A)
    (α := ((n + 1 : ℕ) : ℝ) - 5 / 2) hs (by linarith)
  refine ⟨C * B, mul_pos hC hB, fun w hw hA D E hE i j hij hex => ?_⟩
  exact h w hw hA D E hE B hB fun T => hW d (fun i => (D i).toCubeGrid) E hE i j hij hex T

/-- **Endpoint with two distinguished coordinates** for a rectangular
`A_∞` density. -/
public theorem dyadicSoria : DyadicSoriaStatement := by
  intro m hm d hd w hw
  obtain ⟨s, hws⟩ := hw
  obtain ⟨C, hC, h⟩ := dyadicSoriaUniform m hm d hd s (rectangularCharacteristic s w).toReal
    hws.1
  exact ⟨C, hC, h w hws.2.1 (characteristic_le_ofReal_toReal hws)⟩

/-! ## Exclusions of the families `𝒟_Γ` -/

/-- A family `𝒟_Γ` consists of rectangles of the product grid. -/
theorem scaleRectangles_subset_gridRectangles' {m : ℕ} {d : Fin m → ℕ}
    (D : ∀ i, CubeGrid (d i)) (Γ : Set (Fin m → ℤ)) :
    scaleRectangles D Γ ⊆ gridRectangles D := by
  rintro I ⟨κ, -, hI⟩ i
  exact ⟨κ i, hI i⟩

/-- A family `𝒟_Γ` of a product of half-open grids consists of rectangles of that product. -/
theorem scaleRectangles_subset_halfOpenGridRectangles {m : ℕ} {d : Fin m → ℕ}
    (D : ∀ i, HalfOpenGrid (d i)) (Γ : Set (Fin m → ℤ)) :
    scaleRectangles (fun i => (D i).toCubeGrid) Γ ⊆ halfOpenGridRectangles D := by
  rintro I ⟨κ, -, hI⟩ i
  exact ⟨κ i, hI i⟩

/-- Excluding a pattern excludes every pattern containing it. -/
theorem tuplesExclude_mono {α : Type*} [LinearOrder α] {m : ℕ} {U : Set (Fin m → α)}
    {P N P' N' : Finset (Fin m)} (h : TuplesExclude U P N) (hP : P ⊆ P') (hN : N ⊆ N') :
    TuplesExclude U P' N' := by
  rintro ⟨u, hu, v, hv, h1, h2⟩
  exact h ⟨u, hu, v, hv, fun i hi => h1 i (hP hi), fun i hi => h2 i (hN hi)⟩

/-- An excluded pattern `(P₊, P₋)` on `S`, in the sign-vector form of the label count under exclusions on every set of k + 1 coordinates:
the sign of `q ∈ S` is `+` exactly when `q ∈ P₊`. -/
theorem excludesSigns_of_tuplesExclude {α : Type*} [LinearOrder α] {m : ℕ}
    {V : Set (Fin m → α)} {S P N : Finset (Fin m)} (hPN : IsPatternOn S P N)
    (h : TuplesExclude V P N) : LabelCounting.ExcludesSigns V S (fun q => decide (q ∈ P)) := by
  intro u hu v hv huv
  refine h ⟨u, hu, v, hv, fun q hq => ?_, fun q hq => ?_⟩
  · have hqS : q ∈ S := hPN.2 ▸ Finset.mem_union_left _ hq
    simpa [LabelCounting.StrictSign, hq] using huv q hqS
  · have hqS : q ∈ S := hPN.2 ▸ Finset.mem_union_right _ hq
    have hqP : q ∉ P := fun h' => Finset.disjoint_left.1 hPN.1 h' hq
    simpa [LabelCounting.StrictSign, hqP] using huv q hqS

/-- `(+, …, +, -, +)` is a pattern on the retained coordinates `p 0 < ⋯ < p k`. -/
theorem chainPattern_isPatternOn {a b : ℕ} {p : Fin (a + 2) → Fin (a + (b + 2))}
    (hp : StrictMono p) :
    IsPatternOn (Finset.univ.image p) (chainPatternPos p) (chainPatternNeg p) := by
  refine ⟨?_, ?_⟩
  · rw [chainPatternNeg, Finset.disjoint_singleton_right]
    intro h
    obtain ⟨t, ht, hpt⟩ := Finset.mem_image.1 h
    exact (Finset.mem_erase.1 ht).1 (hp.injective hpt)
  · ext y
    simp only [chainPatternPos, chainPatternNeg, Finset.mem_union, Finset.mem_image,
      Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton, true_and]
    constructor
    · rintro (⟨t, -, rfl⟩ | rfl)
      · exact ⟨t, rfl⟩
      · exact ⟨_, rfl⟩
    · rintro ⟨t, rfl⟩
      by_cases ht : t = chainMinusPlace a
      · right
        rw [ht]
      · left
        exact ⟨t, ht, rfl⟩

/-- **The count comparison for every `r`** (paragraph after the common exclusion for successive monotone dependence):
the common exclusion for successive monotone dependence gives an excluded pattern on every set of `k + 1` coordinates, so
the label count under exclusions on every set of k + 1 coordinates gives `W_{𝒟_Γ}(T) ≤ N_{𝒟_Γ}(T) ≤ ∑_{j ≤ k} C(k + r, j) T^j
≲ (1 + T)^k`. -/
public theorem coupledGraphDistinctCount : CoupledGraphDistinctCountStatement := by
  intro a b ha
  refine ⟨(((a + 1 : ℕ) : ℝ) + 1) * 2 ^ (a + (b + 2)), by positivity, ?_⟩
  intro d hd D φ χ Γ hmono hΓ T
  have hgrid : scaleRectangles D Γ ⊆ gridRectangles D := scaleRectangles_subset_gridRectangles' D Γ
  -- The label vectors exclude a pattern on every set of `k + 1 = a + 2` coordinates.
  have hex : ∀ H r, AdmissiblePairwiseLabels (scaleRectangles D Γ) T H r →
      LabelCounting.ExcludesOnSubsets (a + 1)
        (LabelCounting.labelImage r H : Set (Fin (a + (b + 2)) → Fin (T + 1))) := by
    intro H r hadm S hS
    have hp : StrictMono (S.orderEmbOfFin hS) := (S.orderEmbOfFin hS).strictMono
    have hfam := coupledGraphGrid a b ha φ χ Γ hmono hΓ d hd D _ hp
    have htup := tuplesExclude_labelImage_of_familyExcludes hgrid hadm hfam
    have hsigns := excludesSigns_of_tuplesExclude (chainPattern_isPatternOn hp) htup
    rw [Finset.image_orderEmbOfFin_univ] at hsigns
    exact ⟨_, hsigns⟩
  refine ⟨?_, ?_⟩
  · exact pairwiseWidthCount_le fun H r hadm =>
      (ambientWidth_le_card _).trans (card_labelImage_le_pairwiseDistinctCount hadm)
  · have hN : pairwiseDistinctCount (scaleRectangles D Γ) T ≤
        LabelCounting.projectionCount (a + (b + 2)) (a + 1) T :=
      pairwiseDistinctCount_le fun H r hadm =>
        LabelCounting.card_le_projectionCount (a + 1) _ (hex H r hadm)
    calc (pairwiseDistinctCount (scaleRectangles D Γ) T : ℝ)
        ≤ LabelCounting.projectionCount (a + (b + 2)) (a + 1) T := by exact_mod_cast hN
      _ ≤ _ := projectionCount_le_pow _ _ _

/-- **The common-pattern criterion for successive monotone dependence** (paragraphs after
the common exclusion for successive monotone dependence): for `r ≥ 2`, omitting any one coordinate, a pair realizing
`(+, …, +, -, +)` on the remaining `m - 1` coordinates realizes `(+, …, +, -, +)` on the last
`k + 1` of them, which the common exclusion for successive monotone dependence excludes. -/
public theorem coupledGraphCommonPattern : CoupledGraphCommonPatternStatement := by
  intro a b ha hb α _ φ χ Γ hmono hΓ l
  -- The last `k + 1 = a + 2` of the remaining coordinates, at positions `b - 1, …, a + b`.
  let p : Fin (a + 2) → Fin (a + (b + 2)) := fun t => l.succAbove ⟨b - 1 + t, by omega⟩
  have hp : StrictMono p := fun t t' htt =>
    Fin.strictMono_succAbove l (Fin.mk_lt_mk.2 (by have := Fin.lt_def.1 htt; omega))
  refine tuplesExclude_mono (coupledGraph a b ha α φ χ Γ hmono hΓ p hp) ?_ ?_
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
    have htm : (t : ℕ) ≠ a := fun h' =>
      (Finset.mem_erase.1 ht).1 (Fin.ext (by simp [chainMinusPlace, h']))
    refine Finset.mem_image.2 ⟨⟨b - 1 + t, by omega⟩, Finset.mem_filter.2
      ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    simp only [penultimateMinus, decide_eq_true_eq]
    omega
  · intro x hx
    rw [chainPatternNeg, Finset.mem_singleton] at hx
    subst hx
    refine Finset.mem_image.2 ⟨⟨b - 1 + a, by omega⟩, Finset.mem_filter.2
      ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · simp only [penultimateMinus, decide_eq_false_iff_not, not_not]
      omega
    · simp [p, chainMinusPlace]

/-- For `r ≥ 2`, the family `𝒟_Γ` has the common exclusion `(+, …, +, -, +)`. -/
theorem familyCommonExclusion_coupledGraph {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {φ : (Fin a → ℝ) → ℝ → ℝ} {χ : Fin b → ℝ → ℝ → ℝ} {Γ : Set (Fin (a + (b + 2)) → ℤ)}
    (hmono : SeparatelyMonotoneChainMaps φ χ)
    (hΓ : IsSuccessiveChain φ χ ((fun γ i => (γ i : ℝ)) '' Γ))
    {d : Fin (a + (b + 2)) → ℕ} (hd : ∀ i, 0 < d i) (D : ∀ i, CubeGrid (d i)) :
    FamilyCommonExclusion (n := a + (b + 1)) (scaleRectangles D Γ)
      (penultimateMinus (a + (b + 1))) := by
  intro l
  exact scaleRectangles_excludes_of_strictMono (f := fun _ => (Int.cast : ℤ → ℝ))
    (U := (fun γ i => (γ i : ℝ)) '' Γ) hd (fun _ => Int.cast_strictMono)
    (fun γ hγ => ⟨γ, hγ, rfl⟩) (coupledGraphCommonPattern a b ha hb ℝ φ χ _ hmono hΓ l) _
    subset_rfl

/-- `(+, …, +, -, +)` has one sign different from all the others, at position `n - 2`. -/
theorem oneDifferentSign_penultimateMinus {n : ℕ} (hn : 2 ≤ n) :
    OneDifferentSign (penultimateMinus n) ⟨n - 2, by omega⟩ := by
  intro k hk
  have hk' : (k : ℕ) ≠ n - 2 := fun h => hk (Fin.ext h)
  simp only [penultimateMinus, ne_eq, decide_eq_decide]
  omega

/-! ## Strong and endpoint powers for `𝒟_Γ` -/

/-- **Strong power `k` for `𝒟_Γ`**, with the constant uniform in the weight data:
`N_{𝒟_Γ}(T) ≲ (1 + T)^k` and the power and logarithmic bounds for the counts (2). -/
public theorem coupledGraphStrongUniform : CoupledGraphStrongUniformStatement := by
  intro a b ha d hd s A hs
  obtain ⟨B, hB, hN⟩ := coupledGraphDistinctCount a b ha
  obtain ⟨C, hC, h⟩ := strongUniform_of_distinctBound (n := a + (b + 1)) d (by omega) hd
    (A := A) (β := ((a + 1 : ℕ) : ℝ)) hs (by positivity)
  refine ⟨C * B, mul_pos hC hB, fun w hw hA D φ χ Γ hmono hΓ => ?_⟩
  refine h w hw hA D _ (scaleRectangles_subset_halfOpenGridRectangles D Γ) B hB fun T => ?_
  rw [Real.rpow_natCast]
  exact (hN d hd (fun i => (D i).toCubeGrid) φ χ Γ hmono hΓ T).2

/-- **Strong power `k` for `𝒟_Γ`** for a rectangular `A_∞` density. -/
public theorem coupledGraphStrong : CoupledGraphStrongStatement := by
  intro a b ha d hd w hw
  obtain ⟨s, hws⟩ := hw
  obtain ⟨C, hC, h⟩ := coupledGraphStrongUniform a b ha d hd s
    (rectangularCharacteristic s w).toReal hws.1
  exact ⟨C, hC, h w hws.2.1 (characteristic_le_ofReal_toReal hws)⟩

/-- **Endpoint power `k - 1/2` for `r = 2`**, with the constant uniform in the weight data:
the common excluded pattern with `c₁, c₂` distinguished gives `W_{𝒟_Γ}(T) ≲ (1 + T)^{m - 5/2}`,
`m - 5/2 = k - 1/2`, and the power and logarithmic bounds for the counts (1) gives the endpoint. -/
public theorem coupledGraphEndpointUniform : CoupledGraphEndpointUniformStatement := by
  intro a ha d hd s A hs
  obtain ⟨B, hB, hW⟩ := commonPatternWidth (a + (1 + 1)) (by omega)
  obtain ⟨C, hC, h⟩ := endpointUniform_of_widthBound (n := a + (1 + 1)) d (by omega) hd
    (A := A) (α := ((a + 1 : ℕ) : ℝ) - 1 / 2) hs (by push_cast; linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)])
  refine ⟨C * B, mul_pos hC hB, fun w hw hA D φ χ Γ hmono hΓ => ?_⟩
  refine h w hw hA D _ (scaleRectangles_subset_halfOpenGridRectangles D Γ) B hB fun T => ?_
  have hexp : (((a + (1 + 1) + 1 : ℕ) : ℝ) - 5 / 2) = ((a + 1 : ℕ) : ℝ) - 1 / 2 := by
    push_cast
    ring
  have := hW d (fun i => (D i).toCubeGrid) _
    (scaleRectangles_subset_gridRectangles' _ Γ) (penultimateMinus (a + (1 + 1)))
    ⟨a + (1 + 1) - 2, by omega⟩ (oneDifferentSign_penultimateMinus (by omega))
    (familyCommonExclusion_coupledGraph ha le_rfl hmono hΓ hd _) T
  rwa [hexp] at this

/-- **Endpoint power `k - 1/2` for `r = 2`** for a rectangular `A_∞` density. -/
public theorem coupledGraphEndpoint : CoupledGraphEndpointStatement := by
  intro a ha d hd w hw
  obtain ⟨s, hws⟩ := hw
  obtain ⟨C, hC, h⟩ := coupledGraphEndpointUniform a ha d hd s
    (rectangularCharacteristic s w).toReal hws.1
  exact ⟨C, hC, h w hws.2.1 (characteristic_le_ofReal_toReal hws)⟩

/-- **Endpoint power `k` for every `r`**, with the constant uniform in the weight data:
`W_{𝒟_Γ}(T) ≤ N_{𝒟_Γ}(T) ≲ (1 + T)^k` and the power and logarithmic bounds for the counts (1). -/
public theorem coupledGraphEndpointPowerUniform : CoupledGraphEndpointPowerUniformStatement := by
  intro a b ha d hd s A hs
  obtain ⟨B, hB, hN⟩ := coupledGraphDistinctCount a b ha
  obtain ⟨C, hC, h⟩ := endpointUniform_of_widthBound (n := a + (b + 1)) d (by omega) hd
    (A := A) (α := ((a + 1 : ℕ) : ℝ)) hs (by positivity)
  refine ⟨C * B, mul_pos hC hB, fun w hw hA D φ χ Γ hmono hΓ => ?_⟩
  refine h w hw hA D _ (scaleRectangles_subset_halfOpenGridRectangles D Γ) B hB fun T => ?_
  rw [Real.rpow_natCast]
  obtain ⟨hWN, hNb⟩ := hN d hd (fun i => (D i).toCubeGrid) φ χ Γ hmono hΓ T
  exact (Nat.cast_le.2 hWN).trans hNb

end Zygmund.SuccessiveMonotonicity
