module

public import Zygmund.Continuous.Comparison
public import Zygmund.Continuous.GridTransport
public import Zygmund.Continuous.SliceTransport
public import Zygmund.Continuous.BoundsFromDyadicCounts
public import Zygmund.DependentSides.Soria.Rectangles.GraphEstimates
public import Zygmund.Continuous.Slicing.WeightNorm
public import Zygmund.Continuous.Slicing.ExactTransfer

/-!
# Order persistence, measurability, relevant rounded scales and slice criteria

This module formalizes the order, measurability, relevant-rounded-scale, and pattern-exclusion
facts used in the continuous maximal estimates:

* **Rounding order and relevant rounded scales** (the comparison with dyadic families, the rule for rounding side lengths,
  the rounded side lengths):
  - `relevantRoundedScales S` is the set of exponent tuples `(n(s₁), …, n(s_m))` for `s ∈ S`,
    characterizing membership in each rounded family `𝓔^τ(S)`.
  - `lt_of_rounding_lt`: `n(s) < n(t) → s < t` for `s, t > 0`.
  - `scale_lt_of_cubeIco_ssubset`: strict containment `Iⁱ ⊊ Jⁱ` in a shifted grid forces strict
    inequality of scale exponents.
  - `relevantRoundedScales_excludesPattern` and
    `roundedFamily_excludesPattern_of_scaleExcludesPattern`: every strict sign pattern excluded by
    `S ⊆ (0, ∞)^m` persists in `relevantRoundedScales S` and in every rounded family `𝓔^τ(S)`.
* **Measurability and finite exhaustion** (without any measurability hypothesis on `S` or `φ`):
  - Every rounded family `𝓔^τ(S)` is countable, so `M_{𝓔^τ(S),μ} f` is measurable.
  - Every open-rectangle maximal function `M_{G,μ} f` is measurable (having open level sets).
  - Both open-rectangle families `G` and rounded families `𝓔^τ(S)` have measurable members of
    finite `μ`-measure and satisfy `FixedFamily.FiniteExhaustion` for every locally finite `μ`,
    discharging the premises of the passage from the endpoint to strong L^p (`exists_strongEstimateAllP_of_endpointBound`).
* **Separately monotone graphs, unmixed (all-nonincreasing) weak incomparability, singleton-group
  slice criteria, and coupled / monomial pattern criteria** (the one monotone relation,
  the endpoint under the slice-weight hypothesis, the strong estimate for separately monotone maps, the endpoint with two distinguished side lengths,
  the monomial families with k free sides).
-/

open BoxIntegral MeasureTheory Set
open scoped ENNReal BigOperators

namespace Zygmund.DyadicFamilies.HalfOpen.Continuous.SliceCriteria

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification Zygmund.Weighted
  Zygmund.DyadicFamilies.Continuous Zygmund.DyadicFamilies.HalfOpen.Continuous.WeightNorm
  Zygmund.DyadicFamilies.HalfOpen.Continuous.ExactTransfer

/-! ## Definitions -/

/-- The relevant rounded scale-exponent tuples `{(n(s₁), …, n(s_m)) : s ∈ S}` associated with a
set of side-length tuples `S ⊆ (0, ∞)^m` (the rounded side lengths). -/
@[expose] public noncomputable def relevantRoundedScales {m : ℕ} (S : Set (Fin m → ℝ)) :
    Set (Fin m → ℤ) :=
  {k | ∃ s ∈ S, ∀ i, k i = rounding (s i)}

/-- Strict coordinate sign realized by a pair of real side-length tuples `s, t`: `+` (`true`) if
`s i < t i`, and `-` (`false`) if `t i < s i`. -/
@[expose] public def ScaleRealizesSign {m : ℕ} (s t : Fin m → ℝ) (i : Fin m) (σ : Bool) : Prop :=
  if σ then s i < t i else t i < s i

/-- A scale set `S ⊆ (0, ∞)^m` excludes the strict sign pattern `σ` on coordinates `T` when no
pair `s, t ∈ S` realizes `σ` on all of `T`. -/
@[expose] public def ScaleExcludesPattern {m : ℕ} (T : Set (Fin m)) (σ : Fin m → Bool)
    (S : Set (Fin m → ℝ)) : Prop :=
  ∀ s ∈ S, ∀ t ∈ S, ¬ ∀ i ∈ T, ScaleRealizesSign s t i (σ i)

/-- Separate monotonicity of a scale function `φ : (0, ∞)^n → (0, ∞)` allowing any sign partition
`A₊ ⊔ A₋ = {1, …, n}`, including the all-nonincreasing (unmixed) case `A₊ = ∅` of
the strong estimate for separately monotone maps. -/
@[expose] public def SeparatelyMonotoneAny {n : ℕ}
    (phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)) : Prop :=
  ∃ P : Set (Fin n),
    (∀ i ∈ P, Zygmund.DyadicFamilies.Continuous.MonotoneIn phi i) ∧
      ∀ i ∉ P, Zygmund.DyadicFamilies.Continuous.AntitoneIn phi i

/-! ## Rounding order and relevant rounded scales (the comparison with dyadic families) -/

/-- Order reflection of the rounding rule (the comparison with dyadic families): if `n(s) < n(t)` then `s < t`. -/
public theorem lt_of_rounding_lt {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : rounding s < rounding t) : s < t := by
  have _ := hs
  by_contra hst
  have hle : rounding t ≤ rounding s := Zygmund.Endpoint.rounding_mono ht (not_lt.1 hst)
  omega

/-- Strict inclusion `I ⊊ J` of `[lower, upper)` cubes in the same shifted grid forces a strictly
smaller scale exponent `k < l`. -/
public theorem scale_lt_of_cubeIco_ssubset {d : ℕ} {tau : Fin d → Fin 3} {k l : ℤ}
    {I J : Box (Fin d)} (hI : I ∈ shiftedCubes tau k) (hJ : J ∈ shiftedCubes tau l)
    (hIJ : cubeIco I ⊂ cubeIco J) : k < l := by
  by_contra hkl
  rcases (Zygmund.Endpoint.shiftedCubes_disjoint_or_subset (not_lt.1 hkl) hJ hI).2 with h | h
  · have hx : I.lower ∈ cubeIco I := fun j => ⟨le_rfl, I.lower_lt_upper j⟩
    exact Set.disjoint_left.1 h (hIJ.subset hx) hx
  · exact hIJ.not_subset h

/-- Characterization of `𝓔^τ(S)` via its relevant rounded scale tuples: `R ∈ 𝓔^τ(S)` if and only
if the factor cubes of `R` lie at some exponent tuple `k ∈ relevantRoundedScales S`. -/
public theorem mem_roundedFamily_iff_relevantRoundedScales {m : ℕ} {d : Fin m → ℕ}
    (tau : ∀ i, Fin (d i) → Fin 3) (S : Set (Fin m → ℝ)) (R : Rectangle d) :
    R ∈ roundedFamily tau S ↔
      ∃ k ∈ relevantRoundedScales S, ∀ i, R i ∈ shiftedCubes (tau i) (k i) := by
  constructor
  · rintro ⟨s, hs, hR⟩
    exact ⟨fun i => rounding (s i), ⟨s, hs, fun _ => rfl⟩, hR⟩
  · rintro ⟨k, ⟨s, hs, hk⟩, hR⟩
    exact ⟨s, hs, fun i => by rw [← hk i]; exact hR i⟩

/-- For a graph `S_φ = {(s, φ(s))}`, the relevant rounded scales coincide with `roundedScales φ`. -/
public theorem relevantRoundedScales_graphScales {n : ℕ}
    (phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)) :
    relevantRoundedScales (graphScales phi) = roundedScales phi := by
  ext k
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, hk⟩
    refine ⟨s, funext fun i => ?_⟩
    rw [hk i]
    cases i using Fin.lastCases <;> simp
  · rintro ⟨s, rfl⟩
    refine ⟨_, ⟨s, rfl⟩, fun i => ?_⟩
    cases i using Fin.lastCases <;> simp

/-- Persistence of excluded strict sign patterns to `relevantRoundedScales S`: since `n` reflects
strict order, any strict sign pattern excluded by `S ⊆ (0, ∞)^m` is excluded by the integer tuples
of `relevantRoundedScales S`. -/
public theorem relevantRoundedScales_excludesPattern {m : ℕ} {T : Set (Fin m)}
    {σ : Fin m → Bool} {S : Set (Fin m → ℝ)} (hS : ∀ s ∈ S, ∀ i, 0 < s i)
    (hex : ScaleExcludesPattern T σ S) :
    ∀ k ∈ relevantRoundedScales S, ∀ l ∈ relevantRoundedScales S,
      ¬ ∀ i ∈ T, if σ i then k i < l i else l i < k i := by
  rintro k ⟨s, hs, hk⟩ l ⟨t, ht, hl⟩ hkl
  refine hex s hs t ht fun i hi => ?_
  have h := hkl i hi
  rw [hk i, hl i] at h
  unfold ScaleRealizesSign
  cases hσ : σ i
  · simp only [hσ, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact lt_of_rounding_lt (hS t ht i) (hS s hs i) h
  · simp only [hσ, ↓reduceIte] at h ⊢
    exact lt_of_rounding_lt (hS s hs i) (hS t ht i) h

/-- Persistence of excluded strict sign patterns to every rounded family `𝓔^τ(S)`
(the comparison with dyadic families, the rounded side lengths). -/
public theorem roundedFamily_excludesPattern_of_scaleExcludesPattern {m : ℕ} {d : Fin m → ℕ}
    {T : Set (Fin m)} {σ : Fin m → Bool} {S : Set (Fin m → ℝ)} (hS : ∀ s ∈ S, ∀ i, 0 < s i)
    (hex : ScaleExcludesPattern T σ S) (tau : ∀ i, Fin (d i) → Fin 3) :
    Zygmund.DyadicFamilies.Continuous.ExcludesPattern T σ (roundedFamily (d := d) tau S) := by
  intro I hI J hJ _ hsign
  obtain ⟨k, hk, hIk⟩ := (mem_roundedFamily_iff_relevantRoundedScales tau S I).1 hI
  obtain ⟨l, hl, hJl⟩ := (mem_roundedFamily_iff_relevantRoundedScales tau S J).1 hJ
  refine relevantRoundedScales_excludesPattern hS hex k hk l hl fun i hi => ?_
  have h := hsign i hi
  unfold RealizesSign at h
  cases hσ : σ i
  · simp only [hσ, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact scale_lt_of_cubeIco_ssubset (hJl i) (hIk i) h
  · simp only [hσ, ↓reduceIte] at h ⊢
    exact scale_lt_of_cubeIco_ssubset (hIk i) (hJl i) h

/-! ## Measurability and finite exhaustion of continuous and rounded families -/

/-- Every rounded family `𝓔^τ(S)` is countable, as a subfamily of the shifted grid `𝒟_τ`. -/
public theorem roundedFamily_countable {m : ℕ} {d : Fin m → ℕ}
    (tau : ∀ i, Fin (d i) → Fin 3) (S : Set (Fin m → ℝ)) :
    (roundedFamily (d := d) tau S).Countable := by
  exact (shiftedRectangles_countable tau).mono (roundedFamily_subset_shiftedRectangles tau S)

/-- For any countable family `G` of measurable sets `S R`, the maximal function `M_{G,μ} f` is
measurable (hence a.e. strongly measurable). -/
public theorem measurable_setAverageMaximal_of_countable {m : ℕ} {d : Fin m → ℕ}
    (μ : Measure (Point d)) {S : Rectangle d → Set (Point d)} {G : Set (Rectangle d)}
    (hG : G.Countable) (hS : ∀ R ∈ G, MeasurableSet (S R)) (f : Point d → ℝ) :
    Measurable (setAverageMaximal μ S G f) := by
  have : Countable G := hG.to_subtype
  have hEq : setAverageMaximal μ S G f = fun x =>
      ⨆ R : G, (S R.1).indicator
        (fun _ => (∫⁻ y in S R.1, ENNReal.ofReal |f y| ∂μ) / μ (S R.1)) x := by
    funext x
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun R hR => iSup_le fun hx => ?_
      refine le_iSup_of_le ⟨R, hR⟩ ?_
      rw [Set.indicator_of_mem hx]
    · refine iSup_le fun R => ?_
      by_cases hx : x ∈ S R.1
      · rw [Set.indicator_of_mem hx]
        exact le_iSup₂_of_le R.1 R.2 (le_iSup_of_le hx le_rfl)
      · rw [Set.indicator_of_notMem hx]
        exact zero_le
  rw [hEq]
  exact Measurable.iSup fun R => measurable_const.indicator (hS R.1 R.2)

/-- Every rounded maximal function `M_{𝓔^τ(S),μ} f` is measurable, with no measurability
assumption on `S`. -/
public theorem measurable_setAverageMaximal_roundedFamily {m : ℕ} {d : Fin m → ℕ}
    (μ : Measure (Point d)) (tau : ∀ i, Fin (d i) → Fin 3) (S : Set (Fin m → ℝ))
    (f : Point d → ℝ) :
    Measurable (setAverageMaximal μ rectangleIco (roundedFamily (d := d) tau S) f) := by
  exact measurable_setAverageMaximal_of_countable μ (roundedFamily_countable tau S)
    (fun R _ => Zygmund.DyadicFamilies.FixedFamily.measurableSet_rectangleIco R) f

/-- Every open-rectangle maximal function `M_{G,μ} f` is measurable (its strict superlevel sets
are open), with no measurability assumption on `G`. -/
public theorem measurable_setAverageMaximal_openRectangle {m : ℕ} {d : Fin m → ℕ}
    (μ : Measure (Point d)) (G : Set (Rectangle d)) (f : Point d → ℝ) :
    Measurable (setAverageMaximal μ openRectangle G f) := by
  exact (lowerSemicontinuous_setAverageMaximal_openRectangle μ G f).measurable

/-- Standing fixed-family data for an arbitrary open-rectangle family `G` and any locally finite
measure `μ`: every member is measurable of finite `μ`-measure and `G` admits `FiniteExhaustion`. -/
public theorem measurableFiniteExhaustion_openRectangle {m : ℕ} {d : Fin m → ℕ} (μ : Measure (Point d))
    [IsLocallyFiniteMeasure μ] (G : Set (Rectangle d)) :
    (∀ R ∈ G, MeasurableSet (openRectangle R) ∧ μ (openRectangle R) ≠ ⊤) ∧
      Zygmund.DyadicFamilies.FixedFamily.FiniteExhaustion μ openRectangle G := by
  exact ⟨openRectangle_measurable_finite μ G, finiteExhaustion_openRectangle μ G⟩

/-- Standing fixed-family data for every rounded family `𝓔^τ(S)` and any locally finite measure
`μ`: every member is measurable of finite `μ`-measure and `𝓔^τ(S)` admits `FiniteExhaustion`. -/
public theorem measurableFiniteExhaustion_roundedFamily {m : ℕ} {d : Fin m → ℕ} (μ : Measure (Point d))
    [IsLocallyFiniteMeasure μ] (tau : ∀ i, Fin (d i) → Fin 3) (S : Set (Fin m → ℝ)) :
    (∀ R ∈ roundedFamily (d := d) tau S,
        MeasurableSet (rectangleIco R) ∧ μ (rectangleIco R) ≠ ⊤) ∧
      Zygmund.DyadicFamilies.FixedFamily.FiniteExhaustion μ rectangleIco
        (roundedFamily (d := d) tau S) := by
  exact ⟨fun R _ => ⟨Zygmund.DyadicFamilies.FixedFamily.measurableSet_rectangleIco R,
      ((measure_mono (Zygmund.DyadicFamilies.FixedFamily.rectangleIco_subset_Icc R)).trans_lt
        isCompact_Icc.measure_lt_top).ne⟩,
    Zygmund.DyadicFamilies.FixedFamily.finiteExhaustion_of_countable (roundedFamily_countable tau S)⟩

/-! ## Separately monotone graphs, unmixed weak incomparability and slice criteria -/

/-- Dichotomy for separately monotone functions (the one dependent side,
the strong estimate for separately monotone maps): either `φ` is nondecreasing in at least one variable
(`SeparatelyMonotone φ`, mixed signs) or `φ` is nonincreasing in every variable (`A₊ = ∅`,
unmixed signs). -/
public theorem separatelyMonotoneAny_iff {n : ℕ}
    (phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)) :
    SeparatelyMonotoneAny phi ↔
      SeparatelyMonotone phi ∨ ∀ i, Zygmund.DyadicFamilies.Continuous.AntitoneIn phi i := by
  constructor
  · rintro ⟨P, hP, hN⟩
    rcases P.eq_empty_or_nonempty with rfl | hne
    · exact Or.inr fun i => hN i (Set.notMem_empty i)
    · exact Or.inl ⟨P, hne, hP, hN⟩
  · rintro (⟨P, -, hP, hN⟩ | hanti)
    · exact ⟨P, hP, hN⟩
    · exact ⟨∅, fun i hi => absurd hi (Set.notMem_empty i), fun i _ => hanti i⟩

/-- Scale-tuple signed exclusion (the one monotone relation on real scales): if `φ` is nondecreasing on
`P` and nonincreasing off `P`, then `S_φ = {(s, φ(s))}` excludes the pattern with `+` on `P` and
`-` on `Pᶜ ∪ {m}`. -/
public theorem scaleExcludesPattern_graphScales {n : ℕ}
    {phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)} {P : Set (Fin n)}
    (hP : ∀ i ∈ P, Zygmund.DyadicFamilies.Continuous.MonotoneIn phi i)
    (hN : ∀ i ∉ P, Zygmund.DyadicFamilies.Continuous.AntitoneIn phi i)
    (σ : Fin (n + 1) → Bool) (hσ : ∀ k, σ k = true ↔ k ∈ Fin.castSucc '' P) :
    ScaleExcludesPattern Set.univ σ (graphScales phi) := by
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ h
  refine graph_not_signed hP hN s t fun k => ⟨fun hk => ?_, fun hk => ?_⟩
  · have h1 := h k (Set.mem_univ k)
    unfold ScaleRealizesSign at h1
    simpa only [(hσ k).2 hk, ↓reduceIte] using h1
  · have h1 := h k (Set.mem_univ k)
    have hk' : σ k = false := Bool.eq_false_iff.2 fun h' => hk ((hσ k).1 h')
    unfold ScaleRealizesSign at h1
    simpa only [hk', Bool.false_eq_true, ↓reduceIte] using h1

/-- Unmixed (all-nonincreasing) case of the strong estimate for separately monotone maps: when `φ` is nonincreasing
in every variable (`A₊ = ∅`), each rounded family `𝓔^τ(S_φ)` is weakly incomparable (in the
unsigned sense `Zygmund.RectangleGeometry.WeaklyIncomparable`), ready for the uniform weighted bounds from the Lebesgue maximal estimate. -/
public theorem weaklyIncomparable_roundedFamily_of_antitone {n : ℕ} {d : Fin (n + 1) → ℕ}
    {phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)}
    (hanti : ∀ i, Zygmund.DyadicFamilies.Continuous.AntitoneIn phi i)
    (tau : ∀ i, Fin (d i) → Fin 3) :
    WeaklyIncomparable (roundedFamily (d := d) tau (graphScales phi)) := by
  have hscale : ScaleExcludesPattern Set.univ (fun _ => false) (graphScales phi) :=
    scaleExcludesPattern_graphScales (P := ∅) (fun i hi => absurd hi (Set.notMem_empty i))
      (fun i _ => hanti i) (fun _ => false) (fun k => by simp)
  have hex := roundedFamily_excludesPattern_of_scaleExcludesPattern (d := d)
    (graphScales_pos phi) hscale tau
  intro R hR S hS hRS
  have hne : (rectangleIco S ∩ rectangleIco R).Nonempty := by
    rw [Set.inter_comm]
    exact rectangleIco_inter_nonempty_of_ssubset (P := Set.univ)
      (fun i _ => hRS i) (fun i hi => absurd (Set.mem_univ i) hi)
  refine hex S hS R hR hne fun i _ => ?_
  simpa only [RealizesSign, Bool.false_eq_true, ↓reduceIte] using cubeIco_ssubset_iff_coe.2 (hRS i)

/-- Singleton-group slice criterion (the endpoint under the slice-weight hypothesis): when `φ` has singleton sign group
`{j}` (`j = m` with `φ` nondecreasing in every variable, or `j < m` with `φ` nondecreasing in
`s_j` and nonincreasing in all other variables), each rounded family `𝓔^τ(S_φ)` satisfies the
slicing theorem's signed weak incomparability `Slicing.SignedWeaklyIncomparable ({j}ᶜ)`. -/
public theorem slicingSignedWeaklyIncomparable_roundedFamily_of_singleton {n : ℕ} (hn : 2 ≤ n)
    {d : Fin (n + 1) → ℕ} {phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)}
    {j : Fin (n + 1)} (hj : SingletonGroup phi j) (tau : ∀ i, Fin (d i) → Fin 3) :
    Zygmund.DyadicFamilies.Slicing.SignedWeaklyIncomparable ({j}ᶜ)
      (roundedFamily (d := d) tau (graphScales phi)) := by
  exact signedWeaklyIncomparable_singleton_iff_slicing.1
    (signedWeaklyIncomparable_roundedFamily_singleton hn hj tau)

/-- Exact equivalence between `SliceApBoundAt` (the uniform rectangular weight condition on complementary slices in `Continuous`) and
`Slicing.SliceCoordinateWeight` (used by the weighted dyadic Zygmund endpoint). -/
public theorem sliceApBoundAt_iff_sliceCoordinateWeight_exact {n : ℕ} {d : Fin (n + 1) → ℕ}
    (j : Fin (n + 1)) (s A : ℝ) (w : Point d → ℝ) :
    SliceApBoundAt j s A w ↔ Zygmund.DyadicFamilies.Slicing.SliceCoordinateWeight j s A w := by
  exact sliceApBoundAt_iff_sliceCoordinateWeight

/-! ## Coupled Soria and monomial scale-exclusion persistence -/

/-- Pattern exclusion for the nonlinear Soria scale set `{(s, t, φ(s,t), χ(φ(s,t), t))}` and its
persistence to every rounded family `𝓔^τ(S)` (the endpoint with two distinguished side lengths). -/
public theorem scaleExcludesPattern_soriaScales_and_rounded {d : Fin 4 → ℕ}
    {phi chi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)}
    (hphi : Monotone phi) (hchi : Monotone chi) :
    (∀ a b c : Fin 4, List.Sublist [a, b, c] [0, 2, 3, 1] →
      ScaleExcludesPattern {a, b, c} (fun i => decide (i ≠ b)) (soriaScales phi chi)) ∧
    ∀ tau : ∀ i, Fin (d i) → Fin 3,
      Zygmund.DyadicFamilies.Continuous.CoupledWeaklyIncomparable
        (roundedFamily (d := d) tau (soriaScales phi chi)) := by
  have hscale : ∀ a b c : Fin 4, List.Sublist [a, b, c] [0, 2, 3, 1] →
      ScaleExcludesPattern {a, b, c} (fun i => decide (i ≠ b)) (soriaScales phi chi) := by
    intro a b c habc
    have hne : a ≠ b ∧ c ≠ b := by
      revert habc
      fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
    rintro _ ⟨st, rfl⟩ _ ⟨st', rfl⟩ h
    have ha := h a (by simp)
    have hb := h b (by simp)
    have hc := h c (by simp)
    simp [ScaleRealizesSign, hne.1, hne.2] at ha hb hc
    exact soria_not_alternating hphi hchi a b c habc st st' ⟨ha, hb, hc⟩
  exact ⟨hscale, fun tau a b c habc =>
    roundedFamily_excludesPattern_of_scaleExcludesPattern soriaScales_pos (hscale a b c habc) tau⟩

/-- Pattern exclusion on every `k + 1` coordinates for the monomial scale set
`{s : s_j = ∏_{i < k} s_i^{a_{ji}}}` and its persistence to every rounded family `𝓔^τ(S)`
(the monomial families with k free sides). -/
public theorem scaleExcludesPattern_monomialScales_and_rounded {m : ℕ} {d : Fin m → ℕ} {k : ℕ}
    (a : Fin m → Fin m → ℝ) :
    (∀ T : Finset (Fin m), T.card = k + 1 →
      ∃ σ : Fin m → Bool, ScaleExcludesPattern (↑T) σ (monomialScales k a)) ∧
    ∀ tau : ∀ i, Fin (d i) → Fin 3,
      Zygmund.DyadicFamilies.Continuous.ExcludesOnEverySubset k
        (roundedFamily (d := d) tau (monomialScales k a)) := by
  have hscale : ∀ T : Finset (Fin m), T.card = k + 1 →
      ∃ σ : Fin m → Bool, ScaleExcludesPattern (↑T) σ (monomialScales k a) := by
    intro T hT
    obtain ⟨σ, hσ⟩ := monomial_not_realizes a hT
    refine ⟨σ, fun s hs t ht h =>
      hσ s t hs.1 hs.2 ht.1 ht.2 fun j hj => ⟨fun hσj => ?_, fun hσj => ?_⟩⟩
    · have h1 := h j (Finset.mem_coe.2 hj)
      unfold ScaleRealizesSign at h1
      simpa only [hσj, ↓reduceIte] using h1
    · have h1 := h j (Finset.mem_coe.2 hj)
      unfold ScaleRealizesSign at h1
      simpa only [hσj, Bool.false_eq_true, ↓reduceIte] using h1
  refine ⟨hscale, fun tau T hT => ?_⟩
  obtain ⟨σ, hσ⟩ := hscale T hT
  have hpos : ∀ s ∈ monomialScales k a, ∀ i, 0 < s i := fun _ hs => hs.1
  exact ⟨σ, roundedFamily_excludesPattern_of_scaleExcludesPattern hpos hσ tau⟩

end Zygmund.DyadicFamilies.HalfOpen.Continuous.SliceCriteria
