module

public import Zygmund.Counting.Exclusions.Width
public import Zygmund.Counting.Exclusions.Distinct
public import Zygmund.FixedFamily.Implications.FullGridStrong
public import Zygmund.Counting.Exclusions.Extremizers

/-!
# The number of strict containments: counts and maximal estimates

The uniform bound under coordinate exclusions combines the width estimate on intersecting incomparable pairs
(`widthCount_le_of_restrictedOnIncomparable`, from the coordinate projections on an antichain)
with the two bounds on distinct label vectors (`distinctCount_le_of_restrictedOnIncomparable`,
through `Λ' = Λ ∪ {(a, 0), (0, a)}`, and `distinctCount_le_of_restrictedOnIntersecting`,
through the forbidden patterns and the label count under exclusions on every set of k + 1 coordinates).

The upper bounds of the maximal bounds under coordinate exclusions follow from these counts and the counting principle for geometric maximal operators
(`LabelCounting.labelCountEndpoint`, `LabelCounting.labelCountStrong`):

* `∑_{j=0}^{n} C(m, j) T^j ≤ (∑_{j=0}^{n} C(m, j)) (T + 1)^n`, so the counts are of the form
  `B (T + 1)^α` with `α = k_* - 1` for `W_ℰ` and `α = k_*`, resp. `k`, for `N_ℰ`;
* the counting principle for geometric maximal operators is stated for the `(lower, upper]` rectangles; for `dμ = w dx` and a
  countable family the maximal functions over the `[lower, upper)` and the `(lower, upper]`
  rectangles agree `μ`-almost everywhere;
* the strong estimate of the counting principle for geometric maximal operators covers `1 < p ≤ 2`; for `p > 2` the `L²(μ)` bound
  `A` gives the bound `A^{2/p} ≤ max(A, 1) ≤ max(A, 1) (p')^β` by the strong estimate with power growth in p′.

The Lebesgue case `w = 1` gives the uniform upper bounds of the proposition.

For the three restrictions listed after the proposition, `1 ≤ k < m`, the restriction
`#{i : Iⁱ ≠ Jⁱ} ≤ k` is the restriction on intersecting pairs by `{(a, b) : a + b ≤ k}`, since
`#{i : Iⁱ ≠ Jⁱ} = a(I, J) + a(J, I)` for intersecting grid rectangles; the restriction
`#{i : Iⁱ ⊊ Jⁱ} ≤ k` is the restriction by `{(a, b) : a, b ≤ k, a + b ≤ m}`, on all intersecting
pairs or only on the incomparable ones. Their maxima are `k = k_* = k` for the first set and
`k = k`, `k_* = k + 1` for the second.
-/

open MeasureTheory
open scoped ENNReal Classical

@[expose] public section

namespace Zygmund.DyadicFamilies.HalfOpen.Classification

open Zygmund.RectangleGeometry Zygmund.Weighted Zygmund.DyadicFamilies.LabelCounting
  Zygmund.DyadicFamilies.FixedFamily

variable {m : ℕ}

/-- **The number of strict containments** (the uniform label bounds under coordinate exclusions). -/
theorem coordinateLabelCounts (d : Fin m → ℕ) : CoordinateLabelCounts d := by
  intro hm Λ hΛ D E hE
  exact ⟨fun hres T => ⟨widthCount_le_of_restrictedOnIncomparable hm hΛ hE hres T,
      distinctCount_le_of_restrictedOnIncomparable hE hΛ hres T⟩,
    fun hres T => distinctCount_le_of_restrictedOnIntersecting hE hΛ hres T⟩

/-! ## Pairwise intersecting families have a common point

In a finite nonempty pairwise intersecting subfamily of a product dyadic grid,
the cubes in each coordinate are nested. The product of the smallest cubes
lies in every member. This identifies the common-point condition in
`AdmissibleLabels` with pairwise intersection in the definitions of
`N_ℰ(T)` and `W_ℰ(T)`. -/

section CommonPoint

variable {d : Fin m → ℕ}

/-- A nonempty finite set of pairwise comparable elements has a least element. -/
theorem exists_le_forall_of_comparable {α : Type*} [PartialOrder α] (C : Finset α)
    (hC : C.Nonempty) (hcomp : ∀ a ∈ C, ∀ b ∈ C, a ≤ b ∨ b ≤ a) :
    ∃ R ∈ C, ∀ c ∈ C, R ≤ c := by
  induction C using Finset.induction_on with
  | empty => exact absurd hC Finset.not_nonempty_empty
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · refine ⟨a, Finset.mem_insert_self a ∅, fun c hc => ?_⟩
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hc
      rw [hc]
    · obtain ⟨R, hR, hRle⟩ := ih hs fun x hx y hy =>
        hcomp x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
      rcases hcomp a (Finset.mem_insert_self a s) R (Finset.mem_insert_of_mem hR) with h | h
      · refine ⟨a, Finset.mem_insert_self a s, fun c hc => ?_⟩
        rcases Finset.mem_insert.1 hc with rfl | hc
        · exact le_rfl
        · exact h.trans (hRle c hc)
      · refine ⟨R, Finset.mem_insert_of_mem hR, fun c hc => ?_⟩
        rcases Finset.mem_insert.1 hc with rfl | hc
        · exact h
        · exact hRle c hc

/-- The `i`-th coordinate block of the point with blocks `z` is `z i`. -/
theorem block_ofBlocks (z : ∀ i, Fin (d i) → ℝ) (i : Fin m) : block (ofBlocks z) i = z i := by
  funext j
  have h : finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨i, j⟩ : (i : Fin m) × Fin (d i))) =
      ⟨i, j⟩ := Equiv.symm_apply_apply _ _
  unfold block ofBlocks
  rw [h]

/-- **Common point of a pairwise intersecting family.** A finite family of rectangles of one
product of dyadic grids whose members pairwise intersect has a point lying in every member
(`(lower, upper]` rectangles). In each coordinate the cubes `Iⁱ`, `I ∈ ℋ`, are pairwise nested;
the upper corner of the smallest of them lies in all of them. -/
theorem exists_common_point_of_pairwise_intersect {D : ∀ i, CubeGrid (d i)}
    {H : Finset (Rectangle d)} (hH : ∀ I ∈ H, I ∈ gridRectangles D)
    (hint : ∀ I ∈ H, ∀ J ∈ H, RectanglesIntersect I J) :
    ∃ x : Point d, ∀ I ∈ H, x ∈ rectangle I := by
  rcases H.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun I hI => absurd hI (Finset.notMem_empty I)⟩
  -- The smallest cube in each coordinate.
  have hmin : ∀ i, ∃ R ∈ H.image (fun I => I i), ∀ c ∈ H.image (fun I => I i), R ≤ c := by
    intro i
    refine exists_le_forall_of_comparable _ (hne.image _) fun a ha b hb => ?_
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hb
    exact le_or_le_of_mem_gridRectangles (hH I hI) (hH J hJ) (hint I hI J hJ) i
  choose R hR hRle using hmin
  refine ⟨ofBlocks fun i => (R i).upper, fun I hI => mem_rectangle_iff_block.2 fun i => ?_⟩
  rw [block_ofBlocks]
  exact BoxIntegral.Box.coe_subset_coe.2 (hRle i (I i) (Finset.mem_image_of_mem _ hI))
    (BoxIntegral.Box.upper_mem _)

/-- **Admissible labels on a grid family.** For a finite
subfamily of a product dyadic grid with labels nondecreasing under inclusion,
the common-point condition is equivalent to pairwise intersection. -/
theorem admissibleLabels_iff_pairwise_intersect {D : ∀ i, CubeGrid (d i)}
    {E : Set (Rectangle d)} (hE : E ⊆ gridRectangles D) {T : ℕ} {H : Finset (Rectangle d)}
    {r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1)} :
    AdmissibleLabels E T H r ↔
      (↑H ⊆ E) ∧ (∀ I ∈ H, ∀ J ∈ H, RectanglesIntersect I J) ∧
        ∀ i, ∀ I ∈ H, ∀ J ∈ H,
          (I i : Set (Fin (d i) → ℝ)) ⊆ (J i : Set (Fin (d i) → ℝ)) → r i (I i) ≤ r i (J i) := by
  constructor
  · rintro ⟨hHE, ⟨x, hx⟩, hmono⟩
    exact ⟨hHE, fun I hI J hJ => rectanglesIntersect_of_mem (hx I hI) (hx J hJ), hmono⟩
  · rintro ⟨hHE, hint, hmono⟩
    exact ⟨hHE, exists_common_point_of_pairwise_intersect (fun I hI => hE (hHE hI)) hint, hmono⟩

/-- **The distinct-label count.** For a family in a
product dyadic grid, `N_ℰ(T)` is the largest number of distinct label vectors
over finite pairwise intersecting subfamilies and admissible labels. -/
theorem distinctCount_eq_sSup_pairwise_intersect {D : ∀ i, CubeGrid (d i)}
    {E : Set (Rectangle d)} (hE : E ⊆ gridRectangles D) (T : ℕ) :
    distinctCount E T = sSup {n | ∃ (H : Finset (Rectangle d))
      (r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1)),
      ((↑H ⊆ E) ∧ (∀ I ∈ H, ∀ J ∈ H, RectanglesIntersect I J) ∧
        ∀ i, ∀ I ∈ H, ∀ J ∈ H,
          (I i : Set (Fin (d i) → ℝ)) ⊆ (J i : Set (Fin (d i) → ℝ)) → r i (I i) ≤ r i (J i)) ∧
      (labelImage r H).card = n} := by
  unfold distinctCount
  congr 1
  ext n
  exact exists_congr fun H => exists_congr fun r =>
    and_congr_left' (admissibleLabels_iff_pairwise_intersect hE)

/-- **The width count.** For a family in a product dyadic
grid, `W_ℰ(T)` is the largest size of an incomparable set of label vectors
over finite pairwise intersecting subfamilies and admissible labels. -/
theorem widthCount_eq_sSup_pairwise_intersect {D : ∀ i, CubeGrid (d i)}
    {E : Set (Rectangle d)} (hE : E ⊆ gridRectangles D) (T : ℕ) :
    widthCount E T = sSup {n | ∃ (H : Finset (Rectangle d))
      (r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1)),
      ((↑H ⊆ E) ∧ (∀ I ∈ H, ∀ J ∈ H, RectanglesIntersect I J) ∧
        ∀ i, ∀ I ∈ H, ∀ J ∈ H,
          (I i : Set (Fin (d i) → ℝ)) ⊆ (J i : Set (Fin (d i) → ℝ)) → r i (I i) ≤ r i (J i)) ∧
      _root_.Zygmund.IncomparableLabelVectors.width (labelImage r H) = n} := by
  unfold widthCount
  congr 1
  ext n
  exact exists_congr fun H => exists_congr fun r =>
    and_congr_left' (admissibleLabels_iff_pairwise_intersect hE)

end CommonPoint

/-! ## The counts in the form of the counting principle for geometric maximal operators -/

/-- `k_* ≥ 1` when `m ≥ 1`: the defining condition of `k_*` is empty for `j = 1`. -/
theorem one_le_incomparablePairsMax {Λ : Set (ℕ × ℕ)} (hm : 1 ≤ m) :
    1 ≤ incomparablePairsMax m Λ :=
  Nat.le_findGreatest hm fun a b ha hb hab => absurd hab (by omega)

/-- `∑_{i=0}^{j} C(m, i) T^i ≤ (∑_{i=0}^{j} C(m, i)) (T + 1)^j`. -/
theorem binomialCount_le_mul_rpow (m j T : ℕ) :
    (binomialCount m (j + 1) T : ℝ) ≤
      (∑ i ∈ Finset.range (j + 1), (m.choose i : ℝ)) * ((T : ℝ) + 1) ^ (j : ℝ) :=
  projectionCount_le_mul_pow m j T

/-- A restriction on all intersecting pairs is a restriction on intersecting incomparable
pairs. -/
theorem RestrictedOnIntersecting.restrictedOnIncomparable {d : Fin m → ℕ} {Λ : Set (ℕ × ℕ)}
    {E : Set (Rectangle d)} (h : RestrictedOnIntersecting Λ E) : RestrictedOnIncomparable Λ E :=
  fun I hI J hJ hIJ _ => h I hI J hJ hIJ

/-! ## Constants, boundary conventions and exponents above two -/

section Estimates

variable {d : Fin m → ℕ} {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)}
  {E : Set (Rectangle d)}

/-- The endpoint estimate persists when the constant increases. -/
theorem EndpointEstimate.mono_const {α C C' : ℝ} (h : EndpointEstimate μ S E α C)
    (hC : C ≤ C') : EndpointEstimate μ S E α C' :=
  fun f hf lam hlam => (h f hf lam hlam).trans (by gcongr)

/-- The norm inequality persists when the constant increases. -/
theorem StrongBound.mono_const {p B B' : ℝ} (h : StrongBound μ S E p B) (hB : B ≤ B') :
    StrongBound μ S E p B' :=
  fun f hf => (h f hf).trans (by gcongr)

/-- For `0 ≤ t ≤ 1`, `a^t ≤ max(a, 1)`. -/
theorem rpow_le_max_one {a t : ℝ} (ha : 0 ≤ a) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    a ^ t ≤ max a 1 := by
  rcases le_total a 1 with h | h
  · exact (Real.rpow_le_one ha h ht0).trans (le_max_right _ _)
  · calc a ^ t ≤ a ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h ht1
      _ = a := Real.rpow_one a
      _ ≤ max a 1 := le_max_left _ _

/-- For `p > 1`, `(p')^β ≥ 1` when `β ≥ 0`, where `p' = p/(p - 1) ≥ 1`. -/
theorem one_le_conj_rpow {p β : ℝ} (hp : 1 < p) (hβ : 0 ≤ β) : 1 ≤ (p / (p - 1)) ^ β := by
  refine Real.one_le_rpow ?_ hβ
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- **All exponents `1 < p < ∞`.** A strong estimate `‖M f‖_p ≤ C (p')^β ‖f‖_p` for
`1 < p ≤ 2` gives `‖M f‖_p ≤ K (p')^β ‖f‖_p` for every `p > 1`, with
`K = max(max(C, 0) 2^β, 1)`. For `p ≤ 2` this enlarges the constant. For `p > 2`,
the strong estimate with power growth in p′ turns the `L²` bound `A = max(C, 0) 2^β` into the bound
`A^{2/p} ≤ max(A, 1) ≤ K (p')^β`. -/
theorem strongBound_of_le_two {β C : ℝ} (hβ : 0 ≤ β)
    (h : ∀ p : ℝ, 1 < p → p ≤ 2 → StrongBound μ S E p (C * (p / (p - 1)) ^ β))
    (p : ℝ) (hp : 1 < p) :
    StrongBound μ S E p (max (max C 0 * 2 ^ β) 1 * (p / (p - 1)) ^ β) := by
  have hpow := one_le_conj_rpow hp hβ
  have h2β : 1 ≤ (2 : ℝ) ^ β := Real.one_le_rpow one_le_two hβ
  have hA0 : 0 ≤ max C 0 * 2 ^ β := mul_nonneg (le_max_right _ _) (by positivity)
  rcases le_or_gt p 2 with hp2 | hp2
  · refine StrongBound.mono_const (h p hp hp2) (mul_le_mul_of_nonneg_right ?_ (by linarith))
    calc C ≤ max C 0 := le_max_left _ _
      _ ≤ max C 0 * 2 ^ β := le_mul_of_one_le_right (le_max_right _ _) h2β
      _ ≤ _ := le_max_left _ _
  · have h2 : StrongBound μ S E 2 (max C 0 * 2 ^ β) := by
      refine StrongBound.mono_const (h 2 one_lt_two le_rfl) ?_
      rw [show (2 : ℝ) / (2 - 1) = 2 by norm_num]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    refine StrongBound.mono_const ((fixedPower m d μ S E p _ hp2 hA0).2 h2) ?_
    calc (max C 0 * 2 ^ β) ^ (2 / p) ≤ max (max C 0 * 2 ^ β) 1 :=
          rpow_le_max_one hA0 (by positivity) (by rw [div_le_one (by linarith)]; linarith)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hpow

/-- For `μ ≪ dx` and a countable family, the endpoint conclusion of the counting principle for geometric maximal operators
(over the `(lower, upper]` rectangles) gives the logarithmic endpoint inequality for the `[lower, upper)`
rectangles with the same power and constant: the two level sets differ by a `μ`-null set. -/
theorem endpointEstimate_rectangleIco_of_measureMaximal (hμ : μ ≪ volume) (hE : E.Countable)
    {α C : ℝ}
    (h : ∀ f : Point d → ℝ, LocallyIntegrable f μ → ∀ lam : ℝ, 0 < lam →
      μ {x | ENNReal.ofReal lam < measureMaximal μ E f x} ≤
        ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (|f x| / lam *
          Real.log (Real.exp 1 + |f x| / lam) ^ α) ∂μ) :
    EndpointEstimate μ rectangleIco E α C := by
  intro f hf lam hlam
  rw [measure_congr (Endpoint.setAverageMaximal_levelSet_Ico_ae_eq hμ hE f lam)]
  exact h f hf lam hlam

/-- For `μ ≪ dx` and a countable family, the strong conclusion of the counting principle for geometric maximal operators
(`MaximalBound`, over the `(lower, upper]` rectangles) is the norm inequality for the
`[lower, upper)` rectangles: the two maximal functions agree `μ`-almost everywhere. -/
theorem strongBound_rectangleIco_of_maximalBound' (hμ : μ ≪ volume) (hE : E.Countable)
    {p B : ℝ} (h : MaximalBound μ E p B) : StrongBound μ rectangleIco E p B :=
  (_root_.Zygmund.DyadicFamilies.EstimateImplications.strongBound_rectangleIco_iff hμ hE).2 h

end Estimates

/-! ## Weighted upper bounds -/

/-- **Weighted upper bounds** (the maximal bounds under coordinate exclusions, last sentence). For `dμ = w dx` with
`[w]_{A_s} ≤ A` and a family `ℰ` of half-open rectangles of a product of half-open grids,
restricted by `Λ` on intersecting incomparable pairs: the width bound
`W_ℰ(T) ≤ ∑_{j<k_*} C(m, j) T^j ≤ B (T + 1)^{k_* - 1}` gives the endpoint estimate with power
`k_* - 1`, and `N_ℰ(T) ≤ B' (T + 1)^{k_*}` gives the strong estimate with power `k_*`. A
restriction on all intersecting pairs is in particular one on incomparable pairs, and
`N_ℰ(T) ≤ B'' (T + 1)^k` gives the strong estimate with power `k`. One constant serves both
estimates and every `1 < p < ∞`. -/
theorem coordinateCountsWeighted (d : Fin m → ℕ) : CoordinateCountsWeighted d := by
  intro hm hd s hs A Λ hΛ
  set ks := incomparablePairsMax m Λ with hks_def
  set k := allPairsMax m Λ with hk_def
  have hks1 : 1 ≤ ks := one_le_incomparablePairsMax (by omega)
  have hks' : ks - 1 + 1 = ks := Nat.sub_add_cancel hks1
  have hα : ((ks - 1 : ℕ) : ℝ) = (ks : ℝ) - 1 := by rw [Nat.cast_sub hks1, Nat.cast_one]
  -- The counting principle for geometric maximal operators for the three counts, before the weight and the family are chosen.
  obtain ⟨Ce, hCe⟩ := labelCountEndpoint d hm hd s hs A
    (∑ i ∈ Finset.range (ks - 1 + 1), (m.choose i : ℝ)) ((ks - 1 : ℕ) : ℝ) (Nat.cast_nonneg _)
  obtain ⟨C₁, hC₁⟩ := labelCountStrong d hm hd s hs A
    (∑ i ∈ Finset.range (ks + 1), (m.choose i : ℝ)) (ks : ℝ) (Nat.cast_nonneg _)
  obtain ⟨C₂, hC₂⟩ := labelCountStrong d hm hd s hs A
    (∑ i ∈ Finset.range (k + 1), (m.choose i : ℝ)) (k : ℝ) (Nat.cast_nonneg _)
  set K₁ := max (max C₁ 0 * 2 ^ (ks : ℝ)) 1
  set K₂ := max (max C₂ 0 * 2 ^ (k : ℝ)) 1
  refine ⟨max Ce (max K₁ K₂), fun w hw hchar G E hE => ?_⟩
  have hED : E ⊆ gridRectangles fun i => (G i).toCubeGrid := hE
  have hμ : weightedMeasure w ≪ volume := withDensity_absolutelyContinuous _ _
  have hc : E.Countable := (_root_.Zygmund.DyadicFamilies.EstimateImplications.halfOpenGridRectangles_countable G).mono hE
  have hcounts := coordinateLabelCounts d hm Λ hΛ _ E hED
  -- The endpoint estimate from the width count.
  have hend : RestrictedOnIncomparable Λ E →
      EndpointEstimate (weightedMeasure w) rectangleIco E ((ks : ℝ) - 1)
        (max Ce (max K₁ K₂)) := by
    intro hres
    rw [← hα]
    refine EndpointEstimate.mono_const (endpointEstimate_rectangleIco_of_measureMaximal hμ hc
      (hCe w hw hchar _ E hED fun T => ?_)) (le_max_left _ _)
    have h1 : widthCount E T ≤ binomialCount m (ks - 1 + 1) T := by
      rw [hks']; exact (hcounts.1 hres T).1
    exact (Nat.cast_le.2 h1).trans (binomialCount_le_mul_rpow m (ks - 1) T)
  -- The strong estimate for every `1 < p < ∞` from a bound `N_ℰ(T) ≤ binomialCount m (j+1) T`.
  have hstrong : ∀ (j : ℕ) (C K : ℝ), K = max (max C 0 * 2 ^ (j : ℝ)) 1 → K ≤ max Ce (max K₁ K₂) →
      ((∀ T : ℕ, (distinctCount E T : ℝ) ≤
          (∑ i ∈ Finset.range (j + 1), (m.choose i : ℝ)) * ((T : ℝ) + 1) ^ (j : ℝ)) →
        ∀ p : ℝ, 1 < p → p ≤ 2 →
          MaximalBound (weightedMeasure w) E p (C * (p / (p - 1)) ^ (j : ℝ))) →
      (∀ T : ℕ, distinctCount E T ≤ binomialCount m (j + 1) T) →
      ∀ p : ℝ, 1 < p → StrongBound (weightedMeasure w) rectangleIco E p
        (max Ce (max K₁ K₂) * (p / (p - 1)) ^ (j : ℝ)) := by
    intro j C K hK hKle hlabel hN p hp
    have hmax := hlabel fun T => (Nat.cast_le.2 (hN T)).trans (binomialCount_le_mul_rpow m j T)
    refine StrongBound.mono_const (strongBound_of_le_two (Nat.cast_nonneg j)
      (fun q hq hq2 => strongBound_rectangleIco_of_maximalBound' hμ hc (hmax q hq hq2))
      p hp) ?_
    rw [← hK]
    exact mul_le_mul_of_nonneg_right hKle (by linarith [one_le_conj_rpow hp (Nat.cast_nonneg j)])
  refine ⟨fun hres => ⟨hend hres, ?_⟩, fun hres => ⟨hend hres.restrictedOnIncomparable, ?_⟩⟩
  · exact hstrong ks C₁ K₁ rfl ((le_max_left _ _).trans (le_max_right _ _))
      (hC₁ w hw hchar _ E hED) fun T => (hcounts.1 hres T).2
  · exact hstrong k C₂ K₂ rfl ((le_max_right _ _).trans (le_max_right _ _))
      (hC₂ w hw hchar _ E hED) fun T => hcounts.2 hres T

/-! ## Uniform Lebesgue upper bounds -/

/-- **Uniform Lebesgue upper bounds** (the maximal bounds under coordinate exclusions). The weight `w = 1` has
`[w]_{A_2} ≤ 1` and `w dx = dx`, so the weighted upper bounds with `s = 2`, `A = 1` give one
constant for all half-open grids and all families of each class. -/
theorem coordinateCountsUpper : CoordinateCountsUpper := by
  intro m d hm hd Λ hΛ
  obtain ⟨C, hC⟩ := coordinateCountsWeighted d hm hd 2 one_lt_two 1 Λ hΛ
  have hone : rectangularCharacteristic 2 (fun _ : Point d => (1 : ℝ)) ≤ ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_one]
    exact rectangularCharacteristic_one_le 2
  have h := fun G E hE => hC (fun _ => 1) isWeight_one hone G E hE
  simp only [weightedMeasure_one] at h
  exact ⟨⟨C, fun G E hE hres => ((h G E hE).2 hres).1⟩,
    ⟨C, fun G E hE hres => ((h G E hE).2 hres).2⟩,
    ⟨C, fun G E hE hres => ((h G E hE).1 hres).1⟩,
    ⟨C, fun G E hE hres => ((h G E hE).1 hres).2⟩⟩

/-! ## The restrictions after the maximal bounds under coordinate exclusions -/

/-- `Λ₁ = {(a, b) : a + b ≤ k}`: the restriction `#{i : Iⁱ ≠ Jⁱ} ≤ k` on intersecting pairs,
since `#{i : Iⁱ ≠ Jⁱ} = a(I, J) + a(J, I)` for intersecting rectangles of one product of
grids. -/
def unequalFactorsPairs (k : ℕ) : Set (ℕ × ℕ) :=
  {p | p.1 + p.2 ≤ k}

/-- `Λ₂ = {(a, b) : a ≤ k, b ≤ k, a + b ≤ m}`: the restriction `#{i : Iⁱ ⊊ Jⁱ} ≤ k` on ordered
pairs, since `a(I, J) + a(J, I) ≤ m` always. -/
def strictFactorsPairs (m k : ℕ) : Set (ℕ × ℕ) :=
  {p | p.1 ≤ k ∧ p.2 ≤ k ∧ p.1 + p.2 ≤ m}

/-- For `k ≤ m`, `Λ₁` is symmetric, downward closed, contains `(0, 0)` and lies in
`a + b ≤ m`. -/
theorem isPairRestriction_unequalFactorsPairs {k : ℕ} (hk : k ≤ m) :
    IsPairRestriction m (unequalFactorsPairs k) where
  sum_le p hp := le_trans hp hk
  symm a b h := by simp only [unequalFactorsPairs, Set.mem_ofPred_eq] at h ⊢; omega
  down a b a' b' h ha hb := by simp only [unequalFactorsPairs, Set.mem_ofPred_eq] at h ⊢; omega
  zero_mem := by simp [unequalFactorsPairs]

/-- `Λ₂` is symmetric, downward closed, contains `(0, 0)` and lies in `a + b ≤ m`. -/
theorem isPairRestriction_strictFactorsPairs (k : ℕ) :
    IsPairRestriction m (strictFactorsPairs m k) where
  sum_le p hp := hp.2.2
  symm a b h := by simp only [strictFactorsPairs, Set.mem_ofPred_eq] at h ⊢; omega
  down a b a' b' h ha hb := by simp only [strictFactorsPairs, Set.mem_ofPred_eq] at h ⊢; omega
  zero_mem := by simp [strictFactorsPairs]

/-- For `k ≤ m`, the first maximum of `Λ₁` is `k`. -/
theorem allPairsMax_unequalFactorsPairs {k : ℕ} (hk : k ≤ m) :
    allPairsMax m (unequalFactorsPairs k) = k := by
  unfold allPairsMax
  rw [Nat.findGreatest_eq_iff]
  refine ⟨hk, fun _ a b hab => hab, fun n hkn _ hP => ?_⟩
  have h := hP n 0 (by omega)
  simp only [unequalFactorsPairs, Set.mem_ofPred_eq] at h
  omega

/-- For `1 ≤ k ≤ m`, the second maximum of `Λ₁` is `k`: the pair `(1, n - 1)` of size
`n > k` has both entries positive. -/
theorem incomparablePairsMax_unequalFactorsPairs {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m) :
    incomparablePairsMax m (unequalFactorsPairs k) = k := by
  unfold incomparablePairsMax
  rw [Nat.findGreatest_eq_iff]
  refine ⟨hk, fun _ a b _ _ hab => hab, fun n hkn _ hP => ?_⟩
  have h := hP 1 (n - 1) le_rfl (by omega) (by omega)
  simp only [unequalFactorsPairs, Set.mem_ofPred_eq] at h
  omega

/-- For `k ≤ m`, the first maximum of `Λ₂` is `k`: `(n, 0) ∉ Λ₂` for `n > k`. -/
theorem allPairsMax_strictFactorsPairs {k : ℕ} (hk : k ≤ m) :
    allPairsMax m (strictFactorsPairs m k) = k := by
  unfold allPairsMax
  rw [Nat.findGreatest_eq_iff]
  refine ⟨hk, fun _ a b hab => ?_, fun n hkn _ hP => ?_⟩
  · simp only [strictFactorsPairs, Set.mem_ofPred_eq]
    omega
  · have h := hP n 0 (by omega)
    simp only [strictFactorsPairs, Set.mem_ofPred_eq] at h
    omega

/-- For `1 ≤ k < m`, the second maximum of `Λ₂` is `k + 1`: pairs with both entries positive
and sum at most `k + 1` have entries at most `k`, while `(n - 1, 1) ∉ Λ₂` for `n > k + 1`. -/
theorem incomparablePairsMax_strictFactorsPairs {k : ℕ} (hk : k < m) :
    incomparablePairsMax m (strictFactorsPairs m k) = k + 1 := by
  unfold incomparablePairsMax
  rw [Nat.findGreatest_eq_iff]
  refine ⟨hk, fun _ a b ha hb hab => ?_, fun n hkn _ hP => ?_⟩
  · simp only [strictFactorsPairs, Set.mem_ofPred_eq]
    omega
  · have h := hP (n - 1) 1 (by omega) le_rfl (by omega)
    simp only [strictFactorsPairs, Set.mem_ofPred_eq] at h
    omega

section Identifications

variable {d : Fin m → ℕ}

/-- For intersecting rectangles of one product of dyadic grids, the cubes are nested, so
`Iⁱ ≠ Jⁱ` means `Iⁱ ⊊ Jⁱ` or `Jⁱ ⊊ Iⁱ`, and `#{i : Iⁱ ≠ Jⁱ} = a(I, J) + a(J, I)`. -/
theorem card_ne_eq_strictCount_add_strictCount {D : ∀ i, CubeGrid (d i)} {I J : Rectangle d}
    (hI : I ∈ gridRectangles D) (hJ : J ∈ gridRectangles D) (hIJ : RectanglesIntersect I J) :
    (Finset.univ.filter fun i => I i ≠ J i).card = strictCount I J + strictCount J I := by
  unfold strictCount
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, factorSSubset_iff]
    rcases le_or_le_of_mem_gridRectangles hI hJ hIJ i with h | h
    · constructor
      · exact fun hne => Or.inl (lt_of_le_of_ne h hne)
      · rintro (h' | h')
        · exact h'.ne
        · exact h'.ne'
    · constructor
      · exact fun hne => Or.inr (lt_of_le_of_ne h (Ne.symm hne))
      · rintro (h' | h')
        · exact h'.ne
        · exact h'.ne'
  · rw [Finset.disjoint_filter]
    intro i _ h1 h2
    rw [factorSSubset_iff] at h1 h2
    exact lt_asymm h1 h2

/-- On a family of rectangles of a product of half-open grids, `#{i : Iⁱ ≠ Jⁱ} ≤ k` for every
intersecting pair is the restriction by `Λ₁ = {(a, b) : a + b ≤ k}` on intersecting pairs. -/
theorem unequalFactorsClass_iff {G : ∀ i, HalfOpenGrid (d i)} {E : Set (Rectangle d)}
    (hE : E ⊆ halfOpenGridRectangles G) (k : ℕ) :
    unequalFactorsClass d k E ↔ intersectingClass d (unequalFactorsPairs k) E := by
  have hED : E ⊆ gridRectangles fun i => (G i).toCubeGrid := hE
  unfold unequalFactorsClass intersectingClass RestrictedOnIntersecting
  refine forall₂_congr fun I hI => forall₂_congr fun J hJ => forall_congr' fun hIJ => ?_
  rw [card_ne_eq_strictCount_add_strictCount (hED hI) (hED hJ) hIJ]
  rfl

/-- `#{i : Iⁱ ⊊ Jⁱ} ≤ k` for every ordered intersecting pair is the restriction by
`Λ₂ = {(a, b) : a, b ≤ k, a + b ≤ m}` on intersecting pairs: apply the bound to `(I, J)` and to
`(J, I)`, and use `a(I, J) + a(J, I) ≤ m`. -/
theorem strictFactorsClass_iff (E : Set (Rectangle d)) (k : ℕ) :
    strictFactorsClass d k E ↔ intersectingClass d (strictFactorsPairs m k) E := by
  constructor
  · intro h I hI J hJ hIJ
    simp only [strictFactorsPairs, Set.mem_ofPred_eq]
    exact ⟨h I hI J hJ hIJ, h J hJ I hI hIJ.symm, strictCount_add_strictCount_le I J⟩
  · intro h I hI J hJ hIJ
    have h' := h I hI J hJ hIJ
    simp only [strictFactorsPairs, Set.mem_ofPred_eq] at h'
    exact h'.1

/-- `#{i : Iⁱ ⊊ Jⁱ} ≤ k` for every ordered intersecting incomparable pair is the restriction
by `Λ₂` on intersecting incomparable pairs. -/
theorem strictFactorsIncomparableClass_iff (E : Set (Rectangle d)) (k : ℕ) :
    strictFactorsIncomparableClass d k E ↔ incomparablePairsClass d (strictFactorsPairs m k) E := by
  constructor
  · intro h I hI J hJ hIJ hinc
    simp only [strictFactorsPairs, Set.mem_ofPred_eq]
    exact ⟨h I hI J hJ hIJ hinc, h J hJ I hI hIJ.symm ⟨hinc.2, hinc.1⟩,
      strictCount_add_strictCount_le I J⟩
  · intro h I hI J hJ hIJ hinc
    have h' := h I hI J hJ hIJ hinc
    simp only [strictFactorsPairs, Set.mem_ofPred_eq] at h'
    exact h'.1

/-! ### Classes agreeing on grid families -/

/-- Two classes with the same members among the families of every product of half-open grids
have the same uniform endpoint powers. -/
theorem uniformEndpoint_congr {C C' : FamilyClass d}
    (h : ∀ G : ∀ i, HalfOpenGrid (d i), ∀ E ⊆ halfOpenGridRectangles G, (C E ↔ C' E)) (α : ℝ) :
    UniformEndpoint C α ↔ UniformEndpoint C' α := by
  unfold UniformEndpoint
  refine exists_congr fun K => forall_congr' fun G => forall₂_congr fun E hE => ?_
  rw [h G E hE]

/-- Two classes with the same members among the families of every product of half-open grids
have the same uniform strong powers. -/
theorem uniformStrongAll_congr {C C' : FamilyClass d}
    (h : ∀ G : ∀ i, HalfOpenGrid (d i), ∀ E ⊆ halfOpenGridRectangles G, (C E ↔ C' E)) (β : ℝ) :
    UniformStrongAll C β ↔ UniformStrongAll C' β := by
  unfold UniformStrongAll
  refine exists_congr fun K => forall_congr' fun G => forall₂_congr fun E hE => ?_
  rw [h G E hE]

/-- Two classes with the same members among the families of every product of half-open grids
have the same sharp uniform powers. -/
theorem sharpPowers_congr {C C' : FamilyClass d}
    (h : ∀ G : ∀ i, HalfOpenGrid (d i), ∀ E ⊆ halfOpenGridRectangles G, (C E ↔ C' E))
    (α β : ℝ) : SharpPowers C α β ↔ SharpPowers C' α β := by
  unfold SharpPowers
  simp only [uniformEndpoint_congr h, uniformStrongAll_congr h]

end Identifications

/-! ## The sharp powers

The upper bounds (`coordinateCountsUpper`) and the strong lower bounds by fixed factors
(`coordinateCountsStrongLower`) hold for all positive block dimensions. The endpoint lower
bound uses the volume-one rectangles of the volume-one rectangle example in `k_*` factors: it is proved
here for scalar factors (`coordinateCountsEndpointLower_scalar`), and for arbitrary block
dimensions from the volume-one lower bound `IncomparableEndpointLowerBlocks`, which is a
hypothesis of the estimates named `…_of_endpointLowerBlocks`. -/

section Assembly

variable {d : Fin m → ℕ}

/-- The maximal bounds under coordinate exclusions for one `Λ`, given the endpoint lower bound for its two
classes. -/
theorem sharpPowers_of_endpointLower (hm : 2 ≤ m) (hd : ∀ i, 0 < d i) {Λ : Set (ℕ × ℕ)}
    (hΛ : IsPairRestriction m Λ)
    (hEL : ∀ α : ℝ, 0 ≤ α → α < (incomparablePairsMax m Λ : ℝ) - 1 →
      ¬ UniformEndpoint (intersectingClass d Λ) α ∧
        ¬ UniformEndpoint (incomparablePairsClass d Λ) α) :
    SharpPowers (intersectingClass d Λ) ((incomparablePairsMax m Λ : ℝ) - 1)
        (allPairsMax m Λ) ∧
      SharpPowers (incomparablePairsClass d Λ) ((incomparablePairsMax m Λ : ℝ) - 1)
        (incomparablePairsMax m Λ) := by
  obtain ⟨hU1, hU2, hU3, hU4⟩ := coordinateCountsUpper m d hm hd Λ hΛ
  obtain ⟨hS1, hS2⟩ := coordinateCountsStrongLower m d hm hd Λ hΛ
  exact ⟨⟨hU1, hU2, fun α h0 hα => (hEL α h0 hα).1, hS1⟩,
    ⟨hU3, hU4, fun α h0 hα => (hEL α h0 hα).2, hS2⟩⟩

/-- **The maximal bounds under coordinate exclusions, scalar factors.** With all block dimensions `1`, the sharp
uniform Lebesgue powers are `(k_* - 1, k)` on all intersecting pairs and `(k_* - 1, k_*)` on
intersecting incomparable pairs. -/
theorem coordinateCounts_scalar (m : ℕ) (hm : 2 ≤ m) (Λ : Set (ℕ × ℕ))
    (hΛ : IsPairRestriction m Λ) :
    SharpPowers (intersectingClass (fun _ : Fin m => (1 : ℕ)) Λ)
        ((incomparablePairsMax m Λ : ℝ) - 1) (allPairsMax m Λ) ∧
      SharpPowers (incomparablePairsClass (fun _ : Fin m => (1 : ℕ)) Λ)
        ((incomparablePairsMax m Λ : ℝ) - 1) (incomparablePairsMax m Λ) :=
  sharpPowers_of_endpointLower hm (fun _ => Nat.one_pos) hΛ
    (coordinateCountsEndpointLower_scalar m hm Λ hΛ)

/-- **The maximal bounds under coordinate exclusions in arbitrary block dimensions, from the volume-one lower
bound.** The hypothesis `IncomparableEndpointLowerBlocks` is the endpoint
lower bound of the volume-one rectangle example for arbitrary positive block dimensions. -/
theorem coordinateCounts_of_endpointLowerBlocks (h : IncomparableEndpointLowerBlocks) :
    CoordinateCounts := fun m d hm hd Λ hΛ =>
  sharpPowers_of_endpointLower hm hd hΛ
    (coordinateCountsEndpointLower_of_endpointLowerBlocks h m d hm hd Λ hΛ)

/-- The three restrictions after the maximal bounds under coordinate exclusions, given the endpoint lower bounds of
the classes defined by pair sets: `Λ₁ = {a + b ≤ k}` has `k = k_* = k`, and
`Λ₂ = {a, b ≤ k, a + b ≤ m}` has `k = k`, `k_* = k + 1`. -/
theorem restrictionExamples_of_endpointLower (hm : 2 ≤ m) (hd : ∀ i, 0 < d i)
    (hEL : ∀ Λ : Set (ℕ × ℕ), IsPairRestriction m Λ → ∀ α : ℝ, 0 ≤ α →
      α < (incomparablePairsMax m Λ : ℝ) - 1 →
        ¬ UniformEndpoint (intersectingClass d Λ) α ∧
          ¬ UniformEndpoint (incomparablePairsClass d Λ) α)
    (k : ℕ) (hk1 : 1 ≤ k) (hkm : k < m) :
    SharpPowers (unequalFactorsClass d k) ((k : ℝ) - 1) k ∧
      SharpPowers (strictFactorsClass d k) k k ∧
      SharpPowers (strictFactorsIncomparableClass d k) k ((k : ℝ) + 1) := by
  have h1 := sharpPowers_of_endpointLower hm hd (isPairRestriction_unequalFactorsPairs hkm.le)
    (hEL _ (isPairRestriction_unequalFactorsPairs hkm.le))
  have h2 := sharpPowers_of_endpointLower hm hd (isPairRestriction_strictFactorsPairs k)
    (hEL _ (isPairRestriction_strictFactorsPairs k))
  rw [allPairsMax_unequalFactorsPairs hkm.le,
    incomparablePairsMax_unequalFactorsPairs hk1 hkm.le] at h1
  rw [allPairsMax_strictFactorsPairs hkm.le, incomparablePairsMax_strictFactorsPairs hkm] at h2
  have e1 : (((k + 1 : ℕ) : ℝ) - 1) = (k : ℝ) := by push_cast; ring
  have e2 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  rw [e1, e2] at h2
  exact ⟨(sharpPowers_congr (fun G E hE => unequalFactorsClass_iff hE k) _ _).2 h1.1,
    (sharpPowers_congr (fun G E _ => strictFactorsClass_iff E k) _ _).2 h2.1,
    (sharpPowers_congr (fun G E _ => strictFactorsIncomparableClass_iff E k) _ _).2 h2.2⟩

/-- **The three restrictions, scalar factors**, `1 ≤ k < m`: sharp powers `(k - 1, k)`,
`(k, k)` and `(k, k + 1)`. -/
theorem restrictionExamples_scalar (m : ℕ) (hm : 2 ≤ m) (k : ℕ) (hk1 : 1 ≤ k) (hkm : k < m) :
    SharpPowers (unequalFactorsClass (fun _ : Fin m => (1 : ℕ)) k) ((k : ℝ) - 1) k ∧
      SharpPowers (strictFactorsClass (fun _ : Fin m => (1 : ℕ)) k) k k ∧
      SharpPowers (strictFactorsIncomparableClass (fun _ : Fin m => (1 : ℕ)) k) k
        ((k : ℝ) + 1) :=
  restrictionExamples_of_endpointLower hm (fun _ => Nat.one_pos)
    (coordinateCountsEndpointLower_scalar m hm) k hk1 hkm

/-- **The three restrictions in arbitrary block dimensions, from the volume-one lower
bound.** This uses the lower-bound hypothesis `IncomparableEndpointLowerBlocks`. -/
theorem restrictionExamples_of_endpointLowerBlocks (h : IncomparableEndpointLowerBlocks) :
    RestrictionExamples := fun m d hm hd k hk1 hkm =>
  restrictionExamples_of_endpointLower hm hd
    (coordinateCountsEndpointLower_of_endpointLowerBlocks h m d hm hd) k hk1 hkm

end Assembly

end Zygmund.DyadicFamilies.HalfOpen.Classification
