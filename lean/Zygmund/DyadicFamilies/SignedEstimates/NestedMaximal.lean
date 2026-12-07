module

public import Zygmund.Counting.FiniteFamilies.RectangleTransport
public import Zygmund.DyadicFamilies.SignedEstimates.MaximalAndSparseBounds
public import Zygmund.FixedFamily.Forward
public import Zygmund.Endpoint.SparseOverlap

/-!
# Weak type `(1,1)` for nested families

Let `𝓔` be a countable family of measurable sets in which any two intersecting members are
nested. For a finite testing family whose `μ`-averages of `|f|` exceed `λ`, the maximal
members are disjoint and cover the union, so `λ μ(⋃) ≤ ∫ |f| dμ`
(`mul_measure_biUnion_le_of_nested`). Increasing finite testing families exhaust the level
set of the maximal function, which is therefore of weak type `(1,1)` with constant one for
every measure.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.Signed

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification FixedFamily

variable {m : ℕ} {d : Fin m → ℕ}

/-- An average of `|f|` above `λ > 0` bounds `λ μ(S)` by the integral of `|f|` over `S`. -/
theorem ofReal_mul_measure_le_of_lt_average {μ : Measure (Point d)} {S : Set (Point d)}
    {f : Point d → ℝ} {lam : ℝ}
    (h : ENNReal.ofReal lam < (∫⁻ y in S, ENNReal.ofReal |f y| ∂μ) / μ S) :
    ENNReal.ofReal lam * μ S ≤ ∫⁻ y in S, ENNReal.ofReal |f y| ∂μ := by
  by_cases h0 : μ S = 0
  · simp [h0]
  by_cases htop : μ S = ⊤
  · rw [htop, ENNReal.div_top] at h
    exact absurd h (not_lt.2 bot_le)
  calc ENNReal.ofReal lam * μ S
      ≤ (∫⁻ y in S, ENNReal.ofReal |f y| ∂μ) / μ S * μ S := mul_le_mul_left h.le _
    _ = ∫⁻ y in S, ENNReal.ofReal |f y| ∂μ := ENNReal.div_mul_cancel h0 htop

/-- **Finite nested testing families.** If the members of a finite `F` are measurable and
any two intersecting members are nested, then `μ{M_{F,μ} f > λ} ≤ ∫ |f|/λ dμ`. -/
theorem measure_levelSet_le_of_nested_finite (μ : Measure (Point d))
    (S : Rectangle d → Set (Point d)) (F : Set (Rectangle d)) (hF : F.Finite)
    (hmeas : ∀ R ∈ F, MeasurableSet (S R))
    (hnest : ∀ I ∈ F, ∀ J ∈ F, (S I ∩ S J).Nonempty → S I ⊆ S J ∨ S J ⊆ S I)
    (f : Point d → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    μ {x | ENNReal.ofReal lam < setAverageMaximal μ S F f x} ≤
      ∫⁻ x, ENNReal.ofReal (|f x| / lam) ∂μ := by
  classical
  -- The testing members: those whose average exceeds `λ`.
  set L : Finset (Set (Point d)) := (hF.toFinset.filter fun R =>
    ENNReal.ofReal lam < (∫⁻ y in S R, ENNReal.ofReal |f y| ∂μ) / μ (S R)).image S with hL
  have hLmem : ∀ T ∈ L, ∃ R ∈ F, S R = T ∧
      ENNReal.ofReal lam < (∫⁻ y in S R, ENNReal.ofReal |f y| ∂μ) / μ (S R) := by
    intro T hT
    obtain ⟨R, hR, rfl⟩ := Finset.mem_image.1 hT
    obtain ⟨hRF, hRlt⟩ := Finset.mem_filter.1 hR
    exact ⟨R, hF.mem_toFinset.1 hRF, rfl, hRlt⟩
  -- The level set lies in the union of the testing members.
  have hsub : {x | ENNReal.ofReal lam < setAverageMaximal μ S F f x} ⊆ ⋃ T ∈ L, T := by
    intro x hx
    simp only [Set.mem_ofPred_eq, setAverageMaximal, lt_iSup_iff] at hx
    obtain ⟨R, hR, hxR, hlt⟩ := hx
    simp only [Set.mem_iUnion]
    exact ⟨S R, Finset.mem_image.2 ⟨R, Finset.mem_filter.2 ⟨hF.mem_toFinset.2 hR, hlt⟩, rfl⟩, hxR⟩
  have hmain := mul_measure_biUnion_le_of_nested μ L
    (fun T hT => by obtain ⟨R, hR, rfl, -⟩ := hLmem T hT; exact hmeas R hR)
    (fun T hT T' hT' hne => by
      obtain ⟨R, hR, rfl, -⟩ := hLmem T hT
      obtain ⟨R', hR', rfl, -⟩ := hLmem T' hT'
      exact hnest R hR R' hR' hne)
    (fun x => ENNReal.ofReal |f x|) (ENNReal.ofReal lam)
    (fun T hT => by
      obtain ⟨R, -, rfl, hlt⟩ := hLmem T hT
      exact ofReal_mul_measure_le_of_lt_average hlt)
  have hint : ∫⁻ x in ⋃ T ∈ L, T, ENNReal.ofReal |f x| ∂μ ≤ ∫⁻ x, ENNReal.ofReal |f x| ∂μ :=
    setLIntegral_le_lintegral _ _
  have hlam' : ENNReal.ofReal lam ≠ 0 := by simpa using hlam
  have hrhs : ∫⁻ x, ENNReal.ofReal (|f x| / lam) ∂μ =
      (ENNReal.ofReal lam)⁻¹ * ∫⁻ x, ENNReal.ofReal |f x| ∂μ := by
    rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hlam')]
    refine lintegral_congr fun x => ?_
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_inv_of_pos hlam,
      mul_comm]
  calc μ {x | ENNReal.ofReal lam < setAverageMaximal μ S F f x}
      ≤ μ (⋃ T ∈ L, T) := measure_mono hsub
    _ = (ENNReal.ofReal lam)⁻¹ * (ENNReal.ofReal lam * μ (⋃ T ∈ L, T)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hlam' ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal lam)⁻¹ * ∫⁻ x, ENNReal.ofReal |f x| ∂μ :=
        mul_le_mul' le_rfl (hmain.trans hint)
    _ = ∫⁻ x, ENNReal.ofReal (|f x| / lam) ∂μ := hrhs.symm

/-- **Countable nested families**. If `𝓔` is countable, its members are
measurable and any two intersecting members are nested, then `M_{𝓔,μ}` is of weak type
`(1,1)` with constant one: `EndpointEstimate μ S 𝓔 0 1`. -/
theorem endpointEstimate_of_nested (μ : Measure (Point d)) (S : Rectangle d → Set (Point d))
    (E : Set (Rectangle d)) (hE : E.Countable) (hmeas : ∀ R ∈ E, MeasurableSet (S R))
    (hnest : ∀ I ∈ E, ∀ J ∈ E, (S I ∩ S J).Nonempty → S I ⊆ S J ∨ S J ⊆ S I) :
    EndpointEstimate μ S E 0 1 := by
  intro f _ lam hlam
  have hrhs : ∀ x, logPowerOrlicz 0 (|f x| / lam) = |f x| / lam := fun x => by
    simp [logPowerOrlicz]
  simp only [hrhs, ENNReal.ofReal_one, one_mul]
  obtain ⟨F, hmono, hF, hae⟩ := finiteExhaustion_of_countable (μ := μ) (S := S) hE f
  -- The level sets of the finite testing families increase to the level set.
  have hlev : Monotone fun N => {x | ENNReal.ofReal lam < setAverageMaximal μ S (F N) f x} := by
    intro N N' hNN' x hx
    change ENNReal.ofReal lam < setAverageMaximal μ S (F N) f x at hx
    change ENNReal.ofReal lam < setAverageMaximal μ S (F N') f x
    exact lt_of_lt_of_le hx (biSup_mono fun R hR => hmono hNN' hR)
  have heq : {x | ENNReal.ofReal lam < setAverageMaximal μ S E f x} =ᵐ[μ]
      ⋃ N, {x | ENNReal.ofReal lam < setAverageMaximal μ S (F N) f x} := by
    filter_upwards [hae] with x hx
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, hx, lt_iSup_iff]
  rw [measure_congr heq, hlev.measure_iUnion]
  exact iSup_le fun N => measure_levelSet_le_of_nested_finite μ S (F N) (hF N).2
    (fun R hR => hmeas R ((hF N).1 hR))
    (fun I hI J hJ => hnest I ((hF N).1 hI) J ((hF N).1 hJ)) f hlam

/-! ## Two parameters -/

section TwoParameters

variable {d : Fin 2 → ℕ}

/-- For `m = 2` the two sign groups are `{1}, {2}` in some order, so a pair of members with
`I¹ ⊊ J¹` and `J² ⊊ I²` realizes the excluded pattern for one of the two orders of the pair. -/
theorem false_of_signed_two {E : Set (Rectangle d)} {P : Finset (Fin 2)}
    (hP : SignedWeaklyIncomparable E P) {I J : Rectangle d} (hI : I ∈ E) (hJ : J ∈ E)
    (h0 : I 0 < J 0) (h1 : J 1 < I 1) : False := by
  by_cases hP0 : (0 : Fin 2) ∈ P
  · have hP1 : (1 : Fin 2) ∉ P := by
      intro hP1
      obtain ⟨i, hi⟩ := hP.2.1
      rw [Finset.mem_compl] at hi
      fin_cases i
      · exact hi hP0
      · exact hi hP1
    refine hP.2.2 I hI J hJ ⟨fun i hi => ?_, fun i hi => ?_⟩
    · fin_cases i
      · exact factorSSubset_iff.2 h0
      · exact absurd hi hP1
    · fin_cases i
      · exact absurd hP0 hi
      · exact factorSSubset_iff.2 h1
  · have hP1 : (1 : Fin 2) ∈ P := by
      obtain ⟨i, hi⟩ := hP.1
      fin_cases i
      · exact absurd hi hP0
      · exact hi
    refine hP.2.2 J hJ I hI ⟨fun i hi => ?_, fun i hi => ?_⟩
    · fin_cases i
      · exact absurd hi hP0
      · exact factorSSubset_iff.2 h1
    · fin_cases i
      · exact factorSSubset_iff.2 h0
      · exact absurd hP1 hi

/-- Factorwise inclusion of boxes gives inclusion of the half-open rectangles. -/
theorem rectangleIco_mono {m : ℕ} {d : Fin m → ℕ} {I J : Rectangle d}
    (h : ∀ i, I i ≤ J i) : rectangleIco I ⊆ rectangleIco J := by
  intro x hx
  simp only [rectangleIco, Set.mem_ofPred_eq] at hx ⊢
  intro i j
  have hb := BoxIntegral.Box.le_iff_bounds.1 (h i)
  exact ⟨(hb.1 j).trans (hx i j).1, (hx i j).2.trans_le (hb.2 j)⟩

/-- In each coordinate, intersecting cubes of one grid are nested. -/
theorem factors_comparable {m : ℕ} {d : Fin m → ℕ} {D : ∀ i, CubeGrid (d i)}
    {I J : Rectangle d} (hI : I ∈ gridRectangles D) (hJ : J ∈ gridRectangles D)
    (hint : ∀ i, ((I i : Set (Fin (d i) → ℝ)) ∩ (J i : Set (Fin (d i) → ℝ))).Nonempty) :
    ∀ i, I i ≤ J i ∨ J i ≤ I i := by
  intro i
  obtain ⟨k, hk⟩ := hI i
  obtain ⟨l, hl⟩ := hJ i
  rcases (D i).nested k l (I i) (J i) hk hl with hdisj | hsub | hsub
  · exact absurd (hint i)
      (Set.not_nonempty_iff_eq_empty.2 (Set.disjoint_iff_inter_eq_empty.1 hdisj))
  · exact Or.inl (BoxIntegral.Box.coe_subset_coe.1 hsub)
  · exact Or.inr (BoxIntegral.Box.coe_subset_coe.1 hsub)

/-- **Nesting for two parameters**. When `m = 2`, two members of a family
weakly incomparable with signs whose factors are comparable are comparable in both factors
at once: strict inclusions in opposite directions in the two coordinates would realize the
excluded pattern. -/
theorem factors_le_or_ge_of_signed_two {E : Set (Rectangle d)} {P : Finset (Fin 2)}
    (hP : SignedWeaklyIncomparable E P) {I J : Rectangle d} (hI : I ∈ E) (hJ : J ∈ E)
    (hfac : ∀ i, I i ≤ J i ∨ J i ≤ I i) : (∀ i, I i ≤ J i) ∨ ∀ i, J i ≤ I i := by
  have hall : ∀ {A B : Rectangle d}, A 0 ≤ B 0 → A 1 ≤ B 1 → ∀ i, A i ≤ B i :=
    fun h0 h1 i => by fin_cases i; exacts [h0, h1]
  rcases hfac 0 with h0 | h0 <;> rcases hfac 1 with h1 | h1
  · exact Or.inl (hall h0 h1)
  · by_cases he0 : I 0 = J 0
    · exact Or.inr (hall he0.ge h1)
    by_cases he1 : I 1 = J 1
    · exact Or.inl (hall h0 he1.le)
    exact (false_of_signed_two hP hI hJ (lt_of_le_of_ne h0 he0)
      (lt_of_le_of_ne h1 (Ne.symm he1))).elim
  · by_cases he0 : I 0 = J 0
    · exact Or.inl (hall he0.le h1)
    by_cases he1 : I 1 = J 1
    · exact Or.inr (hall h0 he1.ge)
    exact (false_of_signed_two hP hJ hI (lt_of_le_of_ne h0 (Ne.symm he0))
      (lt_of_le_of_ne h1 he1)).elim
  · exact Or.inr (hall h0 h1)

/-- When `m = 2`, intersecting half-open members of a family weakly incomparable with signs
are nested. -/
theorem rectangleIco_nested_of_signed_two {D : ∀ i, CubeGrid (d i)} {E : Set (Rectangle d)}
    (hE : E ⊆ gridRectangles D) {P : Finset (Fin 2)} (hP : SignedWeaklyIncomparable E P)
    {I J : Rectangle d} (hI : I ∈ E) (hJ : J ∈ E)
    (hne : (rectangleIco I ∩ rectangleIco J).Nonempty) :
    rectangleIco I ⊆ rectangleIco J ∨ rectangleIco J ⊆ rectangleIco I :=
  (factors_le_or_ge_of_signed_two hP hI hJ (factors_comparable (hE hI) (hE hJ)
    fun i => cubeIco_inter_nonempty_iff_coe.1 ((rectanglesIntersect_iff.1 hne) i))).imp
    rectangleIco_mono rectangleIco_mono

/-- When `m = 2`, intersecting `(lower, upper]` members of a family weakly incomparable with
signs are nested. -/
theorem rectangle_nested_of_signed_two {D : ∀ i, CubeGrid (d i)} {E : Set (Rectangle d)}
    (hE : E ⊆ gridRectangles D) {P : Finset (Fin 2)} (hP : SignedWeaklyIncomparable E P)
    {I J : Rectangle d} (hI : I ∈ E) (hJ : J ∈ E)
    (hne : (rectangle I ∩ rectangle J).Nonempty) :
    rectangle I ⊆ rectangle J ∨ rectangle J ⊆ rectangle I :=
  (factors_le_or_ge_of_signed_two hP hI hJ (factors_comparable (hE hI) (hE hJ)
    (rectangle_inter_nonempty_iff.1 hne))).imp rectangle_mono rectangle_mono

/-- **The two-parameter signed estimate**. For `m = 2`, a family weakly
incomparable with signs is nested on intersecting pairs, so its maximal operator is of weak
type `(1,1)` with constant one for every measure, with the half-open dyadic rectangles. -/
theorem signedNestedWeak : SignedNestedWeak := by
  intro d D E P hE hP μ
  exact endpointEstimate_of_nested μ rectangleIco E ((gridRectangles_countable D).mono hE)
    (fun R _ => measurableSet_rectangleIco R)
    (fun _ hI _ hJ hne => rectangleIco_nested_of_signed_two hE hP hI hJ hne)

/-- The same estimate for the `(lower, upper]` rectangles used with weighted measures. -/
theorem signedNestedWeak_rectangle {D : ∀ i, CubeGrid (d i)} {E : Set (Rectangle d)}
    (hE : E ⊆ gridRectangles D) {P : Finset (Fin 2)} (hP : SignedWeaklyIncomparable E P)
    (μ : Measure (Point d)) : EndpointEstimate μ rectangle E 0 1 :=
  endpointEstimate_of_nested μ rectangle E ((gridRectangles_countable D).mono hE)
    (fun R _ => Zygmund.Endpoint.measurableSet_rectangle R)
    (fun _ hI _ hJ hne => rectangle_nested_of_signed_two hE hP hI hJ hne)

end TwoParameters

end Zygmund.DyadicFamilies.Signed
