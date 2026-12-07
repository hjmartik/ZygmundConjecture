module

public import Zygmund.FixedFamily.Statements

/-!
# The halo estimate and the ordered half-sparse selection

This file proves the fixed-family halo bound and the selection preceding the passage from sparse overlap to strong L^p
in the fixed-family estimates.

* `fixedHalo`: for a finite union `U` of members of `E`, Chebyshev's inequality at level
  `1/2` and the `L²(μ)` bound `A` give `μ{M_{E,μ} 1_U ≥ 1/2} ≤ 4 A² μ(U)`.
* `orderedHalfSparseSelection`: list a finite subfamily in any order and keep a member
  exactly when at least half of its measure lies outside the union of the members kept
  before it. The newly covered pieces are disjoint, so the kept family is `1/2`-sparse.
  Every discarded member of an initial segment has more than half of its measure in the
  union `U` of the kept members of the segment, so off the null union of members of
  measure zero the shadow of the segment lies in `{M 1_U ≥ 1/2}`; the halo estimate then
  bounds its measure.

The general facts used here are the measurability of the maximal function over a
countable family of measurable sets, the monotonicity of the maximal function in the
family, and, for finite families, the overlap as a finite sum of indicators and the bound of
the measure of the shadow by the sum of the measures of the members.
-/

open MeasureTheory Set
open scoped ENNReal

public section

namespace Zygmund.DyadicFamilies.FixedFamily

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification

noncomputable section

variable {m : ℕ} {d : Fin m → ℕ}

/-! ## The maximal function: measurability and monotonicity -/

/-- The supremum over the single condition `x ∈ s` is the indicator of `s`. -/
theorem iSup_mem_eq_indicator (s : Set (Point d)) (a : ℝ≥0∞) (x : Point d) :
    (⨆ (_ : x ∈ s), a) = s.indicator (fun _ => a) x := by
  by_cases hx : x ∈ s <;> simp [hx]

/-- Over a countable family of measurable sets the maximal function is measurable: it is
the supremum of countably many constant multiples of indicators. -/
theorem measurable_setAverageMaximal {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)}
    {G : Set (Rectangle d)} (hG : G.Countable) (hS : ∀ R ∈ G, MeasurableSet (S R))
    (f : Point d → ℝ) : Measurable (setAverageMaximal μ S G f) := by
  unfold setAverageMaximal
  refine Measurable.biSup _ hG fun R hR => ?_
  simp_rw [iSup_mem_eq_indicator]
  exact measurable_const.indicator (hS R hR)

/-- Under `FiniteExhaustion`, the maximal function of a family of measurable sets is almost
everywhere measurable. -/
theorem aemeasurable_setAverageMaximal {μ : Measure (Point d)}
    {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)}
    (hS : ∀ R ∈ E, MeasurableSet (S R)) (hex : FiniteExhaustion μ S E) (f : Point d → ℝ) :
    AEMeasurable (setAverageMaximal μ S E f) μ := by
  obtain ⟨F, -, hF, hae⟩ := hex f
  refine ⟨fun x => ⨆ N, setAverageMaximal μ S (F N) f x, ?_, hae⟩
  exact Measurable.iSup fun N =>
    measurable_setAverageMaximal (hF N).2.countable (fun R hR => hS R ((hF N).1 hR)) f

/-- The maximal function increases with the family. -/
theorem setAverageMaximal_mono {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)}
    {G E : Set (Rectangle d)} (hGE : G ⊆ E) (f : Point d → ℝ) (x : Point d) :
    setAverageMaximal μ S G f x ≤ setAverageMaximal μ S E f x :=
  biSup_mono fun _ hR => hGE hR

/-- A finite union of measurable members is measurable. -/
theorem measurableSet_setShadow {S : Rectangle d → Set (Point d)} {G : Set (Rectangle d)}
    (hG : G.Countable) (hS : ∀ R ∈ G, MeasurableSet (S R)) : MeasurableSet (setShadow S G) := by
  unfold setShadow
  have := hG.to_subtype
  exact MeasurableSet.iUnion fun R => hS R.1 R.2

/-! ## The halo estimate -/

/-- **The halo estimate** (the fixed-family halo bound). Chebyshev's inequality at level `1/2` and the
`L²(μ)` bound `‖M_{E,μ} 1_U‖₂ ≤ A ‖1_U‖₂ = A μ(U)^{1/2}` give
`μ{M_{E,μ} 1_U ≥ 1/2} ≤ 4 A² μ(U)`. -/
theorem fixedHalo : FixedHalo := by
  intro m d μ S E A hE _hex h2 U hUE hU
  have hUm : MeasurableSet (setShadow S U) :=
    measurableSet_setShadow hU.countable fun R hR => (hE R (hUE hR)).1
  set g : Point d → ℝ := (setShadow S U).indicator fun _ => 1 with hg_def
  have hnorm := h2 g (measurable_const.indicator hUm).aemeasurable
  have h2ne : ENNReal.ofReal 2 ≠ 0 := by simp
  have h2top : ENNReal.ofReal 2 ≠ ⊤ := ENNReal.ofReal_ne_top
  have h2real : (ENNReal.ofReal 2).toReal = 2 := by simp
  -- `‖1_U‖₂ = μ(U)^{1/2}`.
  have hg2 : eLpNorm g (ENNReal.ofReal 2) μ = μ (setShadow S U) ^ (1 / (2 : ℝ)) := by
    rw [hg_def, eLpNorm_indicator_const hUm.nullMeasurableSet h2ne h2top, h2real]
    simp
  -- Chebyshev's inequality at level `1/2`.
  have hcheb := mul_meas_ge_le_pow_eLpNorm' μ h2ne h2top
    (f := setAverageMaximal μ S E g) (1 / 2 : ℝ≥0∞)
  simp only [eNorm_eq_self, h2real] at hcheb
  have hpow : (eLpNorm (setAverageMaximal μ S E g) (ENNReal.ofReal 2) μ) ^ (2 : ℝ) ≤
      ENNReal.ofReal A ^ (2 : ℝ) * μ (setShadow S U) := by
    calc (eLpNorm (setAverageMaximal μ S E g) (ENNReal.ofReal 2) μ) ^ (2 : ℝ)
        ≤ (ENNReal.ofReal A * μ (setShadow S U) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) := by
          rw [← hg2]; gcongr
      _ = ENNReal.ofReal A ^ (2 : ℝ) * μ (setShadow S U) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
          norm_num
  have hA : (4 : ℝ≥0∞) * ENNReal.ofReal A ^ (2 : ℝ) ≤ ENNReal.ofReal (4 * A ^ 2) := by
    rcases le_or_gt 0 A with hA0 | hA0
    · rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_rpow_of_nonneg hA0 (by norm_num)]
      norm_num
    · rw [ENNReal.ofReal_of_nonpos hA0.le, ENNReal.zero_rpow_of_pos (by norm_num), mul_zero]
      exact bot_le
  have hhalf : ((1 / 2 : ℝ≥0∞)) ^ (2 : ℝ) = 4⁻¹ := by
    rw [one_div, ENNReal.inv_rpow]
    norm_num
  calc μ {x | 1 / 2 ≤ setAverageMaximal μ S E g x}
      = 4 * ((1 / 2 : ℝ≥0∞) ^ (2 : ℝ) * μ {x | 1 / 2 ≤ setAverageMaximal μ S E g x}) := by
        rw [hhalf, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    _ ≤ 4 * (ENNReal.ofReal A ^ (2 : ℝ) * μ (setShadow S U)) := by
        gcongr 4 * ?_
        exact hcheb.trans hpow
    _ ≤ ENNReal.ofReal (4 * A ^ 2) * μ (setShadow S U) := by
        rw [← mul_assoc]; gcongr

/-! ## The ordered selection -/

/-- The shadow as a union indexed by the members. -/
theorem setShadow_eq_biUnion (S : Rectangle d → Set (Point d)) (G : Set (Rectangle d)) :
    setShadow S G = ⋃ R ∈ G, S R :=
  (biUnion_eq_iUnion G fun R _ => S R).symm

/-- The overlap of a finite family is the finite sum of the indicators of its members. -/
theorem setOverlap_coe_finset (S : Rectangle d → Set (Point d)) (T : Finset (Rectangle d))
    (x : Point d) :
    setOverlap S ↑T x = ∑ R ∈ T, (S R).indicator (fun _ => (1 : ℝ≥0∞)) x :=
  Finset.tsum_subtype T fun R => (S R).indicator (fun _ => (1 : ℝ≥0∞)) x

/-- The shadow of a finite family has measure at most the sum of the measures of its
members. -/
theorem measure_setShadow_coe_finset_le (μ : Measure (Point d))
    (S : Rectangle d → Set (Point d)) (T : Finset (Rectangle d)) :
    μ (setShadow S ↑T) ≤ ∑ R ∈ T, μ (S R) := by
  rw [setShadow_eq_biUnion]
  exact measure_biUnion_finset_le T S

/-- The maximal function exceeds `s` at `x` exactly when some member containing `x` has
average exceeding `s`. -/
theorem lt_setAverageMaximal_iff {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)}
    {F : Set (Rectangle d)} {f : Point d → ℝ} {x : Point d} {s : ℝ≥0∞} :
    s < setAverageMaximal μ S F f x ↔
      ∃ R ∈ F, x ∈ S R ∧ s < (∫⁻ y in S R, ENNReal.ofReal |f y| ∂μ) / μ (S R) := by
  unfold setAverageMaximal
  simp only [lt_iSup_iff, exists_prop]

/-- The integral of `|1_U|` over `T` is `μ(U ∩ T)`. -/
theorem lintegral_ofReal_abs_indicator_one {μ : Measure (Point d)} {U : Set (Point d)}
    (hU : MeasurableSet U) (T : Set (Point d)) :
    ∫⁻ y in T, ENNReal.ofReal |U.indicator (fun _ => (1 : ℝ)) y| ∂μ = μ (U ∩ T) := by
  have h : (fun y => ENNReal.ofReal |U.indicator (fun _ => (1 : ℝ)) y|) = U.indicator 1 := by
    ext y; by_cases hy : y ∈ U <;> simp [hy]
  rw [h, lintegral_indicator_one hU, Measure.restrict_apply hU]

/-- If `μ(T) ≤ 2 μ(T ∩ U)` with `0 < μ(T) < ∞`, then the average of `1_U` over `T` is at
least `1/2`. -/
theorem half_le_average_indicator {μ : Measure (Point d)} {U T : Set (Point d)}
    (hU : MeasurableSet U) (h0 : μ T ≠ 0) (htop : μ T ≠ ⊤) (h : μ T ≤ 2 * μ (T ∩ U)) :
    1 / 2 ≤ (∫⁻ y in T, ENNReal.ofReal |U.indicator (fun _ => (1 : ℝ)) y| ∂μ) / μ T := by
  rw [lintegral_ofReal_abs_indicator_one hU, inter_comm,
    ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl htop)]
  calc 1 / 2 * μ T ≤ 1 / 2 * (2 * μ (T ∩ U)) := by gcongr
    _ = μ (T ∩ U) := by
        rw [one_div, ENNReal.inv_mul_cancel_left (by norm_num) (by norm_num)]

section Selection

variable (μ : Measure (Point d)) (S : Rectangle d → Set (Point d)) (r : ℕ → Rectangle d)

open Classical in
/-- The positions kept among the first `k` members of the sequence `r 0, r 1, …`: the
position `k` is kept when `μ(r k) ≤ 2 μ(r k \ ⋃_{j < k kept} r j)`. -/
def keptBefore : ℕ → Set ℕ
  | 0 => ∅
  | k + 1 => if μ (S (r k)) ≤ 2 * μ (S (r k) \ ⋃ j ∈ keptBefore k, S (r j))
      then insert k (keptBefore k) else keptBefore k

/-- The selection rule at the position `k`: at least half of the measure of `r k` lies outside
the union of the members kept before it. -/
def KeepIndex (k : ℕ) : Prop :=
  μ (S (r k)) ≤ 2 * μ (S (r k) \ ⋃ j ∈ keptBefore μ S r k, S (r j))

theorem keptBefore_eq (k : ℕ) : keptBefore μ S r k = {j | j < k ∧ KeepIndex μ S r j} := by
  induction k with
  | zero => simp [keptBefore]
  | succ k ih =>
    ext j
    by_cases h : KeepIndex μ S r k
    · have h' : μ (S (r k)) ≤ 2 * μ (S (r k) \ ⋃ j ∈ keptBefore μ S r k, S (r j)) := h
      simp only [keptBefore, h', ↓reduceIte]
      simp only [mem_insert_iff, ih, mem_ofPred_eq]
      constructor
      · rintro (rfl | ⟨hj, hk⟩)
        · exact ⟨Nat.lt_succ_self _, h⟩
        · exact ⟨by omega, hk⟩
      · rintro ⟨hj, hk⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with hj | rfl
        · exact Or.inr ⟨hj, hk⟩
        · exact Or.inl rfl
    · have h' : ¬ μ (S (r k)) ≤ 2 * μ (S (r k) \ ⋃ j ∈ keptBefore μ S r k, S (r j)) := h
      simp only [keptBefore, h', ↓reduceIte]
      simp only [ih, mem_ofPred_eq]
      constructor
      · rintro ⟨hj, hk⟩; exact ⟨by omega, hk⟩
      · rintro ⟨hj, hk⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with hj | rfl
        · exact ⟨hj, hk⟩
        · exact absurd hk h

end Selection

open Classical in
/-- **The ordered half-sparse selection** (the selection preceding
the passage from sparse overlap to strong L^p). The kept members of a listed finite family form a `1/2`-sparse
family whose sparse sets are the newly covered pieces. For every initial segment, every
discarded member has more than half of its measure in the union `U` of the kept members
of the segment, and every kept member lies in `U`. Hence, off the null union of the listed
members of measure zero, the shadow of the segment lies in `{M 1_U ≥ 1/2}`, and the halo
estimate bounds its measure by `4 A² μ(U)`. -/
theorem orderedHalfSparseSelection : OrderedHalfSparseSelection := by
  intro m d μ S E A hE hex h2 l hl hlE
  have hne : Nonempty (Rectangle d) := ⟨fun _ => ⟨0, 1, fun _ => zero_lt_one⟩⟩
  set r : ℕ → Rectangle d := fun j => l.getD j (Classical.arbitrary _) with hr
  have hrl : ∀ j (hj : j < l.length), r j = l[j] := fun j hj => by
    simp [hr, List.getElem?_eq_getElem hj]
  have hrE : ∀ j, j < l.length → r j ∈ E := fun j hj => by
    rw [hrl j hj]; exact hlE _ (List.getElem_mem hj)
  have hSm : ∀ j, j < l.length → MeasurableSet (S (r j)) := fun j hj => (hE _ (hrE j hj)).1
  have hSfin : ∀ j, j < l.length → μ (S (r j)) ≠ ⊤ := fun j hj => (hE _ (hrE j hj)).2
  let keep : Rectangle d → Prop := fun R =>
    ∃ k, ∃ _ : k < l.length, l[k] = R ∧ KeepIndex μ S r k
  have hkeep : ∀ k (hk : k < l.length), keep l[k] ↔ KeepIndex μ S r k := by
    intro k hk
    constructor
    · rintro ⟨k', hk', heq, hK⟩
      have : k' = k := (hl.getElem_inj_iff).1 heq
      subst this; exact hK
    · intro hK; exact ⟨k, hk, rfl, hK⟩
  -- The members of an initial segment, and its kept members, as images of sets of positions.
  have htake : ∀ k, {R | R ∈ l.take k} = r '' {j | j < min k l.length} := by
    intro k; ext R
    simp only [mem_ofPred_eq, mem_image, List.mem_take_iff_getElem]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, hrl i (lt_of_lt_of_le hi (min_le_right _ _))⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, (hrl i (lt_of_lt_of_le hi (min_le_right _ _))).symm⟩
  have htakeK : ∀ k, {R | R ∈ l.take k ∧ keep R} =
      r '' {j | j < min k l.length ∧ KeepIndex μ S r j} := by
    intro k; ext R
    constructor
    · rintro ⟨hR, hkR⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.1 hR
      have hin : i < l.length := lt_of_lt_of_le hi (min_le_right _ _)
      exact ⟨i, ⟨hi, (hkeep i hin).1 hkR⟩, hrl i hin⟩
    · rintro ⟨i, ⟨hi, hK⟩, rfl⟩
      have hin : i < l.length := lt_of_lt_of_le hi (min_le_right _ _)
      rw [hrl i hin]
      exact ⟨List.mem_take_iff_getElem.2 ⟨i, hi, rfl⟩, (hkeep i hin).2 hK⟩
  have hsh_eq : ∀ k, setShadow S {R | R ∈ l.take k} = ⋃ j ∈ {j | j < min k l.length}, S (r j) :=
    fun k => by rw [htake, setShadow_eq_biUnion, biUnion_image]
  have hU_eq : ∀ k, setShadow S {R | R ∈ l.take k ∧ keep R} =
      ⋃ j ∈ {j | j < min k l.length ∧ KeepIndex μ S r j}, S (r j) :=
    fun k => by rw [htakeK, setShadow_eq_biUnion, biUnion_image]
  refine ⟨keep, ?_, ?_, ?_⟩
  · -- The selection rule.
    intro k hk
    rw [hkeep k hk, hU_eq, min_eq_left hk.le, ← keptBefore_eq, ← hrl k hk]
    exact Iff.rfl
  · -- The newly covered pieces are disjoint sparse sets.
    refine ⟨fun R => S R \ ⋃ j ∈ keptBefore μ S r (l.idxOf R), S (r j), ?_, ?_⟩
    · rintro R ⟨hR, hkR⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hR
      have hK := (hkeep k hk).1 hkR
      simp only [hl.idxOf_getElem]
      refine ⟨?_, sdiff_subset, ?_⟩
      · refine ((hE _ (hlE _ hR)).1.diff (MeasurableSet.biUnion (to_countable _)
          fun j hj => hSm j ?_)).nullMeasurableSet
        rw [keptBefore_eq] at hj
        exact lt_trans hj.1 hk
      · have h' : μ (S l[k]) ≤ 2 * μ (S l[k] \ ⋃ j ∈ keptBefore μ S r k, S (r j)) := by
          have := hK
          unfold KeepIndex at this
          rwa [hrl k hk] at this
        have hhalf : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
          rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
        calc ENNReal.ofReal (1 / 2) * μ (S l[k])
            ≤ 2⁻¹ * (2 * μ (S l[k] \ ⋃ j ∈ keptBefore μ S r k, S (r j))) := by
              rw [hhalf]; gcongr
          _ = μ (S l[k] \ ⋃ j ∈ keptBefore μ S r k, S (r j)) :=
              ENNReal.inv_mul_cancel_left (by norm_num) (by norm_num)
    · rintro R ⟨hR, hkR⟩ R' ⟨hR', hkR'⟩ hne
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hR
      obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem hR'
      have hii : i ≠ i' := fun h => hne (by subst h; rfl)
      simp only [hl.idxOf_getElem]
      -- An earlier kept member lies in the union removed from a later one.
      have key : ∀ a b (ha : a < l.length) (hb : b < l.length), a < b → keep l[a] →
          Disjoint (S l[a] \ ⋃ j ∈ keptBefore μ S r a, S (r j))
            (S l[b] \ ⋃ j ∈ keptBefore μ S r b, S (r j)) := by
        intro a b ha hb hab hka
        have hmem : a ∈ keptBefore μ S r b := by
          rw [keptBefore_eq]; exact ⟨hab, (hkeep a ha).1 hka⟩
        have hsub : S l[a] ⊆ ⋃ j ∈ keptBefore μ S r b, S (r j) := by
          rw [← hrl a ha]; exact subset_biUnion_of_mem (u := fun j => S (r j)) hmem
        exact Disjoint.mono_left (sdiff_subset.trans hsub) disjoint_sdiff_right
      rcases lt_or_gt_of_ne hii with h | h
      · exact key i i' hi hi' h hkR
      · exact (key i' i hi' hi h hkR').symm
  · -- The halo containment and the measure bound for an initial segment.
    intro k
    have hk'n : min k l.length ≤ l.length := min_le_right _ _
    have hUm : MeasurableSet (⋃ j ∈ {j | j < min k l.length ∧ KeepIndex μ S r j}, S (r j)) :=
      MeasurableSet.biUnion (to_countable _) fun j hj => hSm j (lt_of_lt_of_le hj.1 hk'n)
    -- The listed members of measure zero form a null set.
    have hN : μ (⋃ j ∈ {j | j < l.length ∧ μ (S (r j)) = 0}, S (r j)) = 0 :=
      (measure_biUnion_null_iff (to_countable _)).2 fun j hj => hj.2
    have hae : ∀ᵐ x ∂μ, x ∈ setShadow S {R | R ∈ l.take k} →
        1 / 2 ≤ setAverageMaximal μ S {R | R ∈ l}
          ((setShadow S {R | R ∈ l.take k ∧ keep R}).indicator fun _ => 1) x := by
      rw [hU_eq k, hsh_eq k]
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with x hxN hx
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx
      have hj' : j < min k l.length := hj
      have hjn : j < l.length := lt_of_lt_of_le hj' hk'n
      have hμ0 : μ (S (r j)) ≠ 0 := fun h0 => hxN (mem_iUnion₂.2 ⟨j, ⟨hjn, h0⟩, hxj⟩)
      have hrj : r j ∈ {R | R ∈ l} := by
        rw [hrl j hjn]; exact List.getElem_mem hjn
      unfold setAverageMaximal
      refine le_trans ?_ (le_iSup₂_of_le (r j) hrj (le_iSup_of_le hxj le_rfl))
      apply half_le_average_indicator hUm hμ0 (hSfin j hjn)
      by_cases hK : KeepIndex μ S r j
      · -- A kept member lies in `U`.
        have hsub : S (r j) ⊆ ⋃ i ∈ {j | j < min k l.length ∧ KeepIndex μ S r j}, S (r i) :=
          subset_biUnion_of_mem (u := fun i => S (r i)) (show j ∈ _ from ⟨hj', hK⟩)
        rw [inter_eq_left.2 hsub, two_mul]
        exact le_add_self
      · -- A discarded member has more than half of its measure in `U`.
        have hlt : 2 * μ (S (r j) \ ⋃ i ∈ keptBefore μ S r j, S (r i)) < μ (S (r j)) :=
          not_le.1 hK
        have hsub : (⋃ i ∈ keptBefore μ S r j, S (r i)) ⊆
            ⋃ i ∈ {j | j < min k l.length ∧ KeepIndex μ S r j}, S (r i) := by
          rw [keptBefore_eq]
          exact biUnion_subset_biUnion_left fun i hi => ⟨lt_trans hi.1 hj', hi.2⟩
        have hb : μ (S (r j) \ ⋃ i ∈ {j | j < min k l.length ∧ KeepIndex μ S r j}, S (r i)) ≤
            μ (S (r j) \ ⋃ i ∈ keptBefore μ S r j, S (r i)) :=
          measure_mono (sdiff_subset_sdiff_right hsub)
        have hsplit := measure_inter_add_sdiff (μ := μ) (S (r j)) hUm
        set a := μ (S (r j) ∩ ⋃ i ∈ {j | j < min k l.length ∧ KeepIndex μ S r j}, S (r i))
        set b := μ (S (r j) \ ⋃ i ∈ {j | j < min k l.length ∧ KeepIndex μ S r j}, S (r i))
        have h2b : 2 * b < a + b := by
          rw [hsplit]; exact lt_of_le_of_lt (by gcongr) hlt
        have hba : b ≤ a := by
          refine le_of_not_gt fun hab => ?_
          have : a + b ≤ 2 * b := by rw [two_mul]; gcongr
          exact lt_irrefl _ (lt_of_lt_of_le h2b this)
        rw [← hsplit, two_mul]
        gcongr
    refine ⟨hae, ?_⟩
    have hKE : {R | R ∈ l.take k ∧ keep R} ⊆ E := fun R hR => hlE R (List.mem_of_mem_take hR.1)
    have hKfin : {R | R ∈ l.take k ∧ keep R}.Finite :=
      l.finite_toSet.subset fun R hR => List.mem_of_mem_take hR.1
    calc μ (setShadow S {R | R ∈ l.take k})
        ≤ μ {x | 1 / 2 ≤ setAverageMaximal μ S {R | R ∈ l}
            ((setShadow S {R | R ∈ l.take k ∧ keep R}).indicator fun _ => 1) x} :=
          measure_mono_ae (hae.mono fun x hx => hx)
      _ ≤ μ {x | 1 / 2 ≤ setAverageMaximal μ S E
            ((setShadow S {R | R ∈ l.take k ∧ keep R}).indicator fun _ => 1) x} :=
          measure_mono fun x hx =>
            le_trans hx (setAverageMaximal_mono (fun R hR => hlE R hR) _ x)
      _ ≤ _ := fixedHalo m d μ S E A hE hex h2 _ hKE hKfin

end

end Zygmund.DyadicFamilies.FixedFamily
