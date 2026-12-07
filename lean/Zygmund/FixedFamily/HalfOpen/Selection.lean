module

public import Zygmund.FixedFamily.HalfOpen.Halo
public import Zygmund.FixedFamily.Selection
public import Zygmund.FixedFamily.Forward

/-!
# Selection under a halo bound

This file proves the `L²` sufficient condition for the fixed-family halo bound, the selection in a prescribed order and
the reduction to finite families.

* `haloOfStrongBound`: Chebyshev's inequality at level `1/2` and an `L²(μ)` bound `A` give
  the fixed-family halo bound with `K = 4 A²` (this is `fixedHalo`).
* `haloSelection`: list finitely many members `I₀, I₁, …` of `E` and keep `I_k` exactly
  when `μ(I_k ∩ U_k) ≤ ½ μ(I_k)`, where `U_k` is the union of the members kept before
  `I_k`. The pieces `I_k \ U_k` of the kept members are disjoint and carry at least half of
  their measure, so the kept family is `1/2`-sparse. In an initial segment `I₀, …, I_{n-1}`,
  a kept member lies in the union `U_n` of the kept members of the segment, and a discarded
  member satisfies `μ(I_j ∩ U_n) ≥ μ(I_j ∩ U_j) > ½ μ(I_j)`. Hence every member of positive
  measure lies in `{M_{E,μ} 1_{U_n} ≥ 1/2}`, the members of measure zero form a null set,
  and the halo estimate bounds `μ(I₀ ∪ ⋯ ∪ I_{n-1})` by `K μ(U_n)`.
* `fixedFiniteReduction` (the reduction to finite families): for a countable family, or a family
  of open sets, each `f` admits increasing finite `F_N ⊆ E` with `M_{F_N,μ} f ↑ M_{E,μ} f`
  pointwise (finite initial sets of an enumeration, after a countable subfamily is chosen
  by Lindelöf at rational levels in the open case). Monotone convergence for
  `(M_{F_N,μ} f)^p` and for the level sets `{M_{F_N,μ} f > λ}` then transfers uniform
  strong and endpoint estimates from the finite subfamilies to `E`.
-/

open MeasureTheory Set
open scoped ENNReal

public section

namespace Zygmund.DyadicFamilies.FixedFamily

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification

noncomputable section

variable {m : ℕ} {d : Fin m → ℕ}

/-! ## The `L²` sufficient condition -/

/-- **The `L²` sufficient condition for the halo estimate** (after the fixed-family halo bound).
Chebyshev's inequality at level `1/2` and `‖M_{E,μ} 1_U‖₂ ≤ A μ(U)^{1/2}` give
`μ{M_{E,μ} 1_U ≥ 1/2} ≤ 4 A² μ(U)`. -/
theorem haloOfStrongBound : HaloOfStrongBound := by
  intro m d μ S E A hE hex h2 U hUE hU
  exact fixedHalo m d μ S E A hE hex h2 U hUE hU

/-! ## The rule for selection in a prescribed order -/

section HaloRule

variable (μ : Measure (Point d)) (S : Rectangle d → Set (Point d)) (r : ℕ → Rectangle d)

open Classical in
/-- The positions kept among the first `k` members of the sequence `r 0, r 1, …`: the
position `k` is kept when `μ(r k ∩ ⋃_{j < k kept} r j) ≤ ½ μ(r k)`. -/
def haloKeptBefore : ℕ → Set ℕ
  | 0 => ∅
  | k + 1 => if μ (S (r k) ∩ ⋃ j ∈ haloKeptBefore k, S (r j)) ≤ 1 / 2 * μ (S (r k))
      then insert k (haloKeptBefore k) else haloKeptBefore k

/-- The rule for selection in a prescribed order at the position `k`: at most half of the
measure of `r k` lies in the union `U_k` of the members kept before it. -/
@[expose] def HaloKeepIndex (k : ℕ) : Prop :=
  μ (S (r k) ∩ ⋃ j ∈ haloKeptBefore μ S r k, S (r j)) ≤ 1 / 2 * μ (S (r k))

theorem haloKeptBefore_eq (k : ℕ) :
    haloKeptBefore μ S r k = {j | j < k ∧ HaloKeepIndex μ S r j} := by
  induction k with
  | zero => simp [haloKeptBefore]
  | succ k ih =>
    ext j
    by_cases h : HaloKeepIndex μ S r k
    · have h' : μ (S (r k) ∩ ⋃ j ∈ haloKeptBefore μ S r k, S (r j)) ≤ 1 / 2 * μ (S (r k)) :=
        h
      simp only [haloKeptBefore, h', ↓reduceIte]
      simp only [mem_insert_iff, ih, mem_ofPred_eq]
      constructor
      · rintro (rfl | ⟨hj, hk⟩)
        · exact ⟨Nat.lt_succ_self _, h⟩
        · exact ⟨by omega, hk⟩
      · rintro ⟨hj, hk⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with hj | rfl
        · exact Or.inr ⟨hj, hk⟩
        · exact Or.inl rfl
    · have h' : ¬ μ (S (r k) ∩ ⋃ j ∈ haloKeptBefore μ S r k, S (r j)) ≤
          1 / 2 * μ (S (r k)) := h
      simp only [haloKeptBefore, h', ↓reduceIte]
      simp only [ih, mem_ofPred_eq]
      constructor
      · rintro ⟨hj, hk⟩; exact ⟨by omega, hk⟩
      · rintro ⟨hj, hk⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with hj | rfl
        · exact ⟨hj, hk⟩
        · exact absurd hk h

end HaloRule

/-- If at most half of the measure of `T` lies in the measurable set `U`, and `μ(T) < ∞`,
then at least half of it lies outside `U`: `μ(T) = μ(T ∩ U) + μ(T \ U)`. -/
theorem half_le_measure_sdiff_of_inter_le {μ : Measure (Point d)} {T U : Set (Point d)}
    (hU : MeasurableSet U) (htop : μ T ≠ ⊤) (h : μ (T ∩ U) ≤ 1 / 2 * μ T) :
    ENNReal.ofReal (1 / 2) * μ T ≤ μ (T \ U) := by
  have hhalf : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have h1 : μ T ≤ 2⁻¹ * μ T + μ (T \ U) := by
    rw [← one_div]
    calc μ T = μ (T ∩ U) + μ (T \ U) := (measure_inter_add_sdiff T hU).symm
      _ ≤ 1 / 2 * μ T + μ (T \ U) := by gcongr
  have h2 : μ T - μ T / 2 ≤ μ (T \ U) := by
    rw [tsub_le_iff_left, ENNReal.div_eq_inv_mul]; exact h1
  rw [ENNReal.sub_half htop] at h2
  rw [hhalf, ← ENNReal.div_eq_inv_mul]
  exact h2

/-- If more than half of the measure of `T` lies in `U`, then `μ(T) ≤ 2 μ(T ∩ U)`. -/
theorem measure_le_two_mul_inter_of_half_lt {μ : Measure (Point d)} {T U : Set (Point d)}
    (h : 1 / 2 * μ T < μ (T ∩ U)) : μ T ≤ 2 * μ (T ∩ U) := by
  calc μ T = 2 * (1 / 2 * μ T) := by
        rw [one_div, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    _ ≤ 2 * μ (T ∩ U) := by gcongr

open Classical in
/-- **Selection under a halo bound** (the selection in a prescribed order). List distinct members
`I₀, I₁, …` of `E` and keep `I_k` exactly when `μ(I_k ∩ U_k) ≤ ½ μ(I_k)`, with `U_k` the
union of the members kept before `I_k`. The sets `I_k \ U_k` of the kept members are
disjoint sparse sets. For an initial segment `I₀, …, I_{n-1}` with kept union `U_n`, every
kept member lies in `U_n` and every discarded member satisfies
`μ(I_j ∩ U_n) ≥ μ(I_j ∩ U_j) > ½ μ(I_j)`; so, off the null union of members of measure zero,
the segment lies in `{M_{E,μ} 1_{U_n} ≥ 1/2}`, and the fixed-family halo bound gives
`μ(I₀ ∪ ⋯ ∪ I_{n-1}) ≤ K μ(U_n)`. -/
theorem haloSelection : HaloSelection := by
  intro m d μ S E K hE hhalo l hl hlE
  have hne : Nonempty (Rectangle d) := ⟨fun _ => ⟨0, 1, fun _ => zero_lt_one⟩⟩
  set r : ℕ → Rectangle d := fun j => l.getD j (Classical.arbitrary _) with hr
  have hrl : ∀ j (hj : j < l.length), r j = l[j] := fun j hj => by
    simp [hr, List.getElem?_eq_getElem hj]
  have hrE : ∀ j, j < l.length → r j ∈ E := fun j hj => by
    rw [hrl j hj]; exact hlE _ (List.getElem_mem hj)
  have hSm : ∀ j, j < l.length → MeasurableSet (S (r j)) := fun j hj => (hE _ (hrE j hj)).1
  have hSfin : ∀ j, j < l.length → μ (S (r j)) ≠ ⊤ := fun j hj => (hE _ (hrE j hj)).2
  let keep : Rectangle d → Prop := fun R =>
    ∃ k, ∃ _ : k < l.length, l[k] = R ∧ HaloKeepIndex μ S r k
  have hkeep : ∀ k (hk : k < l.length), keep l[k] ↔ HaloKeepIndex μ S r k := by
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
      r '' {j | j < min k l.length ∧ HaloKeepIndex μ S r j} := by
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
      ⋃ j ∈ {j | j < min k l.length ∧ HaloKeepIndex μ S r j}, S (r j) :=
    fun k => by rw [htakeK, setShadow_eq_biUnion, biUnion_image]
  -- The union of the members kept before a listed position is measurable.
  have hUjm : ∀ k, k < l.length →
      MeasurableSet (⋃ j ∈ haloKeptBefore μ S r k, S (r j)) := by
    intro k hk
    refine MeasurableSet.biUnion (to_countable _) fun j hj => hSm j ?_
    rw [haloKeptBefore_eq] at hj
    exact lt_trans hj.1 hk
  refine ⟨keep, ?_, ?_, ?_⟩
  · -- The selection rule.
    intro k hk
    rw [hkeep k hk, hU_eq, min_eq_left hk.le, ← haloKeptBefore_eq, ← hrl k hk]
    exact Iff.rfl
  · -- The pieces `I_k \ U_k` of the kept members are disjoint sparse sets.
    refine ⟨fun R => S R \ ⋃ j ∈ haloKeptBefore μ S r (l.idxOf R), S (r j), ?_, ?_⟩
    · rintro R ⟨hR, hkR⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hR
      have hK := (hkeep k hk).1 hkR
      simp only [hl.idxOf_getElem]
      refine ⟨((hE _ (hlE _ hR)).1.diff (hUjm k hk)).nullMeasurableSet, sdiff_subset, ?_⟩
      have h' : μ (S l[k] ∩ ⋃ j ∈ haloKeptBefore μ S r k, S (r j)) ≤ 1 / 2 * μ (S l[k]) := by
        have := hK
        unfold HaloKeepIndex at this
        rwa [hrl k hk] at this
      exact half_le_measure_sdiff_of_inter_le (hUjm k hk) (hE _ (hlE _ hR)).2 h'
    · rintro R ⟨hR, hkR⟩ R' ⟨hR', hkR'⟩ hne
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hR
      obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem hR'
      have hii : i ≠ i' := fun h => hne (by subst h; rfl)
      simp only [hl.idxOf_getElem]
      -- An earlier kept member lies in the union removed from a later one.
      have key : ∀ a b (ha : a < l.length) (hb : b < l.length), a < b → keep l[a] →
          Disjoint (S l[a] \ ⋃ j ∈ haloKeptBefore μ S r a, S (r j))
            (S l[b] \ ⋃ j ∈ haloKeptBefore μ S r b, S (r j)) := by
        intro a b ha hb hab hka
        have hmem : a ∈ haloKeptBefore μ S r b := by
          rw [haloKeptBefore_eq]; exact ⟨hab, (hkeep a ha).1 hka⟩
        have hsub : S l[a] ⊆ ⋃ j ∈ haloKeptBefore μ S r b, S (r j) := by
          rw [← hrl a ha]; exact subset_biUnion_of_mem (u := fun j => S (r j)) hmem
        exact Disjoint.mono_left (sdiff_subset.trans hsub) disjoint_sdiff_right
      rcases lt_or_gt_of_ne hii with h | h
      · exact key i i' hi hi' h hkR
      · exact (key i' i hi' hi h hkR').symm
  · -- The halo containment and the measure bound for an initial segment.
    intro k
    have hk'n : min k l.length ≤ l.length := min_le_right _ _
    have hUm : MeasurableSet
        (⋃ j ∈ {j | j < min k l.length ∧ HaloKeepIndex μ S r j}, S (r j)) :=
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
      by_cases hK : HaloKeepIndex μ S r j
      · -- A kept member lies in `U_n`.
        have hsub : S (r j) ⊆
            ⋃ i ∈ {j | j < min k l.length ∧ HaloKeepIndex μ S r j}, S (r i) :=
          subset_biUnion_of_mem (u := fun i => S (r i)) (show j ∈ _ from ⟨hj', hK⟩)
        rw [inter_eq_left.2 hsub, two_mul]
        exact le_add_self
      · -- A discarded member has more than half of its measure in `U_j ⊆ U_n`.
        have hlt : 1 / 2 * μ (S (r j)) < μ (S (r j) ∩ ⋃ i ∈ haloKeptBefore μ S r j, S (r i)) :=
          not_le.1 hK
        have hsub : (⋃ i ∈ haloKeptBefore μ S r j, S (r i)) ⊆
            ⋃ i ∈ {j | j < min k l.length ∧ HaloKeepIndex μ S r j}, S (r i) := by
          rw [haloKeptBefore_eq]
          exact biUnion_subset_biUnion_left fun i hi => ⟨lt_trans hi.1 hj', hi.2⟩
        exact measure_le_two_mul_inter_of_half_lt
          (lt_of_lt_of_le hlt (measure_mono (inter_subset_inter_right _ hsub)))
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
      _ ≤ _ := hhalo _ hKE hKfin

/-! ## Reduction to finite families -/

section FiniteReduction

variable {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)}

/-- **Pointwise exhaustion by finite subfamilies.** For a countable family, or a family of
open sets, and a fixed `f`, there are increasing finite `F_N ⊆ E` with
`M_{F_N,μ} f ↑ M_{E,μ} f` at every point. A countable family is exhausted by finite initial
sets of an enumeration. In the open case, for each rational level the union of the members
with average above that level has a countable subcover (Lindelöf); the union `E₀` of these
subcovers has the same maximal function as `E`, and `E₀` is exhausted as before. -/
theorem exists_monotone_finite_exhaustion_pointwise {E : Set (Rectangle d)}
    (hE : E.Countable ∨ ∀ R ∈ E, IsOpen (S R)) (f : Point d → ℝ) :
    ∃ F : ℕ → Set (Rectangle d), Monotone F ∧ (∀ N, F N ⊆ E ∧ (F N).Finite) ∧
      (∀ x, Monotone fun N => setAverageMaximal μ S (F N) f x) ∧
      ∀ x, setAverageMaximal μ S E f x = ⨆ N, setAverageMaximal μ S (F N) f x := by
  -- The maximal function increases along an increasing sequence of families.
  have hmono : ∀ F : ℕ → Set (Rectangle d), Monotone F →
      ∀ x, Monotone fun N => setAverageMaximal μ S (F N) f x :=
    fun F hF x _ _ hab => setAverageMaximal_mono (hF hab) f x
  rcases hE with hE | hS
  · obtain ⟨F, hFm, hFE, hsup⟩ := exists_finite_exhaustion_of_countable (μ := μ) (S := S) hE f
    exact ⟨F, hFm, hFE, hmono F hFm, hsup⟩
  · obtain ⟨E₀, hE₀E, hE₀, heq⟩ := exists_countable_setAverageMaximal_eq (μ := μ) hS f
    obtain ⟨F, hFm, hFE, hsup⟩ := exists_finite_exhaustion_of_countable (μ := μ) (S := S) hE₀ f
    exact ⟨F, hFm, fun N => ⟨(hFE N).1.trans hE₀E, (hFE N).2⟩, hmono F hFm,
      fun x => (heq x).symm.trans (hsup x)⟩

/-- **Monotone convergence for `Lᵖ` norms.** For `p > 0` and an increasing sequence of
measurable functions `g_N` with values in `[0, ∞]`,
`‖sup_N g_N‖_{Lᵖ(ν)} = sup_N ‖g_N‖_{Lᵖ(ν)}`: monotone convergence applies to `g_N^p`, and
the powers `t ↦ t^p` and `t ↦ t^{1/p}` commute with suprema. -/
theorem eLpNorm_iSup_nat_of_monotone {X : Type*} [MeasurableSpace X] {ν : Measure X} {p : ℝ}
    (hp : 0 < p) {g : ℕ → X → ℝ≥0∞} (hg : ∀ N, Measurable (g N))
    (hmono : ∀ x, Monotone fun N => g N x) :
    eLpNorm (fun x => ⨆ N, g N x) (ENNReal.ofReal p) ν =
      ⨆ N, eLpNorm (g N) (ENNReal.ofReal p) ν := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by simpa using hp
  have hpr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hnorm : ∀ N, eLpNorm (g N) (ENNReal.ofReal p) ν = (∫⁻ x, g N x ^ p ∂ν) ^ (1 / p) :=
    fun N => by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
        (hg N).aestronglyMeasurable, hpr]
      simp only [eNorm_eq_self]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
    (Measurable.iSup hg).aestronglyMeasurable, hpr, iSup_congr hnorm]
  simp only [eNorm_eq_self]
  have h1p : 0 < 1 / p := by positivity
  calc (∫⁻ x, (⨆ N, g N x) ^ p ∂ν) ^ (1 / p)
      = (⨆ N, ∫⁻ x, g N x ^ p ∂ν) ^ (1 / p) := by
        congr 1
        calc ∫⁻ x, (⨆ N, g N x) ^ p ∂ν = ∫⁻ x, ⨆ N, g N x ^ p ∂ν :=
              lintegral_congr fun x => (ENNReal.orderIsoRpow p hp).map_iSup _
          _ = ⨆ N, ∫⁻ x, g N x ^ p ∂ν :=
              lintegral_iSup (fun N => (hg N).pow_const p) fun a b hab x =>
                ENNReal.rpow_le_rpow (hmono x hab) hp.le
    _ = ⨆ N, (∫⁻ x, g N x ^ p ∂ν) ^ (1 / p) := (ENNReal.orderIsoRpow (1 / p) h1p).map_iSup _

/-- **Strong bounds pass from finite subfamilies** (the reduction to finite families). For a
countable family or a family of open sets with measurable members, an `Lᵖ(μ)` bound `B`
for every finite subfamily gives the bound `B` for `E`: the maximal functions over the
finite families `F_N` of the exhaustion of `f` are measurable and increase to `M_{E,μ} f`,
so monotone convergence applies to `(M_{F_N,μ} f)^p`. -/
theorem strongBound_of_finite_subfamilies {E : Set (Rectangle d)}
    (hE : E.Countable ∨ ∀ R ∈ E, IsOpen (S R)) (hS : ∀ R ∈ E, MeasurableSet (S R))
    {p B : ℝ} (hp : 0 < p) (hfin : ∀ F ⊆ E, F.Finite → StrongBound μ S F p B) :
    StrongBound μ S E p B := by
  intro f hf
  obtain ⟨F, -, hFE, hmono, hsup⟩ := exists_monotone_finite_exhaustion_pointwise (μ := μ) hE f
  have hFm : ∀ N, Measurable (setAverageMaximal μ S (F N) f) := fun N =>
    measurable_setAverageMaximal (hFE N).2.countable (fun R hR => hS R ((hFE N).1 hR)) f
  have heq : setAverageMaximal μ S E f = fun x => ⨆ N, setAverageMaximal μ S (F N) f x :=
    funext hsup
  rw [heq, eLpNorm_iSup_nat_of_monotone hp hFm hmono]
  exact iSup_le fun N => hfin (F N) (hFE N).1 (hFE N).2 f hf

/-- **Endpoint estimates pass from finite subfamilies** (the reduction to finite families). For a
countable family or a family of open sets, the level set `{M_{E,μ} f > λ}` is the increasing
union of the level sets `{M_{F_N,μ} f > λ}` over the exhaustion of `f`, so its measure is
the supremum of their measures (monotone convergence for `1_{\{M_{F_N,μ} f > λ\}}`). -/
theorem endpointEstimate_of_finite_subfamilies {E : Set (Rectangle d)}
    (hE : E.Countable ∨ ∀ R ∈ E, IsOpen (S R)) {α C : ℝ}
    (hfin : ∀ F ⊆ E, F.Finite → EndpointEstimate μ S F α C) :
    EndpointEstimate μ S E α C := by
  intro f hf lam hlam
  obtain ⟨F, -, hFE, hmono, hsup⟩ := exists_monotone_finite_exhaustion_pointwise (μ := μ) hE f
  have hset : {x | ENNReal.ofReal lam < setAverageMaximal μ S E f x} =
      ⋃ N, {x | ENNReal.ofReal lam < setAverageMaximal μ S (F N) f x} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    rw [hsup x, lt_iSup_iff]
  have hmonoset : Monotone fun N => {x | ENNReal.ofReal lam < setAverageMaximal μ S (F N) f x} :=
    fun a b hab x hx => lt_of_lt_of_le hx (hmono x hab)
  rw [hset, hmonoset.measure_iUnion]
  exact iSup_le fun N => hfin (F N) (hFE N).1 (hFE N).2 f hf lam hlam

/-- **Reduction to finite families**. For a countable family
or a family of open sets, every `f` admits increasing finite `F_N ⊆ E` with
`M_{F_N,μ} f ↑ M_{E,μ} f` pointwise; when the members are measurable, uniform strong and
endpoint estimates for the finite subfamilies pass to `E` by monotone convergence. -/
theorem fixedFiniteReduction : FixedFiniteReduction := by
  intro m d μ S E hE
  refine ⟨fun f => exists_monotone_finite_exhaustion_pointwise hE f, fun hS => ⟨?_, ?_⟩⟩
  · intro p B hp hfin
    exact strongBound_of_finite_subfamilies hE hS hp hfin
  · intro α C hfin
    exact endpointEstimate_of_finite_subfamilies hE hfin

end FiniteReduction

end

end Zygmund.DyadicFamilies.FixedFamily
