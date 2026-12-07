module

public import Zygmund.Counting.Density.StoppingCubes

namespace Zygmund.HalfOpen.Density

open scoped Classical

/-- If the densities are measurable in the parameter fixing the other
coordinates, each cube's stop membership and the stopping count are measurable.
The second variable of the count is the point in the coordinate being tested. -/
public theorem measurable_stops_and_overlap {Z α : Type*}
    [MeasurableSpace Z] [MeasurableSpace α]
    (A : Finset (Set α)) (density : Z → Set α → ℝ)
    (hA : ∀ S ∈ A, MeasurableSet S)
    (hDensity : ∀ S ∈ A, Measurable fun z => density z S) :
    (∀ S : Set α, MeasurableSet {z | S ∈ stops A (density z)}) ∧
    ∀ P : Set α, Measurable fun p : Z × α => stoppingOverlap A (density p.1) P p.2 := by
  -- Every stopping generation is contained in `A`.
  have hGenSub : ∀ (f : Set α → ℝ) (j : ℕ), generation A f j ⊆ A := by
    intro f j
    induction j with
    | zero => exact Finset.filter_subset _ A
    | succ j _ =>
      exact Finset.biUnion_subset.2 fun _ _ =>
        (Finset.filter_subset _ _).trans (Finset.filter_subset _ A)
  -- The halving/doubling threshold condition is measurable in the parameter `z`.
  have hJump : ∀ S ∈ A, ∀ U ∈ A,
      MeasurableSet {z | density z U < density z S / 2 ∨ 2 * density z S < density z U} := by
    intro S hS U hU
    exact (measurableSet_lt (hDensity U hU) ((hDensity S hS).div_const 2)).union
      (measurableSet_lt ((hDensity S hS).const_mul 2) (hDensity U hU))
  -- Membership in `stoppingChildren` is determined by finitely many threshold conditions.
  have hChild : ∀ S ∈ A, ∀ V ∈ A,
      MeasurableSet {z | V ∈ stoppingChildren A (density z) S} := by
    intro S hS V hV
    have hEq : {z | V ∈ stoppingChildren A (density z) S} =
        {z | V ⊂ S} ∩
        {z | density z V < density z S / 2 ∨ 2 * density z S < density z V} ∩
        ⋂ W ∈ A, ({z | W ⊂ S} ∩
          {z | density z W < density z S / 2 ∨ 2 * density z S < density z W} ∩
          {z | V ⊂ W})ᶜ := by
      ext z
      simp only [stoppingChildren, maximalMembers, Finset.mem_filter, Set.mem_ofPred_eq,
        Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
      constructor
      · rintro ⟨⟨_, hVS, hJumpV⟩, hMax⟩
        refine ⟨⟨hVS, hJumpV⟩, fun W hW h => ?_⟩
        exact hMax ⟨W, ⟨hW, h.1.1, h.1.2⟩, h.2⟩
      · rintro ⟨⟨hVS, hJumpV⟩, hMax⟩
        refine ⟨⟨hV, hVS, hJumpV⟩, ?_⟩
        rintro ⟨W, ⟨hW, hWS, hJumpW⟩, hVW⟩
        exact hMax W hW ⟨⟨hWS, hJumpW⟩, hVW⟩
    rw [hEq]
    exact ((MeasurableSet.const _).inter (hJump S hS V hV)).inter
      (Finset.measurableSet_biInter A fun W hW =>
        (((MeasurableSet.const _).inter (hJump S hS W hW)).inter
          (MeasurableSet.const _)).compl)
  -- Membership in each generation is measurable by induction on the generation index.
  have hGen : ∀ j : ℕ, ∀ V ∈ A,
      MeasurableSet {z | V ∈ generation A (density z) j} := by
    intro j
    induction j with
    | zero =>
      intro V _
      exact MeasurableSet.const (V ∈ maximalMembers A)
    | succ j ih =>
      intro V hV
      have hEq : {z | V ∈ generation A (density z) (j + 1)} =
          ⋃ S ∈ A, ({z | S ∈ generation A (density z) j} ∩
            {z | V ∈ stoppingChildren A (density z) S}) := by
        ext z
        simp only [generation, Finset.mem_biUnion, Set.mem_ofPred_eq,
          Set.mem_iUnion, Set.mem_inter_iff]
        constructor
        · rintro ⟨S, hS, hVS⟩
          exact ⟨S, hGenSub (density z) j hS, hS, hVS⟩
        · rintro ⟨S, _, hS, hVS⟩
          exact ⟨S, hS, hVS⟩
      rw [hEq]
      exact Finset.measurableSet_biUnion A fun S hS =>
        (ih S hS).inter (hChild S hS V hV)
  -- Membership in `stops` is a countable union of generation memberships over `A`.
  have hStops : ∀ S : Set α, MeasurableSet {z | S ∈ stops A (density z)} := by
    intro S
    by_cases hS : S ∈ A
    · have hEq : {z | S ∈ stops A (density z)} =
          ⋃ j : ℕ, {z | S ∈ generation A (density z) j} := by
        ext z
        simp [stops, hS]
      rw [hEq]
      exact MeasurableSet.iUnion fun j => hGen j S hS
    · have hEq : {z | S ∈ stops A (density z)} = ∅ := by
        ext z
        simp [stops, hS]
      rw [hEq]
      exact MeasurableSet.empty
  -- Express `stoppingOverlap` as a finite sum of measurable product indicators over `A`.
  refine ⟨hStops, fun P => ?_⟩
  have hEq : (fun p : Z × α => stoppingOverlap A (density p.1) P p.2) =
      fun p : Z × α =>
        ∑ S ∈ A, Set.indicator ({z | S ∈ stops A (density z) ∧ S ⊂ P} ×ˢ S)
          (fun _ => (1 : ℕ)) p := by
    funext p
    have hFilter : (stops A (density p.1)).filter (fun S => S ⊂ P ∧ p.2 ∈ S) =
        A.filter (fun S => S ∈ stops A (density p.1) ∧ S ⊂ P ∧ p.2 ∈ S) := by
      ext S
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨(Finset.mem_filter.1 h1).1, h1, h2, h3⟩,
        fun ⟨_, h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩
    rw [stoppingOverlap, hFilter, Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [Set.indicator_apply, Set.mem_prod, Set.mem_ofPred_eq, and_assoc]
  rw [hEq]
  refine Finset.measurable_sum A fun S hS => ?_
  have hSet : MeasurableSet ({z | S ∈ stops A (density z) ∧ S ⊂ P} ×ˢ S) :=
    ((hStops S).inter (MeasurableSet.const (S ⊂ P))).prod (hA S hS)
  exact measurable_const.indicator hSet

end Zygmund.HalfOpen.Density
