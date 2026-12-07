module

public import Zygmund.Counting.Density.ForestFacts

namespace Zygmund.HalfOpen.Density

open scoped Classical
public section

variable {α : Type*} {A : Finset (Set α)} {ρ : Set α → ℝ}

/-- A stop is its own least stopping parent. -/
theorem parent_eq_self_of_stop (p : StoppingParentFacts A ρ) {S : Set α}
    (hS : S ∈ stops A ρ) : stoppingParent A ρ S = S := by
  have hA : S ∈ A := (Finset.mem_filter.1 hS).1
  exact Set.Subset.antisymm (p.parent_minimal S hA S hS (fun _ hx => hx)) (p.subset_parent S hA)

/-- A child of the least stopping parent cannot contain the member cube.
Any such child meeting the cube lies strictly inside it. -/
theorem child_of_parent (p : StoppingParentFacts A ρ) (hA : NestedFamily A)
    {P V : Set α} (hP : P ∈ A) (hV : V ∈ stoppingChildren A ρ (stoppingParent A ρ P)) :
    ¬ P ⊆ V ∧ ((P ∩ V).Nonempty → V ⊂ P) := by
  have hv := (Finset.mem_filter.1 (Finset.mem_filter.1 hV).1)
  obtain ⟨j, hj⟩ := (Finset.mem_filter.1 (p.parent_mem P hP)).2
  have hStop : V ∈ stops A ρ := Finset.mem_filter.2
    ⟨hv.1, j + 1, Finset.mem_biUnion.2 ⟨_, hj, hV⟩⟩
  have hno : ¬ P ⊆ V := fun hpv =>
    hv.2.1.not_ge (p.parent_minimal P hP V hStop hpv)
  refine ⟨hno, ?_⟩
  rintro ⟨y, hyP, hyV⟩
  rcases hA P hP V hv.1 with hd | h | h
  · exact (Set.disjoint_left.1 hd hyP hyV).elim
  · exact (hno h).elim
  · exact ssubset_iff_subset_not_subset.2 ⟨h,hno⟩

/-- On a smaller cube the difference of the two stopping counts is the
number of stops between the two cubes, counting the smaller endpoint. -/
theorem stoppingOverlap_add_between (hA : NestedFamily A) {P R : Set α}
    (hR : R ∈ A) (hRP : R ⊆ P) {y : α} (hy : y ∈ R) :
    stoppingOverlap A ρ P y = stoppingOverlap A ρ R y +
      ((stops A ρ).filter fun S => R ⊆ S ∧ S ⊂ P).card := by
  classical
  let B := (stops A ρ).filter fun S => S ⊂ R ∧ y ∈ S
  let C := (stops A ρ).filter fun S => R ⊆ S ∧ S ⊂ P
  have hd : Disjoint B C := by
    refine Finset.disjoint_left.2 (fun S hb hc => ?_)
    exact (Finset.mem_filter.1 hb).2.1.not_ge (Finset.mem_filter.1 hc).2.1
  have he : ((stops A ρ).filter fun S => S ⊂ P ∧ y ∈ S) = B ∪ C := by
    ext S
    simp only [B, C, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hs, hSP, hyS⟩
      by_cases hrs : R ⊆ S
      · exact Or.inr ⟨hs, hrs, hSP⟩
      · have hSR : S ⊆ R := by
          rcases hA S (Finset.mem_filter.1 hs).1 R hR with hd | h | h
          · exact (Set.disjoint_left.1 hd hyS hy).elim
          · exact h
          · exact (hrs h).elim
        exact Or.inl ⟨hs, ssubset_iff_subset_not_subset.2 ⟨hSR, hrs⟩, hyS⟩
    · rintro (⟨hs, hSR, hyS⟩ | ⟨hs, hrs, hSP⟩)
      · exact ⟨hs, lt_of_lt_of_le hSR hRP, hyS⟩
      · exact ⟨hs, hSP, hrs hy⟩
  change ((stops A ρ).filter fun S => S ⊂ P ∧ y ∈ S).card = B.card + C.card
  rw [he, Finset.card_union_of_disjoint hd]

/-- There is no intermediate stop precisely when the two least parents agree. -/
theorem between_count_eq_zero_iff (p : StoppingParentFacts A ρ) (hA : NestedFamily A)
    (hne : ∀ Q ∈ A, Q.Nonempty) {P R : Set α} (hP : P ∈ A) (hR : R ∈ A)
    (hRP : R ⊆ P) :
    ((stops A ρ).filter fun S => R ⊆ S ∧ S ⊂ P).card = 0 ↔
      stoppingParent A ρ R = stoppingParent A ρ P := by
  classical
  let T := stoppingParent A ρ R
  have hT : T ∈ stops A ρ := p.parent_mem R hR
  have hRT : R ⊆ T := p.subset_parent R hR
  have hTP : T ⊆ stoppingParent A ρ P :=
    p.parent_minimal R hR _ (p.parent_mem P hP) (hRP.trans (p.subset_parent P hP))
  rw [Finset.card_eq_zero]
  constructor
  · intro he
    refine Set.Subset.antisymm hTP (p.parent_minimal P hP T hT ?_)
    by_contra hPT
    obtain ⟨y, hy⟩ := hne R hR
    have hsub : T ⊆ P := by
      rcases hA T (Finset.mem_filter.1 hT).1 P hP with hd | h | h
      · exact (Set.disjoint_left.1 hd (hRT hy) (hRP hy)).elim
      · exact h
      · exact (hPT h).elim
    have ht : T ∈ (stops A ρ).filter (fun S => R ⊆ S ∧ S ⊂ P) :=
      Finset.mem_filter.2 ⟨hT, hRT, ssubset_iff_subset_not_subset.2 ⟨hsub, hPT⟩⟩
    simp [he] at ht
  · intro he
    apply Finset.eq_empty_iff_forall_notMem.2
    intro S hS
    obtain ⟨hs, hRS, hSP⟩ := Finset.mem_filter.1 hS
    have hTS := p.parent_minimal R hR S hs hRS
    rw [he] at hTS
    exact hSP.not_ge ((p.subset_parent P hP).trans hTS)

/-- At a common point, comparing stopping counts is equivalent to comparing
the two least stopping parents by inclusion. -/
theorem stoppingOverlap_le_iff (p : StoppingParentFacts A ρ) (hA : NestedFamily A)
    (hne : ∀ Q ∈ A, Q.Nonempty) {P R : Set α} (hP : P ∈ A) (hR : R ∈ A)
    {y : α} (hy : y ∈ P ∩ R) :
    stoppingOverlap A ρ P y ≤ stoppingOverlap A ρ R y ↔
      stoppingParent A ρ P ⊆ stoppingParent A ρ R := by
  rcases hA P hP R hR with hd | hPR | hRP
  · exact (Set.disjoint_left.1 hd hy.1 hy.2).elim
  · have h := stoppingOverlap_add_between (ρ := ρ) hA hP hPR hy.1
    exact ⟨fun _ => p.parent_minimal P hP _ (p.parent_mem R hR)
      (hPR.trans (p.subset_parent R hR)), fun _ => by omega⟩
  · have h := stoppingOverlap_add_between (ρ := ρ) hA hR hRP hy.2
    have hz := between_count_eq_zero_iff p hA hne hP hR hRP
    have hmono := p.parent_minimal R hR _ (p.parent_mem P hP) (hRP.trans (p.subset_parent P hP))
    constructor
    · intro hle
      have he := hz.1 (by omega)
      exact he.ge
    · intro hsub
      have he := hz.2 (Set.Subset.antisymm hmono hsub)
      omega

end
end Zygmund.HalfOpen.Density
