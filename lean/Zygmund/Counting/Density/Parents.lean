module

public import Zygmund.Counting.Density.ForestFacts

namespace Zygmund.HalfOpen.Density

/-- The maximal violating members of a finite nested family produce disjoint
generations and a least stopping parent with the two density comparisons. -/
public theorem stoppingParentFacts {α : Type*} (A : Finset (Set α))
    (density : Set α → ℝ) (hA : NestedFamily A) (hne : ∀ P ∈ A, P.Nonempty)
    (hρ : ∀ P ∈ A, 0 ≤ density P) : StoppingParentFacts A density := by
  classical
  -- Every member of a finite family is contained in a maximal member of that family.
  have hexists_max : ∀ (B : Finset (Set α)) {P : Set α}, P ∈ B →
      ∃ M ∈ maximalMembers B, P ⊆ M := by
    intro B P hP
    let F := B.filter fun R => P ⊆ R
    have hPF : P ∈ F := Finset.mem_filter.2 ⟨hP, Set.Subset.rfl⟩
    obtain ⟨M, hMF, hMmax⟩ :=
      Finset.exists_max_image F (fun R => (B.filter fun Q => Q ⊆ R).card) ⟨P, hPF⟩
    obtain ⟨hMB, hPM⟩ := Finset.mem_filter.1 hMF
    refine ⟨M, Finset.mem_filter.2 ⟨hMB, ?_⟩, hPM⟩
    rintro ⟨R, hRB, hMR⟩
    have hRF : R ∈ F := Finset.mem_filter.2 ⟨hRB, hPM.trans hMR.subset⟩
    have hle : (B.filter fun Q => Q ⊆ R).card ≤ (B.filter fun Q => Q ⊆ M).card :=
      hMmax R hRF
    have hsub : B.filter (fun Q => Q ⊆ M) ⊆ B.filter (fun Q => Q ⊆ R) := by
      intro Q hQ
      obtain ⟨hQB, hQM⟩ := Finset.mem_filter.1 hQ
      exact Finset.mem_filter.2 ⟨hQB, hQM.trans hMR.subset⟩
    have hssub : B.filter (fun Q => Q ⊆ M) ⊂ B.filter (fun Q => Q ⊆ R) := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun heq => ?_⟩
      have hRmem : R ∈ B.filter (fun Q => Q ⊆ R) := Finset.mem_filter.2 ⟨hRB, Set.Subset.rfl⟩
      rw [← heq] at hRmem
      exact hMR.not_ge (Finset.mem_filter.1 hRmem).2
    have hlt := Finset.card_lt_card hssub
    omega
  -- Maximal members of any subfamily of the nested family `A` are pairwise disjoint.
  have hmax_disj : ∀ {B : Finset (Set α)}, B ⊆ A →
      (↑(maximalMembers B) : Set (Set α)).Pairwise Disjoint := by
    intro B hBA V hV W hW hVW
    have hVm : V ∈ B ∧ ¬ ∃ R ∈ B, V ⊂ R := Finset.mem_filter.1 (Finset.mem_coe.1 hV)
    have hWm : W ∈ B ∧ ¬ ∃ R ∈ B, W ⊂ R := Finset.mem_filter.1 (Finset.mem_coe.1 hW)
    rcases hA V (hBA hVm.1) W (hBA hWm.1) with hd | hsub | hsub
    · exact hd
    · exact absurd ⟨W, hWm.1, ssubset_iff_subset_ne.2 ⟨hsub, hVW⟩⟩ hVm.2
    · exact absurd ⟨V, hVm.1, ssubset_iff_subset_ne.2 ⟨hsub, hVW.symm⟩⟩ hWm.2
  -- Unpack membership in `stoppingChildren`.
  have hchild_mem : ∀ {S V : Set α}, V ∈ stoppingChildren A density S →
      V ∈ A ∧ V ⊂ S ∧ (density V < density S / 2 ∨ 2 * density S < density V) := by
    intro S V hV
    exact Finset.mem_filter.1 (Finset.mem_filter.1 hV).1
  -- Each generation is a subfamily of `A`.
  have hgen_sub : ∀ j, generation A density j ⊆ A := by
    intro j
    induction j with
    | zero => exact Finset.filter_subset _ A
    | succ j _ =>
      intro V hV
      obtain ⟨S, _, hVS⟩ := Finset.mem_biUnion.1 hV
      exact (hchild_mem hVS).1
  -- Each generation is pairwise disjoint by induction on the generation index.
  have hgen_disj : ∀ j, (↑(generation A density j) : Set (Set α)).Pairwise Disjoint := by
    intro j
    induction j with
    | zero => exact hmax_disj (Finset.Subset.refl A)
    | succ j ih =>
      intro V hV W hW hVW
      obtain ⟨S, hS, hVS⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hV)
      obtain ⟨T, hT, hWT⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hW)
      by_cases hST : S = T
      · subst hST
        exact hmax_disj (Finset.filter_subset _ A)
          (Finset.mem_coe.2 hVS) (Finset.mem_coe.2 hWT) hVW
      · exact (ih (Finset.mem_coe.2 hS) (Finset.mem_coe.2 hT) hST).mono
          (hchild_mem hVS).2.1.subset (hchild_mem hWT).2.1.subset
  -- Every cube in any generation belongs to `stops A density`.
  have hgen_mem_stops : ∀ {j : ℕ} {S : Set α},
      S ∈ generation A density j → S ∈ stops A density :=
    fun {j S} hS => Finset.mem_filter.2 ⟨hgen_sub j hS, j, hS⟩
  -- Every `P ∈ A` lies in a generation-zero stop, hence has an inclusion-minimal containing stop.
  have hparents_ne : ∀ P ∈ A, (stoppingParents A density P).Nonempty := by
    intro P hP
    obtain ⟨S₀, hS₀max, hPS₀⟩ := hexists_max A hP
    have hS₀stop : S₀ ∈ stops A density := hgen_mem_stops (j := 0) hS₀max
    let C := (stops A density).filter fun S => P ⊆ S
    have hS₀C : S₀ ∈ C := Finset.mem_filter.2 ⟨hS₀stop, hPS₀⟩
    obtain ⟨S, hSC, hSmin⟩ :=
      Finset.exists_min_image C (fun T => ((stops A density).filter fun Q => Q ⊆ T).card)
        ⟨S₀, hS₀C⟩
    obtain ⟨hSstop, hPS⟩ := Finset.mem_filter.1 hSC
    refine ⟨S, Finset.mem_filter.2 ⟨hSstop, hPS, ?_⟩⟩
    rintro ⟨V, hVstop, hPV, hVS⟩
    have hVC : V ∈ C := Finset.mem_filter.2 ⟨hVstop, hPV⟩
    have hle : ((stops A density).filter fun Q => Q ⊆ S).card ≤
        ((stops A density).filter fun Q => Q ⊆ V).card := hSmin V hVC
    have hsub : (stops A density).filter (fun Q => Q ⊆ V) ⊆
        (stops A density).filter (fun Q => Q ⊆ S) := by
      intro Q hQ
      obtain ⟨hQstop, hQV⟩ := Finset.mem_filter.1 hQ
      exact Finset.mem_filter.2 ⟨hQstop, hQV.trans hVS.subset⟩
    have hssub : (stops A density).filter (fun Q => Q ⊆ V) ⊂
        (stops A density).filter (fun Q => Q ⊆ S) := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun heq => ?_⟩
      have hSmem : S ∈ (stops A density).filter (fun Q => Q ⊆ S) :=
        Finset.mem_filter.2 ⟨hSstop, Set.Subset.rfl⟩
      rw [← heq] at hSmem
      exact hVS.not_ge (Finset.mem_filter.1 hSmem).2
    have hlt := Finset.card_lt_card hssub
    omega
  have hparent_spec : ∀ P ∈ A, stoppingParent A density P ∈ stoppingParents A density P := by
    intro P hP
    simp only [stoppingParent, dite_eq_left (hparents_ne P hP)]
    exact (hparents_ne P hP).choose_spec
  have hparent_mem : ∀ P ∈ A, stoppingParent A density P ∈ stops A density :=
    fun P hP => (Finset.mem_filter.1 (hparent_spec P hP)).1
  have hsubset_parent : ∀ P ∈ A, P ⊆ stoppingParent A density P :=
    fun P hP => (Finset.mem_filter.1 (hparent_spec P hP)).2.1
  -- Any stop containing `P` must contain `stoppingParent A density P` by nesting and minimality.
  have hparent_minimal : ∀ P ∈ A, ∀ S ∈ stops A density,
      P ⊆ S → stoppingParent A density P ⊆ S := by
    intro P hP S hS hPS
    set T := stoppingParent A density P
    have hTspec := Finset.mem_filter.1 (hparent_spec P hP)
    have hTA : T ∈ A := (Finset.mem_filter.1 hTspec.1).1
    have hSA : S ∈ A := (Finset.mem_filter.1 hS).1
    rcases hA T hTA S hSA with hd | hTS | hST
    · obtain ⟨y, hyP⟩ := hne P hP
      exact (Set.disjoint_left.1 hd (hTspec.2.1 hyP) (hPS hyP)).elim
    · exact hTS
    · by_contra hnot
      exact hTspec.2.2 ⟨S, hS, hPS, ssubset_iff_subset_not_subset.2 ⟨hST, hnot⟩⟩
  -- A density violation on `P ⊂ π_S P` would place `P` inside a stopping child of `π_S P`.
  have hdensity_comp : ∀ P ∈ A,
      density (stoppingParent A density P) / 2 ≤ density P ∧
        density P ≤ 2 * density (stoppingParent A density P) := by
    intro P hP
    set S := stoppingParent A density P
    obtain ⟨hSA, j, hSj⟩ := Finset.mem_filter.1 (hparent_mem P hP)
    have hPS : P ⊆ S := hsubset_parent P hP
    by_cases hEq : P = S
    · rw [hEq]
      have hS0 : 0 ≤ density S := hρ S hSA
      constructor <;> linarith
    · have hPS_lt : P ⊂ S := ssubset_iff_subset_ne.2 ⟨hPS, hEq⟩
      by_contra hnot
      have hviol : density P < density S / 2 ∨ 2 * density S < density P := by
        by_cases h1 : density P < density S / 2
        · exact Or.inl h1
        · right
          by_contra h2
          exact hnot ⟨by linarith, by linarith⟩
      let B := A.filter fun V =>
        V ⊂ S ∧ (density V < density S / 2 ∨ 2 * density S < density V)
      have hPB : P ∈ B := Finset.mem_filter.2 ⟨hP, hPS_lt, hviol⟩
      obtain ⟨V, hVchild, hPV⟩ := hexists_max B hPB
      have hVgen : V ∈ generation A density (j + 1) :=
        Finset.mem_biUnion.2 ⟨S, hSj, hVchild⟩
      have hVstop : V ∈ stops A density := hgen_mem_stops hVgen
      have hSV : S ⊆ V := hparent_minimal P hP V hVstop hPV
      exact (hchild_mem hVchild).2.1.not_ge hSV
  -- Combining the two density bounds gives the factor-of-four comparison.
  have hdensity_four : ∀ P ∈ A, ∀ R ∈ A,
      stoppingParent A density P = stoppingParent A density R → density R ≤ 4 * density P := by
    intro P hP R hR hEq
    have hPcomp := hdensity_comp P hP
    have hRcomp := hdensity_comp R hR
    rw [hEq] at hPcomp
    linarith
  exact
    { generation_subset := hgen_sub
      generation_pairwise_disjoint := hgen_disj
      parent_mem := hparent_mem
      subset_parent := hsubset_parent
      parent_minimal := hparent_minimal
      density_comparison := hdensity_comp
      density_le_four_of_parent_eq := hdensity_four }

end Zygmund.HalfOpen.Density
