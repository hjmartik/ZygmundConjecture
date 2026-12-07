module

public import Zygmund.Counting.Density.ForestFacts

namespace Zygmund.HalfOpen.Density

/-- Identify the nth stop through a point inside a member cube from the
generation of its least stopping parent. -/
public theorem stoppingLevelFacts {α : Type*} (A : Finset (Set α))
    (density : Set α → ℝ) (hA : NestedFamily A) (hne : ∀ P ∈ A, P.Nonempty)
    (parents : StoppingParentFacts A density) : StoppingLevelFacts A density := by
  classical
  -- Basic membership and strict inclusion for a stopping child.
  have hchild_mem : ∀ {S V : Set α}, V ∈ stoppingChildren A density S → V ∈ A ∧ V ⊂ S := by
    intro S V hV
    have hV' := Finset.mem_filter.1 (Finset.mem_filter.1 hV).1
    exact ⟨hV'.1, hV'.2.1⟩
  -- No stopping child of the least stopping parent contains `P`; by nesting, any such child
  -- meeting `P` lies strictly inside `P`.
  have hchild_of_parent : ∀ {P V : Set α}, P ∈ A →
      V ∈ stoppingChildren A density (stoppingParent A density P) →
      (P ∩ V).Nonempty → V ⊂ P := by
    intro P V hP hV ⟨y, hyP, hyV⟩
    have hv := hchild_mem hV
    obtain ⟨j, hj⟩ := (Finset.mem_filter.1 (parents.parent_mem P hP)).2
    have hStop : V ∈ stops A density :=
      Finset.mem_filter.2 ⟨hv.1, j + 1, Finset.mem_biUnion.2 ⟨_, hj, hV⟩⟩
    have hno : ¬ P ⊆ V := fun hpv =>
      hv.2.not_ge (parents.parent_minimal P hP V hStop hpv)
    rcases hA P hP V hv.1 with hd | h | h
    · exact (Set.disjoint_left.1 hd hyP hyV).elim
    · exact (hno h).elim
    · exact ssubset_iff_subset_not_subset.2 ⟨h, hno⟩
  -- Every cube in generation `m + r` is contained in a cube of generation `m`.
  have hexists_anc : ∀ (m r : ℕ) {V : Set α}, V ∈ generation A density (m + r) →
      ∃ U ∈ generation A density m, V ⊆ U := by
    intro m r
    induction r with
    | zero =>
      intro V hV
      exact ⟨V, hV, subset_rfl⟩
    | succ r ih =>
      intro V hV
      rw [show m + (r + 1) = (m + r) + 1 by omega] at hV
      obtain ⟨W, hW, hVW⟩ := Finset.mem_biUnion.1 hV
      obtain ⟨U, hU, hWU⟩ := ih hW
      exact ⟨U, hU, le_trans (le_of_lt (hchild_mem hVW).2) hWU⟩
  -- Every cube in a strictly later generation `k > m` lies inside a stopping child of some cube
  -- in generation `m`.
  have hexists_anc_child : ∀ {m k : ℕ} {V : Set α}, m < k → V ∈ generation A density k →
      ∃ U ∈ generation A density m, ∃ W ∈ stoppingChildren A density U, V ⊆ W := by
    intro m k V hmk hV
    have hk : k = (m + 1) + (k - (m + 1)) := by omega
    rw [hk] at hV
    obtain ⟨W, hW, hVW⟩ := hexists_anc (m + 1) (k - (m + 1)) hV
    obtain ⟨U, hU, hWU⟩ := Finset.mem_biUnion.1 hW
    exact ⟨U, hU, W, hWU, hVW⟩
  -- If two stops from distinct generations intersect, the one from the later generation is
  -- strictly contained in its predecessor.
  have hgen_ssubset_of_lt : ∀ {k l : ℕ} {S₁ S₂ : Set α},
      S₁ ∈ generation A density k → S₂ ∈ generation A density l →
      k < l → (S₁ ∩ S₂).Nonempty → S₂ ⊂ S₁ := by
    intro k l S₁ S₂ hS₁ hS₂ hkl ⟨y, hy₁, hy₂⟩
    obtain ⟨U, hU, W, hWU, hS₂W⟩ := hexists_anc_child hkl hS₂
    have hS₂U : S₂ ⊂ U := lt_of_le_of_lt hS₂W (hchild_mem hWU).2
    have hUS₁ : U = S₁ := by
      by_contra hneUS₁
      exact Set.disjoint_left.1
        (parents.generation_pairwise_disjoint k (Finset.mem_coe.2 hU)
          (Finset.mem_coe.2 hS₁) hneUS₁) (le_of_lt hS₂U hy₂) hy₁
    rwa [hUS₁] at hS₂U
  -- Each stopping cube belongs to a unique generation.
  have hgen_unique : ∀ {k l : ℕ} {S : Set α},
      S ∈ generation A density k → S ∈ generation A density l → k = l := by
    intro k l S hk hl
    obtain ⟨y, hy⟩ := hne S (parents.generation_subset k hk)
    by_contra hnekl
    rcases lt_or_gt_of_ne hnekl with hlt | hgt
    · exact lt_irrefl S (hgen_ssubset_of_lt hk hl hlt ⟨y, hy, hy⟩)
    · exact lt_irrefl S (hgen_ssubset_of_lt hl hk hgt ⟨y, hy, hy⟩)
  -- Any stop strictly inside `P` comes from a strictly later generation than `stoppingParent P`.
  have hgen_gt : ∀ {P V : Set α} {j k : ℕ}, P ∈ A →
      stoppingParent A density P ∈ generation A density j →
      V ∈ generation A density k → V ⊂ P → j < k := by
    intro P V j k hP hPj hVk hVP
    obtain ⟨y, hyV⟩ := hne V (parents.generation_subset k hVk)
    have hyP : y ∈ P := le_of_lt hVP hyV
    have hyPar : y ∈ stoppingParent A density P := parents.subset_parent P hP hyP
    by_contra hle
    have hkj : k ≤ j := Nat.le_of_not_lt hle
    rcases eq_or_lt_of_le hkj with rfl | hlt
    · have hVeq : V = stoppingParent A density P := by
        by_contra hneV
        exact Set.disjoint_left.1
          (parents.generation_pairwise_disjoint k (Finset.mem_coe.2 hVk)
            (Finset.mem_coe.2 hPj) hneV) hyV hyPar
      exact hVP.not_ge (hVeq ▸ parents.subset_parent P hP)
    · have hParV : stoppingParent A density P ⊂ V :=
        hgen_ssubset_of_lt hVk hPj hlt ⟨y, hyV, hyPar⟩
      exact hVP.not_ge ((parents.subset_parent P hP).trans (le_of_lt hParV))
  -- Conversely, any stop from a generation strictly after `stoppingParent P` that meets `P`
  -- lies strictly inside `P`.
  have hssubset_of_inter : ∀ {P V : Set α} {j m : ℕ}, P ∈ A →
      stoppingParent A density P ∈ generation A density j →
      j < m → V ∈ generation A density m → (V ∩ P).Nonempty → V ⊂ P := by
    intro P V j m hP hPj hjm hVm ⟨y, hyV, hyP⟩
    obtain ⟨U, hU, W, hWU, hVW⟩ := hexists_anc_child hjm hVm
    have hyW : y ∈ W := hVW hyV
    have hyU : y ∈ U := le_of_lt (hchild_mem hWU).2 hyW
    have hyPar : y ∈ stoppingParent A density P := parents.subset_parent P hP hyP
    have hUeq : U = stoppingParent A density P := by
      by_contra hneU
      exact Set.disjoint_left.1
        (parents.generation_pairwise_disjoint j (Finset.mem_coe.2 hU)
          (Finset.mem_coe.2 hPj) hneU) hyU hyPar
    rw [hUeq] at hWU
    have hWP : W ⊂ P := hchild_of_parent hP hWU ⟨y, hyP, hyW⟩
    exact lt_of_le_of_lt hVW hWP
  constructor
  · -- Level-set identity: `{y ∈ P | n ≤ stoppingOverlap P y} = ⋃ V ∈ generationInside (j + n) P, V`.
    intro P hP j hPj n hn
    ext y
    simp only [Set.mem_sep_iff, Set.mem_iUnion, exists_prop, generationInside, Finset.mem_filter]
    let T : Finset (Set α) := (stops A density).filter fun S => S ⊂ P ∧ y ∈ S
    change (y ∈ P ∧ n ≤ T.card) ↔ ∃ V, (V ∈ generation A density (j + n) ∧ V ⊂ P) ∧ y ∈ V
    constructor
    · -- At least `n` stops through `y` strictly inside `P` lie in distinct generations strictly
      -- above `j`, so their maximal generation is at least `j + n`; taking its ancestor in
      -- generation `j + n` gives the required cube strictly inside `P`.
      rintro ⟨hyP, hnT⟩
      let gen : Set α → ℕ := fun S =>
        if h : ∃ k, S ∈ generation A density k then h.choose else 0
      have hgen_mem : ∀ S ∈ T, S ∈ generation A density (gen S) := by
        intro S hS
        have hStop : S ∈ stops A density := (Finset.mem_filter.1 hS).1
        have hexk : ∃ k, S ∈ generation A density k := (Finset.mem_filter.1 hStop).2
        simp only [gen, hexk, ↓reduceDIte]
        exact hexk.choose_spec
      have hgen_gt_T : ∀ S ∈ T, j < gen S := by
        intro S hS
        exact hgen_gt hP hPj (hgen_mem S hS) (Finset.mem_filter.1 hS).2.1
      have hTne : T.Nonempty := Finset.card_pos.1 (by omega)
      let G : Finset ℕ := T.image gen
      have hGne : G.Nonempty := hTne.image gen
      set M : ℕ := G.max' hGne with hM_def
      let g : Set α → ℕ := fun S => gen S - (j + 1)
      have hg_sub : T.image g ⊆ Finset.range (M - j) := by
        intro a ha
        obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 ha
        have hlt : j < gen S := hgen_gt_T S hS
        have hle : gen S ≤ M := Finset.le_max' G (gen S) (Finset.mem_image_of_mem gen hS)
        exact Finset.mem_range.2 (by dsimp only [g]; omega)
      have hg_inj : Set.InjOn g T := by
        intro S₁ hS₁ S₂ hS₂ heq
        have hS₁' : S₁ ∈ T := Finset.mem_coe.1 hS₁
        have hS₂' : S₂ ∈ T := Finset.mem_coe.1 hS₂
        have hlt₁ : j < gen S₁ := hgen_gt_T S₁ hS₁'
        have hlt₂ : j < gen S₂ := hgen_gt_T S₂ hS₂'
        have hgeq : gen S₁ = gen S₂ := by
          dsimp only [g] at heq
          omega
        have h₁ : S₁ ∈ generation A density (gen S₁) := hgen_mem S₁ hS₁'
        have h₂ : S₂ ∈ generation A density (gen S₁) := hgeq.symm ▸ hgen_mem S₂ hS₂'
        by_contra hneS
        exact Set.disjoint_left.1
          (parents.generation_pairwise_disjoint (gen S₁) (Finset.mem_coe.2 h₁)
            (Finset.mem_coe.2 h₂) hneS)
          (Finset.mem_filter.1 hS₁').2.2 (Finset.mem_filter.1 hS₂').2.2
      have hcard : n ≤ M - j := by
        calc n ≤ T.card := hnT
          _ = (T.image g).card := (Finset.card_image_of_injOn hg_inj).symm
          _ ≤ (Finset.range (M - j)).card := Finset.card_le_card hg_sub
          _ = M - j := Finset.card_range (M - j)
      obtain ⟨Smax, hSmaxT, hSmaxM⟩ := Finset.mem_image.1 (hM_def ▸ Finset.max'_mem G hGne)
      have hSmax_gen : Smax ∈ generation A density M := hSmaxM ▸ hgen_mem Smax hSmaxT
      have hMsum : M = (j + n) + (M - (j + n)) := by omega
      obtain ⟨V, hVgen, hSmaxV⟩ := hexists_anc (j + n) (M - (j + n)) (hMsum ▸ hSmax_gen)
      have hyV : y ∈ V := hSmaxV (Finset.mem_filter.1 hSmaxT).2.2
      have hVP : V ⊂ P := hssubset_of_inter hP hPj (by omega) hVgen ⟨y, hyV, hyP⟩
      exact ⟨V, ⟨hVgen, hVP⟩, hyV⟩
    · -- Conversely, a cube `V ∈ generation (j + n)` strictly inside `P` containing `y` has
      -- distinct ancestors in generations `j + 1, ..., j + n`, all strictly inside `P`.
      rintro ⟨V, ⟨hVgen, hVP⟩, hyV⟩
      have hyP : y ∈ P := le_of_lt hVP hyV
      refine ⟨hyP, ?_⟩
      have hex : ∀ r ∈ Finset.range n, ∃ U ∈ generation A density (j + r + 1), V ⊆ U := by
        intro r hr
        have hrn : r < n := Finset.mem_range.1 hr
        have hsum : j + n = (j + r + 1) + (n - 1 - r) := by omega
        exact hexists_anc (j + r + 1) (n - 1 - r) (hsum ▸ hVgen)
      let f : ℕ → Set α := fun r =>
        if h : r ∈ Finset.range n then (hex r h).choose else ∅
      have hsub : (Finset.range n).image f ⊆ T := by
        intro U hU
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hU
        have hUgen : f r ∈ generation A density (j + r + 1) := by
          simp only [f, hr, ↓reduceDIte]
          exact (hex r hr).choose_spec.1
        have hVU : V ⊆ f r := by
          simp only [f, hr, ↓reduceDIte]
          exact (hex r hr).choose_spec.2
        have hUstop : f r ∈ stops A density :=
          Finset.mem_filter.2 ⟨parents.generation_subset _ hUgen, j + r + 1, hUgen⟩
        have hyU : y ∈ f r := hVU hyV
        have hUP : f r ⊂ P := hssubset_of_inter hP hPj (by omega) hUgen ⟨y, hyU, hyP⟩
        exact Finset.mem_filter.2 ⟨hUstop, hUP, hyU⟩
      have hinj : Set.InjOn f (Finset.range n) := by
        intro r₁ hr₁ r₂ hr₂ heq
        have hr₁' : r₁ ∈ Finset.range n := Finset.mem_coe.1 hr₁
        have hr₂' : r₂ ∈ Finset.range n := Finset.mem_coe.1 hr₂
        have h₁ : f r₁ ∈ generation A density (j + r₁ + 1) := by
          simp only [f, hr₁', ↓reduceDIte]
          exact (hex r₁ hr₁').choose_spec.1
        have h₂ : f r₂ ∈ generation A density (j + r₂ + 1) := by
          simp only [f, hr₂', ↓reduceDIte]
          exact (hex r₂ hr₂').choose_spec.1
        rw [heq] at h₁
        have hgen_eq := hgen_unique h₁ h₂
        omega
      calc n = (Finset.range n).card := (Finset.card_range n).symm
        _ = ((Finset.range n).image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ T.card := Finset.card_le_card hsub
  · -- Recursion for generations strictly inside `P`.
    intro P hP j hPj n hn
    ext W
    simp only [generationInside, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hWgen, hWP⟩
      obtain ⟨S, hSgen, hWS⟩ := Finset.mem_biUnion.1 hWgen
      obtain ⟨y, hyW⟩ := hne W (parents.generation_subset (j + n + 1) hWgen)
      have hSP : S ⊂ P := hssubset_of_inter hP hPj (by omega) hSgen
        ⟨y, le_of_lt (hchild_mem hWS).2 hyW, le_of_lt hWP hyW⟩
      exact ⟨S, ⟨hSgen, hSP⟩, hWS⟩
    · rintro ⟨S, ⟨hSgen, hSP⟩, hWS⟩
      exact ⟨Finset.mem_biUnion.2 ⟨S, hSgen, hWS⟩, lt_trans (hchild_mem hWS).2 hSP⟩

end Zygmund.HalfOpen.Density
