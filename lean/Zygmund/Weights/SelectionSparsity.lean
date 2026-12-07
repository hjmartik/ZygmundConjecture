module

public import Zygmund.Weights.SelectionOrder

/-!
# The ordered Córdoba–Fefferman selection and its sparseness

The construction in the proof of the Córdoba–Fefferman selection. The inclusion-maximal members
`I₁, …, I_N` of a finite family are listed by nonincreasing last side length
`ℓ(I_j^{n+1})`, and considered in this order, starting from the empty family `𝒢`.
When `I_j = I_j' × I_j^{n+1}` is considered, put
`A_j = I_j' ∩ ⋃ {I_i' : i < j, I_i ∈ 𝒢, I_j^{n+1} ⊆ I_i^{n+1}}`
(`coveredPart`), and include `I_j` in `𝒢` precisely when `|A_j| ≤ |I_j'| / 2`.

For a selected `I_j`, the set `E_j = I_j' \ A_j` (`goodPart`) satisfies
`|E_j| ≥ |I_j'| / 2`. If `I_i, I_j` are selected, `i < j`, and their last factors
intersect, then `I_j^{n+1} ⊆ I_i^{n+1}`, so `E_j ∩ I_i' = ∅`. Hence the sets
`E_j × I_j^{n+1} ⊆ I_j` are pairwise disjoint, and at each `t` the sets `E_j` with
`t ∈ I_j^{n+1}` are pairwise disjoint: both `𝒢` and its slices `𝒢_t` are `1/2`-sparse.

The list is processed by `List.foldl`. That `J` comes before `I` in the list `l` is
expressed by the two-element sublist `List.Sublist [J, I] l`.
-/

open MeasureTheory
open scoped ENNReal

namespace Zygmund.Weighted

open Zygmund.RectangleGeometry

/-! ## The construction -/

section Construction

variable {n : ℕ} {d : Fin (n + 1) → ℕ}

@[expose] public section

noncomputable section

/-- The part of `I'` covered by the members `J` of `S` whose last factor contains
`I^{n+1}`: `I' ∩ ⋃ {J' : J ∈ S, I^{n+1} ⊆ J^{n+1}}`. When `S` consists of the earlier
selected rectangles, this is the set `A_j`. -/
def coveredPart (S : Set (Rectangle d)) (I : Rectangle d) :
    Set (Point (fun i : Fin n => d i.castSucc)) :=
  rectangle (initialProjection I) ∩
    ⋃ J ∈ {J | J ∈ S ∧ (I (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)) ⊆ J (Fin.last n)},
      rectangle (initialProjection J)

/-- The set `E_j = I_j' \ A_j`. -/
def goodPart (S : Set (Rectangle d)) (I : Rectangle d) :
    Set (Point (fun i : Fin n => d i.castSucc)) :=
  rectangle (initialProjection I) \ coveredPart S I

open Classical in
/-- One step of the selection: `I` is added to the selected family `S` precisely when the
part of `I'` covered by `S` has at most half the measure of `I'`. -/
def selectionStep (S : Set (Rectangle d)) (I : Rectangle d) : Set (Rectangle d) :=
  if volume (coveredPart S I) ≤ volume (rectangle (initialProjection I)) / 2 then
    insert I S
  else S

/-- The selected family `𝒢`, obtained by considering the members of `l` in order. -/
def greedySelection (l : List (Rectangle d)) : Set (Rectangle d) :=
  l.foldl selectionStep ∅

/-- The selected rectangles listed before `I` in `l`. -/
def earlierSelected (l : List (Rectangle d)) (I : Rectangle d) : Set (Rectangle d) :=
  {J | J ∈ greedySelection l ∧ List.Sublist [J, I] l}

end

end

end Construction

/-! ## Order in a list -/

section ListOrder

variable {α : Type*}

/-- Two distinct members of a list occur in one of the two orders. -/
private theorem sublist_pair_or {l : List α} {a b : α} (ha : a ∈ l) (hb : b ∈ l)
    (hab : a ≠ b) : List.Sublist [a, b] l ∨ List.Sublist [b, a] l := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · exact absurd rfl hab
    · exact Or.inl ((List.singleton_sublist.2 hb').cons_cons _)
    · exact Or.inr ((List.singleton_sublist.2 ha').cons_cons _)
    · exact (ih ha' hb').imp (fun h => h.cons _) (fun h => h.cons _)

/-- If `b ≠ c`, then `a` precedes `b` in `p ++ [c]` exactly when it does in `p`. -/
private theorem sublist_pair_append_singleton_iff {p : List α} {a b c : α} (hbc : b ≠ c) :
    List.Sublist [a, b] (p ++ [c]) ↔ List.Sublist [a, b] p := by
  refine ⟨fun h => ?_, fun h => h.trans (List.sublist_append_left p [c])⟩
  obtain ⟨l₁, l₂, heq, h₁, h₂⟩ := List.sublist_append_iff.1 h
  rcases List.sublist_singleton.1 h₂ with rfl | rfl
  · rw [List.append_nil] at heq
    subst heq
    exact h₁
  · exfalso
    have := congrArg List.getLast? heq
    simp at this
    exact hbc this

/-- Every member of `p` precedes the last entry of `p ++ [c]`. -/
private theorem sublist_pair_append_singleton {p : List α} {a c : α} (ha : a ∈ p) :
    List.Sublist [a, c] (p ++ [c]) :=
  (List.singleton_sublist.2 ha).append (List.Sublist.refl [c])

end ListOrder

/-! ## Which rectangles are selected -/

section Selection

variable {n : ℕ} {d : Fin (n + 1) → ℕ}

public section

theorem subset_selectionStep (S : Set (Rectangle d)) (I : Rectangle d) :
    S ⊆ selectionStep S I := by
  unfold selectionStep
  split_ifs
  · exact Set.subset_insert I S
  · exact subset_rfl

theorem selectionStep_subset (S : Set (Rectangle d)) (I : Rectangle d) :
    selectionStep S I ⊆ insert I S := by
  unfold selectionStep
  split_ifs
  · exact subset_rfl
  · exact Set.subset_insert I S

theorem mem_selectionStep_self_iff {S : Set (Rectangle d)} {I : Rectangle d} (hI : I ∉ S) :
    I ∈ selectionStep S I ↔
      volume (coveredPart S I) ≤ volume (rectangle (initialProjection I)) / 2 := by
  unfold selectionStep
  split_ifs with h
  · simp [h]
  · simp [h, hI]

theorem greedySelection_nil : greedySelection ([] : List (Rectangle d)) = ∅ := rfl

theorem greedySelection_append_singleton (p : List (Rectangle d)) (I : Rectangle d) :
    greedySelection (p ++ [I]) = selectionStep (greedySelection p) I := by
  simp [greedySelection, List.foldl_append]

/-- Only members of `l` are selected. -/
theorem mem_of_mem_greedySelection {l : List (Rectangle d)} {J : Rectangle d}
    (hJ : J ∈ greedySelection l) : J ∈ l := by
  induction l using List.reverseRecOn generalizing J with
  | nil => simp [greedySelection_nil] at hJ
  | append_singleton p c ih =>
    rw [greedySelection_append_singleton] at hJ
    rcases Set.mem_insert_iff.1 (selectionStep_subset _ _ hJ) with rfl | hJ
    · simp
    · exact List.mem_append_left _ (ih hJ)

/-- **The selection rule.** A member `I_j` of a list without repetitions is selected
precisely when `|A_j| ≤ |I_j'| / 2`, where `A_j` is formed from the selected rectangles
listed before `I_j`. -/
theorem mem_greedySelection_iff {l : List (Rectangle d)} (hl : l.Nodup) {I : Rectangle d}
    (hI : I ∈ l) :
    I ∈ greedySelection l ↔
      volume (coveredPart (earlierSelected l I) I) ≤
        volume (rectangle (initialProjection I)) / 2 := by
  induction l using List.reverseRecOn generalizing I with
  | nil => simp at hI
  | append_singleton p c ih =>
    have hp : p.Nodup := hl.sublist (List.sublist_append_left p [c])
    have hcp : c ∉ p := fun h =>
      List.nodup_iff_sublist.1 hl c (sublist_pair_append_singleton h)
    have hcS : c ∉ greedySelection p := fun h => hcp (mem_of_mem_greedySelection h)
    rcases List.mem_append.1 hI with hIp | hIc
    · -- `I` was considered before `c`; the last step changes nothing about `I`.
      have hIc : I ≠ c := fun h => hcp (h ▸ hIp)
      have hmem : ∀ {J}, J ∈ p →
          (J ∈ greedySelection (p ++ [c]) ↔ J ∈ greedySelection p) := by
        intro J hJ
        rw [greedySelection_append_singleton]
        refine ⟨fun h => ?_, fun h => subset_selectionStep _ _ h⟩
        rcases Set.mem_insert_iff.1 (selectionStep_subset _ _ h) with rfl | h
        · exact absurd hJ hcp
        · exact h
      have hE : earlierSelected (p ++ [c]) I = earlierSelected p I := by
        ext J
        simp only [earlierSelected, Set.mem_ofPred_eq, sublist_pair_append_singleton_iff hIc]
        constructor
        · rintro ⟨hJ, hs⟩
          exact ⟨(hmem (hs.subset (List.mem_cons_self ..))).1 hJ, hs⟩
        · rintro ⟨hJ, hs⟩
          exact ⟨(hmem (hs.subset (List.mem_cons_self ..))).2 hJ, hs⟩
      rw [hmem hIp, hE]
      exact ih hp hIp
    · -- `I = c` is the last member; the earlier selected rectangles are `greedySelection p`.
      rw [List.mem_singleton] at hIc
      subst hIc
      have hE : earlierSelected (p ++ [I]) I = greedySelection p := by
        ext J
        simp only [earlierSelected, Set.mem_ofPred_eq, greedySelection_append_singleton]
        constructor
        · rintro ⟨hJ, hs⟩
          rcases Set.mem_insert_iff.1 (selectionStep_subset _ _ hJ) with rfl | hJ
          · exact absurd hs (List.nodup_iff_sublist.1 hl J)
          · exact hJ
        · intro hJ
          exact ⟨subset_selectionStep _ _ hJ,
            sublist_pair_append_singleton (mem_of_mem_greedySelection hJ)⟩
      rw [hE, greedySelection_append_singleton]
      exact mem_selectionStep_self_iff hcS

theorem countable_earlierSelected (l : List (Rectangle d)) (I : Rectangle d) :
    (earlierSelected l I).Countable :=
  (List.finite_toSet l).countable.mono fun _ hJ => mem_of_mem_greedySelection hJ.1

end

end Selection

/-! ## The sets `A_j` and `E_j` -/

section Parts

variable {n : ℕ} {d : Fin (n + 1) → ℕ}

public section

theorem coveredPart_subset (S : Set (Rectangle d)) (I : Rectangle d) :
    coveredPart S I ⊆ rectangle (initialProjection I) :=
  Set.inter_subset_left

theorem goodPart_subset (S : Set (Rectangle d)) (I : Rectangle d) :
    goodPart S I ⊆ rectangle (initialProjection I) :=
  Set.sdiff_subset

/-- If `J ∈ S` and `I^{n+1} ⊆ J^{n+1}`, then `I' ∩ J'` is covered. -/
theorem inter_subset_coveredPart {S : Set (Rectangle d)} {I J : Rectangle d} (hJ : J ∈ S)
    (hIJ : (I (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)) ⊆ J (Fin.last n)) :
    rectangle (initialProjection I) ∩ rectangle (initialProjection J) ⊆ coveredPart S I :=
  fun _ hx => ⟨hx.1, Set.mem_biUnion (x := J) ⟨hJ, hIJ⟩ hx.2⟩

theorem measurableSet_coveredPart {S : Set (Rectangle d)} (hS : S.Countable)
    (I : Rectangle d) : MeasurableSet (coveredPart S I) :=
  (measurableSet_rectangle _).inter
    (MeasurableSet.biUnion (hS.mono fun _ hJ => hJ.1) fun _ _ => measurableSet_rectangle _)

theorem measurableSet_goodPart {S : Set (Rectangle d)} (hS : S.Countable) (I : Rectangle d) :
    MeasurableSet (goodPart S I) :=
  (measurableSet_rectangle _).diff (measurableSet_coveredPart hS I)

/-- For a selected `I_j`, `|E_j| ≥ |I_j'| / 2`. -/
theorem half_mul_volume_le_volume_goodPart {l : List (Rectangle d)} (hl : l.Nodup)
    {I : Rectangle d} (hI : I ∈ greedySelection l) :
    ENNReal.ofReal (1 / 2) * volume (rectangle (initialProjection I)) ≤
      volume (goodPart (earlierSelected l I) I) := by
  have hle := (mem_greedySelection_iff hl (mem_of_mem_greedySelection hI)).1 hI
  have ha : volume (rectangle (initialProjection I)) ≠ ⊤ := volume_rectangle_ne_top _
  have hc : volume (coveredPart (earlierSelected l I) I) ≠ ⊤ :=
    ne_top_of_le_ne_top ha (measure_mono (coveredPart_subset _ _))
  rw [goodPart, measure_sdiff (coveredPart_subset _ _)
    (measurableSet_coveredPart (countable_earlierSelected l I) I).nullMeasurableSet hc,
    one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat,
    ← ENNReal.div_eq_inv_mul]
  refine ENNReal.le_sub_of_add_le_left hc ?_
  calc volume (coveredPart (earlierSelected l I) I) +
        volume (rectangle (initialProjection I)) / 2
      ≤ volume (rectangle (initialProjection I)) / 2 +
          volume (rectangle (initialProjection I)) / 2 := by gcongr
    _ = volume (rectangle (initialProjection I)) := ENNReal.add_halves _

end

end Parts

/-! ## Disjointness of the sets `E_j` -/

section Disjoint

variable {n : ℕ} {d : Fin (n + 1) → ℕ}

public section

/-- In a list sorted by nonincreasing last side, earlier rectangles have last side at
least as large. -/
theorem lastSide_le_of_mem_earlierSelected {l : List (Rectangle d)}
    (hsort : l.Pairwise fun R S => lastSide S ≤ lastSide R) {I J : Rectangle d}
    (hJ : J ∈ earlierSelected l I) : lastSide I ≤ lastSide J := by
  have h := List.Pairwise.sublist hJ.2 hsort
  exact (List.pairwise_pair (R := fun R S => lastSide S ≤ lastSide R)).1 h

/-- If `J` is selected before `I` and their last factors intersect, then
`I^{n+1} ⊆ J^{n+1}`, so `I' ∩ J' ⊆ A_I` and `E_I` misses `J'`. -/
theorem disjoint_goodPart_of_mem_earlierSelected (D : ∀ i, CubeGrid (d i))
    {l : List (Rectangle d)} (hsort : l.Pairwise fun R S => lastSide S ≤ lastSide R)
    (hgrid : ∀ I ∈ l, I ∈ gridRectangles D) {I J : Rectangle d} (hI : I ∈ l)
    (hJ : J ∈ earlierSelected l I)
    (hmeet : ((I (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)) ∩ J (Fin.last n)).Nonempty) :
    Disjoint (goodPart (earlierSelected l I) I) (rectangle (initialProjection J)) := by
  have hsub : (I (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)) ⊆ J (Fin.last n) :=
    lastFactor_subset_of_lastSide_le D (hgrid J (mem_of_mem_greedySelection hJ.1))
      (hgrid I hI) (lastSide_le_of_mem_earlierSelected hsort hJ)
      (Set.inter_comm _ _ ▸ hmeet)
  rw [Set.disjoint_left]
  intro x hx hxJ
  exact hx.2 (inter_subset_coveredPart hJ hsub ⟨hx.1, hxJ⟩)

/-- For distinct selected `I, J` whose last factors intersect, `E_I ∩ E_J = ∅`. -/
theorem disjoint_goodPart (D : ∀ i, CubeGrid (d i)) {l : List (Rectangle d)}
    (hsort : l.Pairwise fun R S => lastSide S ≤ lastSide R)
    (hgrid : ∀ I ∈ l, I ∈ gridRectangles D) {I J : Rectangle d}
    (hI : I ∈ greedySelection l) (hJ : J ∈ greedySelection l) (hIJ : I ≠ J)
    (hmeet : ((I (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)) ∩ J (Fin.last n)).Nonempty) :
    Disjoint (goodPart (earlierSelected l I) I) (goodPart (earlierSelected l J) J) := by
  have hIl := mem_of_mem_greedySelection hI
  have hJl := mem_of_mem_greedySelection hJ
  rcases sublist_pair_or hIl hJl hIJ with h | h
  · -- `I` is listed before `J`.
    exact (disjoint_goodPart_of_mem_earlierSelected D hsort hgrid hJl ⟨hI, h⟩
      (Set.inter_comm _ _ ▸ hmeet)).symm.mono_left (goodPart_subset _ _)
  · -- `J` is listed before `I`.
    exact (disjoint_goodPart_of_mem_earlierSelected D hsort hgrid hIl ⟨hJ, h⟩
      hmeet).mono_right (goodPart_subset _ _)

end

end Disjoint

/-! ## Sparseness of the selected family and of its slices -/

section Sparse

variable {n : ℕ} {d : Fin (n + 1) → ℕ}

public section

/-- **The selected family is `1/2`-sparse**, with the pairwise disjoint sets
`E_j × I_j^{n+1} ⊆ I_j` of measure at least `|I_j| / 2`. -/
theorem sparse_greedySelection (D : ∀ i, CubeGrid (d i)) {l : List (Rectangle d)}
    (hl : l.Nodup) (hsort : l.Pairwise fun R S => lastSide S ≤ lastSide R)
    (hgrid : ∀ I ∈ l, I ∈ gridRectangles D) : Sparse (1 / 2) (greedySelection l) := by
  refine ⟨fun I => appendLastEquiv '' (goodPart (earlierSelected l I) I ×ˢ
    (I (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ))), fun I hI => ⟨?_, ?_, ?_⟩, ?_⟩
  · exact (appendLastEquiv.measurableSet_image.2
      ((measurableSet_goodPart (countable_earlierSelected l I) I).prod
        (measurableSet_box _))).nullMeasurableSet
  · rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    rw [appendLastEquiv_apply, appendLastPoint_mem_rectangle_iff]
    exact ⟨hx.1, ht⟩
  · rw [volume_appendLastEquiv_image_prod, volume_rectangle_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (half_mul_volume_le_volume_goodPart hl hI) (by positivity)
  · intro I hI J hJ hIJ
    refine (Set.disjoint_image_iff appendLastEquiv.injective).2 (Set.disjoint_prod.2 ?_)
    by_cases hmeet : ((I (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)) ∩
        J (Fin.last n)).Nonempty
    · exact Or.inl (disjoint_goodPart D hsort hgrid hI hJ hIJ hmeet)
    · exact Or.inr (Set.disjoint_iff_inter_eq_empty.2 (Set.not_nonempty_iff_eq_empty.1 hmeet))

/-- **Every slice of the selected family is `1/2`-sparse.** A projected rectangle
`P ∈ 𝒢_t` is `I_j'` for a selected `I_j` with `t ∈ I_j^{n+1}`; it receives the set `E_j`.
Selected rectangles whose last factors contain `t` have pairwise disjoint sets `E_j`. -/
theorem sparse_sliceFamily_greedySelection (D : ∀ i, CubeGrid (d i))
    {l : List (Rectangle d)} (hl : l.Nodup)
    (hsort : l.Pairwise fun R S => lastSide S ≤ lastSide R)
    (hgrid : ∀ I ∈ l, I ∈ gridRectangles D) (t : Fin (d (Fin.last n)) → ℝ) :
    Sparse (1 / 2) (sliceFamily (greedySelection l) t) := by
  classical
  refine ⟨fun P => if h : ∃ I, (I ∈ greedySelection l ∧ t ∈ I (Fin.last n)) ∧
      initialProjection I = P then goodPart (earlierSelected l h.choose) h.choose else ∅,
    fun P hP => ?_, fun P hP Q hQ hPQ => ?_⟩
  · have h : ∃ I, (I ∈ greedySelection l ∧ t ∈ I (Fin.last n)) ∧
        initialProjection I = P := hP
    dsimp only
    rw [dite_eq_left h]
    have hs := h.choose_spec
    generalize h.choose = I at hs ⊢
    obtain ⟨⟨hIG, -⟩, rfl⟩ := hs
    exact ⟨(measurableSet_goodPart (countable_earlierSelected l I) I).nullMeasurableSet,
      goodPart_subset _ _, half_mul_volume_le_volume_goodPart hl hIG⟩
  · have hP' : ∃ I, (I ∈ greedySelection l ∧ t ∈ I (Fin.last n)) ∧
        initialProjection I = P := hP
    have hQ' : ∃ I, (I ∈ greedySelection l ∧ t ∈ I (Fin.last n)) ∧
        initialProjection I = Q := hQ
    dsimp only
    rw [dite_eq_left hP', dite_eq_left hQ']
    have hsP := hP'.choose_spec
    have hsQ := hQ'.choose_spec
    generalize hP'.choose = I at hsP ⊢
    generalize hQ'.choose = J at hsQ ⊢
    obtain ⟨⟨hIG, htI⟩, hIP⟩ := hsP
    obtain ⟨⟨hJG, htJ⟩, hJQ⟩ := hsQ
    refine disjoint_goodPart D hsort hgrid hIG hJG ?_ ⟨t, htI, htJ⟩
    rintro rfl
    exact hPQ (hIP.symm.trans hJQ)

end

end Sparse

end Zygmund.Weighted
