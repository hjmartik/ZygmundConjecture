module

public import Zygmund.Weights.SliceSelection

/-!
# Inclusion-maximal members and the order of the Córdoba–Fefferman selection

Two preparatory steps of the ordered selection (the Córdoba–Fefferman selection):

* For a finite family `F`, its inclusion-maximal members `F̃` form an incomparable
  subfamily with the same shadow, and with the same slice shadows `sh(F̃_t) = sh(F_t)`.
* The members of `F̃` are listed by nonincreasing side length `ℓ(I^{n+1})` of the last factor.
  For grid rectangles, if `ℓ(J^{n+1}) ≤ ℓ(I^{n+1})` and the last factors intersect, then
  `J^{n+1} ⊆ I^{n+1}`.
-/

open MeasureTheory
open scoped ENNReal

namespace Zygmund.Weighted

open Zygmund.RectangleGeometry

/-! ## Inclusion-maximal members -/

section Maximal

variable {m : ℕ} {d : Fin m → ℕ}

@[expose] public section

/-- The inclusion-maximal members of `F`: those not contained in a different member. -/
def maximalMembers (F : Set (Rectangle d)) : Set (Rectangle d) :=
  {R | R ∈ F ∧ ∀ S ∈ F, rectangle R ⊆ rectangle S → R = S}

end

public section

theorem mem_maximalMembers_iff {F : Set (Rectangle d)} {R : Rectangle d} :
    R ∈ maximalMembers F ↔ R ∈ F ∧ ∀ S ∈ F, rectangle R ⊆ rectangle S → R = S :=
  Iff.rfl

theorem maximalMembers_subset (F : Set (Rectangle d)) : maximalMembers F ⊆ F :=
  fun _ hR => hR.1

theorem incomparable_maximalMembers (F : Set (Rectangle d)) :
    Incomparable (maximalMembers F) :=
  fun _ hR S hS h => hR.2 S hS.1 h

/-- In a finite family every member lies in an inclusion-maximal member. -/
theorem exists_mem_maximalMembers_subset {F : Set (Rectangle d)} (hF : F.Finite)
    {R : Rectangle d} (hR : R ∈ F) :
    ∃ S ∈ maximalMembers F, rectangle R ⊆ rectangle S := by
  -- Maximize `rectangle S` among the members `S ⊇ R`.
  have hfin : {T | T ∈ F ∧ rectangle R ⊆ rectangle T}.Finite :=
    hF.subset fun _ hT => hT.1
  obtain ⟨S, ⟨hSF, hRS⟩, hmax⟩ :=
    hfin.exists_maximalFor rectangle {T | T ∈ F ∧ rectangle R ⊆ rectangle T}
      ⟨R, hR, subset_rfl⟩
  refine ⟨S, ⟨hSF, fun T hT hST => ?_⟩, hRS⟩
  exact rectangle_injective (subset_antisymm hST (hmax ⟨hT, hRS.trans hST⟩ hST))

theorem shadow_maximalMembers {F : Set (Rectangle d)} (hF : F.Finite) :
    shadow (maximalMembers F) = shadow F := by
  refine subset_antisymm (shadow_mono (maximalMembers_subset F)) fun x hx => ?_
  obtain ⟨R, hR, hxR⟩ := mem_shadow_iff.1 hx
  obtain ⟨S, hS, hRS⟩ := exists_mem_maximalMembers_subset hF hR
  exact mem_shadow_iff.2 ⟨S, hS, hRS hxR⟩

theorem maximalMembers_finite {F : Set (Rectangle d)} (hF : F.Finite) :
    (maximalMembers F).Finite :=
  hF.subset (maximalMembers_subset F)

end

end Maximal

section Slices

variable {n : ℕ} {d : Fin (n + 1) → ℕ}

public section

theorem sliceFamily_mono {G H : Set (Rectangle d)} (hGH : G ⊆ H) (t : Fin (d (Fin.last n)) → ℝ) :
    sliceFamily G t ⊆ sliceFamily H t :=
  Set.image_mono fun _ hR => ⟨hGH hR.1, hR.2⟩

/-- Passing to the inclusion-maximal members does not change the slice shadows:
`sh(F̃_t) = sh(F_t)`. -/
theorem shadow_sliceFamily_maximalMembers {F : Set (Rectangle d)} (hF : F.Finite)
    (t : Fin (d (Fin.last n)) → ℝ) :
    shadow (sliceFamily (maximalMembers F) t) = shadow (sliceFamily F t) := by
  rw [← setOf_appendLastPoint_mem_shadow, ← setOf_appendLastPoint_mem_shadow,
    shadow_maximalMembers hF]

end

/-! ## Ordering by the last side length -/

@[expose] public section

/-- The side length `ℓ(I^{n+1})` of the last factor, as the largest side of the box
`I^{n+1}`. For a cube of side `2 ^ k` in positive dimension this is `2 ^ k`. -/
noncomputable def lastSide (R : Rectangle d) : ℝ :=
  ⨆ j, ((R (Fin.last n)).upper j - (R (Fin.last n)).lower j)

end

public section

theorem lastSide_eq_zpow (D : CubeGrid (d (Fin.last n))) {R : Rectangle d} {k : ℤ}
    (hR : R (Fin.last n) ∈ D.cubes k) (hd : 0 < d (Fin.last n)) :
    lastSide R = (2 : ℝ) ^ k := by
  have : Nonempty (Fin (d (Fin.last n))) := ⟨⟨0, hd⟩⟩
  unfold lastSide
  simp only [D.side_length k _ hR]
  exact ciSup_const

/-- **Nesting of last factors.** For grid rectangles `I, J`, if `ℓ(J^{n+1}) ≤ ℓ(I^{n+1})` and
the last factors intersect, then `J^{n+1} ⊆ I^{n+1}`. -/
theorem lastFactor_subset_of_lastSide_le (D : ∀ i, CubeGrid (d i)) {R S : Rectangle d}
    (hR : R ∈ gridRectangles D) (hS : S ∈ gridRectangles D) (hle : lastSide S ≤ lastSide R)
    (h : ((R (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)) ∩
      (S (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ))).Nonempty) :
    (S (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)) ⊆ R (Fin.last n) := by
  rcases Nat.eq_zero_or_pos (d (Fin.last n)) with h0 | hd
  · -- In dimension zero every box is the whole one-point space.
    intro y _
    have hy : y = (R (Fin.last n)).upper := funext fun j => by
      have := j.2
      omega
    rw [hy]
    exact (BoxIntegral.Box.mem_coe _).2 (BoxIntegral.Box.upper_mem _)
  · obtain ⟨k, hk⟩ := hR (Fin.last n)
    obtain ⟨l, hl⟩ := hS (Fin.last n)
    rw [lastSide_eq_zpow (D (Fin.last n)) hk hd, lastSide_eq_zpow (D (Fin.last n)) hl hd] at hle
    have hlk : l ≤ k := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 hle
    exact CubeGrid.subset_of_le (D (Fin.last n)) hl hk hlk (Set.inter_comm _ _ ▸ h)

/-- Intersecting last factors of grid rectangles are nested. -/
theorem lastFactor_nested (D : ∀ i, CubeGrid (d i)) {R S : Rectangle d}
    (hR : R ∈ gridRectangles D) (hS : S ∈ gridRectangles D)
    (h : ((R (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)) ∩
      (S (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ))).Nonempty) :
    (S (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)) ⊆ R (Fin.last n) ∨
      (R (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)) ⊆ S (Fin.last n) := by
  rcases le_total (lastSide S) (lastSide R) with hle | hle
  · exact Or.inl (lastFactor_subset_of_lastSide_le D hR hS hle h)
  · exact Or.inr (lastFactor_subset_of_lastSide_le D hS hR hle (Set.inter_comm _ _ ▸ h))

/-- A finite family can be listed without repetition as `I₁, …, I_N` with
`ℓ(I₁^{n+1}) ≥ ⋯ ≥ ℓ(I_N^{n+1})`: every earlier member has last side at least that of
every later member. -/
theorem exists_list_sorted_lastSide {F : Set (Rectangle d)} (hF : F.Finite) :
    ∃ l : List (Rectangle d), l.Nodup ∧ (∀ R, R ∈ l ↔ R ∈ F) ∧
      l.Pairwise (fun R S => lastSide S ≤ lastSide R) := by
  classical
  let le : Rectangle d → Rectangle d → Bool := fun R S => decide (lastSide S ≤ lastSide R)
  have hsort := List.pairwise_mergeSort (le := le)
    (fun a b c hab hbc => by
      simp only [le, decide_eq_true_eq] at hab hbc ⊢
      exact hbc.trans hab)
    (fun a b => by
      simp only [le, Bool.or_eq_true, decide_eq_true_eq]
      exact le_total _ _)
    hF.toFinset.toList
  refine ⟨hF.toFinset.toList.mergeSort le, ?_, fun R => ?_, ?_⟩
  · exact (List.mergeSort_perm _ _).nodup_iff.2 (Finset.nodup_toList _)
  · rw [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList, Set.Finite.mem_toFinset]
  · simpa only [le, decide_eq_true_eq] using hsort

end

end Slices

end Zygmund.Weighted
