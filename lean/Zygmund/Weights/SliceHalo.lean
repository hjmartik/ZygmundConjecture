module

public import Zygmund.Weights.SelectionSparsity

/-!
# Halo containments of the ordered selection

The last part of the proof of the Córdoba–Fefferman selection. Let `𝒢` be the ordered selection from the
inclusion-maximal members `I₁, …, I_N` of a finite family `F`.

* For every `j` and `t ∈ I_j^{n+1}`, `|sh(𝒢_t) ∩ I_j'| ≥ |I_j'| / 2`. If `I_j` is
  selected, then `I_j' ∈ 𝒢_t`. If `I_j` is rejected, then `|A_j| > |I_j'| / 2` and
  `A_j ⊆ sh(𝒢_t)`, because every rectangle used in `A_j` is selected and its last factor
  contains `I_j^{n+1} ∋ t`.
* Since `sh(F̃_t) = sh(F_t)`, this gives the slice halo containment
  `sh(F_t) ⊆ {M_{𝒟'} 1_{sh(𝒢_t)} ≥ 1/2}`.
* Averaging the slice bounds over `t ∈ I_j^{n+1}` gives `|sh(𝒢) ∩ I_j| ≥ |I_j| / 2`,
  and since `sh(F̃) = sh(F)`, the full halo containment `sh(F) ⊆ {M_𝒟 1_{sh(𝒢)} ≥ 1/2}`.
-/

open MeasureTheory
open scoped ENNReal

namespace Zygmund.Weighted

open Zygmund.RectangleGeometry

variable {n : ℕ} {d : Fin (n + 1) → ℕ}

public section

/-- If `t ∈ I^{n+1}` and `I ∈ G`, then `I' ∈ G_t`. -/
theorem initialProjection_mem_sliceFamily {G : Set (Rectangle d)} {I : Rectangle d}
    (hI : I ∈ G) {t : Fin (d (Fin.last n)) → ℝ}
    (ht : t ∈ (I (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ))) :
    initialProjection I ∈ sliceFamily G t :=
  Set.mem_image_of_mem _ ⟨hI, ht⟩

/-- For `t ∈ I_j^{n+1}`, the set `A_j` lies in the slice shadow `sh(𝒢_t)`. -/
theorem coveredPart_earlierSelected_subset_shadow {l : List (Rectangle d)} {I : Rectangle d}
    {t : Fin (d (Fin.last n)) → ℝ}
    (ht : t ∈ (I (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ))) :
    coveredPart (earlierSelected l I) I ⊆ shadow (sliceFamily (greedySelection l) t) := by
  intro x hx
  rw [coveredPart, Set.mem_inter_iff, Set.mem_iUnion₂] at hx
  obtain ⟨-, J, ⟨hJ, hIJ⟩, hxJ⟩ := hx
  exact rectangle_subset_shadow (initialProjection_mem_sliceFamily hJ.1 (hIJ ht)) hxJ

theorem finite_sliceFamily_greedySelection (l : List (Rectangle d))
    (t : Fin (d (Fin.last n)) → ℝ) : (sliceFamily (greedySelection l) t).Finite := by
  unfold sliceFamily
  exact ((List.finite_toSet l).subset
    (t := {R | R ∈ greedySelection l ∧ t ∈ R (Fin.last n)})
    fun _ hR => mem_of_mem_greedySelection hR.1).image _

/-- **The slice bound.** For every member `I_j` of the list and every `t ∈ I_j^{n+1}`,
`|sh(𝒢_t) ∩ I_j'| ≥ |I_j'| / 2`. A selected `I_j` gives `I_j' ⊆ sh(𝒢_t)`; for a rejected
`I_j`, `sh(𝒢_t) ∩ I_j'` contains `A_j`, of measure more than `|I_j'| / 2`. -/
theorem half_mul_volume_le_volume_shadow_sliceFamily_inter {l : List (Rectangle d)}
    (hl : l.Nodup) {I : Rectangle d} (hI : I ∈ l) {t : Fin (d (Fin.last n)) → ℝ}
    (ht : t ∈ (I (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ))) :
    1 / 2 * volume (rectangle (initialProjection I)) ≤
      volume (shadow (sliceFamily (greedySelection l) t) ∩
        rectangle (initialProjection I)) := by
  rw [one_div, ← ENNReal.div_eq_inv_mul]
  by_cases hIG : I ∈ greedySelection l
  · -- `I_j` is selected: the average of `1_{sh(𝒢_t)}` over `I_j'` is one.
    have hsub : rectangle (initialProjection I) ⊆ shadow (sliceFamily (greedySelection l) t) :=
      rectangle_subset_shadow (initialProjection_mem_sliceFamily hIG ht)
    rw [Set.inter_eq_right.2 hsub]
    exact ENNReal.half_le_self
  · -- `I_j` is rejected: `|A_j| > |I_j'| / 2` and `A_j ⊆ sh(𝒢_t) ∩ I_j'`.
    have hlt : volume (rectangle (initialProjection I)) / 2 <
        volume (coveredPart (earlierSelected l I) I) :=
      not_le.1 fun h => hIG ((mem_greedySelection_iff hl hI).2 h)
    exact hlt.le.trans (measure_mono fun x hx =>
      ⟨coveredPart_earlierSelected_subset_shadow ht hx, coveredPart_subset _ _ hx⟩)

/-- **Slice halo containment** `sh(F_t) ⊆ {M_{𝒟'} 1_{sh(𝒢_t)} ≥ 1/2}`, for the selection
`𝒢` from a list `l` enumerating the inclusion-maximal members of `F` without repetition. -/
theorem shadow_sliceFamily_subset_maximal (D : ∀ i, CubeGrid (d i)) {F : Set (Rectangle d)}
    (hF : F.Finite) (hFD : F ⊆ gridRectangles D) {l : List (Rectangle d)} (hl : l.Nodup)
    (hmem : ∀ R, R ∈ l ↔ R ∈ maximalMembers F) (t : Fin (d (Fin.last n)) → ℝ) :
    shadow (sliceFamily F t) ⊆
      {x | 1 / 2 ≤ maximal (gridRectangles fun i : Fin n => D i.castSucc)
        ((shadow (sliceFamily (greedySelection l) t)).indicator fun _ => 1) x} := by
  intro x hx
  rw [← shadow_sliceFamily_maximalMembers hF] at hx
  obtain ⟨_, ⟨I, ⟨hIF, ht⟩, rfl⟩, hxI⟩ := mem_shadow_iff.1 hx
  have hIl : I ∈ l := (hmem I).2 hIF
  have hIgrid : I ∈ gridRectangles D := hFD (maximalMembers_subset F hIF)
  exact le_maximal_indicator_of_le_volume_inter (fun i : Fin n => hIgrid i.castSucc) hxI
    (measurableSet_shadow (finite_sliceFamily_greedySelection l t).countable)
    (half_mul_volume_le_volume_shadow_sliceFamily_inter hl hIl ht)

/-- **Full halo containment** `sh(F) ⊆ {M_𝒟 1_{sh(𝒢)} ≥ 1/2}`: for `I_j` and every
`t ∈ I_j^{n+1}`, the slice of `sh(𝒢)` above `t` is `sh(𝒢_t)`, which fills half of `I_j'`;
averaging over `t` gives `|sh(𝒢) ∩ I_j| ≥ |I_j| / 2`. -/
theorem shadow_subset_maximal (D : ∀ i, CubeGrid (d i)) {F : Set (Rectangle d)}
    (hF : F.Finite) (hFD : F ⊆ gridRectangles D) {l : List (Rectangle d)} (hl : l.Nodup)
    (hmem : ∀ R, R ∈ l ↔ R ∈ maximalMembers F) :
    shadow F ⊆
      {x | 1 / 2 ≤ maximal (gridRectangles D) ((shadow (greedySelection l)).indicator
        fun _ => 1) x} := by
  intro x hx
  rw [← shadow_maximalMembers hF] at hx
  obtain ⟨I, hIF, hxI⟩ := mem_shadow_iff.1 hx
  have hIl : I ∈ l := (hmem I).2 hIF
  have hmeas : MeasurableSet (shadow (greedySelection l)) :=
    measurableSet_shadow ((List.finite_toSet l).countable.mono fun _ hJ =>
      mem_of_mem_greedySelection hJ)
  refine le_maximal_indicator_of_le_volume_inter (hFD (maximalMembers_subset F hIF)) hxI
    hmeas (mul_volume_rectangle_le_of_slices hmeas I _ fun t ht => ?_)
  rw [setOf_appendLastPoint_mem_shadow]
  exact half_mul_volume_le_volume_shadow_sliceFamily_inter hl hIl ht

end

end Zygmund.Weighted
