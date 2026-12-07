module

public import Zygmund.Endpoint.Specification.RectangleAndWeightIdentities

/-!
# Slices at a fixed last coordinate

Write a point of `ℝ^d` as `x = (x', t)`, where `x'` collects the first `n` factors and `t`
is the last factor, so that `x = appendLastPoint x' t`. This file records the slice geometry
used in the weak incomparability of slices and its dyadic analogue:

* `(x', t) ∈ R` exactly when `x' ∈ R'` and `t ∈ R^m`, where `R' = initialProjection R`;
* the slice of a shadow is the shadow of the slice family;
* if the projection `R ↦ R'` is injective on the members of `G` whose last factor contains
  `t`, then `h_G(x', t) = h_{G_t}(x')` (the slice overlap identity);
* two cubes of one dyadic grid with a common point are nested, the smaller one inside the
  larger.

Each statement is given for the `(lower, upper]` sets `rectangle R` and for the
`[lower, upper)` sets `rectangleIco R`.
-/

open BoxIntegral MeasureTheory Set
open scoped ENNReal

public section

namespace Zygmund.Endpoint

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification

/-! ## Coordinates of `(x', t)` -/

section Append

variable {n : ℕ} {d : Fin (n + 1) → ℕ}

/-- The scalar coordinate `(i, j)` of `(x', t)`, for a factor `i < n`, is the coordinate
`(i, j)` of `x'`. -/
theorem appendLastPoint_castSucc (x' : Point (fun i : Fin n => d i.castSucc))
    (t : Fin (d (Fin.last n)) → ℝ) (i : Fin n) (j : Fin (d i.castSucc)) :
    appendLastPoint x' t (finSigmaFinEquiv (n := d) ⟨i.castSucc, j⟩) =
      x' (finSigmaFinEquiv (n := fun i : Fin n => d i.castSucc) ⟨i, j⟩) := by
  have h : Fin.cast (Fin.sum_univ_castSucc d) (finSigmaFinEquiv (n := d) ⟨i.castSucc, j⟩) =
      Fin.castAdd (d (Fin.last n))
        (finSigmaFinEquiv (n := fun i : Fin n => d i.castSucc) ⟨i, j⟩) := by
    ext
    simp only [Fin.val_cast, Fin.val_castAdd, finSigmaFinEquiv_apply]
    rfl
  unfold appendLastPoint
  rw [h, Fin.addCases_left]

/-- The scalar coordinate `(m, j)` of `(x', t)` in the last factor is `t j`. -/
theorem appendLastPoint_last (x' : Point (fun i : Fin n => d i.castSucc))
    (t : Fin (d (Fin.last n)) → ℝ) (j : Fin (d (Fin.last n))) :
    appendLastPoint x' t (finSigmaFinEquiv (n := d) ⟨Fin.last n, j⟩) = t j := by
  have h : Fin.cast (Fin.sum_univ_castSucc d) (finSigmaFinEquiv (n := d) ⟨Fin.last n, j⟩) =
      Fin.natAdd (∑ i : Fin n, d i.castSucc) j := by
    ext
    simp only [Fin.val_cast, Fin.val_natAdd, finSigmaFinEquiv_apply]
    rfl
  unfold appendLastPoint
  rw [h, Fin.addCases_right]

/-- `(x', t) ∈ R` if and only if `x' ∈ R'` and `t ∈ R^m`. -/
theorem mem_rectangle_appendLastPoint {R : Rectangle d}
    {x' : Point (fun i : Fin n => d i.castSucc)} {t : Fin (d (Fin.last n)) → ℝ} :
    appendLastPoint x' t ∈ rectangle R ↔
      x' ∈ rectangle (initialProjection R) ∧ t ∈ R (Fin.last n) := by
  simp only [rectangle, mem_ofPred_eq, Box.mem_def, mem_Ioc, initialProjection]
  rw [Fin.forall_fin_succ']
  simp only [appendLastPoint_castSucc, appendLastPoint_last]

/-- The `[lower, upper)` analogue: `(x', t) ∈ R` if and only if `x' ∈ R'` and `t ∈ R^m`. -/
theorem mem_rectangleIco_appendLastPoint {R : Rectangle d}
    {x' : Point (fun i : Fin n => d i.castSucc)} {t : Fin (d (Fin.last n)) → ℝ} :
    appendLastPoint x' t ∈ rectangleIco R ↔
      x' ∈ rectangleIco (initialProjection R) ∧ t ∈ cubeIco (R (Fin.last n)) := by
  simp only [rectangleIco, cubeIco, mem_ofPred_eq, initialProjection]
  rw [Fin.forall_fin_succ']
  simp only [appendLastPoint_castSucc, appendLastPoint_last]

end Append

/-! ## Shadows of slices -/

theorem mem_shadow_iff {m : ℕ} {d : Fin m → ℕ} {G : Set (Rectangle d)} {x : Point d} :
    x ∈ shadow G ↔ ∃ R ∈ G, x ∈ rectangle R := by
  simp only [shadow, mem_iUnion, Subtype.exists, exists_prop]

section Shadow

variable {n : ℕ} {d : Fin (n + 1) → ℕ}

/-- The slice of the shadow above `t` is the shadow of the slice family:
`{x' : (x', t) ∈ sh(F)} = sh(F_t)`. -/
theorem shadow_slice (F : Set (Rectangle d)) (t : Fin (d (Fin.last n)) → ℝ) :
    {x' | appendLastPoint x' t ∈ shadow F} = shadow (sliceFamily F t) := by
  ext x'
  simp only [mem_ofPred_eq, mem_shadow_iff, mem_rectangle_appendLastPoint, sliceFamily,
    mem_image]
  constructor
  · rintro ⟨R, hR, hx, ht⟩
    exact ⟨_, ⟨R, ⟨hR, ht⟩, rfl⟩, hx⟩
  · rintro ⟨_, ⟨R, ⟨hR, ht⟩, rfl⟩, hx⟩
    exact ⟨R, hR, hx, ht⟩

/-- The `[lower, upper)` analogue of `shadow_slice`, with the shadow written as a union. -/
theorem shadowIco_slice (F : Set (Rectangle d)) (t : Fin (d (Fin.last n)) → ℝ) :
    {x' | appendLastPoint x' t ∈ ⋃ R : F, rectangleIco R.1} =
      ⋃ R : sliceFamilyIco F t, rectangleIco R.1 := by
  ext x'
  simp only [mem_ofPred_eq, mem_iUnion, Subtype.exists, exists_prop,
    mem_rectangleIco_appendLastPoint, sliceFamilyIco, mem_image]
  constructor
  · rintro ⟨R, hR, hx, ht⟩
    exact ⟨_, ⟨R, ⟨hR, ht⟩, rfl⟩, hx⟩
  · rintro ⟨_, ⟨R, ⟨hR, ht⟩, rfl⟩, hx⟩
    exact ⟨R, hR, hx, ht⟩

end Shadow

/-! ## Overlap of slices (the slice overlap identity) -/

section Overlap

variable {n : ℕ} {d : Fin (n + 1) → ℕ}

/-- The slice overlap identity. If `I ↦ I'` is injective on the members of `G` whose last factor
contains `t`, then
`h_G(x', t) = ∑_{I ∈ G, t ∈ I^m} 1_{I'}(x') = ∑_{R ∈ G_t} 1_R(x') = h_{G_t}(x')`;
the middle equality reindexes the sum by the injective projection. -/
theorem overlap_appendLastPoint_of_injOn {G : Set (Rectangle d)}
    {t : Fin (d (Fin.last n)) → ℝ}
    (h : InjOn initialProjection {R | R ∈ G ∧ t ∈ R (Fin.last n)})
    (x' : Point (fun i : Fin n => d i.castSucc)) :
    overlap G (appendLastPoint x' t) = overlap (sliceFamily G t) x' := by
  unfold overlap sliceFamily
  refine Eq.trans ?_
    (tsum_image (fun S => (rectangle S).indicator (fun _ => (1 : ℝ≥0∞)) x') h).symm
  rw [tsum_subtype G
      (fun R => (rectangle R).indicator (fun _ => (1 : ℝ≥0∞)) (appendLastPoint x' t)),
    tsum_subtype {R | R ∈ G ∧ t ∈ R (Fin.last n)}
      (fun R => (rectangle (initialProjection R)).indicator (fun _ => (1 : ℝ≥0∞)) x')]
  refine tsum_congr fun R => ?_
  by_cases hG : R ∈ G
  · by_cases ht : t ∈ R (Fin.last n)
    · have hR : R ∈ {R | R ∈ G ∧ t ∈ R (Fin.last n)} := ⟨hG, ht⟩
      rw [indicator_of_mem hG, indicator_of_mem hR]
      by_cases hx : x' ∈ rectangle (initialProjection R)
      · rw [indicator_of_mem hx,
          indicator_of_mem (mem_rectangle_appendLastPoint.2 ⟨hx, ht⟩)]
      · rw [indicator_of_notMem hx,
          indicator_of_notMem fun h => hx (mem_rectangle_appendLastPoint.1 h).1]
    · have hR : R ∉ {R | R ∈ G ∧ t ∈ R (Fin.last n)} := fun h => ht h.2
      rw [indicator_of_mem hG, indicator_of_notMem hR]
      exact indicator_of_notMem (fun h => ht (mem_rectangle_appendLastPoint.1 h).2) _
  · have hR : R ∉ {R | R ∈ G ∧ t ∈ R (Fin.last n)} := fun h => hG h.1
    rw [indicator_of_notMem hG, indicator_of_notMem hR]

/-- The `[lower, upper)` analogue of the slice overlap identity. -/
theorem overlapIco_appendLastPoint_of_injOn {G : Set (Rectangle d)}
    {t : Fin (d (Fin.last n)) → ℝ}
    (h : InjOn initialProjection {R | R ∈ G ∧ t ∈ cubeIco (R (Fin.last n))})
    (x' : Point (fun i : Fin n => d i.castSucc)) :
    overlapIco G (appendLastPoint x' t) = overlapIco (sliceFamilyIco G t) x' := by
  unfold overlapIco sliceFamilyIco
  refine Eq.trans ?_
    (tsum_image (fun S => (rectangleIco S).indicator (fun _ => (1 : ℝ≥0∞)) x') h).symm
  rw [tsum_subtype G
      (fun R => (rectangleIco R).indicator (fun _ => (1 : ℝ≥0∞)) (appendLastPoint x' t)),
    tsum_subtype {R | R ∈ G ∧ t ∈ cubeIco (R (Fin.last n))}
      (fun R => (rectangleIco (initialProjection R)).indicator (fun _ => (1 : ℝ≥0∞)) x')]
  refine tsum_congr fun R => ?_
  by_cases hG : R ∈ G
  · by_cases ht : t ∈ cubeIco (R (Fin.last n))
    · have hR : R ∈ {R | R ∈ G ∧ t ∈ cubeIco (R (Fin.last n))} := ⟨hG, ht⟩
      rw [indicator_of_mem hG, indicator_of_mem hR]
      by_cases hx : x' ∈ rectangleIco (initialProjection R)
      · rw [indicator_of_mem hx,
          indicator_of_mem (mem_rectangleIco_appendLastPoint.2 ⟨hx, ht⟩)]
      · rw [indicator_of_notMem hx,
          indicator_of_notMem fun h => hx (mem_rectangleIco_appendLastPoint.1 h).1]
    · have hR : R ∉ {R | R ∈ G ∧ t ∈ cubeIco (R (Fin.last n))} := fun h => ht h.2
      rw [indicator_of_mem hG, indicator_of_notMem hR]
      exact indicator_of_notMem (fun h => ht (mem_rectangleIco_appendLastPoint.1 h).2) _
  · have hR : R ∉ {R | R ∈ G ∧ t ∈ cubeIco (R (Fin.last n))} := fun h => hG h.1
    rw [indicator_of_notMem hG, indicator_of_notMem hR]

end Overlap

/-! ## Inclusions of cubes and rectangles -/

section Inclusion

variable {k : ℕ}

/-- Of two nested boxes, the one with no larger side lengths lies inside the other. -/
theorem box_le_of_le_or_le {Q P : Box (Fin k)} (h : Q ≤ P ∨ P ≤ Q)
    (hside : ∀ j, Q.upper j - Q.lower j ≤ P.upper j - P.lower j) : Q ≤ P := by
  rcases h with h | h
  · exact h
  · rw [Box.le_iff_bounds] at h ⊢
    obtain ⟨h1, h2⟩ := h
    exact ⟨fun j => by linarith [h1 j, h2 j, hside j],
      fun j => by linarith [h1 j, h2 j, hside j]⟩

/-- Inclusion of `[lower, upper)` cubes is inclusion of the boxes. -/
theorem cubeIco_subset_cubeIco_iff {Q P : Box (Fin k)} : cubeIco Q ⊆ cubeIco P ↔ Q ≤ P := by
  rw [Box.le_iff_bounds]
  constructor
  · intro h
    have key : ∀ j, Ico (Q.lower j) (Q.upper j) ⊆ Ico (P.lower j) (P.upper j) := by
      intro j y hy
      have hmem : Function.update Q.lower j y ∈ cubeIco Q := by
        show ∀ j', Q.lower j' ≤ Function.update Q.lower j y j' ∧
          Function.update Q.lower j y j' < Q.upper j'
        intro j'
        rcases eq_or_ne j' j with rfl | hj
        · simpa using hy
        · simp only [Function.update_of_ne hj]
          exact ⟨le_rfl, Q.lower_lt_upper j'⟩
      have h' : P.lower j ≤ Function.update Q.lower j y j ∧
          Function.update Q.lower j y j < P.upper j := h hmem j
      simpa using h'
    exact ⟨fun j => ((Ico_subset_Ico_iff (Q.lower_lt_upper j)).1 (key j)).1,
      fun j => ((Ico_subset_Ico_iff (Q.lower_lt_upper j)).1 (key j)).2⟩
  · rintro ⟨h1, h2⟩ x hx
    show ∀ j, P.lower j ≤ x j ∧ x j < P.upper j
    intro j
    have hxj : Q.lower j ≤ x j ∧ x j < Q.upper j := hx j
    exact ⟨(h1 j).trans hxj.1, hxj.2.trans_le (h2 j)⟩

variable (D : CubeGrid k)

/-- Two cubes of a dyadic grid with a common point, the first at a scale no larger than the
second, satisfy `Q ≤ P`. -/
theorem le_of_mem_cubes_of_scale_le {a b : ℤ} {Q P : Box (Fin k)} (hQ : Q ∈ D.cubes a)
    (hP : P ∈ D.cubes b) (hab : a ≤ b) {x : Fin k → ℝ} (hxQ : x ∈ Q) (hxP : x ∈ P) :
    Q ≤ P := by
  have hside : ∀ j, Q.upper j - Q.lower j ≤ P.upper j - P.lower j := fun j => by
    rw [D.side_length a Q hQ j, D.side_length b P hP j]
    exact zpow_le_zpow_right₀ one_le_two hab
  rcases D.nested a b Q P hQ hP with h | h | h
  · exact absurd ((Box.mem_coe P).2 hxP) (Set.disjoint_left.1 h ((Box.mem_coe Q).2 hxQ))
  · exact Box.coe_subset_coe.1 h
  · exact box_le_of_le_or_le (Or.inr (Box.coe_subset_coe.1 h)) hside

/-- Two cubes of a dyadic grid with a common point and `ℓ(Q) ≤ ℓ(P)` satisfy `Q ⊆ P`. -/
theorem cube_subset_of_mem_cubes_of_scale_le {a b : ℤ} {Q P : Box (Fin k)}
    (hQ : Q ∈ D.cubes a) (hP : P ∈ D.cubes b) (hab : a ≤ b) {x : Fin k → ℝ} (hxQ : x ∈ Q)
    (hxP : x ∈ P) : (Q : Set (Fin k → ℝ)) ⊆ P :=
  Box.coe_subset_coe.2 (le_of_mem_cubes_of_scale_le D hQ hP hab hxQ hxP)

/-- The `[lower, upper)` analogue: in a grid that also partitions and nests with
`[lower, upper)` boundaries, two cubes with a common point and `ℓ(Q) ≤ ℓ(P)` satisfy
`Q ≤ P`. -/
theorem le_of_mem_cubes_of_scale_le_Ico (hD : IcoGrid D) {a b : ℤ} {Q P : Box (Fin k)}
    (hQ : Q ∈ D.cubes a) (hP : P ∈ D.cubes b) (hab : a ≤ b) {x : Fin k → ℝ}
    (hxQ : x ∈ cubeIco Q) (hxP : x ∈ cubeIco P) : Q ≤ P := by
  have hside : ∀ j, Q.upper j - Q.lower j ≤ P.upper j - P.lower j := fun j => by
    rw [D.side_length a Q hQ j, D.side_length b P hP j]
    exact zpow_le_zpow_right₀ one_le_two hab
  rcases hD.2.2 a b Q P hQ hP with h | h | h
  · exact absurd hxP (Set.disjoint_left.1 h hxQ)
  · exact cubeIco_subset_cubeIco_iff.1 h
  · exact box_le_of_le_or_le (Or.inr (cubeIco_subset_cubeIco_iff.1 h)) hside

/-- The `[lower, upper)` analogue of `cube_subset_of_mem_cubes_of_scale_le`. -/
theorem cubeIco_subset_of_mem_cubes_of_scale_le (hD : IcoGrid D) {a b : ℤ}
    {Q P : Box (Fin k)} (hQ : Q ∈ D.cubes a) (hP : P ∈ D.cubes b) (hab : a ≤ b)
    {x : Fin k → ℝ} (hxQ : x ∈ cubeIco Q) (hxP : x ∈ cubeIco P) : cubeIco Q ⊆ cubeIco P :=
  cubeIco_subset_cubeIco_iff.2 (le_of_mem_cubes_of_scale_le_Ico D hD hQ hP hab hxQ hxP)

/-- A strict inclusion of grid cubes forces a strictly smaller scale. -/
theorem scale_lt_of_ssubset {a b : ℤ} {Q P : Box (Fin k)} (hQ : Q ∈ D.cubes a)
    (hP : P ∈ D.cubes b) (h : (Q : Set (Fin k → ℝ)) ⊂ P) : a < b := by
  by_contra hab
  push Not at hab
  have hPQ : P ≤ Q := box_le_of_le_or_le (Or.inr (Box.coe_subset_coe.1 h.subset)) fun j => by
    rw [D.side_length b P hP j, D.side_length a Q hQ j]
    exact zpow_le_zpow_right₀ one_le_two hab
  exact h.not_subset (Box.coe_subset_coe.2 hPQ)

/-- In positive dimension, an inclusion of grid cubes forces a scale no larger. -/
theorem scale_le_of_le (hk : 0 < k) {a b : ℤ} {Q P : Box (Fin k)} (hQ : Q ∈ D.cubes a)
    (hP : P ∈ D.cubes b) (h : Q ≤ P) : a ≤ b := by
  have j : Fin k := ⟨0, hk⟩
  obtain ⟨h1, h2⟩ := Box.le_iff_bounds.1 h
  have hQs := D.side_length a Q hQ j
  have hPs := D.side_length b P hP j
  have hle : (2 : ℝ) ^ a ≤ 2 ^ b := by linarith [h1 j, h2 j]
  exact (zpow_le_zpow_iff_right₀ one_lt_two).1 hle

end Inclusion

/-- `R ⊆ S` for rectangles exactly when each factor of `R` lies in the corresponding factor
of `S`. -/
theorem rectangle_subset_rectangle_iff {m : ℕ} {d : Fin m → ℕ} {R S : Rectangle d} :
    rectangle R ⊆ rectangle S ↔ ∀ i, R i ≤ S i := by
  rw [rectangle_eq_pi, rectangle_eq_pi, pi_subset_pi_iff]
  have hne : (univ.pi fun k => Ioc (lowerCoord R k) (upperCoord R k)).Nonempty :=
    ⟨fun k => upperCoord R k, fun k _ => ⟨lowerCoord_lt_upperCoord R k, le_rfl⟩⟩
  simp only [hne.ne_empty, or_false, mem_univ, true_implies]
  constructor
  · intro h i
    rw [Box.le_iff_bounds]
    refine ⟨fun j => ?_, fun j => ?_⟩
    · have := (Ioc_subset_Ioc_iff (lowerCoord_lt_upperCoord R _)).1
        (h (finSigmaFinEquiv ⟨i, j⟩))
      simp only [lowerCoord, upperCoord] at this
      rw [Equiv.symm_apply_apply] at this
      exact this.2
    · have := (Ioc_subset_Ioc_iff (lowerCoord_lt_upperCoord R _)).1
        (h (finSigmaFinEquiv ⟨i, j⟩))
      simp only [lowerCoord, upperCoord] at this
      rw [Equiv.symm_apply_apply] at this
      exact this.1
  · intro h k
    have := Box.le_iff_bounds.1 (h (finSigmaFinEquiv.symm k).1)
    exact Ioc_subset_Ioc (this.1 _) (this.2 _)

end Zygmund.Endpoint
