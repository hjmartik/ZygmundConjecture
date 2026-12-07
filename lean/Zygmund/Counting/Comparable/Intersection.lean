module

public import Zygmund.Counting.Comparable.Statement
import Zygmund.Counting.SignedCounts.Intersection
import Zygmund.Counting.FiniteFamilies.LocalOverlap

open MeasureTheory Set
open scoped Classical

public section

namespace Zygmund.HalfOpen.Density

open Zygmund.RectangleGeometry
open Zygmund.DyadicFamilies (HalfOpenGrid halfOpenGridRectangles)
open Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection
open Zygmund.DyadicFamilies.LabelCounting
  (block fibreSet updateBlock block_updateBlock_same block_updateBlock_of_ne)

noncomputable section

variable {m : ℕ} {d : Fin m → ℕ}

private theorem mem_rectangleIco_iff_block {x : Point d} {R : Rectangle d} :
    x ∈ rectangleIco R ↔ ∀ i, block x i ∈ cubeIco (R i) := Iff.rfl

/-- The intersection of the rectangles in a nonempty finite family through
`x` has in each coordinate the smallest member cube in that coordinate. -/
private theorem exists_rectangle_intersection {D : ∀ i, HalfOpenGrid (d i)}
    {I : Rectangle d} {W : Finset (Rectangle d)} {x : Point d}
    (hI : I ∈ halfOpenGridRectangles D) (hW : (↑W : Set (Rectangle d)) ⊆ halfOpenGridRectangles D)
    (hxI : x ∈ rectangleIco I) (hxW : ∀ J ∈ W, x ∈ rectangleIco J) :
    ∃ R : Rectangle d,
      R ∈ halfOpenGridRectangles D ∧ x ∈ rectangleIco R ∧
      rectangleIco R = rectangleIco I ∩ (⋂ J ∈ W, rectangleIco J) ∧
      ∀ i, (∃ J ∈ insert I W, R i = J i) ∧
        cubeIco (R i) = cubeIco (I i) ∩ (⋂ J ∈ W, cubeIco (J i)) := by
  let S := insert I W
  have hSD : (↑S : Set (Rectangle d)) ⊆ gridRectangles (fun i => (D i).toCubeGrid) := by
    intro J hJ
    have hJD : J ∈ halfOpenGridRectangles D := by
      rcases Finset.mem_insert.1 hJ with rfl | hJ
      · exact hI
      · exact hW hJ
    exact hJD
  have hxS : ∀ J ∈ S, x ∈ rectangleIco J := by
    intro J hJ
    rcases Finset.mem_insert.1 hJ with rfl | hJ
    · exact hxI
    · exact hxW J hJ
  have hS : PairwiseIntersecting S := fun J hJ K hK => ⟨x, hxS J hJ, hxS K hK⟩
  obtain ⟨R, hRmem, hRleast⟩ :=
    exists_smallest_cube_product hSD hS ⟨I, Finset.mem_insert_self I W⟩
  have hRmember (i : Fin m) : ∃ J ∈ S, R i = J i := by
    obtain ⟨J, hJ, hEq⟩ := Finset.mem_image.1 (hRmem i)
    exact ⟨J, hJ, hEq.symm⟩
  have hRD : R ∈ halfOpenGridRectangles D := by
    intro i
    obtain ⟨J, hJ, hEq⟩ := hRmember i
    rw [hEq]
    exact hSD hJ i
  have hRcoord (i : Fin m) :
      cubeIco (R i) = cubeIco (I i) ∩ (⋂ J ∈ W, cubeIco (J i)) := by
    apply Subset.antisymm
    · intro y hy
      refine ⟨(hRleast I (Finset.mem_insert_self I W)).1 i hy, ?_⟩
      simp only [mem_iInter]
      exact fun J hJ => (hRleast J (Finset.mem_insert_of_mem hJ)).1 i hy
    · intro y hy
      obtain ⟨J, hJ, hEq⟩ := hRmember i
      rw [hEq]
      rcases Finset.mem_insert.1 hJ with rfl | hJW
      · exact hy.1
      · exact mem_iInter.1 (mem_iInter.1 hy.2 J) hJW
  have hRrect : rectangleIco R = rectangleIco I ∩ (⋂ J ∈ W, rectangleIco J) := by
    ext y
    simp only [mem_rectangleIco_iff_block, hRcoord, mem_inter_iff, mem_iInter]
    exact ⟨fun h => ⟨fun i => (h i).1, fun J hJ i => (h i).2 J hJ⟩,
      fun h i => ⟨h.1 i, fun J hJ => h.2 J hJ i⟩⟩
  refine ⟨R, hRD, ?_, hRrect, fun i => ⟨hRmember i, hRcoord i⟩⟩
  rw [hRrect]
  exact ⟨hxI, mem_iInter.2 fun J => mem_iInter.2 (hxW J)⟩

/-- The union of the nonempty intersections is the overlap superlevel set
inside `I`. Membership uses a finite set of exactly `n` competitors. -/
theorem competitorIntersectionShadow : CompetitorIntersectionShadow := by
  intro m d D I H n _ hI hH
  ext x
  simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨R, hR, hxR⟩
    obtain ⟨_, W, hWH, hCard, hEq⟩ := hR
    rw [hEq] at hxR
    refine ⟨hxR.1, hCard ▸ Finset.card_le_card (fun J hJW => ?_)⟩
    exact Finset.mem_filter.2 ⟨hWH hJW, mem_iInter.1 (mem_iInter.1 hxR.2 J) hJW⟩
  · rintro ⟨hxI, hxCount⟩
    obtain ⟨W, hW, hCard⟩ := Finset.exists_subset_card_eq hxCount
    have hWH : W ⊆ H := fun J hJ => (Finset.mem_filter.1 (hW hJ)).1
    have hxW : ∀ J ∈ W, x ∈ rectangleIco J :=
      fun J hJ => (Finset.mem_filter.1 (hW hJ)).2
    obtain ⟨R, _, hxR, hEq, _⟩ :=
      exists_rectangle_intersection hI (fun _ hJ => hH (hWH hJ)) hxI hxW
    exact ⟨R, ⟨⟨x, hxR⟩, W, hWH, hCard, hEq⟩, hxR⟩

/-- Restricting the fibre set to `E ∩ I` leaves its intersection with any
cube inside the corresponding factor of `I` unchanged. -/
private theorem setDensity_fibreSet_inter_rectangleIco {I : Rectangle d} {x : Point d}
    (hx : x ∈ rectangleIco I) (E : Set (Point d)) (i : Fin m)
    (ν : Measure (Fin (d i) → ℝ)) {P : Set (Fin (d i) → ℝ)} (hP : P ⊆ cubeIco (I i)) :
    setDensity ν (fibreSet (E ∩ rectangleIco I) i x) P =
      setDensity ν (fibreSet E i x) P := by
  have hEq : fibreSet (E ∩ rectangleIco I) i x ∩ P = fibreSet E i x ∩ P := by
    apply Subset.antisymm
    · rintro y ⟨hy, hyP⟩
      exact ⟨hy.1, hyP⟩
    · rintro y ⟨hy, hyP⟩
      refine ⟨⟨hy, mem_rectangleIco_iff_block.2 (fun j => ?_)⟩, hyP⟩
      by_cases hij : j = i
      · subst j
        simpa only [block_updateBlock_same] using hP hyP
      · rw [block_updateBlock_of_ne x y hij]
        exact mem_rectangleIco_iff_block.1 hx j
  simp only [setDensity, hEq]

/-- The stopping parent of a smaller member cube lies in the stopping
parent of a larger member cube. -/
private theorem stoppingParent_mono {Y : Type*} {A : Finset (Set Y)} {ρ : Set Y → ℝ}
    (hForest : StoppingForest A ρ) {P Q : Set Y} (hP : P ∈ A) (hQ : Q ∈ A) (hPQ : P ⊆ Q) :
    stoppingParent A ρ P ⊆ stoppingParent A ρ Q :=
  hForest.parent_minimal P hP _ (hForest.parent_mem Q hQ)
    (hPQ.trans (hForest.subset_parent Q hQ))

/-- The intersection of `I` with the selected competitors has the same
stopping projections as `I`, giving the factor-four comparisons. -/
theorem comparableIntersection : ComparableIntersection := by
  intro m d D G H I x E ν hG hI hH hx A ρ Hx hForest n _ hCard
  obtain ⟨W, hWX, hWCard⟩ := Finset.exists_subset_card_eq hCard
  have hWinfo (J : Rectangle d) (hJ : J ∈ W) :=
    Finset.mem_filter.1 (hWX hJ)
  have hWG : W ⊆ G := fun J hJ => (Finset.mem_erase.1 (hH (hWinfo J hJ).1)).2
  obtain ⟨R, hRD, hxR, hRrect, hRcoord⟩ :=
    exists_rectangle_intersection (hG hI) (fun _ hJ => hG (hWG hJ)) hx.2
      (fun J hJ => (hWinfo J hJ).2.1)
  refine ⟨W, R, hWX, hWCard, hRD, hxR, hRrect, fun i => ?_⟩
  have hAi (J : Rectangle d) (hJ : J ∈ G) : cubeIco (J i) ∈ A i :=
    Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hJ)
  have hRI : cubeIco (R i) ⊆ cubeIco (I i) :=
    (hRcoord i).2 ▸ inter_subset_left
  have hRJ (J : Rectangle d) (hJ : J ∈ W) : cubeIco (R i) ⊆ cubeIco (J i) := by
    rw [(hRcoord i).2]
    exact inter_subset_right.trans (iInter₂_subset J hJ)
  obtain ⟨J₀, hJ₀, hRJ₀⟩ := (hRcoord i).1
  have hRmem : cubeIco (R i) ∈ A i := by
    rw [hRJ₀]
    rcases Finset.mem_insert.1 hJ₀ with rfl | hJ₀
    · exact hAi _ hI
    · exact hAi J₀ (hWG hJ₀)
  let π (P : Rectangle d) := stoppingParent (A i) (ρ i) (cubeIco (P i))
  have hParentRI : π R ⊆ π I := stoppingParent_mono (hForest i) hRmem (hAi I hI) hRI
  have hParentRJ (J : Rectangle d) (hJ : J ∈ W) : π R ⊆ π J :=
    stoppingParent_mono (hForest i) hRmem (hAi J (hWG hJ)) (hRJ J hJ)
  have hParentIJ (J : Rectangle d) (hJ : J ∈ W) : π I ⊆ π J := by
    have hxIJ : block x i ∈ cubeIco (I i) ∩ cubeIco (J i) :=
      ⟨mem_rectangleIco_iff_block.1 hx.2 i, mem_rectangleIco_iff_block.1 (hWinfo J hJ).2.1 i⟩
    exact ((hForest i).label_le_iff_parent_subset _ (hAi I hI) _ (hAi J (hWG hJ)) _ hxIJ).1
      ((hWinfo J hJ).2.2 i)
  have hParentIR : π I ⊆ π R := by
    change π I ⊆ stoppingParent (A i) (ρ i) (cubeIco (R i))
    rw [hRJ₀]
    rcases Finset.mem_insert.1 hJ₀ with rfl | hJ₀
    · exact Subset.rfl
    · exact hParentIJ J₀ hJ₀
  have hParentEq : π R = π I := Subset.antisymm hParentRI hParentIR
  have hParentInter : π R = π I ∩ (⋂ J ∈ W, π J) := by
    apply Subset.antisymm
    · intro y hy
      exact ⟨hParentRI hy, mem_iInter.2 fun J => mem_iInter.2 fun hJ => hParentRJ J hJ hy⟩
    · exact inter_subset_left.trans hParentIR
  exact ⟨hRmem, (hRcoord i).2, hParentInter, hParentEq,
    (hForest i).density_le_four_of_parent_eq _ (hAi I hI) _ hRmem hParentEq.symm,
    setDensity_fibreSet_inter_rectangleIco hx.2 E i (ν i) hRI,
    setDensity_fibreSet_inter_rectangleIco hx.2 E i (ν i) Subset.rfl⟩

end
end Zygmund.HalfOpen.Density
