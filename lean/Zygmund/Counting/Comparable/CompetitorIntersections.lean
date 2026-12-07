module

public import Zygmund.Counting.Comparable.Intersection
import Zygmund.Counting.SignedCounts.Intersection
import Zygmund.FixedFamily.Exhaustion.SparseLimits

open MeasureTheory Set
open scoped Classical ENNReal

public section

namespace Zygmund.HalfOpen.Density

open Zygmund.RectangleGeometry
open Zygmund.DyadicFamilies (HalfOpenGrid halfOpenGridRectangles rectangleIco_subset_iff)
open Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection
open Zygmund.DyadicFamilies.HalfOpen.Exhaustion.SparseLimits (rectangleIco_injective)

variable {m : ℕ} {d : Fin m → ℕ}

/-- Every nonempty competitor intersection is dyadic and is contained in
the fixed top rectangle. -/
theorem competitorIntersection_admissible {D : ∀ i, HalfOpenGrid (d i)}
    {I R : Rectangle d} {H : Finset (Rectangle d)} {n : ℕ}
    (hI : I ∈ halfOpenGridRectangles D) (hH : (H : Set (Rectangle d)) ⊆ halfOpenGridRectangles D)
    (hR : R ∈ competitorIntersections I H n) :
    R ∈ halfOpenGridRectangles D ∧ ∀ i, R i ≤ I i := by
  obtain ⟨⟨x, hx⟩, W, hWH, _, hEq⟩ := hR
  let S := insert I W
  have hxS : ∀ J ∈ S, x ∈ rectangleIco J := by
    rw [hEq] at hx
    intro J hJ
    rcases Finset.mem_insert.1 hJ with rfl | hJ
    · exact hx.1
    · exact mem_iInter.1 (mem_iInter.1 hx.2 J) hJ
  have hSD : (S : Set (Rectangle d)) ⊆ gridRectangles (fun i => (D i).toCubeGrid) := by
    intro J hJ
    rcases Finset.mem_insert.1 hJ with rfl | hJ
    · exact hI
    · exact hH (hWH hJ)
  obtain ⟨P, hPmem, hPleast⟩ := exists_smallest_cube_product hSD
    (fun J hJ K hK => ⟨x, hxS J hJ, hxS K hK⟩) ⟨I, Finset.mem_insert_self I W⟩
  have hPR : rectangleIco P = rectangleIco R := by
    refine Subset.antisymm ?_ ?_
    · rw [hEq]
      intro y hy
      exact ⟨(hPleast I (Finset.mem_insert_self I W)).2.1 hy,
        mem_iInter.2 fun J => mem_iInter.2 fun hJ =>
          (hPleast J (Finset.mem_insert_of_mem hJ)).2.1 hy⟩
    · rw [hEq]
      intro y hy i
      obtain ⟨J, hJ, hPJ⟩ := Finset.mem_image.1 (hPmem i)
      have hyJ : y ∈ rectangleIco J := by
        rcases Finset.mem_insert.1 hJ with rfl | hJ
        · exact hy.1
        · exact mem_iInter.1 (mem_iInter.1 hy.2 J) hJ
      rw [← hPJ]
      exact hyJ i
  have hP_eq_R := rectangleIco_injective hPR
  subst R
  refine ⟨fun i => ?_, rectangleIco_subset_iff.1 ((hPleast I (Finset.mem_insert_self I W)).2.1)⟩
  obtain ⟨J, hJ, hPJ⟩ := Finset.mem_image.1 (hPmem i)
  rw [← hPJ]
  exact hSD hJ i

/-- On a cube of positive finite mass the real density casts to its
extended nonnegative quotient. -/
theorem ofReal_setDensity_eq_div {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (F P : Set Y) (hPos : 0 < ν P) (hFin : ν P ≠ ⊤) :
    ENNReal.ofReal (setDensity ν F P) = ν (F ∩ P) / ν P := by
  have hNum : ν (F ∩ P) ≠ ⊤ := ne_top_of_le_ne_top hFin (measure_mono inter_subset_right)
  unfold setDensity
  change ENNReal.ofReal ((ν (F ∩ P)).toReal / (ν P).toReal) = _
  rw [ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hPos.ne' hFin),
    ENNReal.ofReal_toReal hNum, ENNReal.ofReal_toReal hFin]

end Zygmund.HalfOpen.Density
