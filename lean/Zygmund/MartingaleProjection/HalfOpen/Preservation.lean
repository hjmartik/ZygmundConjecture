module

public import Zygmund.MartingaleProjection.HalfOpen.Definitions
public import Zygmund.MaximalEstimates.Dyadic.Projection

namespace Zygmund.HalfOpen.Projection

/-- Preservation on an arbitrary finite-grid test rectangle in the right-closed representation. -/
public theorem testRectanglePreservationIoc : TestRectanglePreservationIoc := by
  open scoped BigOperators Classical in
  open Zygmund.RectangleGeometry Zygmund.Dyadic.Specification
    Zygmund.Dyadic Zygmund.Dyadic.Geometry in
  · intro m d _hm hd D I k f hset G hG R hR havoidG
    choose l hI hcut using hset.top
    let N := fun i => (l i + k).toNat
    have hfl : ProductLeafConstant I N f :=
      (constantOnBottomRectangles_iff D hI hcut f).mp hset.const
    let u := finiteInput I N f hfl
    have hu : u.1 = f := finiteInput_eq I N f hfl hset.support
    have hfinite := Projection.finite_of_subset_finiteRectangles D hd hI hcut hG
    let g := hfinite.toFinset
    have hg : (g : Set (Rectangle d)) = G := hfinite.coe_toFinset
    have hRd : ∀ i, R i ∈ descendants (I i) (N i) := by
      rw [Projection.finiteRectangles_eq_productDescendants D hd hI hcut] at hR
      exact Projection.mem_productDescendants.mp hR
    -- Every subtracted difference `Δ_L` (`L ⊂ J ∈ G`) has zero average on `R`.
    have hzero : (∑ L ∈ Projection.removedIndices I N g,
        productAverageMap Finset.univ R * productDifferenceMap Finset.univ L) = 0 := by
      apply Finset.sum_eq_zero
      intro L hL
      obtain ⟨hLint, J, hJg, hLJ⟩ := Finset.mem_filter.mp hL
      have havoidL : ∃ i, ¬ R i < L i := by
        by_contra! hstrict
        have hJG : J ∈ G := by
          rw [← hg]
          exact hJg
        exact havoidG J hJG (fun i => lt_of_lt_of_le (hstrict i) (hLJ i))
      obtain ⟨i, hi⟩ := havoidL
      apply productAverageMap_mul_full_difference_eq_zero I N Finset.univ R L
        (fun j _ => hRd j)
      · intro j
        exact interior_subset_descendants (I j) (N j)
          ((Projection.mem_productInterior.mp hLint) j)
      · exact ⟨i, Finset.mem_univ i, hd i, hi⟩
    have hpres :
        productAverageMap Finset.univ R * Projection.finiteProjectionMap I N g =
          productAverageMap Finset.univ R := by
      calc
        _ = productAverageMap Finset.univ R -
            ∑ L ∈ Projection.removedIndices I N g,
              productAverageMap Finset.univ R * productDifferenceMap Finset.univ L := by
          apply LinearMap.ext
          intro v
          simp only [Projection.finiteProjectionMap, mul_apply_eq_comp, LinearMap.sub_apply,
            one_apply_eq_self, map_sub, map_sum, LinearMap.sum_apply]
        _ = _ := by
          rw [hzero]
          apply LinearMap.ext
          intro v
          simp
    have hproj : projection D I k G f = (Projection.finiteProjectionMap I N g u).1 := by
      simpa only [hu, hg] using Projection.projection_eq_finiteProjectionMap D hd hI hcut g u
    calc
      fullAverage R (projection D I k G f) =
          (productAverageMap Finset.univ R (Projection.finiteProjectionMap I N g u)).1 := by
        rw [hproj, fullAverage_eq_productAverageMap]
      _ = (productAverageMap Finset.univ R u).1 :=
        congrArg (fun T : Module.End ℝ (boundedMeasurableFunctions d) => (T u).1) hpres
      _ = fullAverage R f := by
        simpa only [hu] using (fullAverage_eq_productAverageMap R u).symm

end Zygmund.HalfOpen.Projection
