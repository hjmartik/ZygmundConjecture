module

public import Zygmund.MartingaleProjection.HalfOpen.AveragesAndReflection
public import Zygmund.MartingaleProjection.HalfOpen.HalfOpenTransport
public import Zygmund.MartingaleProjection.HalfOpen.Preservation

namespace Zygmund.HalfOpen.Projection

/-- The arbitrary-test-rectangle identity applies to every averaging rectangle. -/
public theorem averagingRectanglePreservationIco :
    AveragingRectanglePreservationIco := by
  open BoxIntegral Zygmund.RectangleGeometry Zygmund.DyadicFamilies.Maximal
    Zygmund.DyadicFamilies.HalfOpen.Measures in
  · intro m d hm hd D hIco I k f hF G hG R hR
    refine testRectanglePreservationIco_of_Ioc testRectanglePreservationIoc
      hm hd D hIco I k f hF G hG R hR.1 ?_
    -- No member of `G` strictly contains an averaging rectangle in every coordinate.
    intro J hJ hstrict
    have hsub : ∀ i, (R i : Set (Fin (d i) → ℝ)) ⊆ J i := fun i => by
      have hneg : reflectBox (R i) ≤ reflectBox (J i) := by
        rw [← Box.coe_subset_coe, coe_reflectBox, coe_reflectBox]
        exact Set.neg_subset_neg.2 (hstrict i).subset
      rw [Box.coe_subset_coe, Box.le_iff_bounds]
      rw [Box.le_iff_bounds] at hneg
      exact ⟨neg_le_neg_iff.1 hneg.2, neg_le_neg_iff.1 hneg.1⟩
    obtain ⟨i, hi⟩ := averaging_exclusion D I k G R hR J hJ hsub
    exact (hstrict i).ne (congrArg cubeIco hi)

end Zygmund.HalfOpen.Projection
