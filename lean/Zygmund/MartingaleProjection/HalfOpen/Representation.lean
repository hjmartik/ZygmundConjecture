module

public import Zygmund.MartingaleProjection.HalfOpen.Reflection
public import Zygmund.MartingaleProjection.HalfOpen.Family
public import Zygmund.MartingaleProjection.HalfOpen.Averaging
public import Zygmund.MaximalEstimates.Dyadic.Projection

namespace Zygmund.HalfOpen.Projection

/-- The signed formula on the enlarged half-open family and the two preservation conclusions. -/
public theorem enlargedSignedRepresentationAndPreservationIco :
    EnlargedSignedRepresentationIco ∧ TestRectanglePreservationIco ∧ AveragingRectanglePreservationIco := by
  open Zygmund.Dyadic.Specification Zygmund.DyadicFamilies.HalfOpen.Measures in
  open scoped BigOperators in
  · refine ⟨?_, testRectanglePreservationIco_of_Ioc testRectanglePreservationIoc,
      averagingRectanglePreservationIco⟩
    intro m d hm hd D hD I k f hF G hG R hR x hx
    dsimp only
    -- Transport the finite setting, projection, rectangle membership, and partial averages via reflection.
    obtain ⟨hF', hG', hproj, hmem, hpart⟩ := finiteProjectionReflection D hD I k f hF G hG
    have hB := averagingFamilyReflection D hD I k G
    -- Map `R ∈ G ∪ ℬ` and `x ∈ R` into the reflected `(lower, upper]` enlarged family.
    have hR' : reflectRect R ∈ (reflectRect '' G) ∪
        averagingRectangles (fun i => reflectGrid (D i) (hD i)) (reflectRect I) k (reflectRect '' G) := by
      rcases hR with hRG | hRB
      · exact Or.inl ⟨R, hRG, rfl⟩
      · refine Or.inr ?_
        rw [← hB]
        exact ⟨R, hRB, rfl⟩
    have hx' : -x ∈ productRectangle (reflectRect R) := (hmem R x).1 hx
    -- Apply the `(lower, upper]` enlarged-family signed representation (the formula in fewer coordinates on the enlarged family) on the reflected data.
    have hrep := (Zygmund.DyadicFamilies.Maximal.representation m hm d hd
      (fun i => reflectGrid (D i) (hD i)) (reflectRect I) k (fun y => f (-y))
      hF' (reflectRect '' G) hG').1 (reflectRect R) hR' (-x) hx'
    have hlhs :
        fullAverageIco R (projectionIco D I k G f) x =
          fullAverage (reflectRect R)
            (projection (fun i => reflectGrid (D i) (hD i)) (reflectRect I) k
              (reflectRect '' G) (fun y => f (-y))) (-x) := by
      change partialAverageIco Finset.univ R (projectionIco D I k G f) x =
        partialAverage Finset.univ (fun i => reflectRect R i)
          (projection (fun i => reflectGrid (D i) (hD i)) (reflectRect I) k
            (reflectRect '' G) (fun y => f (-y))) (-x)
      rw [hpart Finset.univ R (projectionIco D I k G f) x, hproj]
    calc
      fullAverageIco R (projectionIco D I k G f) x
          = fullAverage (reflectRect R)
              (projection (fun i => reflectGrid (D i) (hD i)) (reflectRect I) k
                (reflectRect '' G) (fun y => f (-y))) (-x) := hlhs
      _ = ∑ A ∈ (Finset.univ : Finset (Fin m)).ssubsets,
            (-1 : ℝ) ^ (m + 1 + A.card) *
              partialAverage A (fun i => reflectRect R i)
                (projection (fun i => reflectGrid (D i) (hD i)) (reflectRect I) k
                  (reflectRect '' G) (fun y => f (-y))) (-x) := hrep
      _ = ∑ A ∈ (Finset.univ : Finset (Fin m)).ssubsets,
            (-1 : ℝ) ^ (m + 1 + A.card) *
              partialAverageIco A R (projectionIco D I k G f) x := by
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [hpart A R (projectionIco D I k G f) x, hproj]

end Zygmund.HalfOpen.Projection
