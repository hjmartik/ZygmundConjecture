module

public import Zygmund.Statements.MainStatements
import Zygmund.Proofs.LastSliceWeight

/-! # The dyadic Zygmund endpoint for rectangular weights

The last coordinate has negative sign and all free coordinates have positive sign.
A rectangular weight bound gives the same bound on almost every complementary slice. -/

namespace Zygmund.Proofs

open Zygmund.Specification Zygmund.Statements
open scoped BigOperators

/-- The last-coordinate dyadic endpoint under a rectangular weight bound on the full space. -/
@[expose] public def DyadicZygmundEndpointForRectangularWeights : Prop :=
  ∀ n N : ℕ, 2 ≤ n → ∀ s A : ℝ, 1 < s → ∃ C > (0 : ℝ),
    ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d)), E ⊆ halfOpenGridRectangles D →
    SignedWeaklyIncomparable E ({Fin.last n}ᶜ) →
    ∀ w : Point d → ℝ, IsWeight w → ApBound s A w →
      EndpointEstimate (weightedMeasure w) rectangleIco E (n - 1 : ℕ) C

/-- Apply the dyadic slicing estimate using the inherited characteristic on the last slices. -/
public theorem dyadicZygmundEndpointForRectangularWeightsOfSliceBound
    (dyadic : DyadicZygmundEndpoint) : DyadicZygmundEndpointForRectangularWeights := by
  intro n N hn s A hs
  obtain ⟨C, hC, hend⟩ := dyadic n N hn s A hs
  refine ⟨C, hC, ?_⟩
  intro d hd hN D E hE hsign w hw hA
  exact hend d hd hN D E hE hsign w hw (sliceApBoundAtLast_of_apBound (by omega) hd hs hw hA)

end Zygmund.Proofs
