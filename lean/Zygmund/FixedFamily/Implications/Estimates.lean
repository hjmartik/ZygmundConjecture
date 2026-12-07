module

public import Zygmund.FixedFamily.Implications.UpperRows
public import Zygmund.FixedFamily.Implications.LowerWitnesses

/-!
# Estimates for the dyadic classes and lower-bound examples

The table of dyadic classes concerns `m ≥ 2` parameters, `1 ≤ k < m`
in the last row and `m = 4` in the coupled row. The estimates follow from
`jmzEndpoint`, `fullGridStrong`, `weaklyIncomparableStrong` and three estimates for the
last three rows. `jmzEndpoint` proves the Jessen–Marcinkiewicz–Zygmund estimate cited in the
source. `Zygmund.DyadicFamilies.EstimateImplications.RectangleEstimates` supplies the three estimates from the dyadic proofs and
gives the unconditional table.

The sharpness statements follow from their lower-bound witnesses through
`LowerBoundTransfers` and `ClassInclusionTransfer`. The scalar endpoint sharpness for
incomparable families uses only `ClassInclusionTransfer`. The witnesses proved here are:
* the full-grid and fixed-factor strong lower bounds, using the one-parameter lower bound
  in `Continuous.fixedFactorLower`;
* the fixed-volume endpoint example proved in the volume-one rectangle example and its extension
  by fixed factors to the coordinate-subset class, with all `m` block dimensions equal to `1`;
* the sparse examples for `m ≥ 3`.

The two-parameter sparse lower bound for incomparable families, from Rey’s examples, appears as a hypothesis. The arbitrary-dimension endpoint conclusion uses the corresponding lower-bound hypothesis.

-/

@[expose] public section

namespace Zygmund.DyadicFamilies.EstimateImplications

noncomputable section

/-- The estimates by dyadic class follow from the signed endpoint, the coupled endpoint and strong estimates,
and the strong estimate under an exclusion on each set of `k + 1` coordinates. These
hypotheses are the Lebesgue estimates uniform in the grid and family for rows 3–5.
`dyadicClassesTableFromClassEstimates` obtains rows 1–2 from `jmzEndpoint`, `fullGridStrong` and
`weaklyIncomparableStrong`, and obtains the derived columns of rows 3–5 from the hypotheses. -/
theorem dyadicClassesTable_of_remaining :
    SignedEndpoint → CoupledEstimates → SubsetExclusionStrong → DyadicClassesTable :=
  fun hSigned hCoupled hSub =>
    dyadicClassesTableFromClassEstimates jmzEndpoint fullGridStrong weaklyIncomparableStrong
      hSigned hCoupled hSub

/-- Sharpness for all dyadic rectangles. -/
theorem fullGridSharpness : FullGridSharpness :=
  fullGridSharpnessOfWitness fullGridStrong fullGridStrongLower

/-- Sharpness for incomparable and weakly incomparable families, `m ≥ 3`: strong and sparse
powers, from the sparse examples. -/
theorem incomparableSharpness : IncomparableSharpness :=
  incomparableSharpnessOfWitness incomparableExponentialLower

/-- The fixed-volume example gives endpoint sharpness for incomparable and weakly
incomparable families with scalar factors. -/
theorem incomparableEndpointSharpness : IncomparableEndpointSharpness :=
  incomparableEndpointSharpnessOfWitness incomparableEndpointLower

/-- Sharpness for families weakly incomparable with signs. -/
theorem signedSharpness : SignedSharpness :=
  signedSharpnessOfWitness fullGridStrong signedStrongLower

/-- Sharpness of the strong and sparse powers for coupled families. -/
theorem coupledSharpness : CoupledSharpness :=
  coupledSharpnessOfWitness fullGridStrong coupledStrongLower

/-- Sharpness of the strong and sparse powers under an exclusion on every `k + 1`
coordinates. -/
theorem subsetExclusionSharpness : SubsetExclusionSharpness :=
  subsetExclusionSharpnessOfWitness fullGridStrong subsetExclusionStrongLower

/-- **Sharpness of the table** from the two-parameter sparse lower bound for
incomparable families, from Rey’s example. That hypothesis is itself a component
of the conclusion (the exponential part of `DyadicClassesSharpnessTwoParameter`). The rest of
the two-parameter part is derived from it through `dyadicClassesSharpnessTwoParameterOfRey`
and is not proved unconditionally: the strong lower bounds for incomparable and weakly
incomparable families, and the exponential lower bound for weakly incomparable families.
All other parts are proved. The endpoint lower bounds in `FullGridSharpness` and
`SignedSharpness` hold for every vector of positive block dimensions. The incomparable
endpoint part `IncomparableEndpointSharpness` and the coordinate-subset endpoint part
`SubsetExclusionEndpointLower` are for scalar factors only. -/
theorem dyadicClassesSharpness_of_rey :
    ReyTwoParameterExponentialLower → DyadicClassesSharpness := fun hRey =>
  ⟨fullGridSharpness, incomparableSharpness, incomparableEndpointSharpness,
    dyadicClassesSharpnessTwoParameterOfRey hRey, signedSharpness, coupledSharpness,
    subsetExclusionSharpness, subsetExclusionEndpointLower⟩

/-- The incomparable and coordinate-subset endpoint lower bounds in arbitrary positive
block dimensions are the first and third parts of `DyadicClassesSharpnessBlocks`, up to
binder order and a redundant dimension hypothesis. The second part, for weakly
incomparable families, follows from the first by class inclusion. -/
theorem dyadicClassesSharpnessBlocks_of_witnesses :
    IncomparableEndpointLowerBlocks → SubsetExclusionEndpointLowerBlocks →
      DyadicClassesSharpnessBlocks :=
  dyadicClassesSharpnessBlocksOfWitnesses

end

end Zygmund.DyadicFamilies.EstimateImplications
