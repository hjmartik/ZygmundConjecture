module

import Zygmund

open Zygmund.Specification Zygmund.Statements Zygmund.Proofs

example : Zygmund.Statements.ZygmundConjecture := zygmundConjecture
example : Zygmund.Statements.ReyMaximalAndSparseOverlap := reyMaximalAndSparseOverlap
example : Zygmund.Statements.ReyMaximalAndSparseOverlap := reyMaximalAndSparseOverlapByMartingales
example : Zygmund.Statements.ReyMaximalAndSparseOverlap := reyMaximalAndSparseOverlapByCounting
example : Zygmund.Statements.DyadicZygmundEndpoint :=
  dyadicZygmundEndpointOfOverlap reyMaximalAndSparseOverlap.overlap
example : DyadicZygmundEndpointForRectangularWeights := dyadicZygmundEndpointByCounting
example (dyadic : DyadicZygmundEndpointForRectangularWeights) : Zygmund.Statements.ZygmundConjecture :=
  zygmundConjectureOfDyadic dyadic
example : Zygmund.Statements.ZygmundConjecture := zygmundConjectureBySlicing
example : Zygmund.Statements.SingletonSignDyadicEndpoint := singletonSignDyadicEndpoint
example : Zygmund.Statements.SeparatelyMonotoneMaximalBounds := separatelyMonotoneMaximalBounds
example : Zygmund.Statements.SignedDyadicMaximalBounds := signedDyadicMaximalBounds
example : Zygmund.Statements.MaximalCountingPrinciple := maximalCountingPrinciple
example : Zygmund.Statements.DependentSideMaximalBounds := dependentSideMaximalBounds
example : Zygmund.Statements.LacunaryVolumeOneMaximalBounds := lacunaryVolumeOneMaximalBounds

example {n : ℕ} (D : HalfOpenGrid n) :
    Zygmund.Proofs.Supporting.countingGrid D = D.toProofGrid := rfl

example {m : ℕ} {d : Fin m → ℕ} (D : ∀ i, HalfOpenGrid (d i)) :
    Zygmund.Proofs.sideGrid D = fun i => (D i).toProofGrid := rfl

example : IndependentSideWidthCount := Zygmund.Proofs.independentSideWidthCount
example : IndependentSideWidthCount := Zygmund.Proofs.Supporting.independentSideWidthCount
example : DyadicFreeSideLowerBounds := Zygmund.Proofs.FamilyEstimates.freeSideLower.dyadic
example : IntegerStrongGrowth := IntegerPowers.integerStrongGrowth
example : IntegerPowers.SideLengthPowerTheorem := IntegerPowers.sideLengthPowerTheorem
example : IntegerPowers.MissingLabelBound := IntegerPowers.missingLabelBound
