module

public import Zygmund.Definitions.Dyadic
public import Zygmund.DyadicFamilies.EstimateImplications

/-! # Half-open product grids -/

/-- The grid used in the dyadic estimates has the same cubes at each scale,
the same half-open partitions and the same nesting relation. -/
@[expose] public def Zygmund.Specification.HalfOpenGrid.toProofGrid {n : ℕ}
    (D : Zygmund.Specification.HalfOpenGrid n) : Zygmund.DyadicFamilies.HalfOpenGrid n :=
  ⟨D.cubes, D.side_length, D.pairwise_disjoint, D.covers, D.nested⟩

/-- The grid conversion used in the stopping-label estimates. -/
public abbrev Zygmund.Proofs.Supporting.countingGrid {d : ℕ} (D : Zygmund.Specification.HalfOpenGrid d) :=
  D.toProofGrid

/-- Convert the coordinate grids used in the side-length estimates. -/
public abbrev Zygmund.Proofs.sideGrid {m : ℕ} {d : Fin m → ℕ}
    (D : ∀ i, Zygmund.Specification.HalfOpenGrid (d i)) :=
  fun i => (D i).toProofGrid
