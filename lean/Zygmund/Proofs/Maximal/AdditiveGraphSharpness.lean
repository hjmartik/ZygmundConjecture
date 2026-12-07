module

import Zygmund.Proofs.GridConversions
public import Zygmund.Specification.WeaklyIncomparable
import Zygmund.SparseOverlap.Sharpness.SparseGrowth

/-! # Sharpness of sparse overlap on the additive graph -/

open Zygmund.Specification

namespace Zygmund.Proofs

public theorem additiveGraphSparseSharpness : AdditiveGraphSparseSharpness := by
  intro n hn d hd D η hη hη₁
  let H : ∀ i, Zygmund.DyadicFamilies.HalfOpenGrid (d i) := fun i =>
    (D i).toProofGrid
  obtain ⟨G, bound, divergence⟩ :=
    Zygmund.WeightedFamilies.phiSparseSharpnessIco n hn d hd H η hη hη₁
  refine ⟨G, fun N hN => ?_, divergence⟩
  obtain ⟨hfamily, hinc, hsp, hshadow⟩ := bound N hN
  refine ⟨fun R hR => ?_, hinc, hsp, hshadow⟩
  obtain ⟨k, hk⟩ := hfamily hR
  exact ⟨_, ⟨k, rfl⟩, hk⟩

end Zygmund.Proofs
