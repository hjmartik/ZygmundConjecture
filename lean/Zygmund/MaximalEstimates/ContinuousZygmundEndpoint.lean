module

public import Zygmund.Specification.Main.ZygmundAndRey
import Zygmund.DyadicFamilies.Slicing

namespace Zygmund.Proofs.FamilyEstimates

/-- The continuous Zygmund endpoint and its Lebesgue lower bound. -/
public theorem zygmundConjecture : Zygmund.Specification.LebesgueZygmundConjecture := by
  classical
  -- The two representations of the graph family `𝓡_φ` agree.
  have hzr : ∀ {n : ℕ} (d : Fin (n + 1) → ℕ) (φ : Zygmund.Specification.SideLengthMap n),
      Zygmund.Specification.zygmundRectangles d φ = Zygmund.RectangleGeometry.zygmundRectangles d φ := by
    intro n d φ
    ext R
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, hs⟩
      exact ⟨s, hs⟩
    · rintro ⟨s, hs⟩
      exact ⟨_, ⟨s, rfl⟩, hs⟩
  -- The logarithmic power `m - 2 = n - 1`, as a real number.
  have hcast : ∀ n : ℕ, 2 ≤ n → ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    intro n hn
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  refine ⟨?_, ?_⟩
  · -- Upper bound: slicing (the weighted dyadic Zygmund endpoint) on the shifted grids, transferred to
    -- The continuous graph family (the transfer of dyadic maximal estimates), with one constant at
    -- fixed total dimension.
    intro n N hn
    obtain ⟨⟨C, hC⟩, _⟩ := Zygmund.WeightedFamilies.zygmund_slicing_uniform hn N
    refine ⟨max C 1, lt_max_of_lt_right one_pos, fun d hd hN φ hφ => ?_⟩
    have h := hC d hd hN φ (fun i => hφ i)
    rw [hcast n hn, hzr d φ]
    intro f hf lam hlam
    exact (h f hf lam hlam).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl)
  · -- Sharpness: the `m - 1` free sides force `m - 2` logarithms (the lower bound from the free sides).
    intro n hn d hd φ hφ α B hα _ hE
    obtain ⟨_, hlow⟩ := Zygmund.WeightedFamilies.zygmund_slicing_uniform hn (∑ i, d i)
    rw [hcast n hn]
    rw [hzr d φ] at hE
    exact hlow d hd rfl φ (fun i => hφ i) α B hα hE

end Zygmund.Proofs.FamilyEstimates
