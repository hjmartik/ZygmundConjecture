module

public import Zygmund.DependentSides.MonotoneChains.Propagation
public import Zygmund.DyadicFamilies.EstimateImplications

/-! # Coupled chains on the product domains in the common exclusion for successive monotone dependence -/

open Set
open Zygmund.RectangleGeometry Zygmund.DyadicFamilies
open Zygmund.DyadicFamilies.HalfOpen.Chains.Definitions
open Zygmund.DyadicFamilies.HalfOpen.Chains.Coupled

namespace Zygmund.WeightedFamilies.Dyadic

/-- Separate monotonicity on each link's product domain gives the one-change
order for the real tuples and for dyadic rectangles with those integer scales. -/
public theorem coupledChain_on_product {r : ℕ} (U : Set (Fin (r + 2) → ℝ))
    (χ : Fin r → ℝ × ℝ → ℝ) (A B : Fin r → Set ℝ)
    (hdom : ∀ j, attainedInputs U j ⊆ A j ×ˢ B j)
    (hrel : ∀ u ∈ U, ∀ j : Fin r,
      u (chainCoord r j.succ) = χ j (u (chainCoord r j.castSucc), u 1))
    (h₁ : ∀ j, ∀ b ∈ B j, MonotoneOn (fun a => χ j (a, b)) (A j))
    (h₂ : ∀ j, ∀ a ∈ A j, MonotoneOn (fun b => χ j (a, b)) (B j)) :
    TuplesAtMostSignChanges U (chainOrder r) 1 ∧
    ∀ (d : Fin (r + 2) → ℕ), (∀ i, 0 < d i) → ∀ (D : ∀ i, HalfOpenGrid (d i))
      (Γ : Set (Fin (r + 2) → ℤ)), (∀ γ ∈ Γ, (fun i => (γ i : ℝ)) ∈ U) →
      FamilyAtMostSignChanges (scaleRectangles (fun i => (D i).toCubeGrid) Γ) (chainOrder r) 1 := by
  have hchain : IsCoupledChainOn U χ := by
    refine ⟨hrel, ?_⟩
    intro j p hp q hq hle
    have hp' := hdom j hp
    have hq' := hdom j hq
    exact (h₁ j p.2 hp'.2 hp'.1 hq'.1 hle.1).trans (h₂ j q.1 hq'.1 hp'.2 hq'.2 hle.2)
  have hsign := coupledChain_tuplesAtMostSignChanges hchain
  refine ⟨hsign, ?_⟩
  intro d hd D Γ hΓ
  exact scaleRectangles_atMostSignChanges_of_strictMono hd
    (fun _ _ _ h => Int.cast_lt.2 h) hΓ hsign _ Subset.rfl

end Zygmund.WeightedFamilies.Dyadic
