module

public import Zygmund.DyadicFamilies.Slicing
import Zygmund.Slicing.Graph

/-! # The weighted dyadic graph estimate by slicing -/

open Finset MeasureTheory
open scoped BigOperators
open Zygmund.RectangleGeometry Zygmund.Weighted
open Zygmund.DyadicFamilies
open Zygmund.DyadicFamilies.FixedFamily (EndpointEstimate)

namespace Zygmund.WeightedFamilies

/-- The dyadic Zygmund estimate by slicing on half-open grids. The graph has a singleton sign group at
the coordinate of the slice, and the constant depends only on the block count,
total dimension and slice weight parameters. -/
public theorem dyadicGraphEndpoint_slicing_uniform {n : ℕ} (hn : 2 ≤ n)
    (totalDim : ℕ) (s A : ℝ) (hs : 1 < s) :
    ∃ C : ℝ, ∀ (d : Fin (n + 1) → ℕ), (∀ i, 0 < d i) → ∑ i, d i = totalDim →
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (Φ : (Fin n → ℤ) → ℤ) (j : Fin (n + 1)),
        (((∀ i, Slicing.NondecreasingInVariable Φ i) ∧ j = Fin.last n) ∨
          ∃ i : Fin n, j = i.castSucc ∧ Slicing.NondecreasingInVariable Φ i ∧
            ∀ i' : Fin n, i' ≠ i → Slicing.NonincreasingInVariable Φ i') →
        ∀ w : Point d → ℝ, (∀ᵐ x ∂volume, 0 < w x) → LocallyIntegrable w volume →
          Slicing.SliceCoordinateWeight j s A w →
          EndpointEstimate (weightedMeasure w) rectangleIco
            (dyadicZygmundRectangles (fun i => (D i).toCubeGrid) Φ) ((n : ℝ) - 1) C := by
  classical
  obtain ⟨C, hC⟩ := singletonEndpoint_uniform hn totalDim s A hs
  refine ⟨C, fun d hd hdim D Φ j hΦ w hw hloc hslice => ?_⟩
  let D' := fun i => (D i).toCubeGrid
  refine hC d hd hdim j D w hw hloc hslice (dyadicZygmundRectangles D' Φ)
    (Slicing.dyadicZygmundRectangles_subset_gridRectangles D' Φ) ?_
  rcases hΦ with ⟨hmono, rfl⟩ | ⟨i, rfl, hmono, hanti⟩
  · have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hG := signedGraph n d D' Φ univ hd univ_nonempty
      (fun i _ a x y hxy => hmono i a hxy) (by simp)
    have hsign : (univ : Finset (Fin n)).map Fin.castSuccEmb = {Fin.last n}ᶜ := by
      ext i
      exact Fin.lastCases (by simp [Fin.castSucc_ne_last]) (fun j => by simp) i
    exact Or.inr (hsign ▸ hG)
  · have hG := signedGraph n d D' Φ {i} hd (singleton_nonempty i)
      (by
        intro j hj
        obtain rfl := mem_singleton.mp hj
        exact hmono)
      (fun j hj => hanti j (by simpa using hj))
    exact Or.inl (by simpa using hG)

end Zygmund.WeightedFamilies
