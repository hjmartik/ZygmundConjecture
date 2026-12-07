module

public import Zygmund.Counting.SignedCounts.FullGrid
public import Zygmund.Counting.Counts.Rescaling
public import Zygmund.Counting.Counts.Footprints
public import Zygmund.Counting.Counts.Antichain

open Zygmund.RectangleGeometry
open Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection

namespace Zygmund.HalfOpen.Counts

/-- The independent-coordinate bound in the comparison and projection of label counts. The last coordinate ranges
over all cubes of its dyadic grid at every integer scale. -/
public theorem independentCoordinateWidth {n : ℕ} (_hn : 1 ≤ n)
    (d : Fin (n + 1) → ℕ) (_hd : ∀ i, 0 < d i) (D : ∀ i, CubeGrid (d i))
    (E' : Set (Rectangle (fun i : Fin n => d i.castSucc)))
    (_hE : E' ⊆ gridRectangles (fun i : Fin n => D i.castSucc)) (T : ℕ) :
    pairwiseWidthCount
      {R : Rectangle d | initialProjection R ∈ E' ∧
        ∃ k : ℤ, R (Fin.last n) ∈ (D (Fin.last n)).cubes k} T ≤
      pairwiseDistinctCount E' T := by
  refine pairwiseWidthCount_le fun H r hadm => ?_
  -- Step 1: Project the finite pairwise-intersecting family and restrict labels to the first `n` coordinates.
  obtain ⟨hadm', himg⟩ := projectedLabelling E' (D (Fin.last n)) H r hadm
  -- Step 2: Bound the antichain width of `r(H)` by the cardinality of its projection `π(r(H))`.
  have hwidth := width_le_card_projected (Zygmund.DyadicFamilies.LabelCounting.labelImage r H)
  -- Step 3: Identify `#π(r(H)) = #r'(H')` via the projected label-image equality.
  have hcard := congrArg Finset.card himg.symm
  -- Step 4: Bound `#r'(H')` by `N_{E'}(T)` from admissibility of `(H', r')`.
  have hcount := card_labelImage_le_pairwiseDistinctCount hadm'
  exact (hwidth.trans_eq hcard).trans hcount

end Zygmund.HalfOpen.Counts
