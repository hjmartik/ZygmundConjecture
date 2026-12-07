module

public import Zygmund.Weights.SliceHalo

/-!
# The Córdoba–Fefferman selection

For `m=n+1 ≥ 2`, pass to the inclusion-maximal members of the finite
family. These members are incomparable and preserve the shadow and the
slice shadows. List them without repetition in nonincreasing order of
the last side length, and include `I_j` when
`|A_j| ≤ |I_j'|/2`.

The selected family and its slices are `1/2`-sparse. The full and slice
shadows of the original family lie in the corresponding maximal halos
of the selection.
-/

open MeasureTheory
open scoped ENNReal

namespace Zygmund.Weighted

open Zygmund.RectangleGeometry

public section

/-- For `m=n+1 ≥ 2`, the Córdoba–Fefferman selection gives an
incomparable `1/2`-sparse subfamily of a finite grid family. Its slices
are `1/2`-sparse and its full and slice maximal halos cover the
corresponding original shadows. -/
theorem cordobaFeffermanSelection {n : ℕ} (_hn : 1 ≤ n) (d : Fin (n + 1) → ℕ) :
    CordobaFeffermanSelection d := by
  intro _ D F hFD hF
  obtain ⟨l, hl, hmem, hsort⟩ := exists_list_sorted_lastSide (maximalMembers_finite hF)
  have hlF : ∀ I ∈ l, I ∈ F := fun I hI => maximalMembers_subset F ((hmem I).1 hI)
  have hgrid : ∀ I ∈ l, I ∈ gridRectangles D := fun I hI => hFD (hlF I hI)
  refine ⟨greedySelection l, fun I hI => hlF I (mem_of_mem_greedySelection hI), ?_,
    sparse_greedySelection D hl hsort hgrid,
    sparse_sliceFamily_greedySelection D hl hsort hgrid,
    shadow_sliceFamily_subset_maximal D hF hFD hl hmem,
    shadow_subset_maximal D hF hFD hl hmem⟩
  -- `𝒢` consists of inclusion-maximal members, hence is incomparable.
  intro R hR S hS hRS
  exact incomparable_maximalMembers F R ((hmem R).1 (mem_of_mem_greedySelection hR))
    S ((hmem S).1 (mem_of_mem_greedySelection hS)) hRS

end

end Zygmund.Weighted
