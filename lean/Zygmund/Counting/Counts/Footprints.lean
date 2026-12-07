module

public import Zygmund.Counting.SignedCounts.Intersection

open Zygmund.RectangleGeometry
open Zygmund.DyadicFamilies
open Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection
open scoped Classical

namespace Zygmund.HalfOpen.Counts

/-- In a product with an independent last coordinate, projecting a labelled family
gives an admissible labelled family with exactly the projected label vectors. -/
public theorem projectedLabelling {n T : ℕ} {d : Fin (n + 1) → ℕ}
    (E' : Set (Rectangle (fun i : Fin n => d i.castSucc)))
    (last : CubeGrid (d (Fin.last n))) (H : Finset (Rectangle d))
    (r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1))
    (h : AdmissiblePairwiseLabels
      {R | initialProjection R ∈ E' ∧ ∃ k : ℤ, R (Fin.last n) ∈ last.cubes k} T H r) :
    AdmissiblePairwiseLabels E' T (H.image initialProjection) (fun i => r i.castSucc) ∧
      LabelCounting.labelImage (fun i : Fin n => r i.castSucc) (H.image initialProjection) =
        (LabelCounting.labelImage r H).image (fun u i => u (Fin.castSucc i)) := by
  obtain ⟨hHE, hpi, hmono⟩ := h
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · -- Projected footprints lie in `E'`.
    intro R' hR'
    obtain ⟨R, hR, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hR')
    exact (hHE (Finset.mem_coe.2 hR)).1
  · -- Pairwise intersection restricts to the first `n` coordinates.
    intro I' hI' J' hJ'
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 hI'
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hJ'
    exact rectanglesIntersect_iff.2 fun i =>
      rectanglesIntersect_iff.1 (hpi I hI J hJ) i.castSucc
  · -- Monotonicity on each projected coordinate cube family inherits from `H`.
    intro i Q hQ Q' hQ' hsub
    obtain ⟨I', hI', rfl⟩ := Finset.mem_image.1 hQ
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 hI'
    obtain ⟨J', hJ', rfl⟩ := Finset.mem_image.1 hQ'
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hJ'
    exact hmono i.castSucc (I i.castSucc) (Finset.mem_image_of_mem _ hI)
      (J i.castSucc) (Finset.mem_image_of_mem _ hJ) hsub
  · -- Both label images map `R ∈ H` to `i ↦ r i.castSucc (R i.castSucc)`.
    unfold LabelCounting.labelImage
    rw [Finset.image_image, Finset.image_image]
    rfl

end Zygmund.HalfOpen.Counts
