module

public import Zygmund.DependentSides.SuccessiveMonotonicity.Count

/-!
# Label vectors inherit the exclusions of a dyadic family

For a `T`-labelling `r` of a finite pairwise intersecting subfamily `H` of a family `ℰ` of
rectangles of a product of dyadic grids, a strict label inequality `rᵢ(Iⁱ) < rᵢ(Jⁱ)` forces
`Iⁱ ⊊ Jⁱ` (monotonicity of the labels under containment). Hence every pattern `(P₊, P₋)` excluded by `ℰ` is
excluded by the label vectors `r(H)`. With `soriaCount` this gives the bound for
`W_ℰ(T)` in the incomparable vectors with two distinguished coordinates.
-/

namespace Zygmund.SuccessiveMonotonicity

open Zygmund.RectangleGeometry Zygmund.DyadicFamilies
open Zygmund.DyadicFamilies.HalfOpen.Chains.Definitions
open Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection

variable {m : ℕ} {d : Fin m → ℕ}

/-- The label vectors of an admissible `T`-labelling inherit every excluded pattern of the
family (monotonicity of the labels under containment). -/
public theorem tuplesExclude_labelImage_of_familyExcludes {D : ∀ i, CubeGrid (d i)}
    {E : Set (Rectangle d)} (hE : E ⊆ gridRectangles D) {T : ℕ}
    {H : Finset (Rectangle d)} {r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1)}
    (h : AdmissiblePairwiseLabels E T H r) {Ppos Pneg : Finset (Fin m)}
    (hex : FamilyExcludes E Ppos Pneg) :
    TuplesExclude (LabelCounting.labelImage r H : Set (Fin m → Fin (T + 1))) Ppos Pneg := by
  rintro ⟨u, hu, v, hv, hpos, hneg⟩
  obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
  obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
  exact hex ⟨I, h.1 hI, J, h.1 hJ, h.2.1 I hI J hJ,
    fun i hi => factorSSubset_of_pairwiseLabel_lt hE h hI hJ (hpos i hi),
    fun i hi => factorSSubset_of_pairwiseLabel_lt hE h hJ hI (hneg i hi)⟩

/-- The label vectors of an admissible `T`-labelling inherit the two exclusions of
the incomparable vectors with two distinguished coordinates. -/
public theorem tuplesTwoCoordinateExclusions_labelImage {D : ∀ i, CubeGrid (d i)}
    {E : Set (Rectangle d)} (hE : E ⊆ gridRectangles D) {T : ℕ}
    {H : Finset (Rectangle d)} {r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1)}
    (h : AdmissiblePairwiseLabels E T H r) {i j : Fin m}
    (hex : FamilyTwoCoordinateExclusions E i j) :
    TuplesTwoCoordinateExclusions
      (LabelCounting.labelImage r H : Set (Fin m → Fin (T + 1))) i j := by
  obtain ⟨hi, hj, hl⟩ := hex
  refine ⟨tuplesExclude_labelImage_of_familyExcludes hE h hi,
    tuplesExclude_labelImage_of_familyExcludes hE h hj, fun l hlF => ?_⟩
  obtain ⟨P, N, hPN, hij, hPNex⟩ := hl l hlF
  exact ⟨P, N, hPN, hij, tuplesExclude_labelImage_of_familyExcludes hE h hPNex⟩

/-- **The width count under the two exclusions** (the incomparable vectors with two distinguished coordinates, last sentence):
`W_ℰ(T) ≲_m (1 + T)^{m - 5/2}`. -/
public theorem soriaWidthCount : SoriaWidthCountStatement := by
  intro m hm
  obtain ⟨C, hC, hcount⟩ := soriaCount m hm
  refine ⟨C, hC, fun d D E hE i j hij hex T => ?_⟩
  obtain ⟨H, r, hadm, hW⟩ := exists_ambientWidth_eq_pairwiseWidthCount E T
  obtain ⟨A, hAV, hA, hcard⟩ := exists_incomparable_card_eq_ambientWidth
    (LabelCounting.labelImage r H)
  rw [← hW, ← hcard]
  exact hcount T i j hij _ (tuplesTwoCoordinateExclusions_labelImage hE hadm hex) A
    (Finset.coe_subset.2 hAV) hA

end Zygmund.SuccessiveMonotonicity
