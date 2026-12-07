module

public import Zygmund.Counting.Exclusions.ProjectionRank
public import Zygmund.Counting.FiniteFamilies.ProjectionEstimates

/-!
# The width count under a restriction on intersecting incomparable pairs

This module proves the bound `W_ℰ(T) ≤ ∑_{j=0}^{k_*-1} C(m, j) T^j` of
the uniform label bounds under coordinate exclusions (the endpoint paragraph of its proof).

Let `𝒜 ⊆ r(ℋ)` be an antichain of label vectors of a finite pairwise intersecting
`ℋ ⊆ ℰ`. Choosing one rectangle for each vector of `𝒜` gives a subfamily whose distinct
members have incomparable label vectors (`widthCount_le_of_incomparable_bound`). For two
such members `I, J` with `u = r(I)` and `v = r(J)`:

* a strict label inequality is a strict inclusion of the cubes
  (monotonicity of the labels under containment), so `a(u, v) ≤ a(I, J)` and `a(v, u) ≤ a(J, I)`
  (`labelLtCount_le_strictCount`);
* `u, v` are incomparable, so `a(u, v)` and `a(v, u)` are positive, hence so are
  `a(I, J)` and `a(J, I)`, and then `I, J` are incomparable
  (`incomparablePair_of_strictCount_pos`);
* `I, J` intersect, since they contain a common point.

The restriction gives `(a(I, J), a(J, I)) ∈ Λ`, downward closure gives
`(a(u, v), a(v, u)) ∈ Λ`, and the antichain count `antichainProjectionCount` applies.
-/

@[expose] public section

namespace Zygmund.DyadicFamilies.HalfOpen.Classification

open Zygmund.RectangleGeometry Zygmund.Weighted Zygmund.DyadicFamilies.LabelCounting

variable {m : ℕ} {d : Fin m → ℕ}

open scoped Classical in
/-- If `a(J, I) ≥ 1` and `a(I, J) ≥ 1`, then `I` and `J` are incomparable: a coordinate with
`Jⁱ ⊊ Iⁱ` rules out `I ⊆ J`, since `I ⊆ J` means `Iⁱ ⊆ Jⁱ` in every coordinate. -/
theorem incomparablePair_of_strictCount_pos {I J : Rectangle d} (hIJ : 1 ≤ strictCount I J)
    (hJI : 1 ≤ strictCount J I) : IncomparablePair I J := by
  have key : ∀ {I J : Rectangle d}, 1 ≤ strictCount J I → ¬ rectangleIco I ⊆ rectangleIco J := by
    intro I J h hsub
    obtain ⟨i, hi⟩ := Finset.card_pos.1 h
    have hJIi : FactorSSubset J I i := (Finset.mem_filter.1 hi).2
    have hIJi : cubeIco (I i) ⊆ cubeIco (J i) :=
      cubeIco_subset_iff.2 (rectangleIco_subset_iff.1 hsub i)
    exact not_subset_of_ssubset hJIi hIJi
  exact ⟨key hJI, key hIJ⟩

open scoped Classical in
/-- **Strict labels are strict containments** (monotonicity of the labels under containment). For members
`I, J` of an admissible family, `a(r(I), r(J)) ≤ a(I, J)`. -/
theorem labelLtCount_le_strictCount {D : ∀ i, CubeGrid (d i)} {E : Set (Rectangle d)}
    (hE : E ⊆ gridRectangles D) {T : ℕ} {H : Finset (Rectangle d)}
    {r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1)} (h : AdmissibleLabels E T H r)
    {I J : Rectangle d} (hI : I ∈ H) (hJ : J ∈ H) :
    labelLtCount (labelVector r I) (labelVector r J) ≤ strictCount I J := by
  rw [labelLtCount_eq_card]
  unfold strictCount
  refine Finset.card_le_card fun i hi => ?_
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, factorSSubset_of_label_lt hE h hI hJ hi.2⟩

/-- **The width count** (the uniform label bounds under coordinate exclusions, first bound). Let `m ≥ 2` and let
`Λ` be symmetric, downward closed, with `(0, 0) ∈ Λ`. If `(a(I, J), a(J, I)) ∈ Λ` for all
intersecting incomparable pairs of `ℰ`, then `W_ℰ(T) ≤ ∑_{j=0}^{k_*-1} C(m, j) T^j`. -/
theorem widthCount_le_of_restrictedOnIncomparable (hm : 2 ≤ m) {Λ : Set (ℕ × ℕ)}
    (hΛ : IsPairRestriction m Λ) {D : ∀ i, CubeGrid (d i)} {E : Set (Rectangle d)}
    (hE : E ⊆ gridRectangles D) (hres : RestrictedOnIncomparable Λ E) (T : ℕ) :
    widthCount E T ≤ binomialCount m (incomparablePairsMax m Λ) T := by
  refine widthCount_le_of_incomparable_bound fun G r hadm hinc => ?_
  rw [card_eq_card_labelImage_of_incomparable hinc]
  refine antichainProjectionCount m T Λ (by omega) hΛ (labelImage r G)
    (isAntichain_labelImage_of_incomparable hinc) ?_
  intro u hu v hv huv
  obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 hu
  obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hv
  have hIJ : I ≠ J := fun h => huv (by rw [h])
  have hle₁ := labelLtCount_le_strictCount hE hadm hI hJ
  have hle₂ := labelLtCount_le_strictCount hE hadm hJ hI
  -- Incomparable label vectors have positive strict label counts in both directions.
  have hpos₁ : 1 ≤ labelLtCount (labelVector r I) (labelVector r J) :=
    one_le_labelLtCount_of_not_le (hinc hJ hI hIJ.symm)
  have hpos₂ : 1 ≤ labelLtCount (labelVector r J) (labelVector r I) :=
    one_le_labelLtCount_of_not_le (hinc hI hJ hIJ)
  have hinter : RectanglesIntersect I J := by
    obtain ⟨x, hx⟩ := hadm.2.1
    exact rectanglesIntersect_of_mem (hx I hI) (hx J hJ)
  have hincIJ : IncomparablePair I J :=
    incomparablePair_of_strictCount_pos (hpos₁.trans hle₁) (hpos₂.trans hle₂)
  exact hΛ.down _ _ _ _ (hres I (hadm.1 hI) J (hadm.1 hJ) hinter hincIJ) hle₁ hle₂

end Zygmund.DyadicFamilies.HalfOpen.Classification
