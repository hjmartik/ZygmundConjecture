module

public import Zygmund.Counting.FiniteFamilies.ProjectionEstimates
public import Zygmund.DyadicFamilies.SignedEstimates.Counting

/-!
# Signed families of rectangles and their labels

For a family weakly incomparable with signs `(P, Pᶜ)`, the label vectors of an admissible
common-point subfamily satisfy the signed exclusion: no pair of label vectors increases
strictly on `P` and decreases strictly on `Pᶜ`. Indeed strict label inequalities are
strict inclusions of the corresponding cubes at the common point.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.Signed

open Zygmund.RectangleGeometry Zygmund.Weighted LabelCounting

variable {m : ℕ} {d : Fin m → ℕ}

/-- **Transport of the signed exclusion.** The label vectors of an admissible subfamily of
a family weakly incomparable with signs `(P, Pᶜ)` exclude `+` on `P` together with `-` on
`Pᶜ`. -/
theorem excludesSigns_labelImage_of_signed {D : ∀ i, CubeGrid (d i)} {E : Set (Rectangle d)}
    (hE : E ⊆ gridRectangles D) {T : ℕ} {H : Finset (Rectangle d)}
    {r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1)} (h : AdmissibleLabels E T H r)
    {P : Finset (Fin m)} (hP : SignedWeaklyIncomparable E P) :
    ExcludesSigns (labelImage r H : Set (Fin m → Fin (T + 1))) Finset.univ
      (fun i => decide (i ∈ P)) := by
  intro u hu v hv huv
  obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
  obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
  refine hP.2.2 I (h.1 hI) J (h.1 hJ) ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have hs : r i (I i) < r i (J i) := by
      simpa [StrictSign, hi, labelVector] using huv i (Finset.mem_univ i)
    exact factorSSubset_of_label_lt hE h hI hJ hs
  · have hs : r i (J i) < r i (I i) := by
      simpa [StrictSign, hi, labelVector] using huv i (Finset.mem_univ i)
    exact factorSSubset_of_label_lt hE h hJ hI hs

/-- Signed weak incomparability passes to subfamilies. -/
theorem signedWeaklyIncomparable_mono {E F : Set (Rectangle d)} {P : Finset (Fin m)}
    (hP : SignedWeaklyIncomparable E P) (hFE : F ⊆ E) : SignedWeaklyIncomparable F P :=
  ⟨hP.1, hP.2.1, fun I hI J hJ => hP.2.2 I (hFE hI) J (hFE hJ)⟩

/-- **Signed count** (the weak incomparability with mixed signs). Distinct members of `𝒢` have distinct, pairwise
incomparable label vectors, so `|𝒢|` is the number of label vectors. These satisfy the
signed exclusion, and the difference map from one fixed label in each sign group,
`I ↦ ((rᵢ(Iⁱ) - r_{i₊}(I^{i₊}))_{i ∈ P₊ ∖ {i₊}}, (rᵢ(Iⁱ) - r_{i₋}(I^{i₋}))_{i ∈ P₋ ∖ {i₋}})`,
is injective with `m - 2` entries in `{-T, …, T}` (`card_le_of_signedExclusion`). -/
theorem signedCount (d : Fin m → ℕ) : SignedCount d := by
  intro D P T G r hGD hP hadm hinc
  rw [card_eq_card_labelImage_of_incomparable hinc]
  refine card_le_of_signedExclusion (fun i => decide (i ∈ P)) ?_ ?_ (labelImage r G)
    (isAntichain_labelImage_of_incomparable hinc) (excludesSigns_labelImage_of_signed hGD hadm hP)
  · obtain ⟨i, hi⟩ := hP.1
    exact ⟨i, by simpa using hi⟩
  · obtain ⟨i, hi⟩ := hP.2.1
    exact ⟨i, by simpa using Finset.mem_compl.1 hi⟩

/-- **The width bound for signed families** (proof of the dyadic endpoint under weak incomparability with mixed signs). Every pairwise
incomparable set of label vectors of an admissible family is the set of vectors of a
subfamily with one rectangle for each vector (`widthCount_le_of_incomparable_bound`), to
which the weak incomparability with mixed signs applies. -/
theorem signedWidthCount (d : Fin m → ℕ) : SignedWidthCount d := by
  intro D E P hE hP T
  refine widthCount_le_of_incomparable_bound fun G r hadm hinc => ?_
  have hGE : (G : Set (Rectangle d)) ⊆ E := hadm.1
  exact signedCount d D P T G r (hGE.trans hE) (signedWeaklyIncomparable_mono hP hGE)
    hadm.self hinc

end Zygmund.DyadicFamilies.Signed
