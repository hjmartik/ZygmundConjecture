module

public import Zygmund.Counting.FiniteFamilies.ProjectionEstimates
public import Zygmund.DependentSides.Soria.Counting

/-!
# Coupled families of rectangles and their labels

For a coupled weakly incomparable family in four parameters, the label vectors of an
admissible common-point subfamily satisfy the coupled exclusion: in the order
`(1, 3, 4, 2)`, no pair of label vectors realizes the strict comparisons `(+, -, +)` on an
ordered triple. Within each coordinate a strict inequality of labels forces the
corresponding strict inclusion of cubes, and members with a common point intersect.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.Soria

open Zygmund.RectangleGeometry Zygmund.Weighted LabelCounting

/-- The list `(1, 3, 4, 2)` of `DyadicClasses` and the map `coupledOrder` of the label
count list the same coordinates. -/
theorem getElem_coupledOrder_list (x : Fin 4) (h : x.val < _root_.Zygmund.DyadicFamilies.coupledOrder.length) :
    _root_.Zygmund.DyadicFamilies.coupledOrder[x.val]'h = coupledOrder x := by
  fin_cases x <;> rfl

variable {d : Fin 4 → ℕ}

/-- **Transport of the coupled exclusion.** The label vectors of an admissible subfamily of
a coupled weakly incomparable family satisfy `CoupledExcludes`. -/
theorem coupledExcludes_labelImage {D : ∀ i, CubeGrid (d i)} {E : Set (Rectangle d)}
    (hE : E ⊆ gridRectangles D) {T : ℕ} {H : Finset (Rectangle d)}
    {r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1)} (h : AdmissibleLabels E T H r)
    (hC : CoupledWeaklyIncomparable E) :
    CoupledExcludes (labelImage r H : Set (Fin 4 → Fin (T + 1))) := by
  intro u hu v hv a b c hab hbc hreal
  obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
  obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
  obtain ⟨h1, h2, h3⟩ := hreal
  obtain ⟨x, hx⟩ := h.2.1
  have hab' : a.val < b.val := hab
  have hbc' : b.val < c.val := hbc
  have hc' : c.val < _root_.Zygmund.DyadicFamilies.coupledOrder.length := c.isLt
  have hpat := hC a.val b.val c.val hab' hbc' hc'
  have hb' : b.val < _root_.Zygmund.DyadicFamilies.coupledOrder.length := hbc'.trans hc'
  have ha' : a.val < _root_.Zygmund.DyadicFamilies.coupledOrder.length := hab'.trans hb'
  have hna : coupledOrder a ≠ coupledOrder b := coupledOrder_injective.ne hab.ne
  have hnc : coupledOrder c ≠ coupledOrder b := coupledOrder_injective.ne hbc.ne'
  refine hpat I (h.1 hI) J (h.1 hJ) (rectanglesIntersect_of_mem (hx I hI) (hx J hJ))
    fun i hi => ?_
  simp only [alternatingPattern, getElem_coupledOrder_list] at hi ⊢
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · simpa [hna] using factorSign_eq_one_of_label_lt hE h hI hJ h1
  · simpa using factorSign_eq_neg_one_of_label_lt hE h hI hJ h2
  · simpa [hnc] using factorSign_eq_one_of_label_lt hE h hI hJ h3

/-- **Soria count** (the incomparable vectors with two distinguished coordinates). A pairwise incomparable set of label vectors of an
admissible assignment inherits the coupled exclusion, so the packing argument of
`card_le_of_coupledExcludes` bounds its size by `2T + 1 + T √(2T + 1)`: group the vectors by
their first two entries, of which at most `2T + 1` differences occur, and pack the disjoint
boxes spanned by the planar antichains of the remaining entries. -/
theorem soriaCount : SoriaCount := by
  intro d D E hE hC T
  have hb0 : (0 : ℝ) ≤ 2 * T + 1 + T * Real.sqrt (2 * T + 1) := by positivity
  suffices h : widthCount E T ≤ ⌊(2 * T + 1 + T * Real.sqrt (2 * T + 1) : ℝ)⌋₊ from
    (Nat.cast_le.2 h).trans (Nat.floor_le hb0)
  refine widthCount_le fun H r hadm => ?_
  classical
  unfold _root_.Zygmund.IncomparableLabelVectors.width
  refine Finset.sup_le fun V hV => ?_
  obtain ⟨hVH, hanti⟩ := Finset.mem_filter.1 hV
  have hVsub : (V : Set (Fin 4 → Fin (T + 1))) ⊆ (labelImage r H : Set _) := fun v hv =>
    Finset.mem_coe.2 (Finset.mem_powerset.1 hVH (Finset.mem_coe.1 hv))
  have hcV : CoupledExcludes (V : Set (Fin 4 → Fin (T + 1))) := fun u hu v hv =>
    coupledExcludes_labelImage hE hadm hC u (hVsub hu) v (hVsub hv)
  exact Nat.le_floor (card_le_of_coupledExcludes V hanti hcV)

/-- **The distinct-label count for coupled families** (proof of the endpoint with two distinguished coordinates). The
coupled condition excludes a strict pattern on every triple of coordinates
(`coupledCharacterization`), and the label count under exclusions on every set of k + 1 coordinates with `k = 2` gives
`N_ℰ(T) ≤ 1 + 4T + 6T²`. -/
theorem soriaDistinctCount : SoriaDistinctCount := by
  intro d D E hE hC T
  exact (labelProjections d D E hE 2 (by norm_num) (by norm_num)
    ((coupledCharacterization d E).2 hC) T).trans (projectionCount_four_two T).le

end Zygmund.DyadicFamilies.Soria
