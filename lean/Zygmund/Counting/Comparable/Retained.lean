module

public import Zygmund.Counting.Comparable.Domination
public import Zygmund.Counting.Fibre.Completion
public import Zygmund.Counting.RetainedPieces
import Zygmund.Counting.Density.Measurability
import Zygmund.Continuous.Comparison
import Zygmund.Counting.FiniteFamilies.LocalOverlap
import Mathlib.Tactic

/-! The retained pieces in the two local label counts are defined on half-open
rectangles. All labels use the same finite family of projected cubes. -/

open MeasureTheory Set
open scoped Classical ENNReal

@[expose] public section

namespace Zygmund.HalfOpen.Density

open Zygmund.RectangleGeometry Zygmund.Weighted
open Zygmund.DyadicFamilies.FixedFamily

noncomputable section

variable {m : ℕ} {d : Fin (m + 1) → ℕ}

/-- Keep the part of `E ∩ I` within the common budget, after removing points
at which at least `n` competitors through the point dominate the label of `I` in every coordinate. -/
def retainedLabelSet (w : Point d → ℝ) (E : Set (Point d)) (G H : Finset (Rectangle d))
    (I : Rectangle d) (T n : ℕ) : Set (Point d) :=
  (E ∩ rectangleIco I) \ (Fibre.overBudget (fun i => Fibre.rectangleLabel w E G i (I i))
    (E ∩ rectangleIco I) T ∪ comparableLabelSet w E G H I n)

private theorem comparableLabelSet_eq (w : Point d → ℝ) (E : Set (Point d)) (G H : Finset (Rectangle d))
    (I : Rectangle d) (n : ℕ) :
    comparableLabelSet w E G H I n = {x ∈ E ∩ rectangleIco I | n ≤
      (H.filter fun J => x ∈ rectangleIco J ∧ ∀ i,
        Fibre.rectangleLabel w E G i (I i) x ≤ Fibre.rectangleLabel w E G i (J i) x).card} := by
  ext x
  simp only [comparableLabelSet, Fibre.rectangleLabel, mem_ofPred_eq]
  congr!

/-- Membership records both tests used in the pointwise count: every coordinate is
within budget, and strictly fewer than `n` competitors through the point dominate its label. -/
theorem mem_retainedLabelSet_iff (w : Point d → ℝ) (E : Set (Point d))
    (G H : Finset (Rectangle d)) (I : Rectangle d) (T n : ℕ) (x : Point d) :
    x ∈ retainedLabelSet w E G H I T n ↔ x ∈ E ∩ rectangleIco I ∧
      (∀ i, Fibre.rectangleLabel w E G i (I i) x ≤ T) ∧
      (H.filter fun J => x ∈ rectangleIco J ∧ ∀ i,
        Fibre.rectangleLabel w E G i (I i) x ≤ Fibre.rectangleLabel w E G i (J i) x).card < n := by
  rw [retainedLabelSet, comparableLabelSet_eq]
  simp only [Fibre.overBudget, mem_sdiff, mem_union, mem_inter_iff, mem_ofPred_eq,
    not_or]
  grind only

/-- Measurability of the finite count works in either the Borel or completed σ-algebra. -/
private theorem measurable_label_pieces {X ι k : Type*} [MeasurableSpace X] [Fintype k]
    (B : Set X) (box : ι → Set X) (r : ι → k → X → ℕ) (H : Finset ι) (I : ι) (T n : ℕ)
    (hB : MeasurableSet B) (hbox : ∀ J, MeasurableSet (box J))
    (hr : ∀ J i, Measurable (r J i)) :
    let C := {x ∈ B | n ≤ (H.filter fun J => x ∈ box J ∧ ∀ i, r I i x ≤ r J i x).card}
    MeasurableSet C ∧ MeasurableSet (B \ ((B ∩ {x | ∃ i, T < r I i x}) ∪ C)) := by
  classical
  intro C
  have hJ (J : ι) : MeasurableSet {x | x ∈ box J ∧ ∀ i, r I i x ≤ r J i x} := by
    change MeasurableSet (box J ∩ {x | ∀ i, r I i x ≤ r J i x})
    rw [ofPred_forall]
    exact (hbox J).inter (.iInter fun i => measurableSet_le (hr I i) (hr J i))
  have hcount : Measurable (fun x =>
      (H.filter fun J => x ∈ box J ∧ ∀ i, r I i x ≤ r J i x).card) := by
    have heq (x : X) : (H.filter fun J => x ∈ box J ∧ ∀ i, r I i x ≤ r J i x).card =
        ∑ J ∈ H, {x | x ∈ box J ∧ ∀ i, r I i x ≤ r J i x}.indicator (fun _ => 1) x := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Set.indicator_apply, Set.mem_ofPred_eq]
    simp_rw [heq]
    exact Finset.measurable_sum H fun J _ => measurable_const.indicator (hJ J)
  have hC : MeasurableSet C := hB.inter (measurableSet_le measurable_const hcount)
  refine ⟨hC, hB.diff ((hB.inter ?_).union hC)⟩
  rw [ofPred_exists]
  exact MeasurableSet.iUnion fun i => measurableSet_lt measurable_const (hr I i)

private theorem overlapMeasurability : Fibre.StoppingOverlapMeasurability :=
  fun A ρ hA hρ => (measurable_stops_and_overlap A ρ hA hρ).2

/-- For Borel data the actual comparable-label exceptional set and the retained
piece are Borel, including when the competing family is empty. -/
theorem measurableSet_comparable_and_retained {w : Point d → ℝ} (hw : Measurable w)
    {E : Set (Point d)} (hE : MeasurableSet E) (G H : Finset (Rectangle d))
    (I : Rectangle d) (T n : ℕ) :
    MeasurableSet (comparableLabelSet w E G H I n) ∧ MeasurableSet (retainedLabelSet w E G H I T n) := by
  rw [retainedLabelSet, comparableLabelSet_eq, Fibre.overBudget]
  convert (measurable_label_pieces (E ∩ rectangleIco I) rectangleIco
    (fun J i => Fibre.rectangleLabel w E G i (J i)) H I T n
    (hE.inter (measurableSet_rectangleIco I)) measurableSet_rectangleIco
    (fun J i => Fibre.measurable_rectangleLabel overlapMeasurability i hw hE G (J i))) using 1 <;> congr!

/-- For Lebesgue-measurable data the same two pieces are measurable in the
completion. Passing to Borel representatives preserves the original labels almost everywhere. -/
theorem nullMeasurableSet_comparable_and_retained {w : Point d → ℝ} (hw : AEMeasurable w volume)
    {E : Set (Point d)} (hE : NullMeasurableSet E volume) (G H : Finset (Rectangle d))
    (I : Rectangle d) (T n : ℕ) :
    NullMeasurableSet (comparableLabelSet w E G H I n) volume ∧
      NullMeasurableSet (retainedLabelSet w E G H I T n) volume := by
  let v := hw.mk w
  let F := toMeasurable volume E
  have hEF : E =ᵐ[volume] F := hE.toMeasurable_ae_eq.symm
  have hlabel (J : Rectangle d) : ∀ᵐ x ∂volume, ∀ i,
      Fibre.rectangleLabel w E G i (J i) x = Fibre.rectangleLabel v F G i (J i) x :=
    ae_all_iff.2 fun i => Fibre.rectangleLabel_congr_ae hw.ae_eq_mk hEF G i (J i)
  have hH : ∀ᵐ x ∂volume, ∀ J : ↥H, ∀ i,
      Fibre.rectangleLabel w E G i (J.val i) x = Fibre.rectangleLabel v F G i (J.val i) x :=
    ae_all_iff.2 fun J => hlabel J.val
  have hboth : ∀ᵐ x ∂volume,
      (x ∈ comparableLabelSet w E G H I n ↔ x ∈ comparableLabelSet v F G H I n) ∧
      (x ∈ retainedLabelSet w E G H I T n ↔ x ∈ retainedLabelSet v F G H I T n) := by
    filter_upwards [hEF, hlabel I, hH] with x hx hI hJ
    have hfilters :
        (H.filter fun J => x ∈ rectangleIco J ∧ ∀ i,
          Fibre.rectangleLabel w E G i (I i) x ≤ Fibre.rectangleLabel w E G i (J i) x) =
        (H.filter fun J => x ∈ rectangleIco J ∧ ∀ i,
          Fibre.rectangleLabel v F G i (I i) x ≤ Fibre.rectangleLabel v F G i (J i) x) := by
      apply Finset.filter_congr
      intro J hj
      simp only [hI, hJ ⟨J, hj⟩]
    change (x ∈ E ↔ x ∈ F) at hx
    simp only [comparableLabelSet_eq, mem_retainedLabelSet_iff, mem_ofPred_eq, mem_inter_iff, hfilters]
    simp only [hx, hI, iff_self, and_self]
  obtain ⟨hC, hY⟩ := measurableSet_comparable_and_retained hw.measurable_mk
    (measurableSet_toMeasurable volume E) G H I T n
  exact ⟨⟨_, hC, hboth.mono fun _ h => h.1⟩, ⟨_, hY, hboth.mono fun _ h => h.2⟩⟩

/-- Removing the over-budget half and the comparable-label quarter retains at
least a quarter of the original mass. Local integrability makes the rectangle mass finite. -/
theorem measure_le_four_mul_retained {w : Point d → ℝ} (hw : LocallyIntegrable w volume)
    (E : Set (Point d)) (G H : Finset (Rectangle d)) (I : Rectangle d) (T n : ℕ)
    (hbudget : weightedMeasure w (Fibre.overBudget (fun i => Fibre.rectangleLabel w E G i (I i))
      (E ∩ rectangleIco I) T) ≤ ENNReal.ofReal (1 / 2) * weightedMeasure w (E ∩ rectangleIco I))
    (hcompare : weightedMeasure w (comparableLabelSet w E G H I n) ≤
      ENNReal.ofReal (1 / 4) * weightedMeasure w (E ∩ rectangleIco I)) :
    weightedMeasure w (E ∩ rectangleIco I) ≤ 4 * weightedMeasure w (retainedLabelSet w E G H I T n) := by
  let μ := weightedMeasure w
  let B := E ∩ rectangleIco I
  let U := Fibre.overBudget (fun i => Fibre.rectangleLabel w E G i (I i)) B T ∪
    comparableLabelSet w E G H I n
  have hfin : μ B ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (measure_mono (inter_subset_right (s := E) (t := rectangleIco I)))
    rw [show μ = weightedMeasure w from rfl, Zygmund.DyadicFamilies.Continuous.weightedMeasure_rectangleIco]
    exact weightedMeasure_rectangle_ne_top hw I
  have hret : μ (B \ U) ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono sdiff_subset)
  have hcover : B ⊆ (B \ U) ∪ U := fun x hx => by
    by_cases h : x ∈ U
    · exact Or.inr h
    · exact Or.inl ⟨hx, h⟩
  have hsum : μ B ≤ μ (B \ U) +
      (ENNReal.ofReal (1 / 2) * μ B + ENNReal.ofReal (1 / 4) * μ B) :=
    (measure_mono hcover).trans ((measure_union_le _ _).trans
      (add_le_add le_rfl ((measure_union_le _ _).trans (add_le_add hbudget hcompare))))
  have halfFin := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 1 / 2)) hfin
  have quarterFin := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 1 / 4)) hfin
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hret,
    ENNReal.add_ne_top.mpr ⟨halfFin, quarterFin⟩⟩) hsum
  rw [ENNReal.toReal_add hret (ENNReal.add_ne_top.mpr ⟨halfFin, quarterFin⟩),
    ENNReal.toReal_add halfFin quarterFin] at h
  norm_num [ENNReal.toReal_mul] at h
  change μ B ≤ 4 * μ (B \ U)
  apply (ENNReal.toReal_le_toReal hfin (ENNReal.mul_ne_top (by norm_num) hret)).mp
  rw [ENNReal.toReal_mul]
  norm_num
  linarith

/-- Integrating the overlap of the actual half-open retained pieces gives the
local sum estimate once the pointwise count and the two exceptional losses are known. -/
theorem sum_inter_measure_le_of_retainedLabelSet {w : Point d → ℝ} (hw : LocallyIntegrable w volume)
    (E : Set (Point d)) (hE : NullMeasurableSet E volume) (G : Finset (Rectangle d))
    (H : Rectangle d → Finset (Rectangle d)) (T n : ℕ) (N : ℝ≥0∞)
    (hbudget : ∀ I ∈ G, weightedMeasure w (Fibre.overBudget (fun i => Fibre.rectangleLabel w E G i (I i))
      (E ∩ rectangleIco I) T) ≤ ENNReal.ofReal (1 / 2) * weightedMeasure w (E ∩ rectangleIco I))
    (hcompare : ∀ I ∈ G, weightedMeasure w (comparableLabelSet w E G (H I) I n) ≤
      ENNReal.ofReal (1 / 4) * weightedMeasure w (E ∩ rectangleIco I))
    (hcount : ∀ᵐ x ∂(weightedMeasure w).restrict E,
      ∑ I ∈ G, (retainedLabelSet w E G (H I) I T n).indicator (fun _ => (1 : ℝ≥0∞)) x ≤ N) :
    ∑ I ∈ G, weightedMeasure w (E ∩ rectangleIco I) ≤ 4 * N * weightedMeasure w E := by
  apply sum_inter_measure_le_of_nullMeasurable_retained (weightedMeasure w) G rectangleIco
    (fun I => retainedLabelSet w E G (H I) I T n) E _ _ _ N hcount
  · intro I _
    exact (nullMeasurableSet_comparable_and_retained hw.aestronglyMeasurable.aemeasurable
      hE G (H I) I T n).2.mono_ac (withDensity_absolutelyContinuous _ _)
  · exact fun _ _ => sdiff_subset.trans inter_subset_left
  · exact fun I hI => measure_le_four_mul_retained hw E G (H I) I T n (hbudget I hI) (hcompare I hI)

end

end Zygmund.HalfOpen.Density
