module

public import Zygmund.Counting.Comparable.Pointwise
public import Zygmund.Counting.ModularEndpoint
import Zygmund.Counting.Fibre.LeastBudget
import Zygmund.Counting.Fibre.DensitySupply
import Zygmund.FixedFamily.Selection
import Zygmund.Counting.FiniteFamilies.LocalOverlap
import Zygmund.Counting.SignedCounts.Intersection

/-! The finite local width bound of the local overlap under small mutual overlap. -/

open MeasureTheory Set
open scoped Classical ENNReal

@[expose] public section

namespace Zygmund.HalfOpen.Density

open Zygmund.RectangleGeometry Zygmund.Weighted
open Zygmund.DyadicFamilies (HalfOpenGrid halfOpenGridRectangles)
open Zygmund.DyadicFamilies.FixedFamily
open Zygmund.DyadicFamilies.LabelCounting
open Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection

noncomputable section

variable {m : ℕ} {d : Fin (m + 1) → ℕ}

/-- The small mutual overlap condition for half-open rectangles. -/
def SmallOverlapIco (ρ : ℝ) (G : Set (Rectangle d)) : Prop :=
  ∀ I ∈ G, volume (rectangleIco I ∩ setShadow rectangleIco (G \ {I})) ≤
    ENNReal.ofReal ρ * volume (rectangleIco I)

private theorem no_overlap_without_member (G : Finset (Rectangle d))
    {x : Point d} (hx : 1 ≤ setOverlap rectangleIco (G : Set (Rectangle d)) x) :
    ∃ J ∈ G, x ∈ rectangleIco J := by
  rw [setOverlap_coe_finset, sum_indicator_eq_card] at hx
  have h : 1 ≤ (G.filter fun J => x ∈ rectangleIco J).card := by exact_mod_cast hx
  obtain ⟨J, hJ⟩ := Finset.card_pos.mp h
  exact ⟨J, (Finset.mem_filter.mp hJ).1, (Finset.mem_filter.mp hJ).2⟩

/-- The two losses and the width count give the finite testing sum for the
same family of rectangles on which the stopping labels were constructed. -/
theorem sum_density_le_width_of_losses {w : Point d → ℝ} (hw : LocallyIntegrable w volume)
    (E : Set (Point d)) (hE : NullMeasurableSet E volume) (G : Finset (Rectangle d))
    {𝓔 : Set (Rectangle d)} (hG : (G : Set (Rectangle d)) ⊆ 𝓔) (T : ℕ)
    (hbudget : ∀ I ∈ G, weightedMeasure w
      (Fibre.overBudget (fun i => Fibre.rectangleLabel w E G i (I i)) (E ∩ rectangleIco I) T) ≤
        ENNReal.ofReal (1 / 2) * weightedMeasure w (E ∩ rectangleIco I))
    (hquarter : ∀ I ∈ G, weightedMeasure w (comparableLabelSet w E G (G.erase I) I 1) ≤
        ENNReal.ofReal (1 / 4) * weightedMeasure w (E ∩ rectangleIco I)) :
    ∑ I ∈ G, weightedMeasure w (E ∩ rectangleIco I) ≤
      4 * (widthCount 𝓔 T : ℝ≥0∞) * weightedMeasure w E := by
  apply sum_inter_measure_le_of_retainedLabelSet hw E hE G (fun I => G.erase I) T 1 _ hbudget hquarter
  exact ae_of_all _ fun x => by
    rw [sum_indicator_eq_card]
    exact_mod_cast retained_width_count w E G hG T x

/-- The finite weighted local width bound. The budget constant is chosen
from the number of factors before the dimensions and weight parameters. -/
theorem localWidthUniform (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (d : Fin (m + 1) → ℕ), (∀ i, 0 < d i) → ∀ (s A : ℝ), 1 < s →
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 2 ∧
    ∀ (w : Point d → ℝ), IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (𝓔 : Set (Rectangle d)),
      𝓔 ⊆ halfOpenGridRectangles D →
    ∀ (G : Finset (Rectangle d)), (G : Set (Rectangle d)) ⊆ 𝓔 → SmallOverlapIco ρ (G : Set (Rectangle d)) →
    ∀ (E : Set (Point d)), NullMeasurableSet E volume → ∀ K : ℝ, 0 ≤ K →
      let μ := weightedMeasure w
      ∑ I ∈ endpointDensityFamily μ rectangleIco E K G, μ (E ∩ rectangleIco I) ≤
        4 * (pairwiseWidthCount 𝓔 ⌊C * (K + 1)⌋₊ : ℝ≥0∞) * μ E := by
  obtain ⟨C, hC, hT⟩ := Fibre.leastRectangleBudget_for_nullMeasurableSets halfOpenStoppingTail m
  refine ⟨C, hC, fun d hd s A hs => ?_⟩
  obtain ⟨B, δ, ρ, _, _, _, hρ, hρhalf, _, hdom⟩ := labelDomination d (by omega) hd (A := A) hs
  refine ⟨ρ, hρ, hρhalf, ?_⟩
  intro w hw hchar D 𝓔 h𝓔 G hG hsmall E hE K hK μ
  obtain ⟨T, _, _, hhi, hlin, hbudget⟩ := hT K hK
  let F := endpointDensityFamily μ rectangleIco E K G
  have hFG : F ⊆ G := Finset.filter_subset _ _
  have hFE : (F : Set (Rectangle d)) ⊆ 𝓔 := fun I hI => hG (hFG hI)
  have hFD := hFE.trans h𝓔
  have hden : ∀ I ∈ F, ENNReal.ofReal ((2 : ℝ) ^ (-K)) * μ (rectangleIco I) ≤
      μ (E ∩ rectangleIco I) := fun I hI => (Finset.mem_filter.mp hI).2
  have hbudgetF := hbudget d w hw.2 (ae_of_all _ hw.1) E hE D F hFD hden
  have hfibre := Fibre.rectangleStoppingForests hw E hFD
  have hquarter : ∀ I ∈ F, μ (comparableLabelSet w E F (F.erase I) I 1) ≤
      ENNReal.ofReal (1 / 4) * μ (E ∩ rectangleIco I) := by
    intro I hI
    have hfor : ∀ᵐ x ∂weightedMeasure w, x ∈ rectangleIco I → FibreStoppingForests w E F x :=
      hfibre.mono fun _ hx _ => hx
    apply (hdom w hw hchar D F (F.erase I) I E 1 (by omega) hE hFD hI (fun _ h => h) hfor).2
    refine (measure_mono ?_).trans (hsmall I (hFG hI))
    rintro x ⟨hxI, hx⟩
    obtain ⟨J, hJ, hxJ⟩ := no_overlap_without_member (F.erase I) (by exact_mod_cast hx)
    have hJG := Finset.mem_erase.mp hJ
    exact ⟨hxI, Set.mem_iUnion.2 ⟨⟨J, hFG hJG.2, hJG.1⟩, hxJ⟩⟩
  have hright : 𝓔 ⊆ gridRectangles (fun i => (D i).toCubeGrid) := h𝓔
  have hle : T ≤ ⌊C * (K + 1)⌋₊ := Nat.le_floor (hhi.le.trans hlin)
  have hwidth : widthCount 𝓔 T ≤ pairwiseWidthCount 𝓔 ⌊C * (K + 1)⌋₊ := by
    rw [← pairwiseWidthCount_eq_widthCount hright]
    exact pairwiseWidthCount_budget_mono 𝓔 hle
  exact (sum_density_le_width_of_losses hw.2 E hE F hFE T hbudgetF hquarter).trans
    (mul_le_mul' (mul_le_mul' le_rfl (by exact_mod_cast hwidth)) le_rfl)

/-- The local overlap under small mutual overlap for the actual halving and doubling stopping labels. -/
theorem localWidth (d : Fin (m + 1) → ℕ) (hd : ∀ i, 0 < d i)
    {s A : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, 0 < C ∧ ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 2 ∧
    ∀ (w : Point d → ℝ), IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (𝓔 : Set (Rectangle d)),
      𝓔 ⊆ halfOpenGridRectangles D →
    ∀ (G : Finset (Rectangle d)), (G : Set (Rectangle d)) ⊆ 𝓔 → SmallOverlapIco ρ (G : Set (Rectangle d)) →
    ∀ (E : Set (Point d)), NullMeasurableSet E volume → ∀ K : ℝ, 0 ≤ K →
      let μ := weightedMeasure w
      ∑ I ∈ endpointDensityFamily μ rectangleIco E K G, μ (E ∩ rectangleIco I) ≤
        4 * (pairwiseWidthCount 𝓔 ⌊C * (K + 1)⌋₊ : ℝ≥0∞) * μ E := by
  obtain ⟨C, hC, h⟩ := localWidthUniform m
  exact ⟨C, hC, h d hd s A hs⟩

end
end Zygmund.HalfOpen.Density
