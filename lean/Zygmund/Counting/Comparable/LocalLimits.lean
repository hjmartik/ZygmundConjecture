module

public import Zygmund.Counting.Comparable.SmallOverlapMoments
public import Zygmund.Counting.Comparable.LocalSparse
import Zygmund.DyadicFamilies.Estimates.Tail

open MeasureTheory
open scoped ENNReal

namespace Zygmund.HalfOpen.Density

open Zygmund.RectangleGeometry Zygmund.Weighted
open Zygmund.DyadicFamilies (HalfOpenGrid halfOpenGridRectangles)
open Zygmund.DyadicFamilies.FixedFamily (SetSparse)
open Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection

/-- The local width estimate on the whole density subfamily, including infinite families. -/
public theorem localWidth_arbitrary {m : ℕ} (d : Fin (m + 1) → ℕ) (hd : ∀ i, 0 < d i)
    {s A : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, 0 < C ∧ ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 2 ∧
      ∀ (w : Point d → ℝ), IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (G : Set (Rectangle d)), G ⊆ halfOpenGridRectangles D →
      ∀ H ⊆ G, SmallOverlapIco ρ H →
      ∀ (E : Set (Point d)), NullMeasurableSet E volume → ∀ K : ℝ, 0 ≤ K →
      let μ := weightedMeasure w
      (∑' I : {I : Rectangle d // I ∈ H ∧
          ENNReal.ofReal ((2 : ℝ) ^ (-K)) * μ (rectangleIco I) ≤ μ (E ∩ rectangleIco I)},
          μ (E ∩ rectangleIco I.1)) ≤
        4 * (pairwiseWidthCount G ⌊C * (K + 1)⌋₊ : ℝ≥0∞) * μ E := by
  obtain ⟨C, hC, ρ, hρ, hρhalf, h⟩ := localWidth d hd (A := A) hs
  refine ⟨C, hC, ρ, hρ, hρhalf, fun w hw hA D G hG H hH hsmall E hE K hK => ?_⟩
  exact tsum_density_le_of_finset hsmall
    (fun F hF hsmallF => h w hw hA D G hG F (hF.trans hH) hsmallF E hE K hK)

/-- The local distinct-count estimate on the whole density subfamily. -/
public theorem localSparse_arbitrary {m : ℕ} (d : Fin (m + 1) → ℕ) (hd : ∀ i, 0 < d i)
    {s A : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, 0 < C ∧ ∃ n : ℕ, 1 ≤ n ∧
      ∀ (w : Point d → ℝ), IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (G : Set (Rectangle d)), G ⊆ halfOpenGridRectangles D →
      ∀ H ⊆ G, SetSparse (weightedMeasure w) rectangleIco (1 / 2) H →
      ∀ (E : Set (Point d)), NullMeasurableSet E volume → ∀ K : ℝ, 0 ≤ K →
      let μ := weightedMeasure w
      (∑' I : {I : Rectangle d // I ∈ H ∧
          ENNReal.ofReal ((2 : ℝ) ^ (-K)) * μ (rectangleIco I) ≤ μ (E ∩ rectangleIco I)},
          μ (E ∩ rectangleIco I.1)) ≤
        4 * (n : ℝ≥0∞) * (pairwiseDistinctCount G ⌊C * (K + 1)⌋₊ : ℝ≥0∞) * μ E := by
  obtain ⟨C, hC, n, hn, h⟩ := localSparse d hd (A := A) hs
  refine ⟨C, hC, n, hn, ?_⟩
  intro w hw hA D G hG H hH hsp E hE K hK μ
  refine _root_.Zygmund.DyadicFamilies.HalfOpen.tsum_subtype_le_of_finset
    {I | I ∈ H ∧ ENNReal.ofReal ((2 : ℝ) ^ (-K)) * μ (rectangleIco I) ≤ μ (E ∩ rectangleIco I)}
    (fun I => μ (E ∩ rectangleIco I)) ?_
  intro F hF
  have hFH : (F : Set (Rectangle d)) ⊆ H := fun I hI => (hF hI).1
  have hEq : endpointDensityFamily μ rectangleIco E K F = F :=
    Finset.filter_eq_self.2 fun I hI => (hF hI).2
  obtain ⟨P, hP, hdisj⟩ := hsp
  have hspF : SetSparse μ rectangleIco (1 / 2) (F : Set (Rectangle d)) :=
    ⟨P, fun I hI => hP I (hFH hI), hdisj.mono hFH⟩
  simpa only [show endpointDensityFamily (weightedMeasure w) rectangleIco E K F = F from hEq]
    using h w hw hA D G hG F (hFH.trans hH) hspF E hE K hK

end Zygmund.HalfOpen.Density
