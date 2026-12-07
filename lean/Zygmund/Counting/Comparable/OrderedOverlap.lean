module

public import Zygmund.DyadicFamilies.EstimateImplications
public import Zygmund.ChangeOfMeasure.MeasureBoundary
import Zygmund.DyadicFamilies.Estimates.CountableLocal
import Zygmund.Endpoint.BoundaryConvention

open MeasureTheory Set
open scoped Classical ENNReal

namespace Zygmund.HalfOpen.Density

open Zygmund.RectangleGeometry Zygmund.Weighted
open Zygmund.DyadicFamilies Zygmund.DyadicFamilies.FixedFamily
open Zygmund.DyadicFamilies.LabelCounting Zygmund.DyadicFamilies.LabelCounting.ZeroPower
open Zygmund.DyadicFamilies.HalfOpen Zygmund.DyadicFamilies.HalfOpen.MeasureComparison

variable {m : ℕ}

private theorem volume_ordered_superlevel_eq {d : Fin m → ℕ}
    (I : Rectangle d) (H : Finset (Rectangle d)) (n : ℕ) :
    volume (rectangleIco I ∩
      {x | (n : ℝ≥0∞) ≤ setOverlap rectangleIco (H : Set (Rectangle d)) x}) =
      volume (multipleSet I H n) := by
  apply measure_congr
  rw [Filter.eventuallyEqSet_iff]
  filter_upwards [
    Endpoint.rectangleIco_ae_eq_rectangle Measure.AbsolutelyContinuous.rfl I,
    setOverlap_rectangleIco_ae_eq Measure.AbsolutelyContinuous.rfl H.countable_toSet
  ] with x hxI hxH
  simp only [multipleSet, mem_inter_iff, mem_ofPred_eq, hxI, hxH, overlap_finset_eq]
  norm_cast

/-- A weighted half-sparse family can be ordered so that the sum of the
Lebesgue measures of the intersections of each rectangle with later members
is at most `Dμ` times its measure. Inside each rectangle, the set covered
by at least `n` later members has relative measure at most `ρ` when
`Dμ/n ≤ ρ`. -/
public theorem orderedOverlapHalfOpen (d : Fin (m + 1) → ℕ) (hd : ∀ i, 0 < d i)
    {s A ρ : ℝ} (hs : 1 < s) (hρ : 0 < ρ) :
    ∃ Dμ : ℝ, 0 < Dμ ∧ ∃ n : ℕ, 1 ≤ n ∧ Dμ ≤ n * ρ ∧
      ∀ (w : Point d → ℝ), IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (G : Finset (Rectangle d)),
        (G : Set (Rectangle d)) ⊆ halfOpenGridRectangles D →
        SetSparse (weightedMeasure w) rectangleIco (1 / 2) (G : Set (Rectangle d)) →
        ∃ rank : Rectangle d → ℕ, Set.InjOn rank (G : Set (Rectangle d)) ∧
          ∀ I ∈ G,
            (∑ J ∈ G.filter (fun J => rank I < rank J), volume (rectangleIco I ∩ rectangleIco J) ≤
              ENNReal.ofReal Dμ * volume (rectangleIco I)) ∧
            volume (rectangleIco I ∩ {x | (n : ℝ≥0∞) ≤ setOverlap rectangleIco
              (G.filter (fun J => rank I < rank J) : Set (Rectangle d)) x}) ≤
              ENNReal.ofReal ρ * volume (rectangleIco I) := by
  obtain ⟨ε, C, hε, hRH⟩ := rectangularReverseHolderPrinciple d hd s hs A
  let C' := max C 1
  have hC' : 0 < C' := zero_lt_one.trans_le (le_max_right C 1)
  let η : ℝ := (2 * C') ^ (-((1 + ε) / ε))
  have hη : 0 < η := Real.rpow_pos_of_pos (mul_pos two_pos hC') _
  let L : ℝ := (2 / (2 - 1)) ^ (m + 1)
  have hL : 0 < L := pow_pos (by norm_num) _
  -- Use the full-grid Lebesgue maximal bound in the overlap-square estimate.
  let Dμ := η⁻¹ ^ 2 * L ^ 2
  have hDμ : 0 < Dμ := mul_pos (pow_pos (inv_pos.2 hη) _) (pow_pos hL _)
  let n := ⌈Dμ / ρ⌉₊
  have hn : 1 ≤ n := Nat.ceil_pos.2 (div_pos hDμ hρ)
  have hnρ : Dμ ≤ (n : ℝ) * ρ := (div_le_iff₀ hρ).1 (Nat.le_ceil _)
  refine ⟨Dμ, hDμ, n, hn, hnρ, ?_⟩
  intro w hw hchar D G hG hsp
  let D' : ∀ i, CubeGrid (d i) := fun i => (D i).toCubeGrid
  have hG' : (G : Set (Rectangle d)) ⊆ gridRectangles D' := hG
  have hvol : MeasureSparse volume η (G : Set (Rectangle d)) := by
    apply volumeSparse_of_measureSparse hw hε hC' ?_
      (measureSparse_of_setSparse_rectangleIco (weightedMeasure_absolutelyContinuous w) hsp)
    intro R hR
    exact (hRH w hw hchar R (gridRectangles_subset_cubeRectangles D' (hG' hR))).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left C 1)) le_rfl)
  have hmax : MaximalBound volume (gridRectangles D') 2 L :=
    maximalBound_volume_gridRectangles (by omega) hd D' (by norm_num)
  -- Every remaining subfamily inherits the Lebesgue pieces, so the
  -- overlap-square estimate gives a rectangle to remove next.
  obtain ⟨rank, hrank, hsum⟩ := exists_rank
    (fun (H : Finset (Rectangle d)) I =>
      ∑ J ∈ H.erase I, volume (rectangle I ∩ rectangle J) ≤
        ENNReal.ofReal Dμ * volume (rectangle I)) G
    (fun H hH hne => exists_sum_inter_le_of_volumeSparse hη hL H hne
      (MeasureSparse.mono hvol fun J hJ => hH hJ)
      (MaximalBound.mono (fun J hJ => hG' (hH hJ)) H.countable_toSet hmax))
  refine ⟨rank, hrank, fun I hI => ?_⟩
  let H := G.filter fun J => rank I < rank J
  have hH : H = (G.filter fun J => rank I ≤ rank J).erase I := by
    ext J
    simp only [H, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hJ, hlt⟩
      exact ⟨fun heq => hlt.ne (congrArg rank heq).symm, hJ, hlt.le⟩
    · rintro ⟨hne, hJ, hle⟩
      exact ⟨hJ, lt_of_le_of_ne hle (fun heq => hne (hrank hJ hI heq.symm))⟩
  have hsumI : ∑ J ∈ H, volume (rectangle I ∩ rectangle J) ≤
      ENNReal.ofReal Dμ * volume (rectangle I) := by
    rw [hH]
    exact hsum I hI
  have hrect := fun R : Rectangle d =>
    Endpoint.rectangleIco_ae_eq_rectangle Measure.AbsolutelyContinuous.rfl R
  refine ⟨?_, ?_⟩
  · change ∑ J ∈ H, volume (rectangleIco I ∩ rectangleIco J) ≤
      ENNReal.ofReal Dμ * volume (rectangleIco I)
    rw [measure_congr (hrect I)]
    calc
      ∑ J ∈ H, volume (rectangleIco I ∩ rectangleIco J)
          = ∑ J ∈ H, volume (rectangle I ∩ rectangle J) := by
            refine Finset.sum_congr rfl fun J _ => ?_
            exact measure_congr ((hrect I).inter (hrect J))
      _ ≤ ENNReal.ofReal Dμ * volume (rectangle I) := hsumI
  · rw [volume_ordered_superlevel_eq, measure_congr (hrect I)]
    exact volume_multipleSet_le_of_sum I H hn hnρ hsumI

end Zygmund.HalfOpen.Density
