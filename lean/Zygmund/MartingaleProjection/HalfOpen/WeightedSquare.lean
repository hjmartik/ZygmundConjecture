module

public import Zygmund.MartingaleProjection.HalfOpen.Definitions
public import Zygmund.DyadicFamilies.EstimateImplications
import Zygmund.MaximalEstimates.Dyadic.SquareFunctions

open BoxIntegral MeasureTheory Set
open scoped ENNReal

namespace Zygmund.HalfOpen.Projection

open Zygmund.RectangleGeometry Zygmund.Dyadic.Specification
open Zygmund.DyadicFamilies.Maximal

private theorem cubeIco_ae_eq_coe {d : ℕ} (Q : Box (Fin d)) :
    cubeIco Q =ᵐ[(volume : Measure (Fin d → ℝ))] (Q : Set (Fin d → ℝ)) := by
  rw [_root_.Zygmund.DyadicFamilies.cubeIco_eq_pi, Box.coe_eq_pi, volume_pi]
  exact Measure.univ_pi_Ico_ae_eq_Icc.trans Measure.univ_pi_Ioc_ae_eq_Icc.symm

private theorem cubeAverageIco_ae_eq {d : ℕ} (Q : Box (Fin d)) (u : (Fin d → ℝ) → ℝ) :
    cubeAverageIco Q u =ᵐ[(volume : Measure (Fin d → ℝ))] cubeAverage Q u := by
  have hQ := cubeIco_ae_eq_coe Q
  have hμ := measure_congr hQ
  have hrest := Measure.restrict_congr_set hQ
  rw [Filter.eventuallyEqSet_iff] at hQ
  filter_upwards [hQ] with x hx
  simp only [cubeAverageIco, cubeAverage, cubeMean, Measure.real, hμ, hrest]
  by_cases h : x ∈ (Q : Set (Fin d → ℝ))
  · rw [indicator_of_mem (hx.mpr h), indicator_of_mem h]
  · rw [indicator_of_notMem (fun hm => h (hx.mp hm)), indicator_of_notMem h]

/-- For a single cube, changing only its boundary convention preserves the
martingale difference almost everywhere. -/
public theorem cubeDifferenceIco_ae_eq {d : ℕ} (Q : Box (Fin d)) (u : (Fin d → ℝ) → ℝ) :
    cubeDifferenceIco Q u =ᵐ[(volume : Measure (Fin d → ℝ))] cubeDifference Q u := by
  unfold cubeDifferenceIco cubeDifference
  filter_upwards [(Filter.eventually_all_finset (Prepartition.splitCenter Q).boxes).mpr
    (fun J _ => cubeAverageIco_ae_eq J u), cubeAverageIco_ae_eq Q u] with x hchildren hparent
  simp only [Pi.sub_apply, Finset.sum_apply, hparent]
  rw [Finset.sum_congr rfl hchildren]

/-- The weighted square-function estimate on half-open cubes. The real
functions `u, v` are integrable on the top cube and `v > 0` almost
everywhere there. -/
public theorem weightedSquareEstimateIco {d : ℕ} (hd : 0 < d) (D : _root_.Zygmund.DyadicFamilies.HalfOpenGrid d)
    (Q₀ : Box (Fin d)) (hQ₀ : ∃ l : ℤ, Q₀ ∈ D.cubes l)
    (u v : (Fin d → ℝ) → ℝ) (hu : IntegrableOn u (cubeIco Q₀) volume)
    (hv : IntegrableOn v (cubeIco Q₀) volume)
    (hvpos : ∀ᵐ x ∂(volume.restrict (cubeIco Q₀)), 0 < v x)
    (p : ℝ) (hp : 1 < p) (hp2 : p ≤ 2) :
    (∑' Q : subcubes D.toCubeGrid Q₀,
      ∫⁻ x in cubeIco Q.1, ENNReal.ofReal
        ((cubeDifferenceIco Q.1 u x) ^ 2 /
          ((∫ y in cubeIco Q.1, v y ∂volume) / volume.real (cubeIco Q.1)) ^ (2 - p)) ∂volume) ≤
    ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) * (2 - p)) * ((3 - p) / (p - 1))) *
      ∫⁻ x in cubeIco Q₀, ENNReal.ofReal ((u x) ^ 2 / (v x) ^ (2 - p)) ∂volume := by
  have htop := Measure.restrict_congr_set (cubeIco_ae_eq_coe Q₀)
  rw [IntegrableOn, htop] at hu hv
  rw [htop] at hvpos ⊢
  refine le_trans (le_of_eq (tsum_congr fun Q => ?_))
    (weightedSquareEstimate d hd D.toCubeGrid Q₀ hQ₀ u v hu hv hvpos p hp hp2)
  have hQ := cubeIco_ae_eq_coe Q.1
  have hμ := measure_congr hQ
  rw [Measure.restrict_congr_set hQ, cubeMean, Measure.real, hμ]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (cubeDifferenceIco_ae_eq Q.1 u)] with x hx
  simp only [hx, Measure.real]

end Zygmund.HalfOpen.Projection
