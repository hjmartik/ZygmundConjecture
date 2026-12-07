module

public import Zygmund.Lacunary.DyadicEndpoint
public import Zygmund.Lacunary.Specification
public import Zygmund.Continuous.WeightedTransfer

open MeasureTheory
open scoped ENNReal
open Zygmund.RectangleGeometry Zygmund.Weighted
open Zygmund.DyadicFamilies.Continuous
open Zygmund.WeightedFamilies.Continuous
open Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection (pairwiseWidthCount)
open Zygmund.Endpoint.Specification (setAverageMaximal)

namespace Zygmund.Lacunary

/-- Base-two logarithmic side lengths of the volume-one lacunary family. -/
@[expose] public noncomputable def lacunaryLogScales : Set (Fin 3 → ℝ) :=
  {v | ∃ s > (0 : ℝ), ∃ j : ℕ, 1 ≤ j ∧ v = lacunaryScaleTuple (Real.logb 2 s) (j : ℤ)}

private theorem rpow_lacunaryScaleTuple {s : ℝ} (hs : 0 < s) (j : ℕ) (i : Fin 3) :
    (2 : ℝ) ^ (lacunaryScaleTuple (Real.logb 2 s) (j : ℤ) i) = lacunarySideLengths s j i := by
  have hbase : (0 : ℝ) < 2 := by norm_num
  have hs' : (2 : ℝ) ^ Real.logb 2 s = s := Real.rpow_logb hbase (by norm_num) hs
  have hj : (2 : ℝ) ^ (j : ℤ) = ((2 ^ j : ℕ) : ℝ) := by simp
  fin_cases i
  · change (2 : ℝ) ^ (Real.logb 2 s + (2 : ℝ) ^ (j : ℤ)) = (2 : ℝ) ^ (2 ^ j : ℕ) * s
    rw [Real.rpow_add hbase, hs', hj, Real.rpow_natCast, mul_comm]
  · change (2 : ℝ) ^ (Real.logb 2 s - (2 : ℝ) ^ (j : ℤ)) = s / (2 : ℝ) ^ (2 ^ j : ℕ)
    rw [Real.rpow_sub hbase, hs', hj, Real.rpow_natCast]
  · change (2 : ℝ) ^ (-2 * Real.logb 2 s) = (s ^ 2)⁻¹
    rw [show (-2 : ℝ) * Real.logb 2 s = -(Real.logb 2 s * 2) by ring,
      Real.rpow_neg hbase.le, Real.rpow_mul hbase.le, hs']
    norm_num

/-- Applying the side-length map to the logarithmic tuples gives the continuous family of sides. -/
public theorem rpow_image_lacunaryLogScales :
    (fun v : Fin 3 → ℝ => fun i => (2 : ℝ) ^ v i) '' lacunaryLogScales = lacunarySides := by
  ext t
  constructor
  · rintro ⟨_, ⟨s, hs, j, hj, rfl⟩, rfl⟩
    exact ⟨s, hs, j, hj, funext (rpow_lacunaryScaleTuple hs j)⟩
  · rintro ⟨s, hs, j, hj, rfl⟩
    exact ⟨_, ⟨s, hs, j, hj, rfl⟩, funext (rpow_lacunaryScaleTuple hs j)⟩

private theorem monotone_logScaleRounding :
    Monotone (fun v : ℝ => rounding ((2 : ℝ) ^ v)) := by
  intro a b hab
  exact Zygmund.Endpoint.rounding_mono (by positivity)
    ((Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).2 hab)

/-- The adjacent rounded grids use the monotone integer labels obtained by rounding each side. -/
public theorem roundedFamily_lacunarySides (τ : ∀ _ : Fin 3, Fin 1 → Fin 3) :
    roundedFamily τ lacunarySides = dyadicScaleRectangles
      (fun i => (roundedHalfOpenGrid (τ i)).toCubeGrid)
      ((fun v : Fin 3 → ℝ => fun i => (2 : ℝ) ^ rounding ((2 : ℝ) ^ v i)) '' lacunaryLogScales) := by
  let G := fun i => (roundedHalfOpenGrid (τ i)).toCubeGrid
  rw [← rpow_image_lacunaryLogScales]
  ext R
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, hR⟩
    exact ⟨fun i => ⟨_, hR i⟩, _, ⟨v, hv, rfl⟩,
      fun i j => (G i).side_length _ _ (hR i) j⟩
  · rintro ⟨hG, _, ⟨v, hv, rfl⟩, hSides⟩
    refine ⟨_, ⟨v, hv, rfl⟩, fun i => ?_⟩
    obtain ⟨k, hk⟩ := hG i
    have he : (2 : ℝ) ^ k = (2 : ℝ) ^ rounding ((2 : ℝ) ^ v i) :=
      ((G i).side_length k _ hk 0).symm.trans (hSides i 0)
    have hk' : k = rounding ((2 : ℝ) ^ v i) := by
      exact le_antisymm ((zpow_le_zpow_iff_right₀ one_lt_two).1 he.le)
        ((zpow_le_zpow_iff_right₀ one_lt_two).1 he.ge)
    exact hk' ▸ hk

/-- The logarithmic width bound holds uniformly on every adjacent grid of the continuous family. -/
public theorem lacunaryRoundedWidthCount :
    ∃ C > (0 : ℝ), ∀ (τ : ∀ _ : Fin 3, Fin 1 → Fin 3) (T : ℕ),
      (pairwiseWidthCount (roundedFamily τ lacunarySides) T : ℝ) ≤
        C * (1 + (T : ℝ)) * Real.log (Real.exp 1 + (T : ℝ)) := by
  obtain ⟨C, hC, hcount⟩ := lacunaryDyadicWidthCount
  refine ⟨C, hC, fun τ T => ?_⟩
  rw [roundedFamily_lacunarySides]
  apply hcount (fun _ => 1) (fun _ => by decide)
    (fun i => roundedHalfOpenGrid (τ i)) T lacunaryLogScales
    (fun _ v => rounding ((2 : ℝ) ^ v)) ?_ (fun _ => monotone_logScaleRounding.monotoneOn _)
  rintro _ ⟨s, _, j, _, rfl⟩
  exact ⟨Real.logb 2 s, (j : ℤ), rfl⟩

/-- The dyadic endpoint bound is uniform over the adjacent grids used in the continuous comparison. -/
public theorem lacunaryRoundedEndpoint {w : Point (fun _ : Fin 3 => 1) → ℝ}
    (hw : RectangularAInfty w) :
    ∃ C > (0 : ℝ), ∀ (τ : ∀ _ : Fin 3, Fin 1 → Fin 3)
      (f : Point (fun _ : Fin 3 => 1) → ℝ), LocallyIntegrable f (weightedMeasure w) →
      ∀ lam : ℝ, 0 < lam →
        let μ := weightedMeasure w
        μ {x | ENNReal.ofReal lam < setAverageMaximal μ rectangleIco
          (roundedFamily τ lacunarySides) f x} ≤
          ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (iteratedLogGrowth (|f x| / lam)) ∂μ := by
  obtain ⟨C, hC, hendpoint⟩ := lacunaryDyadicEndpoint (fun _ => 1) (fun _ => by decide) hw
  refine ⟨C, hC, fun τ f hf lam hlam => ?_⟩
  rw [roundedFamily_lacunarySides]
  exact hendpoint (fun i => roundedHalfOpenGrid (τ i)) lacunaryLogScales
    (fun _ v => rounding ((2 : ℝ) ^ v))
    (by rintro _ ⟨s, _, j, _, rfl⟩; exact ⟨Real.logb 2 s, (j : ℤ), rfl⟩)
    (fun _ => monotone_logScaleRounding.monotoneOn _) f hf lam hlam

end Zygmund.Lacunary
