module

public import Zygmund.Continuous.FreeSides.Lower
public import Zygmund.Continuous.Slicing.WeightNorm
public import Zygmund.DyadicFamilies.EstimateImplications
import Zygmund.Continuous.CubeIndicatorMoments

/-! # Continuous and dyadic lower bounds from the free sides -/

open BoxIntegral MeasureTheory
open scoped BigOperators ENNReal
open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification
open Zygmund.DyadicFamilies Zygmund.DyadicFamilies.Continuous Zygmund.DyadicFamilies.HalfOpen
open Zygmund.DyadicFamilies.HalfOpen.Continuous.WeightNorm

namespace Zygmund.WeightedFamilies.Continuous

private theorem cubeIndicatorMoment_of_shellMoment {n : ℕ} (hn : 0 < n)
    (D : CubeGrid n) {p : ℝ} (hp : 1 < p) (hp₂ : p ≤ 2) :
    let P := _root_.Zygmund.DyadicFamilies.Continuous.ancestor D (_root_.Zygmund.DyadicFamilies.Continuous.cornerCube n 0) 0
    ENNReal.ofReal (((2 : ℝ) ^ (n + 3))⁻¹ * (p / (p - 1))) ≤
      ∫⁻ y, Weighted.cubeMaximal volume D
        ((P : Set (Fin n → ℝ)).indicator (fun _ => (1 : ENNReal))) y ^ p := by
  let P := _root_.Zygmund.DyadicFamilies.Continuous.ancestor D (_root_.Zygmund.DyadicFamilies.Continuous.cornerCube n 0) 0
  have hP : P ∈ D.cubes 0 :=
    _root_.Zygmund.DyadicFamilies.Continuous.ancestor_mem D (_root_.Zygmund.DyadicFamilies.Continuous.cornerCube n 0) 0
  have hSide : ∀ j, P.upper j - P.lower j = (2 : ℝ) ^ (0 : ℕ) := by
    intro j
    simpa only [P, Nat.cast_zero] using
      _root_.Zygmund.DyadicFamilies.Continuous.ancestor_side D (_root_.Zygmund.DyadicFamilies.Continuous.cornerCube n 0) 0 j
  have hVolume : volume (P : Set (Fin n → ℝ)) = 1 := by
    rw [(_root_.Zygmund.DyadicFamilies.Continuous.volume_of_side hSide).1]
    simp
  change _ ≤ ∫⁻ y, Weighted.cubeMaximal volume D
    ((P : Set (Fin n → ℝ)).indicator (fun _ => (1 : ENNReal))) y ^ p
  rw [cubeIndicator_shellMoment hn D hP p hp hp₂, hVolume, one_mul]
  have hTerm (j : ℕ) : (2 : ℝ) ^ (-(((j + 1 : ℕ) : ℝ) * n * (p - 1))) =
      (((2 : ℝ) ^ ((j + 1) * n))⁻¹) ^ (p - 1) := by
    rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_neg (by norm_num)]
    push_cast
    ring_nf
  simp_rw [hTerm]
  obtain ⟨_, hsum⟩ := _root_.Zygmund.DyadicFamilies.Continuous.summable_and_le_tsum_shell hn hp hp₂
  have hTwo : (2 : ℝ) ≤ 2 ^ n := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
  have hHalf : (1 : ℝ) / 2 ≤ 1 - ((2 : ℝ) ^ n)⁻¹ := by
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 2) hTwo
    linarith
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (1 / 4 : ℝ) * (((2 : ℝ) ^ (n + 1))⁻¹ * (p / (p - 1))) := by
      rw [show n + 3 = (n + 1) + 2 by omega, pow_add]
      ring
    _ ≤ (1 - ((2 : ℝ) ^ n)⁻¹) *
        ∑' j : ℕ, (((2 : ℝ) ^ ((j + 1) * n))⁻¹) ^ (p - 1) :=
      mul_le_mul (by linarith) hsum (by positivity) (by linarith)
    _ ≤ _ := by linarith

/-- The constant in the lower bound depends only on the total dimension. Both conclusions
hold for every `1 < p < ∞`. The dyadic conclusion uses the half-open product grid. -/
public theorem freeSideLower_uniform (N : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {m : ℕ} (d : Fin m → ℕ), (∀ i, 0 < d i) → ∑ i, d i = N →
      ∀ k : ℕ, 1 ≤ k → k < m →
      (∀ S : Set (Fin m → ℝ), (∀ s ∈ S, ∀ i, 0 < s i) →
        (∀ a : Fin m → ℤ, ∃ s ∈ S, ∀ i : Fin m, (i : ℕ) < k → s i = (2 : ℝ) ^ a i) →
        ∀ p : ℝ, 1 < p → ENNReal.ofReal (c * (p / (p - 1)) ^ k) ≤
          maximalOpNorm volume openRectangle (scaleRectangles (d := d) S) p) ∧
      (∀ S : Set (Fin m → ℝ),
        (∀ a : Fin m → ℤ, ∃ b : Fin m → ℤ, (∀ i : Fin m, (i : ℕ) < k → b i = a i) ∧
          (fun i => (2 : ℝ) ^ b i) ∈ S) →
        ∀ (D : ∀ i, HalfOpenGrid (d i)) (p : ℝ), 1 < p →
          ENNReal.ofReal (c * (p / (p - 1)) ^ k) ≤
            maximalOpNorm volume rectangleIco (dyadicScaleRectangles (fun i => (D i).toCubeGrid) S) p) := by
  obtain ⟨c, hc, h⟩ :=
    freeScaleLowerAllExponents_of_cubeIndicatorMoment cubeIndicatorMoment_of_shellMoment N
  refine ⟨c, hc, fun {m} d hd hdN k hk hkm => ?_⟩
  have hc_pos (p : ℝ) (hp : 1 < p) : 0 < c * (p / (p - 1)) ^ k :=
    mul_pos hc (pow_pos (div_pos (zero_lt_one.trans hp) (sub_pos.2 hp)) _)
  constructor
  · intro S hS hfree p hp
    exact (ofReal_le_maximalOpNorm_iff_normLowerBound (hc_pos p hp)).2
      ((h m d hd hdN k hk hkm S hS).1 hfree p hp)
  · intro S hfree D p hp
    let D' := fun i => (D i).toCubeGrid
    have hlow := (h m d hd hdN k hk hkm {s ∈ S | ∀ i, 0 < s i}
      (fun _ hs => hs.2)).2 (fun a => by
        obtain ⟨b, hb, hbS⟩ := hfree a
        exact ⟨b, hb, hbS, fun i => zpow_pos two_pos _⟩) D' p hp
    have hEq : dyadicScaleRectangles D' {s ∈ S | ∀ i, 0 < s i} =
        dyadicScaleRectangles D' S := by
      ext R
      constructor
      · rintro ⟨hR, s, hs, hside⟩
        exact ⟨hR, s, hs.1, hside⟩
      · rintro ⟨hR, s, hs, hside⟩
        refine ⟨hR, s, ⟨hs, fun i => ?_⟩, hside⟩
        have hsi := hside i ⟨0, hd i⟩
        linarith [(R i).lower_lt_upper ⟨0, hd i⟩]
    rw [hEq] at hlow
    have hcount : (dyadicScaleRectangles D' S).Countable :=
      (countable_gridRectangles D').mono (fun _ hR => hR.1)
    rw [maximalOpNorm_rectangleIco_eq_rectangle Measure.AbsolutelyContinuous.rfl hcount]
    exact (ofReal_le_maximalOpNorm_iff_normLowerBound (hc_pos p hp)).2 hlow

end Zygmund.WeightedFamilies.Continuous
