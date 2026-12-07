module

public import Zygmund.Continuous.Slicing.ExactTransfer
public import Zygmund.Continuous.Slicing.SliceCriteria

/-! # Continuous comparison under doubling on the original family -/

open MeasureTheory
open scoped BigOperators ENNReal
open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification
open Zygmund.DyadicFamilies.Continuous
open Zygmund.DyadicFamilies.HalfOpen.Continuous.ExactTransfer
open Zygmund.DyadicFamilies.HalfOpen.Continuous.WeightNorm

namespace Zygmund.WeightedFamilies.Continuous

private theorem card_dilationTranslations {m : ℕ} (d : Fin m → ℕ) (n : ℕ) :
    Fintype.card (∀ i, Fin (d i) → Fin n) = n ^ ∑ i, d i := by
  classical
  rw [Fintype.card_pi]
  simp only [Fintype.card_fun, Fintype.card_fin]
  exact Finset.prod_pow_eq_pow_sum _ _ _

/-- The domination and both transfer factors with one constant for all decompositions
of the total dimension. The translate cover of the dilate supplies the constant. -/
public theorem continuousTransfer_doubling_uniform (N : ℕ) (D : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {m : ℕ} (d : Fin m → ℕ), ∑ i, d i = N →
      ∀ (S : Set (Fin m → ℝ)), (∀ s ∈ S, ∀ i, 0 < s i) →
      ∀ (μ : Measure (Point d)), FamilyDoubling μ D (scaleRectangles S) →
      (∀ (f : Point d → ℝ) (x : Point d),
        setAverageMaximal μ openRectangle (scaleRectangles S) f x ≤
          ENNReal.ofReal K * ⨆ tau : ∀ i, Fin (d i) → Fin 3,
            setAverageMaximal μ rectangleIco (roundedFamily tau S) f x) ∧
      (∀ {α C₀ : ℝ}, 0 ≤ α → 0 ≤ C₀ →
        (∀ tau : ∀ i, Fin (d i) → Fin 3,
          EndpointBound μ rectangleIco (roundedFamily tau S) α C₀) →
        EndpointBound μ openRectangle (scaleRectangles S) α
          ((3 : ℝ) ^ N * C₀ * K * (1 + Real.log K) ^ α)) ∧
      (∀ {p : ℝ}, 1 < p →
        maximalOpNorm μ openRectangle (scaleRectangles S) p ≤
          ENNReal.ofReal ((3 : ℝ) ^ ((N : ℝ) / p) * K) *
            ⨆ tau : ∀ i, Fin (d i) → Fin 3,
              maximalOpNorm μ rectangleIco (roundedFamily tau S) p) := by
  let K : ℝ := (33 : ℝ) ^ N * max D 1 ^ 16
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (one_le_pow₀ (le_max_right _ _))
  refine ⟨K, hK, fun d hN S hS μ hD => ?_⟩
  have hdilate : ∀ R ∈ scaleRectangles S,
      μ (concentricDilate 16 R) ≤ ENNReal.ofReal K * μ (interior (rectangle R)) := by
    intro R hR
    have h := measure_concentricDilate_le_of_translate_mem
      (μ := μ) (Dc := D) (G := scaleRectangles S)
      (fun R hR h => translateRectangle_mem_scaleRectangles hR h)
      (familyDoubling_iff.1 hD) hR (N := 16) (by norm_num)
    have hcard : (Fintype.card (∀ i, Fin (d i) → Fin (2 * 16 + 1)) : ℝ) = (33 : ℝ) ^ N := by
      rw [card_dilationTranslations, hN, Nat.cast_pow]
      norm_num
    simpa only [K, hcard, Nat.cast_ofNat] using h
  have hdom := fun f x => setAverageMaximal_scale_le_of_dilate μ hS hdilate f x
  refine ⟨hdom, ?_, ?_⟩
  · intro α C₀ hα hC₀ hF
    simpa only [hN] using
      endpointBound_scaleRectangles_of_ae_domination hK hα hC₀
        (fun f _ => ae_of_all _ (hdom f)) hF
  · intro p hp
    simpa only [hN] using
      maximalOpNorm_scaleRectangles_le_of_ae_domination (zero_lt_one.trans hp)
        (zero_le_one.trans hK) (fun f _ => ae_of_all _ (hdom f))

end Zygmund.WeightedFamilies.Continuous
