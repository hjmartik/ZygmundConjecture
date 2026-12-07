module

public import Zygmund.Counting.MixedSignsAndOverlap
public import Zygmund.Counting.DistinctGrowth
public import Zygmund.Counting.SignedCounts.Intersection
public import Zygmund.DyadicFamilies.Signed.Upper
import Zygmund.ChangeOfMeasure.UniformSparseBounds
import Zygmund.FixedFamily.Exhaustion.StrongRange
import Zygmund.Slicing.Endpoint
import Zygmund.Weights.Specification.AverageAndSparsityIdentities

/-! # Weighted power and logarithmic bounds from dyadic label counts -/

open MeasureTheory
open scoped BigOperators ENNReal
open Zygmund.RectangleGeometry Zygmund.Weighted Zygmund.DyadicFamilies
open Zygmund.DyadicFamilies.FixedFamily
open Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection
open Zygmund.DyadicFamilies.HalfOpen.MeasureComparison (exists_uniform_positive_pair_iff)
open Zygmund.DyadicFamilies.HalfOpen.Exhaustion.StrongRange (strongBound_const_mono)
open Zygmund.DyadicFamilies.HalfOpen.Signed.Upper
  (SeparatelyMonotoneInt exists_signedWeaklyIncomparable_dyadicZygmund)
open Zygmund.Endpoint.Specification (setAverageMaximal)
open Zygmund.HalfOpen.Density (normalizedOverlapExponential)

namespace Zygmund.WeightedFamilies

private theorem uniformForWeightedMeasures {m : ℕ} (N : ℕ) {s A : ℝ}
    {P : (d : Fin m → ℕ) → Measure (Point d) → ℝ → Prop}
    (hmono : ∀ d μ C C', C ≤ C' → P d μ C → P d μ C')
    (hlocal : ∀ d : Fin m → ℕ, (∀ i, 0 < d i) → ∃ C : ℝ,
      ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        P d (weightedMeasure w) C) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : Fin m → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
      ∀ w : Point d → ℝ, (∀ᵐ x ∂volume, 0 < w x) → LocallyIntegrable w volume →
      rectangularCharacteristic s w ≤ ENNReal.ofReal A → P d (weightedMeasure w) C := by
  obtain ⟨C, hC⟩ := Slicing.exists_uniform_of_dims N
    (fun d C => ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      P d (weightedMeasure w) C)
    (fun d C C' hle h w hw hA => hmono d _ C C' hle (h w hw hA)) hlocal
  refine ⟨max C 1, lt_max_of_lt_right zero_lt_one, fun d hd hsum w hw hloc hA => ?_⟩
  have hae := positiveRepresentative_ae_eq hw
  rw [← weightedMeasure_congr_ae hae]
  exact hmono d _ C _ (le_max_left _ _)
    (hC d hd hsum _ (isWeight_positiveRepresentative hw hloc)
      (by rwa [rectangularCharacteristic_congr_ae s hae]))

/-- The power and logarithmic bounds for the counts for weighted half-open grids, with the factor B explicit. -/
public theorem labelCountLogarithmicEndpoint_uniform {n : ℕ} (hn : 2 ≤ n + 1) (N : ℕ)
    (s A α θ : ℝ) (hs : 1 < s) (hα : 0 ≤ α) (hθ : 0 ≤ θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
      ∀ w : Point d → ℝ, (∀ᵐ x ∂volume, 0 < w x) → LocallyIntegrable w volume →
      rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d)), E ⊆ halfOpenGridRectangles D →
      ∀ B : ℝ, 0 < B →
      (∀ T : ℝ, 0 ≤ T → (pairwiseWidthCount E ⌊T⌋₊ : ℝ) ≤
        B * (1 + T) ^ α * Real.log (Real.exp 1 + T) ^ θ) →
      ∀ f : Point d → ℝ, LocallyIntegrable f (weightedMeasure w) → ∀ lam : ℝ, 0 < lam →
        let μ := weightedMeasure w
        let u := fun x => |f x| / lam
        μ {x | ENNReal.ofReal lam < setAverageMaximal μ rectangleIco E f x} ≤
          ENNReal.ofReal (C * B) * ∫⁻ x, ENNReal.ofReal
            (u x * (Real.log (Real.exp 1 + u x) ^ α *
              Real.log (Real.log (Real.exp (Real.exp 1) + u x)) ^ θ)) ∂μ := by
  refine uniformForWeightedMeasures N (P := fun d μ C =>
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d)), E ⊆ halfOpenGridRectangles D →
    ∀ B : ℝ, 0 < B →
    (∀ T : ℝ, 0 ≤ T → (pairwiseWidthCount E ⌊T⌋₊ : ℝ) ≤
      B * (1 + T) ^ α * Real.log (Real.exp 1 + T) ^ θ) →
    ∀ f : Point d → ℝ, LocallyIntegrable f μ → ∀ lam : ℝ, 0 < lam →
      let u := fun x => |f x| / lam
      μ {x | ENNReal.ofReal lam < setAverageMaximal μ rectangleIco E f x} ≤
        ENNReal.ofReal (C * B) * ∫⁻ x, ENNReal.ofReal
          (u x * (Real.log (Real.exp 1 + u x) ^ α *
            Real.log (Real.log (Real.exp (Real.exp 1) + u x)) ^ θ)) ∂μ) ?_ ?_
  · intro d μ C C' hle h D E hE B hB hW f hf lam hlam
    exact (h D E hE B hB hW f hf lam hlam).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hle hB.le)) le_rfl)
  · intro d hd
    obtain ⟨C, _, h⟩ := _root_.Zygmund.HalfOpen.labelCountLogarithmicEndpoint d hn hd (A := A) hs hα hθ
    exact ⟨C, h⟩

/-- The strong maximal estimate from distinct-label growth. The constant before
the explicit count factor is uniform in `B` and `θ`. -/
public theorem labelCountLogarithmicStrong_uniform {n : ℕ} (hn : 2 ≤ n + 1) (N : ℕ)
    (s A β : ℝ) (hs : 1 < s) (hβ : 0 ≤ β) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
      ∀ w : Point d → ℝ, (∀ᵐ x ∂volume, 0 < w x) → LocallyIntegrable w volume →
      rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ B θ : ℝ, 0 < B → 0 ≤ θ →
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d)), E ⊆ halfOpenGridRectangles D →
      (∀ T : ℝ, 0 ≤ T → (pairwiseDistinctCount E ⌊T⌋₊ : ℝ) ≤
        B * (1 + T) ^ β * Real.log (Real.exp 1 + T) ^ θ) →
      ∀ p : ℝ, 1 < p →
        let q := p / (p - 1)
        StrongBound (weightedMeasure w) rectangleIco E p
          (C * B * q ^ β * Real.log (Real.exp 1 + q) ^ θ) := by
  refine uniformForWeightedMeasures N (P := fun d μ C =>
    ∀ B θ : ℝ, 0 < B → 0 ≤ θ →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d)), E ⊆ halfOpenGridRectangles D →
    (∀ T : ℝ, 0 ≤ T → (pairwiseDistinctCount E ⌊T⌋₊ : ℝ) ≤
      B * (1 + T) ^ β * Real.log (Real.exp 1 + T) ^ θ) →
    ∀ p : ℝ, 1 < p →
      let q := p / (p - 1)
      StrongBound μ rectangleIco E p
        (C * B * q ^ β * Real.log (Real.exp 1 + q) ^ θ)) ?_ ?_
  · intro d μ C C' hle h B θ hB hθ D E hE hN p hp q
    apply strongBound_const_mono _ (h B θ hB hθ D E hE hN p hp)
    have hq : 0 ≤ q := div_nonneg (zero_lt_one.trans hp).le (sub_pos.2 hp).le
    have hlog : 0 ≤ Real.log (Real.exp 1 + q) :=
      Real.log_nonneg ((Real.one_le_exp zero_le_one).trans (le_add_of_nonneg_right hq))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hB.le)
        (Real.rpow_nonneg hq _)) (Real.rpow_nonneg hlog _)
  · intro d hd
    obtain ⟨C, _, h⟩ := _root_.Zygmund.HalfOpen.Density.labelCountLogarithmicStrong d hn hd (A := A) hs hβ
    exact ⟨C, fun w hw hA B θ hB hθ => h B θ hB hθ w hw hA⟩

private theorem normalizedOverlapExponential_mono {c c' : ℝ} (h : c' ≤ c)
    (β θ : ℝ) (t : ℝ≥0∞) :
    normalizedOverlapExponential c' β θ t ≤ normalizedOverlapExponential c β θ t := by
  by_cases ht : t = ⊤
  · simp [normalizedOverlapExponential, ht]
  · simp only [normalizedOverlapExponential, ht, ite_false]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hlog : 0 ≤ Real.log (Real.exp 1 + t.toReal) :=
      Real.log_nonneg ((Real.one_le_exp zero_le_one).trans
        (le_add_of_nonneg_right ENNReal.toReal_nonneg))
    exact mul_le_mul_of_nonneg_right h
      (Real.rpow_nonneg (div_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hlog _)) _)

private def NormalizedSparseBound {m : ℕ} (d : Fin m → ℕ) (s A B β θ c : ℝ) : Prop :=
  ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d)), E ⊆ halfOpenGridRectangles D →
    (∀ T : ℝ, 0 ≤ T → (pairwiseDistinctCount E ⌊T⌋₊ : ℝ) ≤
      B * (1 + T) ^ β * Real.log (Real.exp 1 + T) ^ θ) →
    ∀ G ⊆ E, ∀ η : ℝ, 0 < η → η ≤ 1 → SetSparse (weightedMeasure w) rectangleIco η G →
    let μ := weightedMeasure w
    (∫⁻ x in setShadow rectangleIco G,
      normalizedOverlapExponential c β θ (ENNReal.ofReal η * setOverlap rectangleIco G x) ∂μ) ≤
      ENNReal.ofReal (Real.exp 1 + 1) * μ (setShadow rectangleIco G)

/-- The exponential sparse overlap estimate has constant `e + 1`. -/
public theorem labelCountLogarithmicSparseExponential_uniform {n : ℕ} (hn : 2 ≤ n + 1) (N : ℕ)
    (s A B β θ : ℝ) (hs : 1 < s) (hB : 0 < B) (hβ : 0 < β) (hθ : 0 ≤ θ) :
    ∃ c : ℝ, 0 < c ∧ ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
      ∀ w : Point d → ℝ, (∀ᵐ x ∂volume, 0 < w x) → LocallyIntegrable w volume →
      rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d)), E ⊆ halfOpenGridRectangles D →
      (∀ T : ℝ, 0 ≤ T → (pairwiseDistinctCount E ⌊T⌋₊ : ℝ) ≤
        B * (1 + T) ^ β * Real.log (Real.exp 1 + T) ^ θ) →
      ∀ G ⊆ E, ∀ η : ℝ, 0 < η → η ≤ 1 → SetSparse (weightedMeasure w) rectangleIco η G →
      let μ := weightedMeasure w
      (∫⁻ x in setShadow rectangleIco G,
        normalizedOverlapExponential c β θ (ENNReal.ofReal η * setOverlap rectangleIco G x) ∂μ) ≤
        ENNReal.ofReal (Real.exp 1 + 1) * μ (setShadow rectangleIco G) := by
  have hlocal (d : Fin (n + 1) → ℕ) (hd : ∀ i, 0 < d i) (_ : Unit) :
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ NormalizedSparseBound d s A B β θ c := by
    obtain ⟨c, hc, h⟩ :=
      _root_.Zygmund.HalfOpen.Density.labelCountLogarithmicSparseExponential d hn hd (A := A) hs hB hβ hθ
    exact ⟨c, 1, hc, one_pos, h⟩
  obtain ⟨c, _, hc, _, h⟩ := (exists_uniform_positive_pair_iff
    (fun d (_ : Unit) c _ => NormalizedSparseBound d s A B β θ c) (by
      intro d _ c C c' C' hle _ h w hw hA D E hE hN G hG η hη hη₁ hsp
      exact (lintegral_mono fun x => normalizedOverlapExponential_mono hle β θ _).trans
        (h w hw hA D E hE hN G hG η hη hη₁ hsp))).mp hlocal N
  refine ⟨c, hc, fun d hd hsum w hw hloc hA D E hE hN G hG η hη hη₁ hsp => ?_⟩
  have hae := positiveRepresentative_ae_eq hw
  rw [← weightedMeasure_congr_ae hae] at hsp ⊢
  exact h d hd hsum () _ (isWeight_positiveRepresentative hw hloc)
    (by rwa [rectangularCharacteristic_congr_ae s hae]) D E hE hN G hG η hη hη₁ hsp

/-- The dyadic endpoint for mixed signs, including two blocks and endpoint power zero. -/
public theorem signedEndpointByWidth_uniform {n : ℕ} (hn : 2 ≤ n + 1) (N : ℕ)
    (s A : ℝ) (hs : 1 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
      ∀ w : Point d → ℝ, (∀ᵐ x ∂volume, 0 < w x) → LocallyIntegrable w volume →
      rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d)), E ⊆ halfOpenGridRectangles D →
      ∀ P : Finset (Fin (n + 1)), SignedWeaklyIncomparable E P →
        EndpointEstimate (weightedMeasure w) rectangleIco E (↑(n + 1 - 2) : ℝ) C := by
  refine uniformForWeightedMeasures N (P := fun d μ C =>
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d)), E ⊆ halfOpenGridRectangles D →
    ∀ P : Finset (Fin (n + 1)), SignedWeaklyIncomparable E P →
      EndpointEstimate μ rectangleIco E (↑(n + 1 - 2) : ℝ) C) ?_ ?_
  · intro d μ C C' hle h D E hE P hP f hf lam hlam
    exact (h D E hE P hP f hf lam hlam).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal hle) le_rfl)
  · intro d hd
    obtain ⟨C, _, h⟩ := _root_.Zygmund.HalfOpen.signedEndpointByWidth d hn hd (A := A) hs
    exact ⟨C, fun w hw hA D E hE P hP => h w hw hA D E P hE hP⟩

/-- The mixed-sign width estimate gives a dyadic endpoint uniform over the graphs. -/
public theorem dyadicGraphEndpointByWidth_uniform {n : ℕ} (hn : 2 ≤ n + 1) (N : ℕ)
    (s A : ℝ) (hs : 1 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
      ∀ w : Point d → ℝ, (∀ᵐ x ∂volume, 0 < w x) → LocallyIntegrable w volume →
      rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (Φ : (Fin n → ℤ) → ℤ),
        SeparatelyMonotoneInt Φ → (∃ i, MonotoneIn Φ i) →
        EndpointEstimate (weightedMeasure w) rectangleIco
          (dyadicZygmundRectangles (fun i => (D i).toCubeGrid) Φ) (↑(n + 1 - 2) : ℝ) C := by
  obtain ⟨C, hC, h⟩ := signedEndpointByWidth_uniform hn N s A hs
  refine ⟨C, hC, fun d hd hsum w hw hloc hA D Φ hsep hinc => ?_⟩
  obtain ⟨P, hP⟩ := exists_signedWeaklyIncomparable_dyadicZygmund d hd
    (fun i => (D i).toCubeGrid) Φ hsep hinc
  exact h d hd hsum w hw hloc hA D _ (Slicing.dyadicZygmundRectangles_subset_gridRectangles _ Φ)
    P hP

end Zygmund.WeightedFamilies
