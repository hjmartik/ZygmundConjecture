module

public import Zygmund.Weights.OrderedSelection
public import Zygmund.Weights.SliceWeights
public import Zygmund.Weights.StrongMaximalInduction
public import Zygmund.Weights.ReverseHolder

/-!
# Change of measure and sparse overlap

The Córdoba–Fefferman selection gives the finite covering used in the
maximal comparison. The weighted strong maximal estimate and
rectangular reverse Hölder inequality give change of measure on the
same rectangle family.

For weakly incomparable families, the Lebesgue estimate for
`1 < p ≤ 2` gives the uniform weighted estimate for all `1 < p < ∞`
and the weighted sparse overlap estimates. The statements for weights
positive almost everywhere follow by using positive representatives.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.Weighted

open Zygmund.RectangleGeometry

variable {m : ℕ}

/-- The comparison of weighted and Lebesgue maximal operators (positive representatives), for `m ≥ 2`. -/
theorem weightedMaximalComparison (hm : 2 ≤ m) (d : Fin m → ℕ) :
    WeightedMaximalComparison d :=
  weightedMaximalComparison_of_strongMaximal_reverseHolder hm d
    (weightedFullGridBoundAtWeightExponent d) (rectangularReverseHolderPrinciple d)

/-- The change of measure (positive representatives), for `m ≥ 2`. -/
theorem weightedMaximalTransfer (hm : 2 ≤ m) (d : Fin m → ℕ) : WeightedMaximalTransfer d :=
  weightedMaximalTransfer_of_strongMaximal_reverseHolder hm d
    (weightedFullGridBoundAtWeightExponent d) (rectangularReverseHolderPrinciple d)

/-- The uniform weighted bounds from the Lebesgue maximal estimate (positive representatives), conditional on the unweighted
estimate of the maximal estimate for weakly incomparable families. -/
theorem weightedWeaklyIncomparableMaximal_of_unweighted (d : Fin m → ℕ)
    (hU : LebesgueWeaklyIncomparableMaximalBound d) : WeightedWeaklyIncomparableMaximal d :=
  weightedWeaklyIncomparableMaximal_of_maximal_reverseHolder d hU (weightedFullGridBoundAtWeightExponent d)
    (rectangularReverseHolderPrinciple d)

/-- The sparse overlap (positive representatives), conditional on the unweighted estimate of
the maximal estimate for weakly incomparable families. -/
theorem weightedSparseOverlap_of_unweighted (d : Fin m → ℕ)
    (hU : LebesgueWeaklyIncomparableMaximalBound d) : WeightedSparseOverlap d :=
  weightedSparseOverlap_of_maximal_reverseHolder d hU (weightedFullGridBoundAtWeightExponent d)
    (rectangularReverseHolderPrinciple d)

/-- The comparison of weighted and Lebesgue maximal operators for weights positive almost everywhere, `m ≥ 2`. -/
theorem weightedMaximalComparison_ae (hm : 2 ≤ m) (d : Fin m → ℕ) (hd : ∀ i, 0 < d i)
    (s : ℝ) (hs : 1 < s) (A : ℝ) :
    ∃ C : ℝ, ∀ w : Point d → ℝ, (∀ᵐ x, 0 < w x) → LocallyIntegrable w volume →
      rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, CubeGrid (d i)) (G : Set (Rectangle d)), G ⊆ gridRectangles D →
      ∀ p : ℝ, 1 < p → ∀ f : Point d → ℝ, AEMeasurable f (weightedMeasure w) →
        eLpNorm (measureMaximal (weightedMeasure w) G f) (ENNReal.ofReal p)
            (weightedMeasure w) ≤
          ENNReal.ofReal C *
            eLpNorm (fun x => (ENNReal.ofReal (w x))⁻¹ * maximal G (fun y => w y * f y) x)
              (ENNReal.ofReal p) (weightedMeasure w) :=
  (weightedMaximalComparison hm d).of_ae_pos hd s hs A

/-- The change of measure for weights positive almost everywhere, `m ≥ 2`. -/
theorem weightedMaximalTransfer_ae (hm : 2 ≤ m) (d : Fin m → ℕ) (hd : ∀ i, 0 < d i)
    (s : ℝ) (hs : 1 < s) (A C₀ k : ℝ) (hk : 0 ≤ k) :
    ∃ C : ℝ, ∀ (D : ∀ i, CubeGrid (d i)) (G : Set (Rectangle d)), G ⊆ gridRectangles D →
      (∀ p : ℝ, 1 < p → p ≤ 2 → MaximalBound volume G p (C₀ * (p / (p - 1)) ^ k)) →
      ∀ w : Point d → ℝ, (∀ᵐ x, 0 < w x) → LocallyIntegrable w volume →
      rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ p : ℝ, 1 < p → MaximalBound (weightedMeasure w) G p (C * (p / (p - 1)) ^ k) :=
  (weightedMaximalTransfer hm d).of_ae_pos hd s hs A C₀ k hk

/-- The uniform weighted bounds from the Lebesgue maximal estimate for weights positive almost everywhere, conditional on the
unweighted estimate of the maximal estimate for weakly incomparable families. -/
theorem weightedWeaklyIncomparableMaximal_ae_of_unweighted (d : Fin m → ℕ)
    (hU : LebesgueWeaklyIncomparableMaximalBound d) (hm : 2 ≤ m) (hd : ∀ i, 0 < d i) (s : ℝ)
    (hs : 1 < s) (A : ℝ) :
    ∃ C : ℝ, ∀ w : Point d → ℝ, (∀ᵐ x, 0 < w x) → LocallyIntegrable w volume →
      rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, CubeGrid (d i)) (G : Set (Rectangle d)), G ⊆ gridRectangles D →
      WeaklyIncomparable G → ∀ p : ℝ, 1 < p →
        MaximalBound (weightedMeasure w) G p (C * (p / (p - 1)) ^ ((m : ℝ) - 1)) :=
  (weightedWeaklyIncomparableMaximal_of_unweighted d hU).of_ae_pos hm hd s hs A

/-- **Endpoint-facing overlap bound**, conditional on the unweighted estimate of
the maximal estimate for weakly incomparable families: for `m ≥ 2`, positive dimensions, `s > 1` and `A`, there are constants with
`WeightedOverlapBound d s A C c`. -/
theorem exists_weightedOverlapBound_of_unweighted (d : Fin m → ℕ)
    (hU : LebesgueWeaklyIncomparableMaximalBound d) (hm : 2 ≤ m) (hd : ∀ i, 0 < d i) (s : ℝ) (hs : 1 < s)
    (A : ℝ) : ∃ C c : ℝ, 0 < c ∧ WeightedOverlapBound d s A C c :=
  weightedSparseOverlap_of_unweighted d hU hm hd s hs A

/-- The sparse overlap for weights positive almost everywhere, conditional on the unweighted
estimate of the maximal estimate for weakly incomparable families. -/
theorem weightedSparseOverlap_ae_of_unweighted (d : Fin m → ℕ)
    (hU : LebesgueWeaklyIncomparableMaximalBound d) (hm : 2 ≤ m) (hd : ∀ i, 0 < d i) (s : ℝ) (hs : 1 < s)
    (A : ℝ) :
    ∃ C c : ℝ, 0 < c ∧ ∀ w : Point d → ℝ, (∀ᵐ x, 0 < w x) → LocallyIntegrable w volume →
      rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, CubeGrid (d i)) (G : Set (Rectangle d)), G ⊆ gridRectangles D →
      WeaklyIncomparable G →
      ∀ eta : ℝ, 0 < eta → eta ≤ 1 → MeasureSparse (weightedMeasure w) eta G →
        (∀ q : ℝ, 1 ≤ q →
          eLpNorm (overlap G) (ENNReal.ofReal q) (weightedMeasure w) ≤
            ENNReal.ofReal (C * eta⁻¹ * q ^ ((m : ℝ) - 1)) *
              weightedMeasure w (shadow G) ^ (1 / q)) ∧
        ∫⁻ x in shadow G,
            exp (ENNReal.ofReal c * (ENNReal.ofReal eta * overlap G x) ^ (1 / ((m : ℝ) - 1)))
              ∂(weightedMeasure w) ≤
          ENNReal.ofReal C * weightedMeasure w (shadow G) :=
  (weightedSparseOverlap_of_unweighted d hU).of_ae_pos hm hd s hs A

end Zygmund.Weighted
