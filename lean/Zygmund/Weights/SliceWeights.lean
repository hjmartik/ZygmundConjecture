module

public import Zygmund.Weights.FiniteExhaustion
public import Zygmund.Weights.MeasureTransfer
public import Zygmund.Weights.WeightedMaximal

/-!
# Change of measure and the overlap estimate on slices

Change of measure and sparse overlap:

* the comparison of weighted and Lebesgue maximal operators from the ordered selection, the weighted strong maximal
  estimate and the reverse Hölder inequality;
* the change of measure from the comparison, the same two background estimates
  and the openness of `A_p` derived from reverse Hölder;
* the uniform weighted bounds from the Lebesgue maximal estimate from the transfer and the Lebesgue maximal estimate;
* the sparse overlap from the corollary.

The estimates `LebesgueWeaklyIncomparableMaximalBound`, `WeightedFullGridBoundAtWeightExponent` and
`RectangularReverseHolderPrinciple` appear as hypotheses. The endpoint-facing form
`WeightedOverlapBound d s A C c` is stated for every dimension tuple `d`, as used for the
complementary slices, also for weights that are positive almost everywhere.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.Weighted

open Zygmund.RectangleGeometry

variable {m : ℕ}

/-- The comparison of weighted and Lebesgue maximal operators, conditional on the full-grid maximal and reverse Hölder estimates. -/
theorem weightedMaximalComparison_of_strongMaximal_reverseHolder (hm : 2 ≤ m)
    (d : Fin m → ℕ) (hSM : WeightedFullGridBoundAtWeightExponent d) (hRH : RectangularReverseHolderPrinciple d) :
    WeightedMaximalComparison d :=
  weightedMaximalComparison_of_fullGrid_reverseHolder hm d hSM hRH

/-- The change of measure, conditional on the full-grid maximal and reverse Hölder estimates. -/
theorem weightedMaximalTransfer_of_strongMaximal_reverseHolder (hm : 2 ≤ m)
    (d : Fin m → ℕ) (hSM : WeightedFullGridBoundAtWeightExponent d) (hRH : RectangularReverseHolderPrinciple d) :
    WeightedMaximalTransfer d :=
  weightedMaximalTransfer_of_comparison d (weightedMaximalComparison_of_fullGrid_reverseHolder hm d hSM hRH)
    hSM hRH

/-- The uniform weighted bounds from the Lebesgue maximal estimate, conditional on the Lebesgue maximal estimate and the
full-grid maximal and reverse Hölder estimates. -/
theorem weightedWeaklyIncomparableMaximal_of_maximal_reverseHolder (d : Fin m → ℕ)
    (hU : LebesgueWeaklyIncomparableMaximalBound d) (hSM : WeightedFullGridBoundAtWeightExponent d)
    (hRH : RectangularReverseHolderPrinciple d) : WeightedWeaklyIncomparableMaximal d := fun hm =>
  weightedWeaklyIncomparableMaximal_of_transfer d
    (weightedMaximalTransfer_of_strongMaximal_reverseHolder hm d hSM hRH) hU hm

/-- The sparse overlap, conditional on the Lebesgue maximal estimate and the two
full-grid maximal and reverse Hölder estimates. -/
theorem weightedSparseOverlap_of_maximal_reverseHolder (d : Fin m → ℕ)
    (hU : LebesgueWeaklyIncomparableMaximalBound d) (hSM : WeightedFullGridBoundAtWeightExponent d)
    (hRH : RectangularReverseHolderPrinciple d) : WeightedSparseOverlap d :=
  weightedSparseOverlap_of_maximal d (weightedWeaklyIncomparableMaximal_of_maximal_reverseHolder d hU hSM hRH)

/-- **Endpoint-facing overlap bound.** For `m ≥ 2`, positive dimensions, `s > 1` and `A`,
there are constants `C` and `c > 0` with `WeightedOverlapBound d s A C c`, conditional on
the Lebesgue maximal, full-grid weighted maximal and reverse Hölder estimates. -/
theorem exists_weightedOverlapBound_of_maximal_reverseHolder (d : Fin m → ℕ)
    (hU : LebesgueWeaklyIncomparableMaximalBound d) (hSM : WeightedFullGridBoundAtWeightExponent d)
    (hRH : RectangularReverseHolderPrinciple d) (hm : 2 ≤ m) (hd : ∀ i, 0 < d i) (s : ℝ) (hs : 1 < s)
    (A : ℝ) : ∃ C c : ℝ, 0 < c ∧ WeightedOverlapBound d s A C c :=
  weightedSparseOverlap_of_maximal_reverseHolder d hU hSM hRH hm hd s hs A

/-- **Endpoint-facing overlap bound for weights positive almost everywhere**, conditional on
the Lebesgue maximal, full-grid weighted maximal and reverse Hölder estimates: the bounds of the sparse overlap with constants depending only on
`d, s, A`, for every locally integrable `w > 0` a.e. with `[w]_{A_s} ≤ A`. -/
theorem weightedOverlap_ae_of_maximal_reverseHolder (d : Fin m → ℕ)
    (hU : LebesgueWeaklyIncomparableMaximalBound d) (hSM : WeightedFullGridBoundAtWeightExponent d)
    (hRH : RectangularReverseHolderPrinciple d) (hm : 2 ≤ m) (hd : ∀ i, 0 < d i) (s : ℝ) (hs : 1 < s)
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
  (weightedSparseOverlap_of_maximal_reverseHolder d hU hSM hRH).of_ae_pos hm hd s hs A

end Zygmund.Weighted
