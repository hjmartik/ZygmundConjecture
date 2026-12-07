module

public import Zygmund.Statements.MainStatements

/-! # Strong-norm growth and the tests for the reverse counting bound -/

open MeasureTheory
open scoped BigOperators Classical ENNReal

@[expose] public section

namespace Zygmund.Statements
open _root_.Zygmund.Specification
open _root_.Zygmund.Specification.LabelCounts

noncomputable section

/-- A translation-invariant family is determined by a nonempty set of positive side-length
tuples and includes all translates. The constants in the two-sided strong estimate may
depend on the family. -/
def IntegerStrongGrowth : Prop :=
  ∀ m : ℕ, 0 < m → ∀ S : Set (Fin m → ℝ), S.Nonempty →
    (∀ s ∈ S, ∀ i, 0 < s i) →
    let E := scaleRectangles (d := fun _ : Fin m => 1) S
    ∃ k : ℕ, k ≤ m ∧ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      StrongEstimate volume openRectangle E k C ∧
        StrongGrowthLowerBound volume openRectangle E k c

/-- In the proof of the counting principle for geometric maximal operators, replace the labels used in each coordinate
by their ranks starting at zero. Order and equality of label vectors on the
chosen finite family are preserved. -/
def CompressDyadicLabels : Prop :=
  ∀ {m : ℕ} {d : Fin m → ℕ} (E : Set (Rectangle d)) (T : ℕ)
    (H : Finset (Rectangle d)) (r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1)),
    H.Nonempty → AdmissiblePairwiseLabels E T H r →
    ∃ r' : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1),
      AdmissiblePairwiseLabels E T H r' ∧
      (∀ i, ∃ n : Fin (T + 1), (coordCubes H i).image (r' i) = Finset.Iic n) ∧
      (∀ i, ∀ Q ∈ coordCubes H i, ∀ P ∈ coordCubes H i,
        r' i Q ≤ r' i P ↔ r i Q ≤ r i P) ∧
      (labelImage r' H).card = (labelImage r H).card

/-- Each attained label vector determines a disjoint layer of the prescribed measure.
On this layer the maximal average of the product indicator admits the stated lower bound. -/
def DyadicProductTest : Prop :=
  ∀ {m : ℕ} {d : Fin m → ℕ}, (∀ i, 0 < d i) →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (Γ : Set (Fin m → ℤ)) (T : ℕ)
      (H : Finset (Rectangle d)) (r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1)),
      let family := dyadicScaleRectangles D Γ
      H.Nonempty → AdmissiblePairwiseLabels family T H r →
      (∀ i, ∃ n : Fin (T + 1), (coordCubes H i).image (r i) = Finset.Iic n) →
      ∃ base : ∀ i, Set (Fin (d i) → ℝ),
        let E : Set (Point d) := {x | ∀ i, (fun j => x (finSigmaFinEquiv (n := d) ⟨i, j⟩)) ∈ base i}
        (∀ i, MeasurableSet (base i)) ∧ 0 < volume E ∧ volume E < ⊤ ∧
        ∃ F : (Fin m → Fin (T + 1)) → Set (Point d),
          ((labelImage r H : Finset _) : Set _).PairwiseDisjoint F ∧
          ∀ u ∈ labelImage r H, MeasurableSet (F u) ∧
            (2 : ℝ≥0∞) ^ (∑ i, (u i).val) * volume E / (2 : ℝ≥0∞) ^ m ≤ volume (F u) ∧
            ∀ x ∈ F u, ((2 : ℝ≥0∞) ^ (∑ i, (u i).val))⁻¹ ≤
              setAverageMaximal volume rectangleIco family (E.indicator (fun _ => (1 : ℝ))) x

/-- Summing the disjoint layers in the product test and taking the supremum
gives the root bound just before the final estimate in the counting principle for geometric maximal operators. -/
def DyadicLabelRootBound : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ c > (0 : ℝ), ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (Γ : Set (Fin m → ℤ)) (p : ℝ), 1 < p →
      let E := dyadicScaleRectangles D Γ
      ENNReal.ofReal c * (distinctCount E (p / (p - 1)) : ℝ≥0∞) ^ (1 / p) ≤
        maximalOpNorm volume rectangleIco E p

/-- The standard dyadic subfamily at the end of the proof of the sharp endpoint for a lacunary ratio
admits a labelling with at least `(T+1)^2` distinct vectors. -/
def LacunaryQuadraticLabelCount : Prop :=
  let E := standardDyadicRectangles (fun _ : Fin 3 => 1) ∩ lacunaryFamily
  ∀ T : ℕ, 1 ≤ T → ∃ H r, AdmissiblePairwiseLabels E T H r ∧
    (T + 1) ^ 2 ≤ (labelImage r H).card

end

end Zygmund.Statements
