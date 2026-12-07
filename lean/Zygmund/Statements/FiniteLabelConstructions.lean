module

public import Zygmund.Statements.Counting
public import Zygmund.Statements.StrongGrowth

/-! # Finite constructions for the lower bounds in the counting principle -/

open MeasureTheory
open scoped Classical ENNReal

@[expose] public section

namespace Zygmund.Statements
open _root_.Zygmund.Specification
open _root_.Zygmund.Specification.LabelCounts

noncomputable section

/-- Coordinate construction in the counting principle for geometric maximal operators. The compressed labels run from
zero to `n`. At each positive label the selected children occupy half of
every partition cube. At the scale of a cube of label `u`, the bottom set
occupies exactly the fraction `2⁻ᵘ` of each partition cube. -/
def CoordinateHalfRetention : Prop :=
  ∀ d : ℕ, 0 < d → ∀ (D : HalfOpenGrid d) (H : Finset (BoxIntegral.Box (Fin d)))
    (n : ℕ) (r : BoxIntegral.Box (Fin d) → Fin (n + 1)),
    H.Nonempty → (∀ Q ∈ H, ∃ k, Q ∈ D.cubes k) →
    (∀ P ∈ H, ∀ Q ∈ H, (cubeIco P ∩ cubeIco Q).Nonempty) →
    (∀ P ∈ H, ∀ Q ∈ H, cubeIco P ⊆ cubeIco Q → r P ≤ r Q) →
    H.image r = Finset.univ →
    ∃ E : ℕ → Set (Fin d → ℝ),
      (∃ Q ∈ H, E n = cubeIco Q ∧ ∀ P ∈ H, cubeIco P ⊆ cubeIco Q) ∧
      0 < volume (E 0) ∧ volume (E 0) < ⊤ ∧
      (∀ j ≤ n, MeasurableSet (E j) ∧ volume (E j) = 2 ^ j * volume (E 0)) ∧
      (∀ j < n, E j ⊆ E (j + 1)) ∧
      (∀ j < n, ∃ k : ℤ,
        (∃ P ∈ H, (r P).val = j + 1 ∧ P ∈ D.cubes k) ∧
        (∀ P ∈ H, (r P).val = j + 1 → ∀ l, P ∈ D.cubes l → k ≤ l) ∧
        (∀ x ∈ E (j + 1), ∃ Q ∈ D.cubes k, x ∈ cubeIco Q ∧ cubeIco Q ⊆ E (j + 1)) ∧
        ∀ Q ∈ D.cubes k, cubeIco Q ⊆ E (j + 1) →
          ∃ children : Finset (BoxIntegral.Box (Fin d)),
            (↑children : Set _) ⊆ gridChildren D Q ∧ children.card = 2 ^ (d - 1) ∧
            E j ∩ cubeIco Q = ⋃ P ∈ (children : Set _), cubeIco P) ∧
      ∀ P ∈ H, ∀ k, P ∈ D.cubes k →
        (∀ x ∈ E (r P).val, ∃ Q ∈ D.cubes k, x ∈ cubeIco Q ∧ cubeIco Q ⊆ E (r P).val) ∧
        ∀ Q ∈ D.cubes k, cubeIco Q ⊆ E (r P).val →
          volume (E 0 ∩ cubeIco Q) = volume (cubeIco Q) / 2 ^ (r P).val

/-- The strong lower bound in the sharp endpoint for a lacunary ratio uses rectangles through the origin
at scales `(z + δ, z - δ, -2z)`. The first-coordinate scale intervals are
separated, and the labels are exactly `(j, 0, T - z)`. -/
def LacunaryLabelConstruction : Prop :=
  ∀ T : ℕ, 1 ≤ T →
    ∃ k : Fin (T + 1) → ℕ, (∀ j, 1 ≤ k j) ∧
    let δ := fun j => (2 : ℤ) ^ k j
    (∀ i j, i < j → δ i + T < δ j) ∧
    ∃ R : Fin (T + 1) → Fin (T + 1) → Rectangle (fun _ : Fin 3 => 1),
      (∀ z j, 0 ∈ rectangleIco (R z j) ∧ ∀ i : Fin 3,
        R z j i ∈ standardDyadicCubes 1
          (![ (z.val : ℤ) + δ j, (z.val : ℤ) - δ j, -2 * (z.val : ℤ)] i)) ∧
      let H := Finset.univ.image (fun p : Fin (T + 1) × Fin (T + 1) => R p.1 p.2)
      ∃ r, AdmissiblePairwiseLabels
          (standardDyadicRectangles (fun _ : Fin 3 => 1) ∩ lacunaryFamily) T H r ∧
        (∀ z j, labelVector r (R z j) = ![j, 0, z.rev]) ∧
        (labelImage r H).card = (T + 1) ^ 2

end

end Zygmund.Statements
