module

public import Zygmund.DyadicFamilies.Estimates.GraphAndSoriaStatements
public import Zygmund.DyadicFamilies.Estimates.WeightedLabels
public import Zygmund.DependentSides.LowerBounds.MonomialAndCoupledStatements
public import Zygmund.DependentSides.IndependentFactors.Interpolant

open MeasureTheory Set
open scoped ENNReal

namespace Zygmund.DyadicFamilies.HalfOpen.MeasureComparison

open Zygmund.RectangleGeometry Zygmund.Weighted
open Zygmund.DyadicFamilies.FixedFamily

public abbrev PositivePairMap := Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)

/-- The full statement of the four-parameter successive monotone bounds. The Lebesgue lower constant is
independent of the density data used for the upper estimates. -/
@[expose] public def CoupledEstimates : Prop :=
  _root_.Zygmund.DyadicFamilies.HalfOpen.DependentSideLowerBounds.CoupledLower ∧ ∀ N : ℕ, ∀ s A : ℝ, 1 < s → ∃ C : ℝ, 0 < C ∧
    ∀ d : Fin 4 → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
    ∀ φ χ : PositivePairMap, Monotone φ → Monotone χ →
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    let E := _root_.Zygmund.DyadicFamilies.Continuous.scaleRectangles (d := d) (_root_.Zygmund.DyadicFamilies.Continuous.soriaScales φ χ)
    EndpointEstimate (weightedMeasure w) _root_.Zygmund.DyadicFamilies.Continuous.openRectangle E (3 / 2) C ∧
    ∀ p : ℝ, 1 < p → StrongBound (weightedMeasure w) _root_.Zygmund.DyadicFamilies.Continuous.openRectangle E p
      (C * (p / (p - 1)) ^ 2)

/-- Three free sides s,t,u and dependent sides st^j, 1 ≤ j ≤ r. -/
@[expose] public def seriesScales (r : ℕ) : Set (Fin (r + 3) → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ ∀ j : Fin r,
    x ⟨3 + j.val, by omega⟩ = x 0 * (x 1) ^ (j.val + 1)}

/-- One Lebesgue row, with an endpoint upper exponent and a possibly smaller
necessary exponent, and matching upper and lower strong powers. -/
@[expose] public def LebesgueRow {m : ℕ} {d : Fin m → ℕ}
    (E : Set (Rectangle d)) (lower upper β : ℝ) : Prop :=
  (∃ C : ℝ, 0 < C ∧ EndpointEstimate volume _root_.Zygmund.DyadicFamilies.Continuous.openRectangle E upper C ∧
    ∀ p : ℝ, 1 < p → StrongBound volume _root_.Zygmund.DyadicFamilies.Continuous.openRectangle E p
      (C * (p / (p - 1)) ^ β)) ∧
  (∀ α C : ℝ, 0 ≤ α → EndpointEstimate volume _root_.Zygmund.DyadicFamilies.Continuous.openRectangle E α C →
    lower ≤ α) ∧
  ∃ c : ℝ, 0 < c ∧ ∀ p : ℝ, 1 < p → p ≤ 2 →
    _root_.Zygmund.DyadicFamilies.Continuous.NormLowerBound volume _root_.Zygmund.DyadicFamilies.Continuous.openRectangle E p
      (c * (p / (p - 1)) ^ β)

/-- The positive product map used twice in the family (s,t,st,st²). -/
@[expose] public def multiplySides : PositivePairMap :=
  fun x => ⟨(x.1 : ℝ) * x.2, mul_pos x.1.property x.2.property⟩

/-- Lebesgue estimates for the five dyadic classes. The all-nonincreasing
graph bound uses the volume-one example. -/
@[expose] public def SeriesAndTable : Prop :=
  (∀ r : ℕ, 1 ≤ r → ∀ d : Fin (r + 3) → ℕ, (∀ i, 0 < d i) →
    LebesgueRow (_root_.Zygmund.DyadicFamilies.Continuous.scaleRectangles (d := d) (seriesScales r)) 2 2 3 ∧
    (r + 3 - 1) - 2 = r) ∧
  (∀ m : ℕ, 2 ≤ m → ∀ d : Fin m → ℕ, (∀ i, 0 < d i) →
    LebesgueRow (_root_.Zygmund.DyadicFamilies.Continuous.scaleRectangles (d := d) {s | ∀ i, 0 < s i})
      ((m : ℝ) - 1) ((m : ℝ) - 1) m) ∧
  LebesgueSeparateMonotonicityBounds ∧
  (∀ d : Fin 4 → ℕ, (∀ i, 0 < d i) →
    LebesgueRow (_root_.Zygmund.DyadicFamilies.Continuous.scaleRectangles (d := d)
      (_root_.Zygmund.DyadicFamilies.Continuous.soriaScales multiplySides multiplySides)) 1 (3/2) 2) ∧
  (∀ d : Fin 5 → ℕ, (∀ i, 0 < d i) →
    LebesgueRow (_root_.Zygmund.DyadicFamilies.Continuous.scaleRectangles (d := d)
      (adjoinFreeSide (_root_.Zygmund.DyadicFamilies.Continuous.soriaScales multiplySides multiplySides))) 2 2 3)

/-- Weighted counting, uniform slice bounds and the product-measure estimate.
-/
@[expose] public def HalfClosedAndOpenDensityEstimates : Prop :=
  MeasuresDyadic ∧ MeasuresContinuous ∧ (∀ m : ℕ, ∀ d : Fin m → ℕ, LabelCounts d) ∧
    MeasuresSlicingDyadic ∧ MeasuresSlicingContinuous ∧ MeasuresProductMaximal

/-- The sparse exponential bound with uniform rectangular weight data on a
class of actual open rectangle families. -/
@[expose] public def SparseUpper {m : ℕ} (d : Fin m → ℕ)
    (families : Set (Set (Rectangle d))) (β : ℝ) : Prop :=
  ∀ s A : ℝ, 1 < s → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ E ∈ families, ∀ w : Point d → ℝ, IsWeight w →
    rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ G ⊆ E, ∀ η : ℝ, 0 < η → η ≤ 1 → _root_.Zygmund.DyadicFamilies.Continuous.OpenSparse (weightedMeasure w) η G →
      _root_.Zygmund.DyadicFamilies.Continuous.ExponentialOverlap (weightedMeasure w) G β c C η

/-- Any improved Lebesgue exponential power fails already on finite half-sparse subfamilies. -/
@[expose] public def SparseLower {m : ℕ} {d : Fin m → ℕ} (E : Set (Rectangle d)) (β : ℝ) : Prop :=
  ∀ γ c C : ℝ, 0 < γ → γ < β → 0 < c → 0 < C →
    ¬ HalfSparseExponential volume _root_.Zygmund.DyadicFamilies.Continuous.openRectangle E γ c C

/-- The open-family sparse consequence of the continuous endpoint under the slice-weight hypothesis, with uniform slice
weight and family doubling constants. There are `n + 1` factors. -/
@[expose] public def SparseSlicing : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ N : ℕ, ∀ s A Dc : ℝ, 1 < s →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ d : Fin (n+1) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
      ∀ (φ : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)) (j : Fin (n+1)),
        _root_.Zygmund.DyadicFamilies.Continuous.SingletonGroup φ j →
      ∀ w : Point d → ℝ, IsWeight w → _root_.Zygmund.DyadicFamilies.Continuous.SliceApBoundAt j s A w →
        _root_.Zygmund.DyadicFamilies.Continuous.FamilyDoubling (weightedMeasure w) Dc (zygmundRectangles d φ) →
      ∀ G ⊆ zygmundRectangles d φ, ∀ η : ℝ, 0 < η → η ≤ 1 →
        _root_.Zygmund.DyadicFamilies.Continuous.OpenSparse (weightedMeasure w) η G →
        _root_.Zygmund.DyadicFamilies.Continuous.ExponentialOverlap (weightedMeasure w) G n c C η

/-- Sparse estimates on the open coupled, independent-side, monomial,
separately monotone and uncoupled families, including the slice weights of
the continuous endpoint under the slice-weight hypothesis. Both uncoupled lower estimates use the same monotone maps. -/
@[expose] public def SparseApplications : Prop :=
  (∀ d : Fin 4 → ℕ, (∀ i, 0 < d i) →
    let families : Set (Set (Rectangle d)) := {E | ∃ φ χ : PositivePairMap,
      Monotone φ ∧ Monotone χ ∧ E = _root_.Zygmund.DyadicFamilies.Continuous.scaleRectangles
        (_root_.Zygmund.DyadicFamilies.Continuous.soriaScales φ χ)}
    SparseUpper d families 2 ∧ ∀ E ∈ families, SparseLower E 2) ∧
  (∀ d : Fin 5 → ℕ, (∀ i, 0 < d i) →
    let families : Set (Set (Rectangle d)) := {E | ∃ φ χ : PositivePairMap,
      Monotone φ ∧ Monotone χ ∧ E = _root_.Zygmund.DyadicFamilies.Continuous.scaleRectangles
        (adjoinFreeSide (_root_.Zygmund.DyadicFamilies.Continuous.soriaScales φ χ))}
    SparseUpper d families 3 ∧ ∀ E ∈ families, SparseLower E 3) ∧
  (∀ m : ℕ, ∀ d : Fin m → ℕ, (∀ i, 0 < d i) → ∀ k : ℕ, 1 ≤ k → k < m →
    let families : Set (Set (Rectangle d)) := {E | ∃ a : Fin m → Fin m → ℝ,
      E = _root_.Zygmund.DyadicFamilies.Continuous.scaleRectangles (_root_.Zygmund.DyadicFamilies.Continuous.monomialScales k a)}
    SparseUpper d families k ∧ ∀ E ∈ families, SparseLower E k) ∧
  (∀ n : ℕ, 2 ≤ n → ∀ d : Fin (n+1) → ℕ, (∀ i, 0 < d i) →
    let families : Set (Set (Rectangle d)) := {E | ∃ φ : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ),
      (∀ i, _root_.Zygmund.DyadicFamilies.Continuous.MonotoneIn φ i ∨ _root_.Zygmund.DyadicFamilies.Continuous.AntitoneIn φ i) ∧
      E = zygmundRectangles d φ}
    SparseUpper d families n ∧ ∀ E ∈ families, SparseLower E n) ∧
  (∀ d : Fin 4 → ℕ, (∀ i, 0 < d i) →
    SparseUpper d {E | ∃ φ ψ : PositivePairMap, Monotone φ ∧ Monotone ψ ∧
      E = _root_.Zygmund.DyadicFamilies.Continuous.scaleRectangles (uncoupledScales φ ψ)} 3 ∧
    SparseLower (_root_.Zygmund.DyadicFamilies.Continuous.scaleRectangles (d := d)
      (uncoupledScales Uncoupled.soriaPhi Uncoupled.soriaPsi)) 3) ∧
  (∀ d : Fin 5 → ℕ, (∀ i, 0 < d i) →
    SparseUpper d {E | ∃ φ ψ : PositivePairMap, Monotone φ ∧ Monotone ψ ∧
      E = _root_.Zygmund.DyadicFamilies.Continuous.scaleRectangles (adjoinFreeSide (uncoupledScales φ ψ))} 4 ∧
    SparseLower (_root_.Zygmund.DyadicFamilies.Continuous.scaleRectangles (d := d)
      (adjoinFreeSide (uncoupledScales Uncoupled.soriaPhi Uncoupled.soriaPsi))) 4) ∧
  SparseSlicing

end Zygmund.DyadicFamilies.HalfOpen.MeasureComparison
