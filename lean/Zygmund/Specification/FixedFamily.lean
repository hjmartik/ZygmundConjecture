module

public import Zygmund.Definitions.Dyadic
public import Zygmund.Definitions.Weights

/-! # Endpoint, strong and sparse estimates for a fixed family

The norm `eLpNorm f (ENNReal.ofReal p) μ` is the `Lᵖ(μ)` norm with values in
`[0,∞]`. It is infinite if the function is not almost everywhere strongly measurable.
The condition `MemLp f (ENNReal.ofReal p) μ` asserts measurability in that sense
and finiteness of the norm.
-/

open MeasureTheory
open scoped BigOperators Classical ENNReal

@[expose] public section

namespace Zygmund.Specification

noncomputable section

variable {m : ℕ} {d : Fin m → ℕ}

/-- The fixed-family estimates allow countably many measurable rectangle carriers, or
arbitrarily many open rectangles. A countable family may use closed faces even when
the measure gives those faces positive mass. -/
def FixedRectangleFamily (S : Rectangle d → Set (Point d)) (E : Set (Rectangle d)) : Prop :=
  (E.Countable ∧ ∀ R ∈ E, MeasurableSet (S R) ∧ openRectangle R ⊆ S R ∧ S R ⊆ closedRectangle R) ∨
    S = openRectangle

/-- On a family containing every translate of each admissible shape, the open
and closed carriers give the same maximal function for an absolutely continuous measure. -/
def OpenClosedMaximalAgreement : Prop :=
  ∀ {m : ℕ} {d : Fin m → ℕ}, (∀ i, 0 < d i) →
    ∀ (w : Point d → ℝ), LocallyIntegrable w volume → (∀ᵐ x ∂volume, 0 ≤ w x) →
    ∀ (S : Set (Fin m → ℝ)) (f : Point d → ℝ),
      LocallyIntegrable f (weightedMeasure w) →
      ∀ x, setAverageMaximal (weightedMeasure w) openRectangle (scaleRectangles S) f x =
        setAverageMaximal (weightedMeasure w) closedRectangle (scaleRectangles S) f x

/-- The full dyadic maximal operator is bounded on `L²` under uniform rectangular
weight control on the blocks other than the indicated slice coordinate. -/
def DyadicFullGridSliceL2 : Prop :=
  ∀ n totalDim : ℕ, 1 ≤ n → ∀ s A : ℝ, 1 < s → ∃ B > (0 : ℝ),
    ∀ (d : Fin (n + 1) → ℕ), (∀ i, 0 < d i) → ∑ i, d i = totalDim →
    ∀ (w : Point d → ℝ), IsWeight w →
    ∀ j : Fin (n + 1), SliceApBoundAt j s A w →
    ∀ D : ∀ i, HalfOpenGrid (d i),
      StrongBound (weightedMeasure w) rectangleIco (halfOpenGridRectangles D) 2 B

/-- The halo at threshold `1/2` for indicators of finite unions from the family. -/
def HaloBound (μ : Measure (Point d)) (S : Rectangle d → Set (Point d))
    (E : Set (Rectangle d)) (K : ℝ) : Prop :=
  ∀ F ⊆ E, F.Finite →
    μ {x | (1 / 2 : ℝ≥0∞) ≤ setAverageMaximal μ S E ((setShadow S F).indicator fun _ => 1) x} ≤
      ENNReal.ofReal K * μ (setShadow S F)

/-- The halo from the strong `L²` bound. -/
def HaloFromL2 : Prop :=
  ∀ {m : ℕ} {d : Fin m → ℕ} (μ : Measure (Point d)) [IsLocallyFiniteMeasure μ]
    (S : Rectangle d → Set (Point d)) (E : Set (Rectangle d)),
    FixedRectangleFamily S E → ∀ B : ℝ, 0 < B →
    StrongBound μ S E 2 B → HaloBound μ S E (4 * B ^ 2)

/-- An endpoint estimate implies the strong bound with one additional power of `p'`. -/
def EndpointToStrong : Prop :=
  ∀ α : ℝ, 0 ≤ α → ∃ C > (0 : ℝ),
    ∀ {m : ℕ} {d : Fin m → ℕ} (μ : Measure (Point d)) [IsLocallyFiniteMeasure μ]
      (S : Rectangle d → Set (Point d)) (E : Set (Rectangle d)),
      FixedRectangleFamily S E → ∀ A : ℝ, 0 < A → EndpointEstimate μ S E α A →
        ∀ p : ℝ, 1 < p → StrongBound μ S E p (C * A ^ (1 / p) * (p / (p - 1)) ^ (α + 1))

/-- Moment estimates and exponential integrability on a set of finite measure. -/
def MomentsAndExponentialIntegrability : Prop :=
  ∀ {m : ℕ} {d : Fin m → ℕ} (μ : Measure (Point d)) [IsLocallyFiniteMeasure μ]
    (Ω : Set (Point d)), MeasurableSet Ω → μ Ω < ⊤ →
    ∀ H : Point d → ℝ≥0∞, AEMeasurable H (μ.restrict Ω) → ∀ γ : ℝ, 0 < γ →
      (∀ B : ℝ, 0 < B →
        (∀ q : ℝ, 2 ≤ q → eLpNorm H (ENNReal.ofReal q) (μ.restrict Ω) ≤
          ENNReal.ofReal (B * q ^ γ) * μ Ω ^ (1 / q)) →
        ∫⁻ x in Ω,
          exp (ENNReal.ofReal ((1 / 2) * (Real.exp 1 * B) ^ (-(1 / γ))) * H x ^ (1 / γ)) ∂μ ≤
          ENNReal.ofReal (Real.exp 1 + 1) * μ Ω) ∧
      (∀ c C : ℝ, 0 < c → 0 < C →
        (∫⁻ x in Ω, exp (ENNReal.ofReal c * H x ^ (1 / γ)) ∂μ) ≤ ENNReal.ofReal C * μ Ω →
        ∀ q : ℝ, 1 ≤ q → eLpNorm H (ENNReal.ofReal q) (μ.restrict Ω) ≤
          ENNReal.ofReal (max 1 C * (γ / (Real.exp 1 * c)) ^ γ * q ^ γ) * μ Ω ^ (1 / q))

/-- Strong boundedness gives the normalized moments for every sparse subfamily and,
at a positive power, the exponential bound. -/
def StrongToSparseOverlap : Prop :=
  ∀ {m : ℕ} {d : Fin m → ℕ} (μ : Measure (Point d)) [IsLocallyFiniteMeasure μ]
    (S : Rectangle d → Set (Point d)) (E : Set (Rectangle d)),
    FixedRectangleFamily S E →
    ∀ β B : ℝ, 0 ≤ β → 0 < B → StrongEstimate μ S E β B →
    ∀ η : ℝ, 0 < η → η ≤ 1 →
      SparseMomentEstimate μ S E η β B ∧
      (0 < β → SparseExponentialEstimate μ S E η β
        ((1 / 2) * (Real.exp 1 * B) ^ (-(1 / β))) (Real.exp 1 + 1))

/-- The shadow of occurrences kept among the first `n` entries of an ordered family. -/
def selectedPrefixShadow {N : ℕ} (S : Rectangle d → Set (Point d))
    (I : Fin N → Rectangle d) (kept : Finset (Fin N)) (n : ℕ) : Set (Point d) :=
  ⋃ j : Fin N, ⋃ (_ : j.val < n ∧ j ∈ kept), S (I j)

/-- In the given order, keep an occurrence exactly when its overlap with the previous
shadow is at most half its measure. Every prefix satisfies the stated halo inclusion. -/
def OrderedSparseSelection : Prop :=
  ∀ {m : ℕ} {d : Fin m → ℕ} (μ : Measure (Point d)) [IsLocallyFiniteMeasure μ]
    (S : Rectangle d → Set (Point d)) (E : Set (Rectangle d)),
    FixedRectangleFamily S E → ∀ (N : ℕ) (I : Fin N → Rectangle d),
    (∀ j, I j ∈ E) → ∃ kept : Finset (Fin N),
      (∀ j : Fin N, j ∈ kept ↔
        μ (S (I j) ∩ selectedPrefixShadow S I kept j.val) ≤ (1 / 2 : ℝ≥0∞) * μ (S (I j))) ∧
      SetSparse μ S (1 / 2) (I '' (kept : Set (Fin N))) ∧
      ∀ n : ℕ, n ≤ N →
        (⋃ j : Fin N, ⋃ (_ : j.val < n ∧ 0 < μ (S (I j))), S (I j)) ⊆
          {x | (1 / 2 : ℝ≥0∞) ≤ setAverageMaximal μ S E
            ((selectedPrefixShadow S I kept n).indicator fun _ => 1) x} ∧
        ∀ K : ℝ, HaloBound μ S E K →
          μ (⋃ j : Fin N, ⋃ (_ : j.val < n), S (I j)) ≤
            ENNReal.ofReal K * μ (selectedPrefixShadow S I kept n)

/-- Finite subfamilies exhaust the maximal function pointwise and inherit uniform bounds. -/
def FixedFamilyFiniteReduction : Prop :=
  ∀ {m : ℕ} {d : Fin m → ℕ} (μ : Measure (Point d)) [IsLocallyFiniteMeasure μ]
    (S : Rectangle d → Set (Point d)) (E : Set (Rectangle d)),
    FixedRectangleFamily S E →
    (∀ f : Point d → ℝ, AEMeasurable f μ → ∃ F : ℕ → Set (Rectangle d),
      Monotone F ∧ (∀ n, F n ⊆ E ∧ (F n).Finite) ∧
      ∀ x, setAverageMaximal μ S E f x = ⨆ n, setAverageMaximal μ S (F n) f x) ∧
    (∀ α C : ℝ, (∀ F ⊆ E, F.Finite → EndpointEstimate μ S F α C) →
      EndpointEstimate μ S E α C) ∧
    (∀ p B : ℝ, 1 < p → (∀ F ⊆ E, F.Finite → StrongBound μ S F p B) →
      StrongBound μ S E p B)

/-- The `2p'` moment on finite half-sparse subfamilies, together with a halo, bounds
the strong `Lᵖ` norm. -/
def SparseOverlapToStrong : Prop :=
  ∀ {m : ℕ} {d : Fin m → ℕ} (μ : Measure (Point d)) [IsLocallyFiniteMeasure μ]
    (S : Rectangle d → Set (Point d)) (E : Set (Rectangle d)),
    FixedRectangleFamily S E →
    ∀ K p A : ℝ, 0 < K → HaloBound μ S E K → 1 < p → 0 < A →
      (∀ G ⊆ E, G.Finite → SetSparse μ S (1 / 2) G →
        eLpNorm (setOverlap S G) (ENNReal.ofReal (2 * (p / (p - 1)))) μ ≤
          ENNReal.ofReal A * μ (setShadow S G) ^ (1 / (2 * (p / (p - 1))))) →
      StrongBound μ S E p (4 * K ^ (1 / p) * A)

/-- Pairing with the overlap of a selected family bounds its shadow by a log-power integral. -/
def SelectedOverlapPairing : Prop :=
  ∀ c C γ : ℝ, 0 < c → 0 < C → 0 < γ → ∃ B > (0 : ℝ),
    ∀ {m : ℕ} {d : Fin m → ℕ} (μ : Measure (Point d)) [IsLocallyFiniteMeasure μ]
      (S : Rectangle d → Set (Point d)) (G : Set (Rectangle d)),
      FixedRectangleFamily S G → G.Countable → μ (setShadow S G) < ⊤ →
      ∀ f : Point d → ℝ, AEMeasurable f μ → (∀ x, 0 ≤ f x) →
      ∀ lam : ℝ, 0 < lam →
        (∀ R ∈ G, ENNReal.ofReal lam < setAverage μ (S R) fun x => ENNReal.ofReal (f x)) →
        (∫⁻ x in setShadow S G,
          exp (ENNReal.ofReal c * setOverlap S G x ^ (1 / γ)) ∂μ) ≤
          ENNReal.ofReal C * μ (setShadow S G) →
        μ (setShadow S G) ≤
          ENNReal.ofReal B * ∫⁻ x in setShadow S G, ENNReal.ofReal (logPowerOrlicz γ (f x / lam)) ∂μ

/-- A uniform exponential estimate for finite half-sparse subfamilies and a halo bound
give the endpoint. -/
def SparseOverlapToEndpoint : Prop :=
  ∀ γ c C : ℝ, 0 < γ → 0 < c → 0 < C → ∃ B > (0 : ℝ),
    ∀ K : ℝ, 0 < K → ∀ {m : ℕ} {d : Fin m → ℕ} (μ : Measure (Point d)) [IsLocallyFiniteMeasure μ]
      (S : Rectangle d → Set (Point d)) (E : Set (Rectangle d)),
        FixedRectangleFamily S E → HaloBound μ S E K → HalfSparseExponential μ S E γ c C →
        EndpointEstimate μ S E γ (K * B)

/-- Comparison of the infima of the admissible endpoint, strong and overlap powers. -/
def FixedFamilyOptimalPowers : Prop :=
  ∀ {m : ℕ} {d : Fin m → ℕ} (μ : Measure (Point d)) [IsLocallyFiniteMeasure μ]
    (S : Rectangle d → Set (Point d)) (E : Set (Rectangle d)), FixedRectangleFamily S E →
    ∀ K : ℝ, 0 < K → HaloBound μ S E K →
      let endpoint := {α : ℝ | 0 ≤ α ∧ ∃ C > 0, EndpointEstimate μ S E α C}
      let strong := {β : ℝ | 0 ≤ β ∧ ∃ C > 0, StrongEstimate μ S E β C}
      let overlap := {γ : ℝ | 0 < γ ∧ ∃ c > 0, ∃ C > 0, HalfSparseExponential μ S E γ c C}
      endpoint.Nonempty → strong.Nonempty → overlap.Nonempty →
        sInf endpoint ≤ sInf strong ∧ sInf strong = sInf overlap ∧
        sInf overlap ≤ sInf endpoint + 1

end

end Zygmund.Specification
