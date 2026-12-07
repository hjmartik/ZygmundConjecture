module

public import Zygmund.Proofs.DyadicZygmund
import Zygmund.Continuous.Slicing.SliceCriteria
import Zygmund.Proofs.Maximal.MeasureComparison
import Zygmund.Continuous.WeightedTransfer
import Zygmund.Continuous.ZygmundEstimates
import Zygmund.Slicing.SingletonSignEndpoint

/-!
# The continuous Zygmund endpoint from the dyadic endpoint

Every adjacent dyadic family preserves the negative singleton in the last coordinate.
Doubling on the graph family transfers its dyadic estimate to continuous rectangles.
The free sides give the matching lower bound for Lebesgue measure.
-/

namespace Zygmund.Proofs

open Zygmund.Specification Zygmund.Statements MeasureTheory
open Zygmund.DyadicFamilies.Continuous (graphScales graphScales_pos roundedFamily)
open Zygmund.WeightedFamilies.Continuous (roundedHalfOpenGrid roundedFamily_subset_halfOpenGrid)
open scoped BigOperators ENNReal

/-- Rounding a graph nondecreasing in every free coordinate leaves the dependent
coordinate as a negative singleton. -/
public theorem roundedGraph_signedWeaklyIncomparable {n : ℕ} (hn : 2 ≤ n)
    {d : Fin (n + 1) → ℕ} {φ : SideLengthMap n} (hφ : ∀ i, CoordinateMonotone φ i)
    (τ : ∀ i, Fin (d i) → Fin 3) :
    SignedWeaklyIncomparable (adjacentRoundedRectangles τ (graphSideLengths φ)) ({Fin.last n}ᶜ) := by
  have h := Zygmund.DyadicFamilies.HalfOpen.Continuous.SliceCriteria.slicingSignedWeaklyIncomparable_roundedFamily_of_singleton
    hn (phi := φ) (j := Fin.last n) (Or.inl ⟨rfl, hφ⟩) τ
  rintro ⟨I, hI, J, hJ, hinter, hplus, hminus⟩
  exact (Zygmund.SingletonSlices.signedWeaklyIncomparable_iff_excludes.mp h).2.2
    I hI J hJ hinter ⟨hplus, hminus⟩

/-- An endpoint bound for dyadic families with a negative last-coordinate singleton
applies in every adjacent grid. Family doubling transfers it to the continuous graph. -/
private theorem continuousEndpointOfDyadicFamilies (n N : ℕ) (hn : 2 ≤ n)
    (D B : ℝ) (hB : 0 < B) :
    ∃ C > (0 : ℝ), ∀ d : Fin (n + 1) → ℕ, ∑ i, d i = N →
      ∀ φ : SideLengthMap n, (∀ i, CoordinateMonotone φ i) →
      ∀ μ : Measure (Point d), FamilyDoubling μ D (zygmundRectangles d φ) →
      (∀ (grid : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d)),
        E ⊆ halfOpenGridRectangles grid → SignedWeaklyIncomparable E ({Fin.last n}ᶜ) →
        EndpointEstimate μ rectangleIco E (n - 1 : ℕ) B) →
      EndpointEstimate μ openRectangle (zygmundRectangles d φ) (n - 1 : ℕ) C := by
  obtain ⟨K, hK, transfer⟩ := Zygmund.WeightedFamilies.Continuous.continuousTransfer_doubling_uniform N D
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hlog : 0 < 1 + Real.log K := by linarith [Real.log_nonneg hK]
  refine ⟨(3 : ℝ) ^ N * B * K * (1 + Real.log K) ^ ((n - 1 : ℕ) : ℝ), by positivity, ?_⟩
  intro d hN φ hφ μ hdouble hdyadic
  apply (transfer d hN (graphScales φ) (graphScales_pos φ) μ hdouble).2.1
    (Nat.cast_nonneg _) hB.le
  intro τ
  let grid (i : Fin (n + 1)) : HalfOpenGrid (d i) :=
    let G := roundedHalfOpenGrid (τ i)
    ⟨G.cubes, G.side_length, G.pairwise_disjoint, G.covers, G.nested⟩
  exact hdyadic grid (roundedFamily τ (graphScales φ))
    (roundedFamily_subset_halfOpenGrid τ _) (roundedGraph_signedWeaklyIncomparable hn hφ τ)

/-- A uniform weight bound on the complementary slices gives the dyadic endpoint.
Doubling on the graph family gives the continuous estimate with the same logarithmic power. -/
public theorem continuousZygmundEndpointOfDyadic (dyadic : DyadicZygmundEndpoint)
    (n N : ℕ) (hn : 2 ≤ n) (s A D : ℝ) (hs : 1 < s) :
    ∃ C > (0 : ℝ), ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
      ∀ φ : SideLengthMap n, (∀ i, CoordinateMonotone φ i) →
      ∀ w : Point d → ℝ, IsWeight w → SliceApBoundAt (Fin.last n) s A w →
        FamilyDoubling (weightedMeasure w) D (zygmundRectangles d φ) →
        EndpointEstimate (weightedMeasure w) openRectangle (zygmundRectangles d φ) (n - 1 : ℕ) C := by
  obtain ⟨B, hB, hdyadic⟩ := dyadic n N hn s A hs
  obtain ⟨C, hC, htransfer⟩ := continuousEndpointOfDyadicFamilies n N hn D B hB
  refine ⟨C, hC, ?_⟩
  intro d hd hN φ hφ w hw hslice hdouble
  apply htransfer d hN φ hφ (weightedMeasure w) hdouble
  exact fun grid E hE hsign => hdyadic d hd hN grid E hE hsign w hw hslice

/-- For rectangular weights, the dyadic endpoint gives the continuous upper estimate
by family doubling. The free sides give the matching lower bound for Lebesgue measure. -/
public theorem zygmundConjectureOfDyadic
    (dyadic : DyadicZygmundEndpointForRectangularWeights) : ZygmundConjecture := by
  constructor
  · intro n N hn s A hs
    obtain ⟨B, hB, hdyadic⟩ := dyadic n N hn s A hs
    obtain ⟨C, hC, htransfer⟩ :=
      continuousEndpointOfDyadicFamilies n N hn ((2 : ℝ) ^ ((N : ℝ) * s) * A) B hB
    refine ⟨C, hC, ?_⟩
    intro d hd hN φ hφ w hw hA
    apply htransfer d hN φ hφ (weightedMeasure w)
    · rw [← hN]
      exact rectangularWeightFamilyDoubling _ d hd s A hs w hw hA (graphSideLengths φ)
    · exact fun grid E hE hsign => hdyadic d hd hN grid E hE hsign w hw hA
  · intro n hn d hd φ _ α B hα _ hbound
    have hgraph := Zygmund.DyadicFamilies.Continuous.scaleRectangles_graphScales (d := d) φ
    change Zygmund.DyadicFamilies.Continuous.EndpointBound volume _
      (Zygmund.DyadicFamilies.Continuous.scaleRectangles (graphScales φ)) α B at hbound
    rw [hgraph] at hbound
    simpa only [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] using
      Zygmund.DyadicFamilies.Continuous.continuousZygmundEndpointLower n hn d hd φ α B hα hbound

end Zygmund.Proofs
