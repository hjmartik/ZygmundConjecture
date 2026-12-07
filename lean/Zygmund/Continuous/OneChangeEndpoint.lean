module

public import Zygmund.DyadicFamilies.Estimates.Selection
public import Zygmund.Counting.SignedCounts.MaximalAndSparseEstimates
public import Zygmund.Continuous.Slicing.SliceCriteria
public import Zygmund.Weights.Specification.AverageAndSparsityIdentities
public import Zygmund.Continuous.GridTransport
public import Zygmund.Continuous.WeightedTransfer
import Zygmund.DependentSides.Dyadic.Soria

/-! # Continuous endpoint estimate under one sign change in a fixed coordinate order. -/

open BoxIntegral MeasureTheory
open scoped ENNReal BigOperators
open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification Zygmund.Weighted
open Zygmund.DyadicFamilies.Continuous
open Zygmund.DyadicFamilies.HalfOpen.Continuous

namespace Zygmund.WeightedFamilies.Continuous

/-- Continuous endpoint estimate under one sign change in a fixed coordinate order. -/
public theorem endpoint_of_oneChange (N : ℕ) (s A : ℝ) (hs : 1 < s) :
  ∃ C : ℝ, 0 < C ∧ ∀ (d : Fin 4 → ℕ), (∀ i, 0 < d i) → ∑ i, d i = N →
    ∀ S : Set (Fin 4 → ℝ), (∀ t ∈ S, ∀ i, 0 < t i) →
      (∃ π : Equiv.Perm (Fin 4), ∀ u ∈ S, ∀ v ∈ S, ∀ i j k : Fin 4, i < j → j < k →
        ¬ (u (π i) < v (π i) ∧ v (π j) < u (π j) ∧ u (π k) < v (π k))) →
      ∀ w : Point d → ℝ, (∀ᵐ x ∂volume, 0 < w x) → LocallyIntegrable w volume →
        rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        EndpointBound (weightedMeasure w) openRectangle
          (Zygmund.DyadicFamilies.Continuous.scaleRectangles S) (3 / 2 : ℝ) C := by
  classical
  -- Rounding transfers the forbidden triple in the chosen order to each shifted grid.
  have rounded_one_change {d : Fin 4 → ℕ} {S : Set (Fin 4 → ℝ)}
      (hS : ∀ t ∈ S, ∀ i, 0 < t i) (π : Equiv.Perm (Fin 4))
      (hπ : ∀ u ∈ S, ∀ v ∈ S, ∀ i j k : Fin 4, i < j → j < k →
        ¬ (u (π i) < v (π i) ∧ v (π j) < u (π j) ∧ u (π k) < v (π k)))
      (τ : ∀ i, Fin (d i) → Fin 3) :
      _root_.Zygmund.DyadicFamilies.HalfOpen.OneSignChangeSomeOrder (roundedFamily τ S) := by
    -- The dyadic theorem numbers its reference order as 0,2,3,1.
    let undo : Equiv.Perm (Fin 4) :=
      (Equiv.swap 1 2).trans (Equiv.swap 2 3)
    refine ⟨undo.trans π, ?_⟩
    have hord : _root_.Zygmund.DyadicFamilies.coupledOrder.map (undo.trans π) =
        List.ofFn (fun i : Fin 4 => π i) := by rfl
    rw [hord]
    intro a b c hab hbc hc
    have hc4 : c < 4 := by simpa using hc
    let i : Fin 4 := ⟨a, by omega⟩
    let j : Fin 4 := ⟨b, by omega⟩
    let k : Fin 4 := ⟨c, hc4⟩
    have hij : i < j := hab
    have hjk : j < k := hbc
    have hij' : π i ≠ π j := π.injective.ne hij.ne
    have hkj' : π k ≠ π j := π.injective.ne hjk.ne'
    let T : Finset (Fin 4) := {π i, π j, π k}
    let pat : Fin 4 → Bool := fun x => decide (x ≠ π j)
    have hscale : SliceCriteria.ScaleExcludesPattern (T : Set (Fin 4)) pat S := by
      intro u hu v hv hall
      apply hπ u hu v hv i j k hij hjk
      have first := hall (π i) (by simp [T])
      have middle := hall (π j) (by simp [T])
      have last := hall (π k) (by simp [T])
      exact ⟨by simpa [SliceCriteria.ScaleRealizesSign, pat, hij'] using first,
        by simpa [SliceCriteria.ScaleRealizesSign, pat] using middle,
        by simpa [SliceCriteria.ScaleRealizesSign, pat, hkj'] using last⟩
    have hdyad := SliceCriteria.roundedFamily_excludesPattern_of_scaleExcludesPattern
      (d := d) hS hscale τ
    intro I hI J hJ hIJ hsign
    apply hdyad I hI J hJ hIJ
    intro u hu
    apply (factorSign_eq_iff_realizesSign I J u (pat u)).1
    have hu' : u ∈ T := hu
    have get_pos (l : ℕ) (hl : l < 4) :
        ([π 0, π 1, π 2, π 3] : List (Fin 4))[l]'(by simpa using hl) = π ⟨l, hl⟩ := by
      interval_cases l <;> rfl
    have hpa : a < 4 := by omega
    have hpb : b < 4 := by omega
    let L : List (Fin 4) := [π 0, π 1, π 2, π 3]
    have ha : L[a]'(by simpa [L] using hpa) = π i := get_pos a hpa
    have hb : L[b]'(by simpa [L] using hpb) = π j := get_pos b hpb
    have hc' : L[c]'(by simpa [L] using hc4) = π k := get_pos c hc4
    have h := hsign u (by
      change u ∈ ({L[a]'(by simpa [L] using hpa), L[b]'(by simpa [L] using hpb),
        L[c]'(by simpa [L] using hc4)} : Finset (Fin 4))
      rw [ha, hb, hc']
      exact hu')
    change _root_.Zygmund.DyadicFamilies.factorSign I J u = (if u = L[b]'(by simpa [L] using hpb) then -1 else 1) at h
    rw [hb] at h
    by_cases heq : u = π j <;> simpa [pat, heq] using h
  -- Take a single constant over the finite set of positive block decompositions of N.
  let P : (Fin 4 → ℕ) → ℝ → Prop := fun d C =>
    ∀ S : Set (Fin 4 → ℝ), (∀ t ∈ S, ∀ i, 0 < t i) →
      (∃ π : Equiv.Perm (Fin 4), ∀ u ∈ S, ∀ v ∈ S, ∀ i j k : Fin 4, i < j → j < k →
        ¬ (u (π i) < v (π i) ∧ v (π j) < u (π j) ∧ u (π k) < v (π k))) →
      ∀ w : Point d → ℝ, (∀ᵐ x ∂volume, 0 < w x) → LocallyIntegrable w volume →
        rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        EndpointBound (weightedMeasure w) openRectangle (scaleRectangles S) (3 / 2 : ℝ) C
  have hmono : ∀ d C C', C ≤ C' → P d C → P d C' := by
    intro d C C' hCC' hP S hS hπ w hw hloc hA
    exact (hP S hS hπ w hw hloc hA).mono_const hCC'
  have hdim (d : Fin 4 → ℕ) (hd : ∀ i, 0 < d i) : ∃ C, P d C := by
    obtain ⟨_, _, C₀, _, _, _, hC₀, hdyadic⟩ :=
      _root_.Zygmund.WeightedFamilies.Dyadic.dyadicSoria_uniform d hd (A := A) hs
    let D : ℝ := (8 : ℝ) ^ (((∑ i, d i : ℕ) : ℝ) * s) * A
    obtain ⟨K, _, htransfer⟩ := continuousTransfer_doubling_uniform (∑ i, d i) D
    refine ⟨(3 : ℝ) ^ (∑ i, d i) * C₀ * K * (1 + Real.log K) ^ (3 / 2 : ℝ), ?_⟩
    intro S hS ⟨π, hπ⟩ w hw hloc hA
    let v := positiveRepresentative w
    have hae := positiveRepresentative_ae_eq hw
    have hv := isWeight_positiveRepresentative hw hloc
    have hAv : rectangularCharacteristic s v ≤ ENNReal.ofReal A := by
      rwa [rectangularCharacteristic_congr_ae s hae]
    rw [← weightedMeasure_congr_ae hae]
    have hD : FamilyDoubling (weightedMeasure v) D (scaleRectangles S) :=
      familyDoubling_scaleRectangles_of_ap hS hs hv hAv
    refine (htransfer d rfl S hS (weightedMeasure v) hD).2.1 (by norm_num) hC₀.le ?_
    intro τ
    exact (hdyadic v hv hAv (fun i => roundedHalfOpenGrid (τ i)) _
      (roundedFamily_subset_halfOpenGrid τ S) (rounded_one_change hS π hπ τ)).1
  obtain ⟨C, hC⟩ := _root_.Zygmund.DyadicFamilies.Slicing.exists_uniform_of_dims N P hmono hdim
  exact ⟨max C 1, zero_lt_one.trans_le (le_max_right C 1),
    fun d hd hN => hmono d C _ (le_max_left C 1) (hC d hd hN)⟩

end Zygmund.WeightedFamilies.Continuous
