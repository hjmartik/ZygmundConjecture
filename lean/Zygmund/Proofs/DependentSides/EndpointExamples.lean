module

public import Zygmund.Specification.ConcreteDependentSideExamples
import Zygmund.Proofs.MainBounds
import Zygmund.Proofs.SlicingFromRey
import Zygmund.Proofs.Maximal.FixedFamily
import Zygmund.Proofs.DependentSides.ContinuousExamples
import Zygmund.Proofs.DependentSides.FreeSideLowerBounds
import Zygmund.Proofs.DependentSides.MonomialBounds
import Zygmund.Continuous.Zygmund
import Zygmund.Continuous.GridTransport
import Zygmund.FixedFamily.Exhaustion.StrongRange
import Zygmund.DependentSides.IndependentSide.Bounds
import Zygmund.DyadicFamilies.Estimates.GraphAndSoriaBounds
import Zygmund.Continuous.WeightedTransfer
import Mathlib.Tactic

/-! # Endpoint examples obtained by freeing one side -/

namespace Zygmund.Proofs
open Zygmund.Specification MeasureTheory
open scoped Classical ENNReal BigOperators

open Zygmund.DyadicFamilies.Continuous (graphScales roundedFamily)
open Zygmund.DyadicFamilies.HalfOpen.Continuous.SliceCriteria (roundedFamily_countable)
open Zygmund.WeightedFamilies.Continuous (roundedHalfOpenGrid roundedFamily_subset_halfOpenGrid)

private theorem oneIsWeight {m : ℕ} {d : Fin m → ℕ} :
    IsWeight (fun _ : Point d => 1) :=
  ⟨Zygmund.Weighted.isWeight_one.2, ae_of_all _ (fun _ => zero_lt_one)⟩

private theorem oneApBound {m : ℕ} {d : Fin m → ℕ} :
    ApBound 2 1 (fun _ : Point d => 1) := by
  unfold ApBound
  rw [rectangularCharacteristic_eq_library]
  exact Zygmund.DyadicFamilies.HalfOpen.rectangularCharacteristic_one_le_ofReal_one

private theorem cordobaRounded {φ : SideLengthMap 2} (hφ : Monotone φ)
    (τ : ∀ _ : Fin 3, Fin 1 → Fin 3) :
    SignedWeaklyIncomparable
      (roundedFamily (d := fun _ : Fin 3 => 1) τ (graphScales φ)) ({Fin.last 2}ᶜ) := by
  have hmono : ∀ i, Zygmund.DyadicFamilies.Continuous.MonotoneIn φ i := by
    intro i s t hfix hle
    exact hφ fun j => (eq_or_ne j i).elim (fun h => h ▸ hle) (fun h => (hfix j h).le)
  have hs := Zygmund.DyadicFamilies.Continuous.signedWeaklyIncomparable_roundedFamily_singleton
    (by decide : 2 ≤ 2) (phi := φ) (j := Fin.last 2) (Or.inl ⟨rfl, hmono⟩) τ
  have hsign := Zygmund.DyadicFamilies.Continuous.signedWeaklyIncomparable_iff_slicing.1 hs
  rintro ⟨I, hI, J, hJ, _, hp, hm⟩
  exact hsign.2.2 I hI J hJ
    ⟨fun i hi => Zygmund.DyadicFamilies.Continuous.cubeIco_ssubset_iff_coe.1
       (hp i (by simpa using hi)),
     fun i hi => Zygmund.DyadicFamilies.Continuous.cubeIco_ssubset_iff_coe.1
       (hm i (by simpa using hi))⟩

/-- The one-log estimate on the first three coordinates gives the two-log
endpoint after adjoining an independent fourth side. -/
public theorem soriaCounterexampleUpper : SoriaCounterexampleUpper := by
  let d : Fin 4 → ℕ := fun _ => 1
  let d' : Fin 3 → ℕ := fun _ => 1
  obtain ⟨A, hA, hCordoba⟩ := dyadicZygmundEndpointOfOverlap reyMaximalAndSparseOverlap.overlap 2 3 (by decide) 2 1 one_lt_two
  obtain ⟨K, hK, hEndpointStrong⟩ :=
    Zygmund.Proofs.Supporting.endpointToStrong 1 zero_le_one
  obtain ⟨C, hIndependent⟩ :=
    Zygmund.DyadicFamilies.HalfOpen.IndependentSide.independentSide.2.1 3 4
      (by decide) 2 1 (K * max A 1) 2 one_lt_two (by norm_num)
  refine ⟨max C 1, lt_max_of_lt_right zero_lt_one, fun f g hf _ => ?_⟩
  let φ : SideLengthMap 2 := fun st =>
    ⟨(st 1 : ℝ) * Real.exp (st 1) * (f (st 0) : ℝ),
      mul_pos (mul_pos (st 1).2 (Real.exp_pos _)) (f (st 0)).2⟩
  have hφ : Monotone φ := by
    intro s t h
    exact mul_le_mul
      (mul_le_mul (h 1) (Real.exp_le_exp.2 (h 1)) (Real.exp_pos _).le (t 1).2.le)
      (hf (h 0)) (f (s 0)).2.le (mul_pos (t 1).2 (Real.exp_pos _)).le
  -- The rounded three-coordinate families have the one-log endpoint uniformly.
  have hBase : Zygmund.DyadicFamilies.HalfOpen.IndependentSide.BaseStrong d'
      (graphScales φ) 2 (K * max A 1) := by
    intro τ p hp _
    let E := roundedFamily (d := d') τ (graphScales φ)
    let D (i : Fin 3) : HalfOpenGrid (d' i) :=
      let G := roundedHalfOpenGrid (τ i)
      ⟨G.cubes, G.side_length, G.pairwise_disjoint, G.covers, G.nested⟩
    have hs : SliceApBoundAt (Fin.last 2) 2 1 (fun _ : Point d' => 1) :=
      ae_of_all _ (fun _ => oneApBound)
    have hWeak := hCordoba d' (fun _ => Nat.zero_lt_one) (by decide) D E
      (roundedFamily_subset_halfOpenGrid τ (graphScales φ)) (cordobaRounded hφ τ)
      (fun _ => 1) oneIsWeight hs
    change EndpointEstimate (Zygmund.Weighted.weightedMeasure (fun _ : Point d' => 1))
      rectangleIco E (↑(2 - 1 : ℕ)) A at hWeak
    rw [show ((↑(2 - 1 : ℕ)) : ℝ) = 1 by norm_num,
      Zygmund.Weighted.weightedMeasure_one] at hWeak
    have hgeometry : FixedRectangleFamily rectangleIco E :=
      Or.inl ⟨roundedFamily_countable τ (graphScales φ), fun R _ =>
        ⟨Zygmund.DyadicFamilies.FixedFamily.measurableSet_rectangleIco R,
          fun x hx i j => ⟨(hx i j).1.le, (hx i j).2⟩,
          fun x hx i j => ⟨(hx i j).1, (hx i j).2.le⟩⟩⟩
    -- Convert the endpoint to the strong bound needed for the independent side.
    have hStrong := hEndpointStrong volume rectangleIco E hgeometry A hA hWeak p hp
    have hPow : A ^ (1 / p) ≤ max A 1 := by
      calc A ^ (1 / p) ≤ (max A 1) ^ (1 / p) :=
              Real.rpow_le_rpow hA.le (le_max_left _ _) (by positivity)
        _ ≤ (max A 1) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le
              (le_max_right _ _) (by simpa [one_div] using (inv_le_one_of_one_le₀ hp.le))
        _ = _ := Real.rpow_one _
    refine Zygmund.DyadicFamilies.HalfOpen.Exhaustion.StrongRange.strongBound_const_mono ?_ hStrong
    rw [show (1 : ℝ) + 1 = 2 by norm_num]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow hK.le) (by positivity)
  -- The free fourth side gives an endpoint for the larger continuous family.
  have hAdjoined := hIndependent d (fun _ => Nat.zero_lt_one) (by decide)
    (graphScales φ) (Zygmund.DyadicFamilies.Continuous.graphScales_pos φ)
    hBase (fun _ => 1) Zygmund.Weighted.isWeight_one
    Zygmund.DyadicFamilies.HalfOpen.rectangularCharacteristic_one_le_ofReal_one
  change EndpointEstimate (Zygmund.Weighted.weightedMeasure (fun _ : Point d => 1))
    openRectangle (scaleRectangles (adjoinSideLength (graphSideLengths φ))) 2 C at hAdjoined
  rw [Zygmund.Weighted.weightedMeasure_one] at hAdjoined
  have hsub : (Set.range fun st : PositiveSide × PositiveSide =>
      ![(st.1 : ℝ), (st.2 : ℝ), (st.2 : ℝ) * Real.exp st.2 * (f st.1 : ℝ),
        (st.2 : ℝ) * Real.exp st.2 * (g st.1 : ℝ)]) ⊆ adjoinSideLength (graphSideLengths φ) := by
    rintro _ ⟨st, rfl⟩
    refine ⟨⟨![st.1, st.2], by funext i; fin_cases i <;> rfl⟩, ?_⟩
    exact mul_pos (mul_pos st.2.2 (Real.exp_pos _)) (g st.1).2
  dsimp only
  intro F hF lam hlam
  have hrect : (scaleRectangles (d := d) _ : Set (Rectangle d)) ⊆
      scaleRectangles (adjoinSideLength (graphSideLengths φ)) :=
    fun R ⟨a, ha, hR⟩ => ⟨a, hsub ha, hR⟩
  refine (measure_mono fun x hx => ?_).trans
    ((hAdjoined F hF lam hlam).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl))
  exact lt_of_lt_of_le hx (Zygmund.Endpoint.setAverageMaximal_mono_family _ openRectangle hrect F x)

public theorem fiveSideEndpointExamples : FiveSideEndpointExamples := by
  let d : Fin 5 → ℕ := fun _ => 1
  let E := scaleRectangles (d := d) (adjoinSideLength soriaSideLengths)
  let F := scaleRectangles (d := d) threeFreeMonomialSideLengths
  obtain ⟨C₁, c₁, hC₁, hc₁, h₁⟩ := continuousSoriaIndependentExamples
  obtain ⟨C₂, hC₂, h₂⟩ := monomialMaximalBounds.continuous 3 2 5
    (by decide) (by decide) 2 1 one_lt_two
  obtain ⟨c, hc, hlower⟩ := monomialSideSharpness.continuous 3 2 5 (by decide) (by decide)
  let a : Fin 2 → Fin 3 → ℝ := ![![1,1,1], ![1,2,3]]
  have hu₁ := (h₁ soriaSideLengths (Or.inl rfl)).2.2
  have hu₂ := (h₂ d (fun _ => Nat.zero_lt_one) (by decide) a (fun _ => 1) oneIsWeight oneApBound).2.1
    ⟨by decide, rfl, fun j i => by fin_cases j <;> fin_cases i <;> norm_num [a]⟩
  have hm : weightedMeasure (fun _ : Point d => 1) = volume := Zygmund.Weighted.weightedMeasure_one
  rw [hm] at hu₂
  have hl := (hlower d (fun _ => Nat.zero_lt_one) (by decide) a).2
  refine ⟨max C₁ C₂, hC₁.trans_le (le_max_left _ _), ?_, hu₁.2, ?_, ?_⟩
  · intro f hf lam hlam
    exact (hu₁.1 f hf lam hlam).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl)
  · intro f hf lam hlam
    norm_num at hu₂
    exact (hu₂ f hf lam hlam).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl)
  · norm_num at hl
    exact hl

end Zygmund.Proofs
