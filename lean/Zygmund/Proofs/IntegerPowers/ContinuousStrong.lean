module

public import Zygmund.Proofs.IntegerPowers.DyadicComparison
public import Zygmund.Proofs.IntegerPowers.ContinuousComparison
import Zygmund.Continuous.WeightedTransfer
import Zygmund.Continuous.Slicing.SlicingUpper
import Zygmund.Proofs.ReverseCountProduct

/-! # Strong power for all translates of the prescribed sides -/

open MeasureTheory
open scoped BigOperators ENNReal

namespace Zygmund.Statements.IntegerPowers
open _root_.Zygmund.Specification
noncomputable section

variable {m : ℕ} {d : Fin m → ℕ}

private def adjacentGrid {n : ℕ} (τ : Fin n → Fin 3) : HalfOpenGrid n :=
  let D := Zygmund.WeightedFamilies.Continuous.roundedHalfOpenGrid τ
  ⟨D.cubes, D.side_length, D.pairwise_disjoint, D.covers, D.nested⟩

private theorem adjacentFamily_eq (S : Set (Fin m → ℝ)) (τ : ∀ i, Fin (d i) → Fin 3) :
    Zygmund.DyadicFamilies.Continuous.roundedFamily τ S = dyadicScaleRectangles
      (fun i => adjacentGrid (τ i)) ((fun (s : Fin m → ℝ) i => (⌈Real.logb 2 (s i)⌉ : ℤ) + 2) '' S) := by
  ext R
  constructor
  · rintro ⟨s, hs, hR⟩
    exact ⟨_, ⟨s, hs, rfl⟩, hR⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, hR⟩
    exact ⟨s, hs, hR⟩

private def standardGrid (n : ℕ) : HalfOpenGrid n :=
  let D := Zygmund.DyadicFamilies.EstimateImplications.standardHalfOpenGrid n
  ⟨D.cubes, D.side_length, D.pairwise_disjoint, D.covers, D.nested⟩

/-- The smaller dyadic rectangles test the continuous norm from below.
Conversely, the adjacent-grid comparison on larger dyadic rectangles gives
the upper bound. Both integer shifts preserve the scale power. -/
public theorem continuousStrong_of_dyadic (d : Fin m → ℕ)
    (bounds : ∀ Δ : Set (Fin m → ℤ), Δ.Nonempty → DyadicStrongAt d Δ)
    (Γ : Set (Fin m → ℤ)) (hΓ : Γ.Nonempty) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ S : Set (Fin m → ℝ), S.Nonempty → (∀ s ∈ S, ∀ i, 0 < s i) →
      (fun (s : Fin m → ℝ) i => (⌈Real.logb 2 (s i)⌉ : ℤ)) '' S = Γ →
      let E := scaleRectangles (d := d) S
      StrongEstimate volume openRectangle E (scalePower Γ) C ∧
        StrongGrowthLowerBound volume openRectangle E (scalePower Γ) c := by
  let lowerSet := (fun g : Fin m → ℤ => g + fun _ => -1) '' Γ
  let upperSet := (fun g : Fin m → ℤ => g + fun _ => 2) '' Γ
  let K : ℝ := 2 ^ (∑ i, d i)
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨a, _, ha, _, hl⟩ := bounds lowerSet (hΓ.image _)
  obtain ⟨_, b, _, hb, hu⟩ := bounds upperSet (hΓ.image _)
  obtain ⟨C, hC, transfer⟩ :=
    Zygmund.WeightedFamilies.Continuous.strongEstimateAllP_scaleRectangles_of_doubling
      (∑ i, d i) K b hb
  refine ⟨a / K, C, div_pos ha hK, hC, ?_⟩
  intro S _ hs he E
  have upperScales : ((fun (s : Fin m → ℝ) i => (⌈Real.logb 2 (s i)⌉ : ℤ) + 2) '' S) = upperSet := by
    dsimp only [upperSet]
    rw [← he, Set.image_image]
    rfl
  have lowerScales : ((fun (s : Fin m → ℝ) i => (⌈Real.logb 2 (s i)⌉ : ℤ) - 1) '' S) = lowerSet := by
    dsimp only [lowerSet]
    rw [← he, Set.image_image]
    simp only [sub_eq_add_neg]
    rfl
  constructor
  · apply transfer (scalePower Γ) d rfl S hs volume
      (Zygmund.DyadicFamilies.HalfOpen.Continuous.SlicingUpper.familyDoubling_volume d _)
    intro τ
    rw [adjacentFamily_eq, upperScales, ← scalePower_translate Γ (fun _ => 2)]
    exact (hu (fun i => adjacentGrid (τ i))).1
  · intro p hp B hB
    let D := fun i => standardGrid (d i)
    have hpow : scalePower lowerSet = scalePower Γ := scalePower_translate Γ _
    have hLow := (hl D).2
    rw [hpow] at hLow
    have hB' : a * (p / (p - 1)) ^ (scalePower Γ : ℝ) ≤ K * B := by
      apply hLow p hp
      intro f hf
      have hgeom := dyadicMaximal_le_continuous D hs f
      rw [lowerScales] at hgeom
      have hmeas : AEStronglyMeasurable (setAverageMaximal volume rectangleIco
          (dyadicScaleRectangles D lowerSet) f) volume :=
        (measurable_dyadicScaleMaximal D lowerSet f).aestronglyMeasurable
      have hp' : 0 < p := zero_lt_one.trans hp
      have hav := Zygmund.DyadicFamilies.Continuous.eLpNorm_le_eLpNorm_of_le
        hmeas hgeom hp'
      have hscale := Zygmund.DyadicFamilies.Continuous.eLpNorm_const_mul_le_ennreal (μ := volume)
        (by finiteness : (2 : ℝ≥0∞) ^ (∑ i, d i) ≠ ⊤)
        (setAverageMaximal volume openRectangle E f) hp'
      refine hav.trans (hscale.trans ?_)
      rw [ENNReal.ofReal_mul hK.le, mul_assoc]
      have hcast : ENNReal.ofReal K = (2 : ℝ≥0∞) ^ (∑ i, d i) := by
        simp [K, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
      rw [hcast]
      exact mul_le_mul_right (hB f hf) _
    rw [div_mul_eq_mul_div, div_le_iff₀ hK, mul_comm B K]
    exact hB'

end

end Zygmund.Statements.IntegerPowers
