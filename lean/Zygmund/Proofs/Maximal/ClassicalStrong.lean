module

public import Zygmund.Specification.ZygmundAndRey
import Zygmund.Proofs.Maximal.ContinuousTransfer
import Zygmund.Proofs.Maximal.FixedFamily
import Zygmund.FixedFamily.Implications.FullGridEndpoint
import Zygmund.FixedFamily.Implications.LowerWitnesses
import Zygmund.ChangeOfMeasure.UniformSparseBounds
import Zygmund.Continuous.Slicing.SlicingUpper
import Zygmund.Continuous.FreeScaleLower
import Zygmund.Continuous.WeightedTransfer
import Zygmund.FixedFamily.Exhaustion.StrongRange
import Mathlib.Tactic

/-! # Classical strong maximal bounds -/

open Zygmund.Specification MeasureTheory
open scoped ENNReal BigOperators

namespace Zygmund.Proofs

private theorem allCubes {m : ℕ} {d : Fin m → ℕ} (hd : ∀ i, 0 < d i) :
    cubeRectangles d = scaleRectangles {s | ∀ i, 0 < s i} := by
  ext R
  constructor
  · intro h
    exact ⟨fun i => cubeSide (R i) (hd i),
      fun i => sub_pos.mpr ((R i).lower_lt_upper _), fun i j => h i j _⟩
  · rintro ⟨s, _, hs⟩ i j k
    exact (hs i j).trans (hs i k).symm

private theorem classicalEndpoint (n N : ℕ) : ∃ A > (0 : ℝ),
    ∀ d : Fin (n+1) → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = N →
      EndpointEstimate volume openRectangle (cubeRectangles d) n A := by
  obtain ⟨K, hK, compare⟩ := continuousTransfer.pointwise N (2 ^ N)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  let B := 8 * 4 ^ n * ((n:ℝ)+4)^n
  let A := (3:ℝ)^N * max B 0 * (K * (1+Real.log K) ^ (n:ℝ))
  have hB : 0 < B := by dsimp [B]; positivity
  have hlog : 0 < 1 + Real.log K := by linarith [Real.log_nonneg hK]
  have hK₀ := zero_lt_one.trans_le hK
  refine ⟨A, by dsimp [A]; positivity, fun d hd hN => ?_⟩
  let S : Set (Fin (n+1) → ℝ) := {s | ∀ i, 0 < s i}
  let F := fun τ : ∀ i, Fin (d i) → Fin 3 => adjacentRoundedRectangles τ S
  have doubling : FamilyDoubling volume (2 ^ N) (scaleRectangles (d := d) S) := by
    rw [← hN]
    exact Zygmund.DyadicFamilies.HalfOpen.Continuous.SlicingUpper.familyDoubling_volume d _
  have dyadic (τ : ∀ i, Fin (d i) → Fin 3) :
      Zygmund.DyadicFamilies.Continuous.EndpointBound volume rectangleIco (F τ) n B := by
    let H := fun i => Zygmund.WeightedFamilies.Continuous.roundedHalfOpenGrid (τ i)
    have sub : F τ ⊆ Zygmund.DyadicFamilies.halfOpenGridRectangles H :=
      fun R ⟨s, _, hs⟩ i => ⟨rounding (s i), hs i⟩
    intro f hf lam hlam
    have eq := Zygmund.DyadicFamilies.EstimateImplications.setAverageMaximal_rectangleIco_ae_eq
      Measure.AbsolutelyContinuous.rfl ((Zygmund.DyadicFamilies.EstimateImplications.halfOpenGridRectangles_countable H).mono sub) f
    have level : {x | ENNReal.ofReal lam < setAverageMaximal volume rectangleIco (F τ) f x} =ᵐ[volume]
        {x | ENNReal.ofReal lam < Zygmund.Endpoint.Specification.setAverageMaximal volume
          Zygmund.RectangleGeometry.rectangle (F τ) f x} :=
      Filter.eventuallyEqSet_iff.2 (eq.mono fun _ hx => Iff.of_eq (congrArg (ENNReal.ofReal lam < ·) hx))
    exact (measure_congr level).le.trans <|
      Zygmund.DyadicFamilies.EstimateImplications.volume_lt_setAverageMaximal_le_logPower
      (fun i => (H i).toCubeGrid) sub hf.aestronglyMeasurable hlam
  have estimate := Zygmund.DyadicFamilies.Continuous.endpointBound_of_domination
    hK (Nat.cast_nonneg n) (compare (n+1) (by omega) d hd hN S (fun _ hs => hs)
      volume inferInstance doubling) dyadic
  have card : Fintype.card (∀ i, Fin (d i) → Fin 3) = 3 ^ N := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fun, Fintype.card_fin]
    rw [Finset.prod_pow_eq_pow_sum _ _, hN]
  rw [card, Nat.cast_pow, Nat.cast_ofNat] at estimate
  rw [allCubes hd]
  exact estimate

private theorem classicalLower (m N : ℕ) (hm : 1 ≤ m) : ∃ a > (0 : ℝ),
    ∀ d : Fin m → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = N → ∀ p : ℝ, 1 < p → p ≤ 2 →
      NormLowerBound volume openRectangle (cubeRectangles d) p (a * (p/(p-1))^m) := by
  let P := fun (d : Fin m → ℕ) (_ : Unit) (a _ : ℝ) => ∀ p : ℝ, 1 < p → p ≤ 2 →
    NormLowerBound volume openRectangle (cubeRectangles d) p (a * (p/(p-1))^m)
  have mono : ∀ d i {a B a' B'}, a' ≤ a → B ≤ B' → P d i a B → P d i a' B' := by
    intro d i a B a' B' ha _ h p hp hp' b hb
    exact (mul_le_mul_of_nonneg_right ha (pow_nonneg
      (div_pos (zero_lt_one.trans hp) (sub_pos.2 hp)).le _)).trans (h p hp hp' b hb)
  suffices per : ∀ d : Fin m → ℕ, (∀ i, 0 < d i) → ∀ i, ∃ a B, 0 < a ∧ 0 < B ∧ P d i a B by
    obtain ⟨a, _, ha, _, h⟩ :=
      (Zygmund.DyadicFamilies.HalfOpen.MeasureComparison.exists_uniform_positive_pair_iff P mono).1 per N
    exact ⟨a, ha, fun d hd hN => h d hd hN ()⟩
  intro d hd _
  let D := fun i => Zygmund.Endpoint.shiftedGrid (d := d i) fun _ => 0
  let E := Zygmund.RectangleGeometry.gridRectangles D
  obtain ⟨a, ha, lower⟩ := Zygmund.DyadicFamilies.Continuous.strongMaximal_lower d hd hm
  refine ⟨a, 1, ha, zero_lt_one, fun p hp hp' b hb => lower D p hp hp' b (fun f hf => ?_)⟩
  have sub : E ⊆ cubeRectangles d := by
    intro R hR i j l
    obtain ⟨k, hk⟩ := hR i
    exact ((D i).side_length k _ hk j).trans ((D i).side_length k _ hk l).symm
  have mem : ∀ᵐ x ∂(volume : Measure (Point d)), ∀ R ∈ E,
      x ∈ Zygmund.RectangleGeometry.rectangle R → x ∈ openRectangle R :=
    (ae_ball_iff (Zygmund.DyadicFamilies.Continuous.countable_gridRectangles D)).2 fun R _ =>
      (Filter.eventuallyEqSet_iff.1 (Zygmund.DyadicFamilies.Continuous.openRectangle_ae_eq R)).mono
        fun _ h => h.mpr
  refine le_trans (eLpNorm_mono_eNorm_ae
    (Zygmund.DyadicFamilies.Continuous.measurable_setAverageMaximal
      Zygmund.DyadicFamilies.Continuous.measurableSet_rectangle
      (Zygmund.DyadicFamilies.Continuous.countable_gridRectangles D) f).aestronglyMeasurable ?_) (hb f hf)
  filter_upwards [mem] with x hx
  simp only [eNorm_eq_self]
  refine iSup₂_le fun R hR => iSup_le fun h => ?_
  rw [← Zygmund.DyadicFamilies.Continuous.average_openRectangle R (fun y => ENNReal.ofReal |f y|)]
  exact Zygmund.DyadicFamilies.Continuous.le_setAverageMaximal (sub hR) (hx _ hR h)

public theorem classicalStrongMaximalBounds : ClassicalStrongMaximalBounds := by
  refine ⟨?_, classicalLower, ?_⟩
  · intro m N hm
    obtain ⟨n, rfl⟩ : ∃ n, m = n+1 := ⟨m-1, by omega⟩
    obtain ⟨A,hA,hEnd⟩ := classicalEndpoint n N
    obtain ⟨B,hB,hS⟩ := Zygmund.Proofs.Supporting.endpointToStrong n (Nat.cast_nonneg _)
    refine ⟨B * max A 1, A, mul_pos hB (lt_max_of_lt_right zero_lt_one), hA, fun d hd hN => ⟨?_, hEnd d hd hN⟩⟩
    intro p hp
    apply Zygmund.DyadicFamilies.HalfOpen.Exhaustion.StrongRange.strongBound_const_mono _ (hS volume
      openRectangle (cubeRectangles d) (Or.inr rfl) A hA (hEnd d hd hN) p hp)
    push_cast
    have he : (1:ℝ)/p ≤ 1 := (div_le_one (zero_lt_one.trans hp)).2 hp.le
    have ha : A ^ (1/p) ≤ max A 1 := by
      rcases le_total A 1 with h | h
      · exact (Real.rpow_le_one hA.le h (by positivity)).trans (le_max_right _ _)
      · simpa only [Real.rpow_one, max_eq_left h] using Real.rpow_le_rpow_of_exponent_le h he
    gcongr
  · intro m hm d hd α C hα _ hEnd
    obtain ⟨a, ha, hLow⟩ := classicalLower m (∑ i, d i) hm
    obtain ⟨K,hK⟩ := Zygmund.DyadicFamilies.Continuous.openEndpointImpliesStrong d α C hα
    have h := Zygmund.DyadicFamilies.Continuous.le_of_strongBound_of_normLowerBound ha
      (hK volume inferInstance (cubeRectangles d) hEnd)
      (k := (m:ℝ)) (fun p hp hp' => by rw [Real.rpow_natCast]; exact hLow d hd rfl p hp hp')
    rw [Nat.cast_sub hm, Nat.cast_one]
    linarith

end Zygmund.Proofs
