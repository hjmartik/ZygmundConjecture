module

public import Zygmund.Continuous.PrescribedCover
import Zygmund.Continuous.OneDependentSide
import Zygmund.Continuous.DependentSides.FreeSideSharpness
import Zygmund.Counting.WeakIncomparability.VolumeOne
import Zygmund.MaximalEstimates.GraphFamilies.Upper
import Zygmund.DyadicFamilies.Signed.Upper

open MeasureTheory
open scoped BigOperators ENNReal
open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification
open Zygmund.DyadicFamilies.Continuous

namespace Zygmund.Sharpness

@[expose] public noncomputable section

/-- The last side length of a product of cubes of volume one. -/
def volumeOneScale {n : ℕ} (d : Fin (n + 1) → ℕ)
    (s : Fin n → Set.Ioi (0 : ℝ)) : Set.Ioi (0 : ℝ) :=
  ⟨(∏ i : Fin n, (s i : ℝ) ^ d i.castSucc) ^ (-(1 : ℝ) / (d (Fin.last n) : ℝ)),
    Real.rpow_pos_of_pos (Finset.prod_pos fun i _ => pow_pos (s i).2 _) _⟩

/-- The strong `L^p` inequality for the continuous family of a positive scale map. -/
def strongBound {n : ℕ} {d : Fin (n + 1) → ℕ}
    (φ : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)) (p B : ℝ) : Prop :=
  ∀ f : Point d → ℝ, MemLp f (ENNReal.ofReal p) volume →
    eLpNorm (setAverageMaximal volume openRectangle (zygmundRectangles d φ) f)
      (ENNReal.ofReal p) volume ≤ ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal p) volume

/-- The Zygmund estimates for separately monotone maps. The free sides are indexed by `Fin n`, so `m = n + 1`. -/
def separatelyMonotoneMaximalEstimateAndSharpness : Prop :=
  ∀ n N : ℕ, 2 ≤ n →
    ∃ c Cstrong Cendpoint Call : ℝ,
      0 < c ∧ 0 < Cstrong ∧ 0 < Cendpoint ∧ 0 < Call ∧
      ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
        (∀ φ : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ),
          (∀ i, MonotoneIn φ i ∨ AntitoneIn φ i) →
          ∀ p : ℝ, 1 < p →
            strongBound (d := d) φ p (Cstrong * (p / (p - 1)) ^ n) ∧
            NormLowerBound volume openRectangle (zygmundRectangles d φ) p
              (c * (p / (p - 1)) ^ n)) ∧
        (∀ φ : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ),
          (∀ i, MonotoneIn φ i ∨ AntitoneIn φ i) → (∃ i, MonotoneIn φ i) →
          EndpointBound volume openRectangle (zygmundRectangles d φ) ((n : ℝ) - 1) Cendpoint ∧
          ∀ α A : ℝ, 0 ≤ α → EndpointBound volume openRectangle (zygmundRectangles d φ) α A →
            (n : ℝ) - 1 ≤ α) ∧
        (∀ φ : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ),
          (∀ i, AntitoneIn φ i) →
          EndpointBound volume openRectangle (zygmundRectangles d φ) (n : ℝ) Call) ∧
        (∀ i, AntitoneIn (volumeOneScale d) i) ∧
        (∀ R : Rectangle d, R ∈ zygmundRectangles d (volumeOneScale d) ↔
          IsCubeProduct R ∧ volume (openRectangle R) = 1) ∧
        (∀ α A : ℝ, 0 ≤ α →
          EndpointBound volume openRectangle (zygmundRectangles d (volumeOneScale d)) α A →
          (n : ℝ) ≤ α)

end

/-- The separately monotone graph estimates and their Lebesgue lower powers. -/
public theorem separatelyMonotoneMaximal : separatelyMonotoneMaximalEstimateAndSharpness := by
  intro n N hn
  -- Parts (1) and (2): the maximal estimates for separately monotone maps by label counting, at the unit density
  -- `w = 1` with `[1]_{A_2} ≤ 1`.
  obtain ⟨C₁, C₂, hUpper⟩ :=
    Zygmund.WeightedFamilies.Continuous.oneDependentSide_maximal n N hn 2 1 one_lt_two
  -- Part (3), upper bound: the Jessen–Marcinkiewicz–Zygmund endpoint for all products of
  -- open cubes, with `m - 1 = n` logarithms.
  obtain ⟨Cjmz, hCjmz, hJMZ⟩ :=
    Zygmund.DyadicFamilies.HalfOpen.GraphFamilies.continuousJMZUpper (n + 1) N (by omega)
  -- Sharpness of part (1): the lower bound from the free sides with `k = m - 1 = n` free sides.
  obtain ⟨c, hc, hLower⟩ := Zygmund.WeightedFamilies.Continuous.freeSideLower_uniform N
  refine ⟨c, max C₁ 1, max C₂ 1, Cjmz, hc, lt_max_of_lt_right one_pos,
    lt_max_of_lt_right one_pos, hCjmz, fun d hd hN => ?_⟩
  have hone : Zygmund.Weighted.rectangularCharacteristic 2
      (fun _ : Point d => (1 : ℝ)) ≤ ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_one]
    exact Zygmund.Weighted.rectangularCharacteristic_one_le 2
  -- A separately monotone `φ` is nondecreasing on the variables where it is monotone and
  -- nonincreasing on the others.
  have hsep : ∀ φ : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ),
      (∀ i, MonotoneIn φ i ∨ AntitoneIn φ i) →
        Zygmund.DyadicFamilies.HalfOpen.Continuous.SliceCriteria.SeparatelyMonotoneAny φ :=
    fun φ hφ => ⟨{i | MonotoneIn φ i}, fun _ hi => hi, fun i hi => (hφ i).resolve_left hi⟩
  -- Every dyadic tuple `2^a` of free scales has the completion `(2^a, φ(2^a))` in the graph.
  have hcomp : ∀ φ : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ), ∀ a : Fin (n + 1) → ℤ,
      ∃ u ∈ graphScales φ, ∀ i : Fin (n + 1), (i : ℕ) < n → u i = (2 : ℝ) ^ a i := by
    intro φ a
    let t : Fin n → Set.Ioi (0 : ℝ) := fun i => ⟨(2 : ℝ) ^ a i.castSucc, zpow_pos two_pos _⟩
    refine ⟨_, ⟨t, rfl⟩, fun i hi => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k : Fin n, k.castSucc = i := ⟨⟨i, hi⟩, Fin.ext rfl⟩
    simp [t]
  have hφeq : volumeOneScale d =
      Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.volumeOnePhiReal d := rfl
  refine ⟨fun φ hφ p hp => ⟨?_, ?_⟩, fun φ hφ ⟨i₀, hi₀⟩ => ⟨?_, ?_⟩, fun φ _ => ?_, ?_, ?_, ?_⟩
  · -- Part (1): the strong bound `C (p')^{m-1}`.
    have hS := (hUpper d hd hN φ (hsep φ hφ) _ Zygmund.Weighted.isWeight_one hone).1
    rw [Zygmund.Weighted.weightedMeasure_one] at hS
    intro f hf
    refine (hS p hp f hf.aestronglyMeasurable.aemeasurable).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    rw [Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _)
      (pow_nonneg (div_nonneg (by linarith) (by linarith)) _)
  · -- Sharpness of part (1): the `m - 1` free sides force `(p')^{m-1}`.
    have hpos : 0 < c * (p / (p - 1)) ^ n :=
      mul_pos hc (pow_pos (div_pos (by linarith) (by linarith)) _)
    have hL := (hLower d hd hN n (by omega) (Nat.lt_succ_self n)).1 (graphScales φ)
      (graphScales_pos φ) (hcomp φ) p hp
    rw [scaleRectangles_graphScales] at hL
    exact (Zygmund.DyadicFamilies.HalfOpen.Continuous.WeightNorm.ofReal_le_maximalOpNorm_iff_normLowerBound
      hpos).1 hL
  · -- Part (2): the weak `L(log L)^{m-2}` endpoint when some variable is nondecreasing.
    have hSM : SeparatelyMonotone φ :=
      ⟨{i | MonotoneIn φ i}, ⟨i₀, hi₀⟩, fun _ hi => hi, fun i hi => (hφ i).resolve_left hi⟩
    have hE := (hUpper d hd hN φ (hsep φ hφ) _ Zygmund.Weighted.isWeight_one hone).2 hSM
    rw [Zygmund.Weighted.weightedMeasure_one] at hE
    exact hE.mono_const (le_max_left _ _)
  · -- The free sides force endpoint power at least `m - 2`.
    intro α A hα hE
    rw [← scaleRectangles_graphScales] at hE
    exact Zygmund.WeightedFamilies.Applications.freeSide_endpointPower d hd (k := n) (by omega)
      (Nat.lt_succ_self n) (graphScales_pos φ) (hcomp φ) hα hE
  · -- Part (3), upper bound: `𝓡_φ` is a subfamily of all products of open cubes.
    have hsub : zygmundRectangles d φ ⊆
        Zygmund.DyadicFamilies.HalfOpen.GraphFamilies.allOpenProducts d := by
      rw [← scaleRectangles_graphScales]
      rintro R ⟨u, hu, h⟩
      exact ⟨u, graphScales_pos φ u hu, h⟩
    have hE := (hJMZ d hd hN _ hsub).1
    have hcast : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
    rwa [hcast] at hE
  · -- The volume-one scale function is nonincreasing in every variable.
    rw [hφeq]
    exact Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.antitoneIn_volumeOnePhiReal d hd
  · -- `𝓡_φ` for the volume-one scale consists of all products of cubes of volume one.
    rw [hφeq]
    exact Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.mem_zygmundRectangles_volumeOnePhiReal_iff
      d hd
  · -- Part (3), lower bound: the volume-one rectangle example forces `m - 1` logarithms.
    intro α A _ hE
    rw [hφeq] at hE
    exact Zygmund.WeightedFamilies.volumeOneContinuous_endpointPower_ge (by omega) d hd α A
      ((Zygmund.DyadicFamilies.Continuous.endpointBound_iff_endpointEstimate _ _ _ _ _).1 hE)

end Zygmund.Sharpness
