module

public import Zygmund.Continuous.FreeSideLower
public import Zygmund.DyadicFamilies.Estimates.GraphAndSoriaBounds
public import Zygmund.Continuous.Slicing.SliceCriteria

/-! # Necessary powers from the free sides in continuous and dyadic families -/

open MeasureTheory
open scoped BigOperators ENNReal
open Zygmund.RectangleGeometry Zygmund.DyadicFamilies
open Zygmund.DyadicFamilies.Continuous Zygmund.DyadicFamilies.HalfOpen
open Zygmund.DyadicFamilies.HalfOpen.Continuous
open Zygmund.DyadicFamilies.HalfOpen.Continuous.WeightNorm
open Zygmund.WeightedFamilies.Continuous

namespace Zygmund.WeightedFamilies.Applications

/-- An endpoint estimate for a continuous family with `k` free sides needs at least
`k - 1` powers of the logarithm. -/
public theorem freeSide_endpointPower {m : ℕ} (d : Fin m → ℕ) (hd : ∀ i, 0 < d i)
    {k : ℕ} (hk : 1 ≤ k) (hkm : k < m) {S : Set (Fin m → ℝ)}
    (hS : ∀ s ∈ S, ∀ i, 0 < s i)
    (hfree : ∀ a : Fin m → ℤ, ∃ s ∈ S, ∀ i : Fin m, (i : ℕ) < k → s i = (2 : ℝ) ^ a i)
    {α C : ℝ} (hα : 0 ≤ α)
    (hE : EndpointBound volume openRectangle (scaleRectangles (d := d) S) α C) :
    (k : ℝ) - 1 ≤ α := by
  obtain ⟨c, hc, hlow⟩ := freeSideLower_uniform (∑ i, d i)
  have hdata := SliceCriteria.measurableFiniteExhaustion_openRectangle volume (scaleRectangles (d := d) S)
  refine le_of_endpointEstimate_of_normLowerBound hdata.1 hdata.2 hα hc hE fun p hp _ => ?_
  have hp' : 0 < c * (p / (p - 1)) ^ k :=
    mul_pos hc (pow_pos (div_pos (zero_lt_one.trans hp) (sub_pos.2 hp)) _)
  exact normLowerBound_natCast ((ofReal_le_maximalOpNorm_iff_normLowerBound hp').1
    ((hlow d hd rfl k hk hkm).1 S hS hfree p hp))

/-- The same necessary endpoint power on a half-open product grid when the completing
sides are dyadic. -/
public theorem freeSide_endpointPower_dyadic {m : ℕ} (d : Fin m → ℕ) (hd : ∀ i, 0 < d i)
    {k : ℕ} (hk : 1 ≤ k) (hkm : k < m) {S : Set (Fin m → ℝ)}
    (hfree : ∀ a : Fin m → ℤ, ∃ b : Fin m → ℤ,
      (∀ i : Fin m, (i : ℕ) < k → b i = a i) ∧ (fun i => (2 : ℝ) ^ b i) ∈ S)
    (D : ∀ i, HalfOpenGrid (d i)) {α C : ℝ} (hα : 0 ≤ α)
    (hE : EndpointBound volume rectangleIco
      (dyadicScaleRectangles (fun i => (D i).toCubeGrid) S) α C) :
    (k : ℝ) - 1 ≤ α := by
  obtain ⟨c, hc, hlow⟩ := freeSideLower_uniform (∑ i, d i)
  have hct : (dyadicScaleRectangles (fun i => (D i).toCubeGrid) S).Countable :=
    (countable_gridRectangles (fun i => (D i).toCubeGrid)).mono (fun _ hR => hR.1)
  refine le_of_endpointEstimate_of_normLowerBound
    (fun R _ => ⟨FixedFamily.measurableSet_rectangleIco R, ?_⟩)
    (FixedFamily.finiteExhaustion_of_countable hct) hα hc hE (fun p hp _ => ?_)
  · rw [Endpoint.measure_rectangleIco Measure.AbsolutelyContinuous.rfl]
    exact Weighted.volume_rectangle_ne_top R
  · have hp' : 0 < c * (p / (p - 1)) ^ k :=
      mul_pos hc (pow_pos (div_pos (zero_lt_one.trans hp) (sub_pos.2 hp)) _)
    exact normLowerBound_natCast ((ofReal_le_maximalOpNorm_iff_normLowerBound hp').1
      ((hlow d hd rfl k hk hkm).2 S hfree D p hp))

/-- Fixing the last side lengths at one leaves `k` free sides and excludes
every strict pattern on any `k + 1` coordinates. Its norm has a lower bound
of order `(p')^k`. -/
public theorem fixedSideExamples {m : ℕ} (d : Fin m → ℕ) (hd : ∀ i, 0 < d i)
    {k : ℕ} (hk : 1 ≤ k) (hkm : k < m) :
    let S : Set (Fin m → ℝ) := {s | (∀ i, 0 < s i) ∧ ∀ i : Fin m, k ≤ (i : ℕ) → s i = 1}
    (∀ J : Finset (Fin m), J.card = k + 1 → ∀ σ : Fin m → Bool,
      SliceCriteria.ScaleExcludesPattern (J : Set (Fin m)) σ S) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ p : ℝ, 1 < p →
      ENNReal.ofReal (c * (p / (p - 1)) ^ k) ≤
        maximalOpNorm volume openRectangle (scaleRectangles (d := d) S) p := by
  classical
  intro S
  constructor
  · intro J hJ σ s hs t ht h
    have hfixed : ∃ i ∈ J, k ≤ (i : ℕ) := by
      by_contra h'
      push Not at h'
      let K : Finset (Fin m) := Finset.univ.filter (fun i => (i : ℕ) < k)
      have hJK : J ⊆ K := fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, h' i hi⟩
      have hK : K.card = k := by
        have e : Fin k ≃ {i : Fin m // i ∈ K} :=
          { toFun := fun i => ⟨⟨i.val, i.isLt.trans hkm⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, i.isLt⟩⟩
            invFun := fun i => ⟨i.val.val, (Finset.mem_filter.mp i.property).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        simpa using (Fintype.card_congr e).symm
      have hle := Finset.card_le_card hJK
      omega
    obtain ⟨i, hi, hik⟩ := hfixed
    have hlt := h i hi
    unfold SliceCriteria.ScaleRealizesSign at hlt
    rw [hs.2 i hik, ht.2 i hik] at hlt
    split at hlt <;> exact (lt_irrefl _ hlt)
  · obtain ⟨c, hc, h⟩ := freeSideLower_uniform (∑ i, d i)
    refine ⟨c, hc, (h d hd rfl k hk hkm).1 S (fun _ hs => hs.1) fun a => ?_⟩
    let s (i : Fin m) : ℝ := if (i : ℕ) < k then (2 : ℝ) ^ a i else 1
    refine ⟨s, ⟨fun i => ?_, fun i hi => ite_eq_right (not_lt.2 hi)⟩, fun i hi => ite_eq_left hi⟩
    dsimp [s]
    split <;> positivity

end Zygmund.WeightedFamilies.Applications
