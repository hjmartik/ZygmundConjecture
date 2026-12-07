module

public import Zygmund.HalfOpen.Boundaries.FixedCubes
public import Zygmund.FixedFamily.Exhaustion.StrongRange
public import Zygmund.FixedFamily.Implications.FullGridStrong
import Zygmund.FixedFamily.Implications.LowerWitnesses

/-! Sharpness of the strong power in the `L^p` bound from exclusions on every set of k+1 coordinates, with fixed final cube factors. -/

open MeasureTheory

namespace Zygmund.WeightedFamilies.Dyadic

open Zygmund.RectangleGeometry Zygmund.DyadicFamilies
open Zygmund.DyadicFamilies.Continuous (NormLowerBound)
open Zygmund.DyadicFamilies.HalfOpen.Exhaustion.StrongRange
open Zygmund.HalfOpen.Boundaries

variable {m : ℕ} {d : Fin m → ℕ}

/-- Fixing the last `m - k` cube factors excludes strict increase on each
set of `k + 1` coordinates and leaves the strong norm lower bound of
the first `k` factors. -/
public theorem projectionStrong_fixedFactorLower (d : Fin m → ℕ) (hd : ∀ i, 0 < d i)
    (k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
    ∃ c : ℝ, 0 < c ∧ ∀ (D : ∀ i, HalfOpenGrid (d i)) (Q : Rectangle d),
      (∀ i : Fin m, k ≤ (i : ℕ) → ∃ l : ℤ, Q i ∈ (D i).cubes l) →
      let E : Set (Rectangle d) :=
        {R | R ∈ halfOpenGridRectangles D ∧ ∀ i : Fin m, k ≤ (i : ℕ) → R i = Q i}
      E ⊆ halfOpenGridRectangles D ∧ ExcludesOnSubsets E k ∧
      ∀ p : ℝ, 1 < p → NormLowerBound volume rectangleIco E p (c * (p / (p - 1)) ^ k) := by
  obtain ⟨c, hc, h⟩ := fixedCubes_strongLower d hd k hk hkm
  refine ⟨c, hc, ?_⟩
  intro D Q hQ E
  refine ⟨fun _ hR => hR.1, ?_, h D Q hQ⟩
  exact _root_.Zygmund.DyadicFamilies.EstimateImplications.excludesOnSubsets_of_fixedFactor (Q := Q) (fun _ hR => hR.2)

/-- No power below `k` serves all families of the `L^p` bound from exclusions on every set of k+1 coordinates for Lebesgue
measure, already on the standard half-open grid. -/
public theorem projectionStrong_sharp (d : Fin m → ℕ) (hd : ∀ i, 0 < d i)
    (k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
    ∀ β : ℝ, β < k → ¬ ∃ C : ℝ, ∀ E : Set (Rectangle d),
      E ⊆ halfOpenGridRectangles (fun i => _root_.Zygmund.DyadicFamilies.EstimateImplications.standardHalfOpenGrid (d i)) →
      (k < m → ExcludesOnSubsets E k) →
      FullStrongEstimate volume rectangleIco E β C := by
  rintro β hβ ⟨C, hC⟩
  let D : ∀ i, HalfOpenGrid (d i) := fun i => _root_.Zygmund.DyadicFamilies.EstimateImplications.standardHalfOpenGrid (d i)
  choose Q hQ _ using fun i => (D i).covers 0 0
  obtain ⟨c, hc, h⟩ := projectionStrong_fixedFactorLower d hd k hk hkm
  obtain ⟨hgrid, hexclusion, hlower⟩ := h D Q (fun i _ => ⟨0, hQ i⟩)
  exact _root_.Zygmund.DyadicFamilies.EstimateImplications.false_of_normLowerBound_of_strongEstimate hc hβ
    (fun p hp _ => by simpa only [Real.rpow_natCast] using hlower p hp)
    (fun p hp _ => hC _ hgrid (fun _ => hexclusion) p hp)

end Zygmund.WeightedFamilies.Dyadic
