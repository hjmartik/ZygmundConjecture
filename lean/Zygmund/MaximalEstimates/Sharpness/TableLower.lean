module

public import Zygmund.DyadicFamilies.EstimateImplications
public import Zygmund.FixedFamily.Implications.LowerWitnesses
public import Zygmund.FixedFamily.Implications.Estimates
public import Zygmund.MaximalEstimates.Sharpness.SparseLower
public import Zygmund.MaximalEstimates.Sharpness.ProductLower
public import Zygmund.MaximalEstimates.Sharpness.SparseOverlapGrowth

/-!
# Lower bounds for dyadic maximal estimates

The full-grid lower bound is a product of one-parameter tests. The volume-one
construction gives the endpoint lower bound for incomparable families. For
sparse overlap, Rey’s simplex construction treats two parameters and the
Zygmund scale relation gives examples in higher parameters. Fixing cube factors
transfers the appropriate bounds to families with coordinate exclusions.

The endpoint clause of the combined statement with arbitrary block dimensions
uses the volume-one lower bound as an explicit hypothesis.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.HalfOpen.Witnesses

open Zygmund.RectangleGeometry Zygmund.DyadicFamilies

noncomputable section

/-- **Incomparable families, every `m ≥ 2`** (second row of the table): for incomparable and
weakly incomparable families, no uniform strong power below `m - 1` and no uniform exponential
power `1/γ` with `γ < m - 1`, for every vector of positive block dimensions. -/
def IncomparableSharpnessAllParameters : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), 2 ≤ m → (∀ i, 0 < d i) →
    (∀ β : ℝ, β < (m : ℝ) - 1 → ¬ UniformStrong (incomparableClass d) β) ∧
    (∀ γ : ℝ, 0 < γ → γ < (m : ℝ) - 1 → ¬ UniformExponential (incomparableClass d) γ) ∧
    (∀ β : ℝ, β < (m : ℝ) - 1 → ¬ UniformStrong (weaklyIncomparableClass d) β) ∧
    (∀ γ : ℝ, 0 < γ → γ < (m : ℝ) - 1 →
      ¬ UniformExponential (weaklyIncomparableClass d) γ)

/-- **The lower end of the fourth row** (`m = 4`, at most one sign change in the order
`(1, 3, 4, 2)`): no uniform endpoint power below `1`, for every vector of positive block
dimensions. With the upper bound `3/2` this places the optimal endpoint power in `[1, 3/2]`. -/
def CoupledEndpointLower : Prop :=
  ∀ d : Fin 4 → ℕ, (∀ i, 0 < d i) →
    ∀ α : ℝ, 0 ≤ α → α < 1 → ¬ UniformEndpoint (coupledClass d) α

end

end Zygmund.DyadicFamilies.HalfOpen.Witnesses

/-!
## Proofs

### The lower end of the fourth row

In the standard half-open grid, take the dyadic rectangles with sides
`(s, t, st, st²)`, that is, with scale tuples `(a, b, a + b, a + 2b)`, `a, b ∈ ℤ`.
* They are coupled weakly incomparable by the common exclusion for successive monotone dependence (`soriaCoupled`): in the order
  `(1, 3, 4, 2)` the tuples `(a, a + b, a + 2b, b)` change sign at most once.
* The first two sides are free: every pair of dyadic side lengths `(2^a, 2^b)` has the dyadic
  completion `(2^a, 2^b, 2^{a+b}, 2^{a+2b})`. By the lower bound from the free sides the maximal operator of
  the family has `Lᵖ` norm at least `c (p')²` for `1 < p ≤ 2`, so the class has no uniform
  strong power below `2`.
* By the passage from the endpoint to strong L^p an endpoint power `α ≥ 0` would give the strong power
  `α + 1`, so there is no uniform endpoint power `α < 1`.
-/

namespace Zygmund.DyadicFamilies.HalfOpen.Witnesses

open Zygmund.RectangleGeometry Zygmund.DyadicFamilies Zygmund.DyadicFamilies.EstimateImplications

/-- For positive block dimensions, the dyadic rectangles of the grids `D` with side-length
tuple `(2^{κ₁}, …, 2^{κ_m})` for some `κ ∈ T` are the rectangles of `D` with scale tuple in
`T`: a grid cube of side `2^k` has side `2^{κᵢ}` only if `k = κᵢ`. -/
theorem dyadicScaleRectangles_image_zpow {m : ℕ} {d : Fin m → ℕ} (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i)) (T : Set (Fin m → ℤ)) :
    Continuous.dyadicScaleRectangles D ((fun κ : Fin m → ℤ => fun i => (2 : ℝ) ^ κ i) '' T) =
      Zygmund.DyadicFamilies.scaleRectangles D T := by
  ext R
  constructor
  · rintro ⟨hR, _, ⟨κ, hκ, rfl⟩, hs⟩
    refine ⟨κ, hκ, fun i => ?_⟩
    obtain ⟨k, hk⟩ := hR i
    have hside : (2 : ℝ) ^ k = 2 ^ κ i :=
      ((D i).side_length k (R i) hk ⟨0, hd i⟩).symm.trans (hs i ⟨0, hd i⟩)
    have hkκ : k = κ i :=
      le_antisymm ((zpow_le_zpow_iff_right₀ one_lt_two).1 hside.le)
        ((zpow_le_zpow_iff_right₀ one_lt_two).1 hside.ge)
    exact hkκ ▸ hk
  · rintro ⟨κ, hκ, hR⟩
    exact ⟨fun i => ⟨κ i, hR i⟩, _, ⟨κ, hκ, rfl⟩, fun i j => (D i).side_length _ _ (hR i) j⟩

/-- **The lower end of the fourth row** (`CoupledEndpointLower`). The dyadic
rectangles of the standard half-open grid with sides `(s, t, st, st²)` are coupled weakly
incomparable (the common exclusion for successive monotone dependence, `soriaCoupled`), and their two free sides give the norm
lower bound `c (p')²` for `1 < p ≤ 2` (the lower bound from the free sides, `freeScaleLowerDyadic`); hence
no uniform strong power below `2` (`not_uniformStrong_of_normLowerBound`). The first item of
`LowerBoundTransfers` with `β₀ = 2`, which is the passage from the endpoint to strong L^p read
contrapositively, excludes the endpoint powers `0 ≤ α < 1`. -/
theorem coupledEndpointLower : CoupledEndpointLower := by
  intro d hd α hα hα1
  -- Soria's scale tuples `(a, b, a + b, a + 2b)` and the cube grids of the standard grid.
  set T : Set (Fin 4 → ℤ) :=
    Set.range fun ab : ℤ × ℤ => ![ab.1, ab.2, ab.1 + ab.2, ab.1 + 2 * ab.2] with hT
  set D : ∀ i, CubeGrid (d i) := fun i => (standardHalfOpenGrid (d i)).toCubeGrid with hD
  obtain ⟨c, hc, hlow⟩ := Continuous.freeScaleLowerDyadic 4 d hd 2 (by norm_num) (by norm_num)
  -- The first two sides are free: `(2^a, 2^b)` has the completion `(2^a, 2^b, 2^{a+b}, 2^{a+2b})`.
  have hcomp : ∀ a : Fin 4 → ℤ, ∃ b : Fin 4 → ℤ, (∀ i : Fin 4, (i : ℕ) < 2 → b i = a i) ∧
      (fun i => (2 : ℝ) ^ b i) ∈ (fun κ : Fin 4 → ℤ => fun i => (2 : ℝ) ^ κ i) '' T := by
    intro a
    refine ⟨![a 0, a 1, a 0 + a 1, a 0 + 2 * a 1], fun i hi => ?_, _, ⟨(a 0, a 1), rfl⟩, rfl⟩
    fin_cases i
    · rfl
    · rfl
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
  -- No uniform strong power below `2`.
  have hstrong : ∀ β < ((2 : ℕ) : ℝ), ¬ UniformStrong (coupledClass d) β := by
    refine not_uniformStrong_of_normLowerBound (k := ((2 : ℕ) : ℝ)) hc
      (fun i => standardHalfOpenGrid (d i)) (E := Zygmund.DyadicFamilies.scaleRectangles D T)
      ?_ (soriaCoupled d D hd) fun p hp1 hp2 => ?_
    · rintro R ⟨κ, -, hR⟩ i
      exact ⟨κ i, hR i⟩
    · have h := hlow _ hcomp D p hp1 hp2
      rw [dyadicScaleRectangles_image_zpow hd D T] at h
      rwa [Real.rpow_natCast]
  -- The passage from the endpoint to strong L^p, contrapositively.
  exact (lowerBoundTransfers 4 d (by norm_num) hd (coupledClass d)).1 2
    (fun β hβ => hstrong β (by exact_mod_cast hβ)) α hα (by linarith)

/-! ### Sharpness for weakly incomparable families -/

/-- **Two-parameter sharpness for incomparable families.** In Rey’s simplex example,
`LabelCounting.labelSelection` selects a subfamily with small mutual overlap.
The resulting exponential lower bound rules out a smaller strong power by
strong-to-sparse duality. Class inclusion gives the bounds for weakly incomparable
families. -/
theorem dyadicClassesSharpnessTwoParameter : DyadicClassesSharpnessTwoParameter :=
  dyadicClassesSharpnessTwoParameterOfRey reyTwoParameterExponentialLower

/-- **Incomparable families, every `m ≥ 2`** (`IncomparableSharpnessAllParameters`): from Rey’s simplex example for `m = 2` and the sparse Zygmund examples for `m ≥ 3` (`Zygmund.DyadicFamilies.EstimateImplications.incomparableSharpness`). -/
theorem incomparableSharpnessAllParameters : IncomparableSharpnessAllParameters := by
  intro m d hm hd
  rcases (show m = 2 ∨ 3 ≤ m by omega) with rfl | hm3
  · have h := dyadicClassesSharpnessTwoParameter d hd
    have h21 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
    rw [h21]
    exact h
  · exact _root_.Zygmund.DyadicFamilies.EstimateImplications.incomparableSharpness m d hm3 hd

/-- The dyadic classes have sharp strong and sparse powers, with Rey’s simplex
example supplying the two-parameter case. The endpoint lower bounds here
use scalar factors. The statement `DyadicClassesSharpnessBlocks` uses the
arbitrary-dimension volume-one lower bound as a hypothesis.
-/
theorem dyadicClassesSharpness : DyadicClassesSharpness :=
  _root_.Zygmund.DyadicFamilies.EstimateImplications.dyadicClassesSharpness_of_rey reyTwoParameterExponentialLower

/-- **Endpoint lower bounds in arbitrary block dimensions, conditional on the incomparable
endpoint lower bound.** Given `IncomparableEndpointLowerBlocks` (the volume-one example in
arbitrary positive block dimensions), the coordinate-subset endpoint lower bound follows by fixing
cube factors (`subsetExclusionEndpointLowerBlocksOfIncomparable`), and the weakly incomparable one
by class inclusion.  -/
theorem dyadicClassesSharpnessBlocks_of_incomparableEndpointLowerBlocks
    (h : IncomparableEndpointLowerBlocks) : DyadicClassesSharpnessBlocks :=
  _root_.Zygmund.DyadicFamilies.EstimateImplications.dyadicClassesSharpnessBlocks_of_witnesses h
    (subsetExclusionEndpointLowerBlocksOfIncomparable h)

end Zygmund.DyadicFamilies.HalfOpen.Witnesses
