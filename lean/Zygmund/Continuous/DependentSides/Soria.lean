module

public import Zygmund.Continuous.OneChangeEndpoint
public import Zygmund.Continuous.ProjectionStrong
public import Zygmund.Continuous.RootedSoria
import Zygmund.DependentSides.Dyadic.CoupledChain

/-! # Maximal estimates for coupled side lengths -/

open MeasureTheory
open scoped BigOperators ENNReal
open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification Zygmund.Weighted
open Zygmund.DyadicFamilies.Continuous
open Zygmund.DyadicFamilies.HalfOpen.Continuous
open Zygmund.WeightedFamilies.Continuous
open Zygmund.DyadicFamilies.HalfOpen.Chains.Definitions
open Zygmund.DyadicFamilies.HalfOpen.Chains.Coupled

namespace Zygmund.WeightedFamilies.Applications

/-- The unrooted monomial side set is given by the coupled functions
`φ(s,t) = st` and `χ(c,t) = ct`. -/
public theorem unrootedSoria_coupled :
    ∃ φ χ : (Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ),
      Monotone φ ∧ Monotone χ ∧
      (∀ st, (φ st : ℝ) = (st.1 : ℝ) * (st.2 : ℝ)) ∧
      (∀ ct, (χ ct : ℝ) = (ct.1 : ℝ) * (ct.2 : ℝ)) ∧
      soriaScales φ χ =
        Set.range (fun st : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) =>
          ![(st.1 : ℝ), (st.2 : ℝ), (st.1 : ℝ) * (st.2 : ℝ), (st.1 : ℝ) * (st.2 : ℝ) ^ 2]) := by
  let prod : (Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ) :=
    fun st => ⟨(st.1 : ℝ) * (st.2 : ℝ), mul_pos st.1.2 st.2.2⟩
  have hprod : Monotone prod := fun p q hpq =>
    mul_le_mul hpq.1 hpq.2 p.2.2.le q.1.2.le
  refine ⟨prod, prod, hprod, hprod, fun _ => rfl, fun _ => rfl, ?_⟩
  rw [soriaScales_eq_range]
  refine congrArg Set.range (funext fun st => ?_)
  change ![(st.1 : ℝ), (st.2 : ℝ), (st.1 : ℝ) * (st.2 : ℝ),
    ((st.1 : ℝ) * (st.2 : ℝ)) * (st.2 : ℝ)] = _
  rw [mul_assoc, ← sq]

/-- The coupled side lengths exclude alternating triples in the order
of the two successive dependent sides between the free sides. -/
public theorem soriaScales_excludesTriple
    {φ χ : (Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)}
    (hφ : Monotone φ) (hχ : Monotone χ)
    (a b c : Fin 4) (habc : [a, b, c].Sublist [0, 2, 3, 1]) :
    SliceCriteria.ScaleExcludesPattern {a, b, c} (fun i => decide (i ≠ b)) (soriaScales φ χ) := by
  let tuple (st : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ)) : Fin 4 → Set.Ioi (0 : ℝ) :=
    ![st.1, st.2, φ st, χ (φ st, st.2)]
  let map (j : Fin 2) := if j = 0 then φ else χ
  have hchain : IsCoupledChainOn (r := 2) (Set.range tuple) map := by
    constructor
    · rintro _ ⟨st, rfl⟩ j
      fin_cases j <;> rfl
    · intro j
      have hmap : Monotone (map j) := by
        dsimp [map]
        split_ifs <;> assumption
      exact hmap.monotoneOn _
  let order : Equiv.Perm (Fin 4) := (Equiv.swap 2 3).trans (Equiv.swap 1 2)
  have horder : chainOrder 2 = List.ofFn (fun i => order i) := by decide
  have hpositions : ∀ a b c : Fin 4, [a, b, c].Sublist [0, 2, 3, 1] →
      ∃ i j k : Fin 4, i < j ∧ j < k ∧ order i = a ∧ order j = b ∧ order k = c := by decide
  obtain ⟨i, j, k, hij, hjk, rfl, rfl, rfl⟩ := hpositions a b c habc
  have hAlt := tuplesAtMostSignChanges_one_iff_excludesAlternatingTriples.1
    (coupledChain_tuplesAtMostSignChanges hchain)
  rw [horder] at hAlt
  have hi : order i ≠ order j := order.injective.ne hij.ne
  have hk : order k ≠ order j := order.injective.ne hjk.ne'
  have hco (st : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ)) (l : Fin 4) :
      (tuple st l : ℝ) = soriaTuple φ χ st l := by
    fin_cases l <;> rfl
  rintro _ ⟨st, rfl⟩ _ ⟨st', rfl⟩ hsign
  have h := hAlt _ ⟨st, rfl⟩ _ ⟨st', rfl⟩ i j k hij hjk (by simp)
  simp only [List.getElem_ofFn] at h
  apply h
  have h₁ := hsign (order i) (by simp)
  have h₂ := hsign (order j) (by simp)
  have h₃ := hsign (order k) (by simp)
  simpa [SliceCriteria.ScaleRealizesSign, hi, hk, ← hco] using
    And.intro h₁ (And.intro h₂ h₃)

/-- The two continuous estimates for coupled side lengths, uniform in both maps. -/
public theorem coupledSoria_maximal (N : ℕ) (s A : ℝ) (hs : 1 < s) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (d : Fin 4 → ℕ), (∀ i, 0 < d i) → ∑ i, d i = N →
        ∀ φ χ : (Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ),
          Monotone φ → Monotone χ →
          ∀ w : Point d → ℝ, (∀ᵐ x ∂volume, 0 < w x) → LocallyIntegrable w volume →
            rectangularCharacteristic s w ≤ ENNReal.ofReal A →
          EndpointBound (weightedMeasure w) openRectangle (scaleRectangles (soriaScales φ χ))
              (3 / 2 : ℝ) C₁ ∧
          WeightNorm.StrongEstimateAllP (weightedMeasure w) openRectangle
              (scaleRectangles (soriaScales φ χ)) 2 C₂ := by
  classical
  obtain ⟨C₁, hC₁, hEndpoint⟩ := endpoint_of_oneChange N s A hs
  obtain ⟨C₂, hC₂, hStrong⟩ := projectionStrong_of_scaleExclusions 4 N (by decide) s A hs
  refine ⟨C₁, C₂, hC₁, hC₂, fun d hd hN φ χ hφ hχ w hw hwloc hA => ⟨?_, ?_⟩⟩
  · let order : Equiv.Perm (Fin 4) := (Equiv.swap 2 3).trans (Equiv.swap 1 2)
    refine hEndpoint d hd hN (soriaScales φ χ) soriaScales_pos ⟨order, ?_⟩ w hw hwloc hA
    have horder : ∀ i j k : Fin 4, i < j → j < k →
      [order i, order j, order k].Sublist [0, 2, 3, 1] := by decide
    intro u hu v hv i j k hij hjk hsign
    refine soriaScales_excludesTriple hφ hχ _ _ _ (horder i j k hij hjk) u hu v hv ?_
    intro l hl
    have hl' : l = order i ∨ l = order j ∨ l = order k := by simpa using hl
    rcases hl' with rfl | rfl | rfl
    · simpa [SliceCriteria.ScaleRealizesSign, order.injective.ne hij.ne] using hsign.1
    · simpa [SliceCriteria.ScaleRealizesSign] using hsign.2.1
    · simpa [SliceCriteria.ScaleRealizesSign, order.injective.ne hjk.ne'] using hsign.2.2
  · refine hStrong d hd hN 2 (by decide) (by decide) (soriaScales φ χ) soriaScales_pos
      (fun J hJ => ?_) w hw hwloc hA
    have htriples : ∀ J : Finset (Fin 4), J.card = 3 →
      ∃ a b c : Fin 4, [a, b, c].Sublist [0, 2, 3, 1] ∧ J = {a, b, c} := by decide
    obtain ⟨a, b, c, habc, rfl⟩ := htriples J hJ
    refine ⟨fun i => decide (i ≠ b), ?_⟩
    simpa only [Finset.coe_insert, Finset.coe_singleton] using
      soriaScales_excludesTriple hφ hχ a b c habc

end Zygmund.WeightedFamilies.Applications
