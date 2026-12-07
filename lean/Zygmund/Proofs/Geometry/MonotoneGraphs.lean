module

public import Zygmund.Proofs.Geometry.DyadicGrids
import Zygmund.DependentSides.MonotoneChains.Signs
import Zygmund.Continuous.GridTransport
import Zygmund.Continuous.Monomial
import Mathlib.Tactic

/-! # The pattern excluded by a monotone graph -/

open Zygmund.Specification BoxIntegral
open scoped Classical

namespace Zygmund.Proofs

private theorem excludesGraph {n : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α → β) (hf : StrictMono f) (A : Set (Fin n)) (φ : (Fin n → α) → β)
    (hp : ∀ i ∈ A, CoordinateMonotone φ i) (hn : ∀ i ∉ A, CoordinateAntitone φ i) :
    TuplesExclude (Set.range fun a => Fin.snoc (fun i => f (a i)) (φ a))
      (positiveGraphCoordinates A) (positiveGraphCoordinates A)ᶜ := by
  classical
  let P := A.toFinset
  have signs : Zygmund.DyadicFamilies.HalfOpen.Chains.Signs.IsAllowableSignPartition φ P Pᶜ := by
    refine ⟨⟨disjoint_compl_right, sup_compl_eq_top⟩, ?_, ?_⟩
    · intro i hi a x y h
      apply hp i (Set.mem_toFinset.mp hi)
      · intro j hj
        simp [hj]
      · simpa using h
    · intro i hi a x y h
      apply hn i (fun ha => (Finset.mem_compl.mp hi) (Set.mem_toFinset.mpr ha))
      · intro j hj
        simp [hj]
      · simpa using h
  have height := Zygmund.DyadicFamilies.HalfOpen.Chains.Signs.signedMonotoneOn_of_allowable signs Set.univ
  rintro ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, inc, dec⟩
  have dep : φ a ≤ φ b := by
    apply height a trivial b trivial
    · intro i hi
      have h := inc i.castSucc ⟨i, Set.mem_toFinset.mp hi, rfl⟩
      simpa only [Fin.snoc_castSucc, hf.le_iff_le] using h.le
    · intro i hi
      have hm : i.castSucc ∉ positiveGraphCoordinates A := by
        rintro ⟨j, hj, eq⟩
        exact (Finset.mem_compl.mp hi) (Set.mem_toFinset.mpr (Fin.castSucc_injective _ eq ▸ hj))
      have h := dec i.castSucc hm
      simpa only [Fin.snoc_castSucc, hf.le_iff_le] using h.le
  have hlast : Fin.last n ∉ positiveGraphCoordinates A := by
    rintro ⟨j, _, hj⟩
    exact Fin.castSucc_ne_last _ hj
  exact dep.not_gt (by simpa only [Fin.snoc_last] using dec (Fin.last n) hlast)

public theorem monotoneGraphExcludesPattern : MonotoneGraphExcludesPattern := by
  intro n _ A
  refine ⟨excludesGraph (Int.cast : ℤ → ℝ) (fun _ _ h => Int.cast_lt.mpr h) A,
    excludesGraph (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) (fun _ _ h => h) A, ?_⟩
  rintro d hd D Φ hp hn ⟨I, ⟨_, ⟨a,rfl⟩, hI⟩, J, ⟨_, ⟨b,rfl⟩, hJ⟩, inter, pos, neg⟩
  apply excludesGraph id strictMono_id A Φ hp hn
  have ji : RectanglesIntersect J I := by
    obtain ⟨x, hx, hx'⟩ := inter
    exact ⟨x, hx', hx⟩
  exact ⟨_, ⟨a,rfl⟩, _, ⟨b,rfl⟩,
    fun i hi => (intersectionsDetermineScaleSigns _ d hd D I J _ _ hI hJ inter i).1 (pos i hi),
    fun i hi => (intersectionsDetermineScaleSigns _ d hd D J I _ _ hJ hI ji i).1 (neg i hi)⟩


end Zygmund.Proofs
