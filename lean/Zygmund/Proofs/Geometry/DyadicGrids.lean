module

import Zygmund.Proofs.GridConversions
public import Zygmund.Specification.DyadicContainment
public import Zygmund.Specification.PrescribedCover
import Zygmund.DyadicFamilies.EstimateImplications
import Zygmund.Continuous.Slicing.SliceCriteria
import Zygmund.Continuous.WeightedTransfer
import Mathlib.Tactic

/-! # Dyadic covers and preservation of excluded patterns -/

open Zygmund.Specification BoxIntegral
open scoped Classical

namespace Zygmund.Proofs

public theorem exclusionReverses : ExclusionReverses := by
  intro m d E P N
  have flip (A B : Set (Fin m)) (h : FamilyRealizes E A B) : FamilyRealizes E B A := by
    obtain ⟨I, hI, J, hJ, ⟨x, hx, hx'⟩, hp, hn⟩ := h
    exact ⟨J, hJ, I, hI, ⟨x, hx', hx⟩, hn, hp⟩
  exact ⟨fun h h' => h (flip N P h'), fun h h' => h (flip P N h')⟩

public theorem containmentClassRelations : ContainmentClassRelations := by
  intro m d hm _
  let i : Fin m := ⟨0, hm⟩
  constructor
  · intro E hE I hI J hJ h
    have eq := hE I hI J hJ (fun x hx j =>
      (h j).subset (show (fun k => x (finSigmaFinEquiv (n := d) ⟨j,k⟩)) ∈ cubeIco (I j) from hx j))
    exact (h i).ne (congrArg (fun R : Rectangle d => cubeIco (R i)) eq)
  · intro I J h
    constructor
    · rintro P ⟨⟨p, hp⟩, ⟨n, hn⟩⟩ ⟨K, hK, L, hL, _, pos, neg⟩
      have k : K = I ∨ K = J := by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hK
      have l : L = I ∨ L = J := by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hL
      rcases k with k | k <;> rcases l with l | l <;> subst K <;> subst L
      · exact (pos p hp).false
      · exact (h n).asymm (neg n hn)
      · exact (h p).asymm (pos p hp)
      · exact (pos p hp).false
    · exact fun hw => hw I (by simp) J (by simp) h

public theorem intersectionsDetermineScaleSigns : IntersectionsDetermineScaleSigns := by
  intro m d hd D I J a b ha hb hIJ i
  let G : Zygmund.DyadicFamilies.HalfOpenGrid (d i) := (D i).toProofGrid
  have nonempty : (cubeIco (I i) ∩ cubeIco (J i)).Nonempty := by
    obtain ⟨x, hxi, hxj⟩ := hIJ
    exact ⟨_, hxi i, hxj i⟩
  constructor
  · intro h
    apply Zygmund.DyadicFamilies.exponent_lt_of_lt (D := G.toCubeGrid) (hd i) (ha i) (hb i)
    refine lt_of_le_of_ne (Zygmund.DyadicFamilies.cubeIco_subset_iff.1 h.subset) ?_
    intro he
    exact h.ne (congrArg cubeIco he)
  · intro h
    have hn : ¬ cubeIco (J i) ⊆ cubeIco (I i) := fun hji =>
      h.not_ge (Zygmund.DyadicFamilies.exponent_le_of_le (D := G.toCubeGrid) (hd i)
        (hb i) (ha i) (Zygmund.DyadicFamilies.cubeIco_subset_iff.1 hji))
    rcases (D i).nested _ _ _ _ (ha i) (hb i) with dis | sub | rev
    · exact (Set.not_nonempty_empty (Set.disjoint_iff_inter_eq_empty.mp dis ▸ nonempty)).elim
    · exact Set.ssubset_iff_subset_ne.mpr ⟨sub, fun he => hn (he ▸ Set.Subset.rfl)⟩
    · exact (hn rev).elim

public theorem roundedScaleBounds : RoundedScaleBounds := fun _ hs =>
  ⟨Zygmund.Endpoint.four_mul_le_zpow_rounding hs, Zygmund.Endpoint.zpow_rounding_lt_eight_mul hs⟩

public theorem prescribedDyadicCover : PrescribedDyadicCover := by
  intro d _
  let grid (t : Fin d → Fin 3) := Zygmund.WeightedFamilies.Continuous.roundedHalfOpenGrid t
  refine ⟨fun t => ⟨(grid t).cubes, (grid t).side_length, (grid t).pairwise_disjoint,
    (grid t).covers, (grid t).nested⟩, fun _ => rfl, ?_⟩
  intro Q s _ h
  exact (Zygmund.Endpoint.prescribedCover d).2 Q s h

public theorem roundedFamilyExcludesPatterns : RoundedFamilyExcludesPatterns := by
  rintro m _ d hd D S hS P N _ hex ⟨I, ⟨_, ⟨a, ha, rfl⟩, hI⟩, J,
    ⟨_, ⟨b, hb, rfl⟩, hJ⟩, hint, pos, neg⟩
  apply hex
  have hji : RectanglesIntersect J I := by
    obtain ⟨x, hx, hx'⟩ := hint
    exact ⟨x, hx', hx⟩
  refine ⟨a, ha, b, hb, fun i hi => ?_, fun i hi => ?_⟩
  · exact Zygmund.DyadicFamilies.HalfOpen.Continuous.SliceCriteria.lt_of_rounding_lt
      (hS a ha i) (hS b hb i) ((intersectionsDetermineScaleSigns m d hd D I J _ _ hI hJ hint i).1 (pos i hi))
  · exact Zygmund.DyadicFamilies.HalfOpen.Continuous.SliceCriteria.lt_of_rounding_lt
      (hS b hb i) (hS a ha i) ((intersectionsDetermineScaleSigns m d hd D J I _ _ hJ hI hji i).1 (neg i hi))

end Zygmund.Proofs
