module

public import Zygmund.Specification.LacunaryCounting
import Zygmund.Lacunary.MarkedCells.MarkedLocal
import Mathlib.Tactic

/-! # Lacunary crossings and interval-cell counts -/

open Zygmund.Specification
open Zygmund.Lacunary.MarkedCells
open scoped Classical

namespace Zygmund.Proofs

public theorem lacunaryDistanceCases : LacunaryDistanceCases := by
  intro t δ hδ
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro ⟨h, h'⟩ <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

public theorem lacunaryDistanceCrossings : LacunaryDistanceCrossings := by
  intro M k hk c hc y u d hd hsign hr
  apply orderedDyadicCrossings_le k _ d hd hk hr
  rcases hsign with pos | neg
  · left
    intro i j hij he
    rw [abs_of_pos (pos i), abs_of_pos (pos j)]
    dsimp only
    rw [he]
    linarith [hc i j hij he]
  · right
    intro i j hij he
    rw [abs_of_neg (neg i), abs_of_neg (neg j)]
    dsimp only
    rw [he]
    linarith [hc i j hij he]

public theorem lacunaryLocalCellCount : LacunaryLocalCellCount := by
  classical
  refine ⟨228, ?_⟩
  intro T q U l _ v lab positions hinj hanti Y y hy ha hs hall
  have bound := markedLocalWidth U Y lab hinj hanti ha hs q y hy
  have eq : (U.filter fun a => 2 ^ q ≤ (interiorMarks Y a).card ∧
      (interiorMarks Y a).card < 2 ^ (q + 1) ∧ y ∈ interiorMarks Y a) = U := by
    apply Finset.filter_eq_self.mpr
    intro a h
    obtain ⟨hm, lo, hi⟩ := hall a h
    exact ⟨lo, hi, Finset.mem_filter.mpr ⟨hy, hm⟩⟩
  rwa [eq] at bound

/-- Extend the labels by the largest label already seen to the left.
The level sets of this monotone extension form the required cells. -/
public theorem monotoneLabelsToIntervalCells : MonotoneLabelsToIntervalCells := by
  classical
  intro T V label hlabel
  let f (x : ℝ) := (V.filter (· ≤ x)).sup label
  have mono : Monotone f := by
    intro x y hxy
    apply Finset.sup_mono
    intro a ha
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2.trans hxy⟩
  have agree (x : ℝ) (hx : x ∈ V) : f x = label x := by
    apply le_antisymm
    · exact Finset.sup_le fun a ha => hlabel (Finset.mem_filter.mp ha).1 hx (Finset.mem_filter.mp ha).2
    · exact Finset.le_sup (f := label) (Finset.mem_filter.mpr ⟨hx, le_rfl⟩)
  refine ⟨fun j => {x | f x = j}, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j
    exact ⟨fun x hx y hy z hz => le_antisymm ((mono hz.2).trans_eq hy) (hx ▸ mono hz.1)⟩
  · exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨f x, rfl⟩
  · intro j k h
    exact Set.disjoint_left.mpr fun _ hj hk => h (hj.symm.trans hk)
  · intro j k hjk a ha b hb
    change f a = j at ha
    change f b = k at hb
    by_contra! h
    exact hjk.not_ge (show k ≤ j by simpa only [← ha, ← hb] using mono h.le)
  · intro x hx y hy j k hj hk
    change f x = j at hj
    change f y = k at hk
    rw [← hj, ← hk, agree x hx, agree y hy]

end Zygmund.Proofs
