module

public import Zygmund.Counting.SignedCounts.Intersection

open Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection
open scoped Classical

namespace Zygmund.HalfOpen.Counts

/-- An incomparable subset of label vectors has at
most one member over each footprint in the first coordinates. -/
public theorem width_le_card_projected {n T : ℕ}
    (V : Finset (Fin (n + 1) → Fin (T + 1))) :
    ambientWidth V ≤ (V.image (fun u (i : Fin n) => u i.castSucc)).card := by
  refine ambientWidth_le fun A hAV hA => ?_
  have hinj : Set.InjOn (fun u (i : Fin n) => u i.castSucc)
      (A : Set (Fin (n + 1) → Fin (T + 1))) := by
    intro u hu v hv huv
    by_contra hne
    have hcoord : ∀ i : Fin n, u i.castSucc = v i.castSucc := fun i => congrFun huv i
    rcases le_total (u (Fin.last n)) (v (Fin.last n)) with hlast | hlast
    · refine hA hu hv hne fun i => ?_
      exact Fin.lastCases hlast (fun j => le_of_eq (hcoord j)) i
    · refine hA hv hu (Ne.symm hne) fun i => ?_
      exact Fin.lastCases hlast (fun j => le_of_eq (hcoord j).symm) i
  calc A.card = (A.image (fun u (i : Fin n) => u i.castSucc)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (V.image (fun u (i : Fin n) => u i.castSucc)).card :=
        Finset.card_le_card (Finset.image_subset_image hAV)

end Zygmund.HalfOpen.Counts
