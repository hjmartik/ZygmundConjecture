module

public import Zygmund.DyadicFamilies.Containment
public import Zygmund.Slicing.Endpoint

/-! # Dyadic graph families with a singleton sign group -/

@[expose] public section

namespace Zygmund.DyadicFamilies.Slicing

open Zygmund.RectangleGeometry

private theorem signed_of_finset {m : ℕ} {d : Fin m → ℕ} {E : Set (Rectangle d)}
    {P : Finset (Fin m)} (h : _root_.Zygmund.DyadicFamilies.SignedWeaklyIncomparable E P) :
    Slicing.SignedWeaklyIncomparable (P : Set (Fin m)) E := by
  obtain ⟨hP, hQ, h⟩ := h
  obtain ⟨j, hj⟩ := hQ
  refine ⟨hP, ⟨j, Finset.mem_compl.mp hj⟩, ?_⟩
  rintro I hI J hJ ⟨h₁, h₂⟩
  exact h I hI J hJ ⟨fun i hi => factorSSubset_iff.2 (coe_ssubset_coe_iff.1 (h₁ i hi)),
    fun i hi => factorSSubset_iff.2 (coe_ssubset_coe_iff.1 (h₂ i hi))⟩

/-- The two singleton cases of the signed graph lemma used in the slicing theorem. -/
theorem signedGraph_for_slicing : Slicing.SignedGraph := by
  classical
  intro n hn d hd D Phi
  constructor
  · intro h
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hG := signed_of_finset (_root_.Zygmund.DyadicFamilies.signedGraph n d D Phi Finset.univ hd
      Finset.univ_nonempty (fun i _ a x y hxy => h i a hxy) (by simp))
    have he : ((Finset.univ.map Fin.castSuccEmb : Finset (Fin (n+1))) : Set _) =
        ({Fin.last n} : Set _)ᶜ := by
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.castSucc_ne_last]
    rwa [he] at hG
  · intro i hi hrest
    have hG := signed_of_finset (_root_.Zygmund.DyadicFamilies.signedGraph n d D Phi {i} hd
      (Finset.singleton_nonempty i) (by
        intro j hj a x y hxy
        obtain rfl := Finset.mem_singleton.mp hj
        exact hi a hxy) (fun j hj a x y hxy => hrest j (by simpa using hj) a hxy))
    simpa using hG

/-- The dyadic Zygmund endpoint for a graph with a singleton sign group. -/
theorem dyadicZygmundBySlicing : DyadicZygmundBySlicing :=
  dyadicZygmundBySlicing_of_signedGraph signedGraph_for_slicing

end Zygmund.DyadicFamilies.Slicing
