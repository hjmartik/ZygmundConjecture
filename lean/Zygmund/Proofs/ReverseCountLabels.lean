module

public import Zygmund.Statements.MainStatements
import Mathlib.Data.Finset.Sort

/-! # Compression of coordinate labels in the counting principle for geometric maximal operators -/

open BoxIntegral
open scoped Classical

namespace Zygmund.Statements
open _root_.Zygmund.Specification
open _root_.Zygmund.Specification.LabelCounts

noncomputable section

variable {m : ℕ} {d : Fin m → ℕ}

/-- Compress the labels used in each coordinate to consecutive ranks starting
at zero. The order on the used labels and the number of vectors are preserved. -/
public theorem compressDyadicLabels (E : Set (Rectangle d)) (T : ℕ)
    (H : Finset (Rectangle d)) (r : ∀ i, Box (Fin (d i)) → Fin (T + 1))
    (hH : H.Nonempty) (hr : AdmissiblePairwiseLabels E T H r) :
    ∃ r' : ∀ i, Box (Fin (d i)) → Fin (T + 1),
      AdmissiblePairwiseLabels E T H r' ∧
      (∀ i, ∃ n : Fin (T + 1), (coordCubes H i).image (r' i) = Finset.Iic n) ∧
      (∀ i, ∀ Q ∈ coordCubes H i, ∀ P ∈ coordCubes H i,
        r' i Q ≤ r' i P ↔ r i Q ≤ r i P) ∧
      (labelImage r' H).card = (labelImage r H).card := by
  let A (i : Fin m) := (coordCubes H i).image (r i)
  have hpos (i : Fin m) : 0 < (A i).card := by
    obtain ⟨I, hI⟩ := hH
    exact Finset.card_pos.mpr ⟨r i (I i), Finset.mem_image_of_mem _
      (Finset.mem_image_of_mem _ hI)⟩
  have hcard (i : Fin m) : (A i).card ≤ T + 1 := by
    simpa using (A i).card_le_univ
  let e (i : Fin m) := (A i).orderIsoOfFin rfl
  let r' (i : Fin m) (Q : Box (Fin (d i))) : Fin (T + 1) :=
    if h : r i Q ∈ A i then Fin.castLE (hcard i) ((e i).symm ⟨r i Q, h⟩)
    else 0
  have hmem (i : Fin m) (Q : Box (Fin (d i))) (hQ : Q ∈ coordCubes H i) :
      r i Q ∈ A i := Finset.mem_image_of_mem _ hQ
  have horder (i : Fin m) (Q : Box (Fin (d i))) (hQ : Q ∈ coordCubes H i)
      (P : Box (Fin (d i))) (hP : P ∈ coordCubes H i) :
      r' i Q ≤ r' i P ↔ r i Q ≤ r i P := by
    simp only [r', dite_eq_left (hmem i Q hQ), dite_eq_left (hmem i P hP)]
    change (e i).symm ⟨r i Q, hmem i Q hQ⟩ ≤ (e i).symm ⟨r i P, hmem i P hP⟩ ↔ _
    exact (e i).symm.le_iff_le
  refine ⟨r', ⟨hr.1, hr.2.1, ?_⟩, ?_, horder, ?_⟩
  · intro i Q hQ P hP hQP
    exact (horder i Q hQ P hP).2 (hr.2.2 i Q hQ P hP hQP)
  · intro i
    let n : Fin (T + 1) := ⟨(A i).card - 1, by have := hpos i; have := hcard i; omega⟩
    refine ⟨n, Finset.ext fun a => ?_⟩
    rw [Finset.mem_image, Finset.mem_Iic]
    constructor
    · rintro ⟨Q, hQ, rfl⟩
      have hlt := ((e i).symm ⟨r i Q, hmem i Q hQ⟩).isLt
      simp only [r', dite_eq_left (hmem i Q hQ), n, Fin.le_iff_val_le_val, Fin.val_castLE]
      omega
    · intro ha
      let b : Fin (A i).card := ⟨a.val, by
        have h := Fin.le_iff_val_le_val.mp ha
        change a.val ≤ (A i).card - 1 at h
        have := hpos i
        omega⟩
      obtain ⟨Q, hQ, heq⟩ := Finset.mem_image.mp (e i b).property
      refine ⟨Q, hQ, ?_⟩
      have hs : (⟨r i Q, hmem i Q hQ⟩ : A i) = e i b := Subtype.ext heq
      simp only [r', dite_eq_left (hmem i Q hQ), hs, OrderIso.symm_apply_apply]
      rfl
  · have hcoord (I : Rectangle d) (hI : I ∈ H) (i : Fin m) :
        I i ∈ coordCubes H i := Finset.mem_image_of_mem _ hI
    have hvec (I : Rectangle d) (hI : I ∈ H) (J : Rectangle d) (hJ : J ∈ H) :
        labelVector r' I = labelVector r' J ↔ labelVector r I = labelVector r J := by
      simp only [funext_iff]
      apply forall_congr'
      intro i
      change r' i (I i) = r' i (J i) ↔ r i (I i) = r i (J i)
      rw [le_antisymm_iff, le_antisymm_iff,
        horder i (I i) (hcoord I hI i) (J i) (hcoord J hJ i),
        horder i (J i) (hcoord J hJ i) (I i) (hcoord I hI i)]
    have hpre (a : Fin m → Fin (T + 1)) (ha : a ∈ labelImage r' H) :
        ∃ I ∈ H, labelVector r' I = a := Finset.mem_image.mp ha
    choose I hI heq using hpre
    refine Finset.card_bij (fun a ha => labelVector r (I a ha)) ?_ ?_ ?_
    · intro a ha
      exact Finset.mem_image_of_mem _ (hI a ha)
    · intro a ha b hb hab
      rw [← heq a ha, ← heq b hb]
      exact (hvec _ (hI a ha) _ (hI b hb)).2 hab
    · intro b hb
      obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hb
      refine ⟨labelVector r' J, Finset.mem_image_of_mem _ hJ, ?_⟩
      exact (hvec _ (hI _ _) J hJ).1 (heq _ _)

end

end Zygmund.Statements
