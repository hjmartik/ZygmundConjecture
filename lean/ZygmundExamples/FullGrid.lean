module

public import Zygmund.Definitions.LabelCounts
public import Zygmund.Counting.SignedCounts.Intersection
import Zygmund.Proofs.GridConversions
import Zygmund.Counting.SignedCounts.FullGrid
import Zygmund.DyadicFamilies.EstimateImplications

/-! # Label counts on the full dyadic product grid -/

namespace Zygmund.Examples.FullGrid

open Zygmund.RectangleGeometry Zygmund.DyadicFamilies
  Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection
  Zygmund.DyadicFamilies.HalfOpen.Counts
  Zygmund.DyadicFamilies.HalfOpen.Counts.FullGrid
open scoped Classical

variable {m : ℕ} {d : Fin m → ℕ}

/-- Taking all products of `T + 1` nested cubes in each coordinate and labelling each
chain `0, …, T` in increasing order produces an admissible pairwise intersecting family
in `𝒟` whose label image is the full box `{0, …, T}^m`. -/
public theorem exists_fullBox_witness (D : ∀ i, CubeGrid (d i)) (hd : ∀ i, 0 < d i)
    (T : ℕ) :
    ∃ H r, AdmissiblePairwiseLabels (gridRectangles D) T H r ∧
      LabelCounting.labelImage r H = Finset.univ := by
  choose Q hQ using fun i : Fin m => exists_nested_cube_chain (hd i) (D i) T
  let rect : (Fin m → Fin (T + 1)) → Rectangle d := fun v i => Q i (v i)
  let H : Finset (Rectangle d) := Finset.univ.image rect
  let r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1) :=
    fun i B => if h : ∃ a : Fin (T + 1), Q i a = B then h.choose else 0
  have hQinj : ∀ i, Function.Injective (Q i) := by
    intro i a b hab
    exact le_antisymm
      (((hQ i).2.1 a b).2 (subset_of_eq (congrArg cubeIco hab)))
      (((hQ i).2.1 b a).2 (subset_of_eq (congrArg cubeIco hab.symm)))
  have hrQ : ∀ i (a : Fin (T + 1)), r i (Q i a) = a := by
    intro i a
    have hex : ∃ b : Fin (T + 1), Q i b = Q i a := ⟨a, rfl⟩
    simp only [r, dite_eq_left hex]
    exact hQinj i hex.choose_spec
  have hadm : AdmissiblePairwiseLabels (gridRectangles D) T H r := by
    refine ⟨?_, ?_, ?_⟩
    · intro I hI i
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hI)
      exact ⟨((v i).val : ℤ), (hQ i).1 (v i)⟩
    · intro I hI J hJ
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hI
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hJ
      exact rectanglesIntersect_iff.2 fun i => (hQ i).2.2 (u i) (v i)
    · intro i B hB B' hB' hsub
      obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 hB
      obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hB'
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hI
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hJ
      dsimp only [rect] at hsub ⊢
      rw [hrQ i (u i), hrQ i (v i)]
      exact ((hQ i).2.1 (u i) (v i)).2 hsub
  refine ⟨H, r, hadm, ?_⟩
  ext v
  simp only [Finset.mem_univ, iff_true, LabelCounting.labelImage, Finset.mem_image]
  refine ⟨rect v, Finset.mem_image_of_mem rect (Finset.mem_univ v), ?_⟩
  funext i
  exact hrQ i (v i)

/-- Every subset `V ⊆ {0, …, T}^m` occurs as the label image of an admissible pairwise
intersecting subfamily of the full dyadic grid `𝒟`. -/
public theorem exists_subset_labelImage_witness (D : ∀ i, CubeGrid (d i))
    (hd : ∀ i, 0 < d i) (T : ℕ) (V : Finset (Fin m → Fin (T + 1))) :
    ∃ H r, AdmissiblePairwiseLabels (gridRectangles D) T H r ∧
      LabelCounting.labelImage r H = V := by
  obtain ⟨H, r, hadm, himg⟩ := exists_fullBox_witness D hd T
  refine ⟨H.filter fun I => LabelCounting.labelVector r I ∈ V, r,
    admissiblePairwiseLabels_mono hadm (Finset.filter_subset _ _), ?_⟩
  ext v
  simp only [LabelCounting.labelImage, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨I, ⟨-, hIV⟩, rfl⟩
    exact hIV
  · intro hv
    have hv' : v ∈ LabelCounting.labelImage r H := by rw [himg]; exact Finset.mem_univ v
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 hv'
    exact ⟨I, ⟨hI, hv⟩, rfl⟩

/-- Lower witness for `W_𝒟(T)`: there is an admissible pairwise intersecting subfamily
of `𝒟` whose label image contains an incomparable subset `A` with
`(T + 1)^m ≤ (mT + 1) #A`. -/
public theorem exists_fullGrid_width_lower_witness (D : ∀ i, CubeGrid (d i))
    (hd : ∀ i, 0 < d i) (T : ℕ) :
    ∃ H r, AdmissiblePairwiseLabels (gridRectangles D) T H r ∧
      ∃ A ⊆ LabelCounting.labelImage r H,
        IsIncomparable A ∧ (T + 1) ^ m ≤ (m * T + 1) * A.card := by
  obtain ⟨H, r, hadm, himg⟩ := exists_fullBox_witness D hd T
  obtain ⟨A, hAV, hAinc, hAcard⟩ :=
    exists_incomparable_card_eq_ambientWidth (LabelCounting.labelImage r H)
  refine ⟨H, r, hadm, A, hAV, hAinc, ?_⟩
  calc (T + 1) ^ m = (Finset.univ : Finset (Fin m → Fin (T + 1))).card := by simp
    _ = (LabelCounting.labelImage r H).card := by rw [himg]
    _ ≤ (m * T + 1) * Zygmund.IncomparableLabelVectors.width (LabelCounting.labelImage r H) :=
        Zygmund.IncomparableLabelVectors.card_le_mul_width _
    _ = (m * T + 1) * A.card := by rw [← ambientWidth_eq_width, hAcard]

/-! ## Full-grid counts -/

/-- Exact distinct-label count on the full dyadic grid: `N_𝒟(T) = (T + 1)^m`. -/
public theorem pairwiseDistinctCount_gridRectangles (D : ∀ i, CubeGrid (d i))
    (hd : ∀ i, 0 < d i) (T : ℕ) :
    pairwiseDistinctCount (gridRectangles D) T = (T + 1) ^ m := by
  apply le_antisymm (pairwiseDistinctCount_le_pow (gridRectangles D) T)
  obtain ⟨H, r, hadm, himg⟩ := exists_fullBox_witness D hd T
  calc (T + 1) ^ m = (Finset.univ : Finset (Fin m → Fin (T + 1))).card := by simp
    _ = (LabelCounting.labelImage r H).card := by rw [himg]
    _ ≤ pairwiseDistinctCount (gridRectangles D) T :=
        card_labelImage_le_pairwiseDistinctCount hadm

/-- Integer form of the lower bound on `W_𝒟(T)`: `(T + 1)^m ≤ (mT + 1) W_𝒟(T)`. -/
public theorem pow_le_mul_pairwiseWidthCount_gridRectangles (D : ∀ i, CubeGrid (d i))
    (hd : ∀ i, 0 < d i) (T : ℕ) :
    (T + 1) ^ m ≤ (m * T + 1) * pairwiseWidthCount (gridRectangles D) T := by
  rw [← pairwiseDistinctCount_gridRectangles D hd T]
  exact pairwiseDistinctCount_le_mul_pairwiseWidthCount (gridRectangles D) T

/-- **The full dyadic grid**: for every integer `T ≥ 0`,
`N_𝒟(T) = (T + 1)^m` and `(T + 1)^m / (mT + 1) ≤ W_𝒟(T) ≤ (T + 1)^{m - 1}`. -/
public theorem fullGrid_counts (D : ∀ i, CubeGrid (d i)) (hd : ∀ i, 0 < d i) (T : ℕ) :
    pairwiseDistinctCount (gridRectangles D) T = (T + 1) ^ m ∧
      (((T : ℝ) + 1) ^ m) / ((m : ℝ) * T + 1) ≤
        (pairwiseWidthCount (gridRectangles D) T : ℝ) ∧
      pairwiseWidthCount (gridRectangles D) T ≤ (T + 1) ^ (m - 1) := by
  refine ⟨pairwiseDistinctCount_gridRectangles D hd T, ?_,
    pairwiseWidthCount_le_pow_pred (gridRectangles D) T⟩
  have hpos : (0 : ℝ) < (m : ℝ) * T + 1 := by positivity
  rw [div_le_iff₀ hpos]
  have hnat : (T + 1) ^ m ≤ pairwiseWidthCount (gridRectangles D) T * (m * T + 1) := by
    rw [Nat.mul_comm]
    exact pow_le_mul_pairwiseWidthCount_gridRectangles D hd T
  have hreal : (((T + 1) ^ m : ℕ) : ℝ) ≤
      ((pairwiseWidthCount (gridRectangles D) T * (m * T + 1) : ℕ) : ℝ) := Nat.cast_le.2 hnat
  push_cast at hreal
  exact hreal

/-- Comparability `W_𝒟(T) ~_m (T + 1)^{m - 1}` for `m ≥ 1`:
`(T + 1)^{m - 1} / m ≤ W_𝒟(T) ≤ (T + 1)^{m - 1}`. -/
public theorem pairwiseWidthCount_gridRectangles_comparable (hm : 1 ≤ m)
    (D : ∀ i, CubeGrid (d i)) (hd : ∀ i, 0 < d i) (T : ℕ) :
    (((T : ℝ) + 1) ^ (m - 1)) / (m : ℝ) ≤
        (pairwiseWidthCount (gridRectangles D) T : ℝ) ∧
      pairwiseWidthCount (gridRectangles D) T ≤ (T + 1) ^ (m - 1) := by
  refine ⟨?_, pairwiseWidthCount_le_pow_pred (gridRectangles D) T⟩
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
  rw [div_le_iff₀ hmpos]
  have hmul : (T + 1) ^ (m - 1) * (T + 1) ≤
      (pairwiseWidthCount (gridRectangles D) T * m) * (T + 1) := by
    have hpow : (T + 1) ^ (m - 1) * (T + 1) = (T + 1) ^ m := by
      rw [← Nat.pow_succ]
      exact congrArg ((T + 1) ^ ·) (by omega)
    have hmt : m * T + 1 ≤ m * (T + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    calc (T + 1) ^ (m - 1) * (T + 1)
        = (T + 1) ^ m := hpow
      _ ≤ (m * T + 1) * pairwiseWidthCount (gridRectangles D) T :=
          pow_le_mul_pairwiseWidthCount_gridRectangles D hd T
      _ ≤ (m * (T + 1)) * pairwiseWidthCount (gridRectangles D) T :=
          Nat.mul_le_mul_right _ hmt
      _ = (pairwiseWidthCount (gridRectangles D) T * m) * (T + 1) := by
          rw [Nat.mul_right_comm, Nat.mul_comm m (pairwiseWidthCount (gridRectangles D) T)]
  have hnat : (T + 1) ^ (m - 1) ≤ pairwiseWidthCount (gridRectangles D) T * m :=
    Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos T)
  have hreal : (((T + 1) ^ (m - 1) : ℕ) : ℝ) ≤
      ((pairwiseWidthCount (gridRectangles D) T * m : ℕ) : ℝ) := Nat.cast_le.2 hnat
  push_cast at hreal
  exact hreal

end Zygmund.Examples.FullGrid

namespace Zygmund.Examples
open Zygmund.Specification Zygmund.Specification.LabelCounts

/-- In a full dyadic grid every subset of the label box can be realized.
The explicit cardinals bound its width from both sides. -/
public theorem fullGridLabelCounts :
  ∀ {m : ℕ} {d : Fin m → ℕ}, 2 ≤ m → (∀ i, 0 < d i) →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (T : ℕ),
      let E := halfOpenGridRectangles D
      (∀ V : Finset (Fin m → Fin (T + 1)),
        ∃ H r, AdmissiblePairwiseLabels E T H r ∧ labelImage r H = V) ∧
      pairwiseDistinctCount E T = (T + 1) ^ m ∧
      ((T + 1 : ℝ) ^ m) / (m * T + 1) ≤ (pairwiseWidthCount E T : ℝ) ∧
      pairwiseWidthCount E T ≤ (T + 1) ^ (m - 1) := by
  intro m d _ hd D T
  let G := fun i => (D i).toProofGrid.toCubeGrid
  exact ⟨FullGrid.exists_subset_labelImage_witness G hd T, FullGrid.fullGrid_counts G hd T⟩

end Zygmund.Examples
