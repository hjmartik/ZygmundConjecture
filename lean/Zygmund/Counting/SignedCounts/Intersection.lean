module

public import Zygmund.DyadicFamilies.Containment
public import Zygmund.Counting.FiniteFamilies.Definitions
public import Zygmund.Counting.FiniteFamilies.Projections
public import Zygmund.Counting.LabelVectors

/-!
# Pairwise intersecting dyadic families, admissible labels and ambient width

The counting principle uses the following conventions for intersecting
dyadic rectangles:

* coordinatewise incomparability on `{0, …, T}^m` (identified with `ℕ^m`) and the
  ambient width `ambientWidth V = max { #A : A ⊆ V incomparable }`;
* finite pairwise intersecting subfamilies `H ⊆ E ⊆ 𝒟` of dyadic rectangles, nestedness of
  their coordinate cubes `ℋⁱ = {Iⁱ : I ∈ H}`, the product of smallest cubes lying in
  every member of `H`, and equivalence of pairwise intersection with both common-point
  conventions (`rectangleIco` and `rectangle`) via that smallest-cube product;
* admissible `T`-labellings `rᵢ : ℋⁱ → {0, …, T}` nondecreasing under inclusion, the
  pairwise-intersecting counts `N_E(T)` (`pairwiseDistinctCount`) and `W_E(T)`
  (`pairwiseWidthCount`), their identification with `LabelCounting.distinctCount` and
  `LabelCounting.widthCount` for dyadic families `E ⊆ 𝒟`, and the strict-containment
  implication monotonicity of the labels under containment transferring excluded patterns to label vectors.
-/

open Zygmund.RectangleGeometry Zygmund.DyadicFamilies
open scoped Classical

namespace Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection

variable {m : ℕ} {d : Fin m → ℕ}

@[expose] public section

/-! ## Coordinatewise order and ambient width -/

/-- A finite set `A ⊆ {0, …, T}^m` is incomparable (an antichain) when no distinct
`u, v ∈ A` satisfy `u ≤ v` coordinatewise. -/
def IsIncomparable {T : ℕ} (A : Finset (Fin m → Fin (T + 1))) : Prop :=
  IsAntichain (· ≤ ·) (A : Set (Fin m → Fin (T + 1)))

/-- The ambient width of `V ⊆ {0, …, T}^m`: the largest cardinality of an incomparable
subset `A ⊆ V`. -/
noncomputable def ambientWidth {T : ℕ} (V : Finset (Fin m → Fin (T + 1))) : ℕ :=
  sSup {n | ∃ A : Finset (Fin m → Fin (T + 1)), A ⊆ V ∧ IsIncomparable A ∧ A.card = n}

/-! ## Pairwise intersecting families and common-point conventions -/

/-- A finite family `H` of rectangles is pairwise intersecting when every pair of members
intersects in the half-open convention (`rectangleIco`). -/
def PairwiseIntersecting (H : Finset (Rectangle d)) : Prop :=
  ∀ I ∈ H, ∀ J ∈ H, RectanglesIntersect I J

/-- The finite set `ℋⁱ = {Iⁱ : I ∈ H}` of `i`-th coordinate cubes of `H`. -/
noncomputable def coordCubes (H : Finset (Rectangle d)) (i : Fin m) :
    Finset (BoxIntegral.Box (Fin (d i))) :=
  H.image (fun I => I i)

/-- The members of `H` share a common point in the half-open convention `[lower, upper)`. -/
def HasCommonPointIco (H : Finset (Rectangle d)) : Prop :=
  ∃ x : Point d, ∀ I ∈ H, x ∈ rectangleIco I

/-- The members of `H` share a common point in the `(lower, upper]` convention. -/
def HasCommonPoint (H : Finset (Rectangle d)) : Prop :=
  ∃ x : Point d, ∀ I ∈ H, x ∈ rectangle I

/-! ## Admissible `T`-labellings and label counts -/

/-- A `T`-labelling on a finite pairwise intersecting subfamily `H ⊆ E` (the counting principle for geometric maximal operators):
each coordinate map `r i` assigns a label in `{0, …, T}` to the cubes of `ℋⁱ`, nondecreasing
under half-open cube inclusion. -/
def AdmissiblePairwiseLabels (E : Set (Rectangle d)) (T : ℕ)
    (H : Finset (Rectangle d))
    (r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1)) : Prop :=
  (H : Set (Rectangle d)) ⊆ E ∧ PairwiseIntersecting H ∧
    ∀ i, ∀ Q ∈ coordCubes H i, ∀ Q' ∈ coordCubes H i,
      cubeIco Q ⊆ cubeIco Q' → r i Q ≤ r i Q'

/-- A coordinate-restricted `T`-labelling `rᵢ : ℋⁱ → {0, …, T}` defined directly on the
finite sets of coordinate cubes of `H`. -/
abbrev CoordLabelling (H : Finset (Rectangle d)) (T : ℕ) :=
  ∀ i, {Q // Q ∈ coordCubes H i} → Fin (T + 1)

/-- Monotonicity under inclusion for a coordinate-restricted `T`-labelling. -/
def IsMonotoneCoordLabelling {H : Finset (Rectangle d)} {T : ℕ}
    (r : CoordLabelling H T) : Prop :=
  ∀ i (Q Q' : {Q // Q ∈ coordCubes H i}), cubeIco Q.1 ⊆ cubeIco Q'.1 → r i Q ≤ r i Q'

/-- Extension of a coordinate-restricted `T`-labelling `rᵢ : ℋⁱ → {0, …, T}` to all boxes
by `0` outside `ℋⁱ`. -/
noncomputable def extendCoordLabelling {H : Finset (Rectangle d)} {T : ℕ}
    (r : CoordLabelling H T) :
    ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1) :=
  fun i Q => if h : Q ∈ coordCubes H i then r i ⟨Q, h⟩ else 0

/-- The distinct-label count `N_E(T)` over finite pairwise intersecting subfamilies `H ⊆ E`
and admissible `T`-labellings `r`. -/
noncomputable def pairwiseDistinctCount (E : Set (Rectangle d)) (T : ℕ) : ℕ :=
  sSup {n | ∃ H r, AdmissiblePairwiseLabels E T H r ∧
    (LabelCounting.labelImage r H).card = n}

/-- The width count `W_E(T)` over finite pairwise intersecting subfamilies `H ⊆ E`
and admissible `T`-labellings `r`. -/
noncomputable def pairwiseWidthCount (E : Set (Rectangle d)) (T : ℕ) : ℕ :=
  sSup {n | ∃ H r, AdmissiblePairwiseLabels E T H r ∧
    ambientWidth (LabelCounting.labelImage r H) = n}

end

/-! ## Coordinatewise incomparability and ambient width properties -/

/-- Incomparability in `{0, …, T}^m` agrees with coordinatewise incomparability in `ℕ^m`. -/
public theorem isIncomparable_iff_nat {T : ℕ} (A : Finset (Fin m → Fin (T + 1))) :
    IsIncomparable A ↔
      IsAntichain (· ≤ ·)
        (((fun (u : Fin m → Fin (T + 1)) (i : Fin m) => (u i : ℕ)) ''
          (A : Set (Fin m → Fin (T + 1)))) : Set (Fin m → ℕ)) := by
  constructor
  · intro h a ha b hb hne hab
    obtain ⟨u, hu, rfl⟩ := ha
    obtain ⟨v, hv, rfl⟩ := hb
    have huv : u ≠ v := fun heq => hne (by rw [heq])
    exact h hu hv huv fun i => Fin.le_def.2 (hab i)
  · intro h u hu v hv huv hle
    have hne : (fun i => (u i : ℕ)) ≠ (fun i => (v i : ℕ)) := fun heq =>
      huv (funext fun i => Fin.ext (congrFun heq i))
    exact h ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ hne fun i => Fin.le_def.1 (hle i)

/-- The ambient width `ambientWidth V` coincides with `Zygmund.IncomparableLabelVectors.width V`. -/
public theorem ambientWidth_eq_width {T : ℕ} (V : Finset (Fin m → Fin (T + 1))) :
    ambientWidth V = Zygmund.IncomparableLabelVectors.width V := by
  unfold ambientWidth Zygmund.IncomparableLabelVectors.width
  have hne : {n | ∃ A : Finset (Fin m → Fin (T + 1)), A ⊆ V ∧ IsIncomparable A ∧ A.card = n}.Nonempty :=
    ⟨0, ∅, Finset.empty_subset V, fun _ ha => by simp at ha, rfl⟩
  have hbdd : BddAbove {n | ∃ A : Finset (Fin m → Fin (T + 1)), A ⊆ V ∧ IsIncomparable A ∧ A.card = n} :=
    ⟨V.card, by rintro n ⟨A, hAV, -, rfl⟩; exact Finset.card_le_card hAV⟩
  apply le_antisymm
  · obtain ⟨A, hAV, hA, hcard⟩ := Nat.sSup_mem hne hbdd
    rw [← hcard]
    exact Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hAV, hA⟩)
  · refine Finset.sup_le fun A hA => ?_
    obtain ⟨hAV, hanti⟩ := Finset.mem_filter.1 hA
    exact le_csSup hbdd ⟨A, Finset.mem_powerset.1 hAV, hanti, rfl⟩

/-- The ambient width is attained by an incomparable subset of `V`. -/
public theorem exists_incomparable_card_eq_ambientWidth {T : ℕ}
    (V : Finset (Fin m → Fin (T + 1))) :
    ∃ A ⊆ V, IsIncomparable A ∧ A.card = ambientWidth V := by
  have hne : {n | ∃ A : Finset (Fin m → Fin (T + 1)), A ⊆ V ∧ IsIncomparable A ∧ A.card = n}.Nonempty :=
    ⟨0, ∅, Finset.empty_subset V, fun _ ha => by simp at ha, rfl⟩
  have hbdd : BddAbove {n | ∃ A : Finset (Fin m → Fin (T + 1)), A ⊆ V ∧ IsIncomparable A ∧ A.card = n} :=
    ⟨V.card, by rintro n ⟨A, hAV, -, rfl⟩; exact Finset.card_le_card hAV⟩
  exact Nat.sSup_mem hne hbdd

/-- Every incomparable subset of `V` has cardinality at most `ambientWidth V`. -/
public theorem card_le_ambientWidth {T : ℕ} {V A : Finset (Fin m → Fin (T + 1))}
    (hAV : A ⊆ V) (hA : IsIncomparable A) :
    A.card ≤ ambientWidth V := by
  have hbdd : BddAbove {n | ∃ B : Finset (Fin m → Fin (T + 1)), B ⊆ V ∧ IsIncomparable B ∧ B.card = n} :=
    ⟨V.card, by rintro n ⟨B, hBV, -, rfl⟩; exact Finset.card_le_card hBV⟩
  exact le_csSup hbdd ⟨A, hAV, hA, rfl⟩

/-- A uniform bound on all incomparable subsets of `V` bounds `ambientWidth V`. -/
public theorem ambientWidth_le {T n : ℕ} {V : Finset (Fin m → Fin (T + 1))}
    (h : ∀ A ⊆ V, IsIncomparable A → A.card ≤ n) :
    ambientWidth V ≤ n := by
  have hne : {k | ∃ A : Finset (Fin m → Fin (T + 1)), A ⊆ V ∧ IsIncomparable A ∧ A.card = k}.Nonempty :=
    ⟨0, ∅, Finset.empty_subset V, fun _ ha => by simp at ha, rfl⟩
  exact csSup_le hne (by rintro _ ⟨A, hAV, hA, rfl⟩; exact h A hAV hA)

/-- Ambient width is monotone with respect to set inclusion. -/
public theorem ambientWidth_mono {T : ℕ} {V W : Finset (Fin m → Fin (T + 1))}
    (hVW : V ⊆ W) :
    ambientWidth V ≤ ambientWidth W := by
  exact ambientWidth_le fun A hAV hA => card_le_ambientWidth (hAV.trans hVW) hA

/-- The ambient width of `V` is at most the cardinality of `V`. -/
public theorem ambientWidth_le_card {T : ℕ} (V : Finset (Fin m → Fin (T + 1))) :
    ambientWidth V ≤ V.card := by
  rw [ambientWidth_eq_width]
  exact Zygmund.IncomparableLabelVectors.width_le_card V

/-! ## Pairwise intersection, nested cubes and common-point conventions -/

/-- Pairwise intersection in the half-open convention agrees with pairwise intersection
in the `(lower, upper]` convention. -/
public theorem pairwiseIntersecting_iff_rectangle (H : Finset (Rectangle d)) :
    PairwiseIntersecting H ↔
      ∀ I ∈ H, ∀ J ∈ H, (rectangle I ∩ rectangle J).Nonempty := by
  exact forall₂_congr fun I _ => forall₂_congr fun J _ => (halfOpenBoxRelations m d I J).1

/-- For a finite pairwise intersecting subfamily of a dyadic product grid, the coordinate
cubes `ℋⁱ` in each coordinate `i` are totally ordered by inclusion. -/
public theorem coordCubes_total_of_pairwiseIntersecting {D : ∀ i, CubeGrid (d i)}
    {H : Finset (Rectangle d)} (hH : (H : Set (Rectangle d)) ⊆ gridRectangles D)
    (hpi : PairwiseIntersecting H) (i : Fin m) :
    ∀ Q ∈ coordCubes H i, ∀ Q' ∈ coordCubes H i,
      cubeIco Q ⊆ cubeIco Q' ∨ cubeIco Q' ⊆ cubeIco Q := by
  intro Q hQ Q' hQ'
  obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 hQ
  obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hQ'
  obtain ⟨k, hk⟩ := hH (Finset.mem_coe.2 hI) i
  obtain ⟨l, hl⟩ := hH (Finset.mem_coe.2 hJ) i
  have hinter : (cubeIco (I i) ∩ cubeIco (J i)).Nonempty :=
    (rectanglesIntersect_iff.1 (hpi I hI J hJ)) i
  rcases le_or_le_of_inter hk hl hinter with h | h
  · exact Or.inl (cubeIco_subset_iff.2 h)
  · exact Or.inr (cubeIco_subset_iff.2 h)

/-- For a nonempty finite pairwise intersecting subfamily of a dyadic product grid, the
product of the smallest cubes in each `ℋⁱ` lies in every member of `H`, under both
boundary conventions. -/
public theorem exists_smallest_cube_product {D : ∀ i, CubeGrid (d i)}
    {H : Finset (Rectangle d)} (hH : (H : Set (Rectangle d)) ⊆ gridRectangles D)
    (hpi : PairwiseIntersecting H) (hne : H.Nonempty) :
    ∃ Q : Rectangle d, (∀ i, Q i ∈ coordCubes H i) ∧
      ∀ I ∈ H, (∀ i, cubeIco (Q i) ⊆ cubeIco (I i)) ∧
        rectangleIco Q ⊆ rectangleIco I ∧ rectangle Q ⊆ rectangle I := by
  have hmin : ∀ i : Fin m, ∃ Q ∈ coordCubes H i, ∀ R ∈ coordCubes H i, Q ≤ R := by
    intro i
    have htot : ∀ Q ∈ coordCubes H i, ∀ R ∈ coordCubes H i, Q ≤ R ∨ R ≤ Q := by
      intro Q hQ R hR
      rcases coordCubes_total_of_pairwiseIntersecting hH hpi i Q hQ R hR with h | h
      · exact Or.inl (cubeIco_subset_iff.1 h)
      · exact Or.inr (cubeIco_subset_iff.1 h)
    have hS : ∀ S : Finset (BoxIntegral.Box (Fin (d i))),
        S.Nonempty → (∀ Q ∈ S, ∀ R ∈ S, Q ≤ R ∨ R ≤ Q) → ∃ Q ∈ S, ∀ R ∈ S, Q ≤ R := by
      intro S
      induction S using Finset.induction_on with
      | empty => rintro ⟨x, hx⟩; simp at hx
      | insert a s _ ih =>
        intro _ hcmp
        rcases s.eq_empty_or_nonempty with rfl | hs
        · exact ⟨a, Finset.mem_singleton_self a,
            fun R hR => le_of_eq (Finset.mem_singleton.1 hR).symm⟩
        · obtain ⟨q, hqs, hqmin⟩ := ih hs fun Q hQ R hR =>
            hcmp Q (Finset.mem_insert_of_mem hQ) R (Finset.mem_insert_of_mem hR)
          rcases hcmp a (Finset.mem_insert_self a s) q (Finset.mem_insert_of_mem hqs) with h | h
          · refine ⟨a, Finset.mem_insert_self a s, fun R hR => ?_⟩
            rcases Finset.mem_insert.1 hR with rfl | hRs
            · exact le_rfl
            · exact h.trans (hqmin R hRs)
          · refine ⟨q, Finset.mem_insert_of_mem hqs, fun R hR => ?_⟩
            rcases Finset.mem_insert.1 hR with rfl | hRs
            · exact h
            · exact hqmin R hRs
    exact hS (coordCubes H i) (hne.image _) htot
  choose Q hQmem hQle using hmin
  refine ⟨Q, hQmem, fun I hI => ?_⟩
  have hle : ∀ i, Q i ≤ I i := fun i => hQle i (I i) (Finset.mem_image_of_mem _ hI)
  refine ⟨fun i => cubeIco_subset_iff.2 (hle i), ?_, rectangle_mono hle⟩
  intro x hx i j
  have hb := BoxIntegral.Box.le_iff_bounds.1 (hle i)
  exact ⟨(hb.1 j).trans (hx i j).1, (hx i j).2.trans_le (hb.2 j)⟩

/-- For a finite pairwise intersecting subfamily of a dyadic product grid, the product of
smallest coordinate cubes yields a common point lying in every member of `H` under both
boundary conventions (`rectangleIco` and `rectangle`). -/
public theorem exists_commonPoint_of_pairwiseIntersecting {D : ∀ i, CubeGrid (d i)}
    {H : Finset (Rectangle d)} (hH : (H : Set (Rectangle d)) ⊆ gridRectangles D)
    (hpi : PairwiseIntersecting H) :
    ∃ x : Point d, ∀ I ∈ H, x ∈ rectangleIco I ∧ x ∈ rectangle I := by
  rcases H.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun _ h => by simp at h⟩
  · obtain ⟨Q, -, hQsub⟩ := exists_smallest_cube_product hH hpi hne
    let g : (Σ i, Fin (d i)) → ℝ := fun p => ((Q p.1).lower p.2 + (Q p.1).upper p.2) / 2
    let x : Point d := fun q => g ((finSigmaFinEquiv (n := d)).symm q)
    have hxij : ∀ i j, x (finSigmaFinEquiv (n := d) ⟨i, j⟩) =
        ((Q i).lower j + (Q i).upper j) / 2 := by
      intro i j
      dsimp only [x]
      rw [Equiv.symm_apply_apply]
    have hxIco : x ∈ rectangleIco Q := by
      intro i j
      rw [hxij i j]
      have hlt : (Q i).lower j < (Q i).upper j := (Q i).lower_lt_upper j
      have hlo : (Q i).lower j < ((Q i).lower j + (Q i).upper j) / 2 :=
        (lt_div_iff₀ (zero_lt_two : (0 : ℝ) < 2)).2 (by rw [mul_two]; exact add_lt_add_right hlt _)
      have hhi : ((Q i).lower j + (Q i).upper j) / 2 < (Q i).upper j :=
        (div_lt_iff₀ (zero_lt_two : (0 : ℝ) < 2)).2 (by rw [mul_two]; exact add_lt_add_left hlt _)
      exact ⟨le_of_lt hlo, hhi⟩
    have hxRect : x ∈ rectangle Q := by
      intro i j
      rw [hxij i j]
      have hlt : (Q i).lower j < (Q i).upper j := (Q i).lower_lt_upper j
      have hlo : (Q i).lower j < ((Q i).lower j + (Q i).upper j) / 2 :=
        (lt_div_iff₀ (zero_lt_two : (0 : ℝ) < 2)).2 (by rw [mul_two]; exact add_lt_add_right hlt _)
      have hhi : ((Q i).lower j + (Q i).upper j) / 2 < (Q i).upper j :=
        (div_lt_iff₀ (zero_lt_two : (0 : ℝ) < 2)).2 (by rw [mul_two]; exact add_lt_add_left hlt _)
      exact ⟨hlo, le_of_lt hhi⟩
    exact ⟨x, fun I hI => ⟨(hQsub I hI).2.1 hxIco, (hQsub I hI).2.2 hxRect⟩⟩

/-- For a finite subfamily of a dyadic product grid, pairwise intersection is equivalent
to sharing a common point in the half-open convention `[lower, upper)`. -/
public theorem pairwiseIntersecting_iff_hasCommonPointIco {D : ∀ i, CubeGrid (d i)}
    {H : Finset (Rectangle d)} (hH : (H : Set (Rectangle d)) ⊆ gridRectangles D) :
    PairwiseIntersecting H ↔ HasCommonPointIco H := by
  constructor
  · intro hpi
    obtain ⟨x, hx⟩ := exists_commonPoint_of_pairwiseIntersecting hH hpi
    exact ⟨x, fun I hI => (hx I hI).1⟩
  · rintro ⟨x, hx⟩ I hI J hJ
    exact ⟨x, hx I hI, hx J hJ⟩

/-- For a finite subfamily of a dyadic product grid, the two common-point conventions
(`rectangleIco` and `rectangle`) are equivalent. -/
public theorem hasCommonPointIco_iff_hasCommonPoint {D : ∀ i, CubeGrid (d i)}
    {H : Finset (Rectangle d)} (hH : (H : Set (Rectangle d)) ⊆ gridRectangles D) :
    HasCommonPointIco H ↔ HasCommonPoint H := by
  constructor
  · intro h
    have hpi : PairwiseIntersecting H :=
      (pairwiseIntersecting_iff_hasCommonPointIco hH).2 h
    obtain ⟨x, hx⟩ := exists_commonPoint_of_pairwiseIntersecting hH hpi
    exact ⟨x, fun I hI => (hx I hI).2⟩
  · rintro ⟨x, hx⟩
    have hpi : PairwiseIntersecting H :=
      (pairwiseIntersecting_iff_rectangle H).2 fun I hI J hJ => ⟨x, hx I hI, hx J hJ⟩
    obtain ⟨y, hy⟩ := exists_commonPoint_of_pairwiseIntersecting hH hpi
    exact ⟨y, fun I hI => (hy I hI).1⟩

/-- For a finite subfamily of a dyadic product grid, pairwise intersection is equivalent
to sharing a common point in the `(lower, upper]` convention. -/
public theorem pairwiseIntersecting_iff_hasCommonPoint {D : ∀ i, CubeGrid (d i)}
    {H : Finset (Rectangle d)} (hH : (H : Set (Rectangle d)) ⊆ gridRectangles D) :
    PairwiseIntersecting H ↔ HasCommonPoint H := by
  exact (pairwiseIntersecting_iff_hasCommonPointIco hH).trans
    (hasCommonPointIco_iff_hasCommonPoint hH)

/-! ## Admissible `T`-labellings and count identifications -/

/-- The empty family is admissible for every labelling. -/
public theorem admissiblePairwiseLabels_empty {E : Set (Rectangle d)} {T : ℕ}
    (r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1)) :
    AdmissiblePairwiseLabels E T ∅ r := by
  exact ⟨by simp, fun _ h => by simp at h, fun _ _ h => by simp [coordCubes] at h⟩

/-- Any subfamily of an admissible pairwise intersecting family is admissible with the
same labels. -/
public theorem admissiblePairwiseLabels_mono {E : Set (Rectangle d)} {T : ℕ}
    {H G : Finset (Rectangle d)} {r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1)}
    (h : AdmissiblePairwiseLabels E T H r) (hG : G ⊆ H) :
    AdmissiblePairwiseLabels E T G r := by
  obtain ⟨hHE, hpi, hmono⟩ := h
  refine ⟨(Finset.coe_subset.2 hG).trans hHE,
    fun I hI J hJ => hpi I (hG hI) J (hG hJ),
    fun i Q hQ Q' hQ' hsub => hmono i Q (Finset.image_subset_image hG hQ)
      Q' (Finset.image_subset_image hG hQ') hsub⟩

/-- Every monotone coordinate-restricted `T`-labelling `rᵢ : ℋⁱ → {0, …, T}` extends to an
admissible pairwise labelling agreeing with `r` on every cube `Iⁱ` (`I ∈ H`). -/
public theorem admissiblePairwiseLabels_extendCoordLabelling {E : Set (Rectangle d)}
    {T : ℕ} {H : Finset (Rectangle d)} (hHE : (H : Set (Rectangle d)) ⊆ E)
    (hpi : PairwiseIntersecting H) {r : CoordLabelling H T}
    (hr : IsMonotoneCoordLabelling r) :
    AdmissiblePairwiseLabels E T H (extendCoordLabelling r) ∧
      ∀ I ∈ H, ∀ (i : Fin m) (hmem : I i ∈ coordCubes H i),
        extendCoordLabelling r i (I i) = r i ⟨I i, hmem⟩ := by
  refine ⟨⟨hHE, hpi, fun i Q hQ Q' hQ' hsub => ?_⟩, fun I _ i hmem => ?_⟩
  · simp only [extendCoordLabelling, dite_eq_left hQ, dite_eq_left hQ']
    exact hr i ⟨Q, hQ⟩ ⟨Q', hQ'⟩ hsub
  · simp only [extendCoordLabelling, dite_eq_left hmem]

/-- For a family `E` of dyadic rectangles, admissible `T`-labellings on pairwise
intersecting subfamilies agree with the common-point admissible label convention
`LabelCounting.AdmissibleLabels`. -/
public theorem admissiblePairwiseLabels_iff_admissibleLabels {D : ∀ i, CubeGrid (d i)}
    {E : Set (Rectangle d)} (hE : E ⊆ gridRectangles D)
    (T : ℕ) (H : Finset (Rectangle d))
    (r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1)) :
    AdmissiblePairwiseLabels E T H r ↔ LabelCounting.AdmissibleLabels E T H r := by
  unfold AdmissiblePairwiseLabels LabelCounting.AdmissibleLabels
  refine and_congr_right fun hHE =>
    and_congr (pairwiseIntersecting_iff_hasCommonPoint (hHE.trans hE)) ?_
  constructor
  · intro hmono i I hI J hJ hsub
    refine hmono i (I i) (Finset.mem_image_of_mem _ hI) (J i) (Finset.mem_image_of_mem _ hJ) ?_
    exact cubeIco_subset_iff.2 (BoxIntegral.Box.coe_subset_coe.1 hsub)
  · intro hmono i Q hQ Q' hQ' hsub
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 hQ
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hQ'
    exact hmono i I hI J hJ (BoxIntegral.Box.coe_subset_coe.2 (cubeIco_subset_iff.1 hsub))

/-- For a family `E` of dyadic rectangles, the pairwise-intersecting distinct-label count
`N_E(T)` agrees with `LabelCounting.distinctCount E T`. -/
public theorem pairwiseDistinctCount_eq_distinctCount {D : ∀ i, CubeGrid (d i)}
    {E : Set (Rectangle d)} (hE : E ⊆ gridRectangles D) (T : ℕ) :
    pairwiseDistinctCount E T = LabelCounting.distinctCount E T := by
  unfold pairwiseDistinctCount
  have hne : {n | ∃ H r, AdmissiblePairwiseLabels E T H r ∧
      (LabelCounting.labelImage r H).card = n}.Nonempty :=
    ⟨0, ∅, fun _ _ => 0, admissiblePairwiseLabels_empty _, by simp [LabelCounting.labelImage]⟩
  have hbdd : BddAbove {n | ∃ H r, AdmissiblePairwiseLabels E T H r ∧
      (LabelCounting.labelImage r H).card = n} :=
    ⟨(T + 1) ^ m, by rintro n ⟨H, r, -, rfl⟩; exact LabelCounting.card_labelImage_le r H⟩
  apply le_antisymm
  · obtain ⟨H, r, hadm, hcard⟩ := Nat.sSup_mem hne hbdd
    rw [← hcard]
    exact LabelCounting.card_labelImage_le_distinctCount
      ((admissiblePairwiseLabels_iff_admissibleLabels hE T H r).1 hadm)
  · obtain ⟨H, r, hadm, hcard⟩ := LabelCounting.exists_card_eq_distinctCount (E := E) (T := T)
    rw [← hcard]
    exact le_csSup hbdd ⟨H, r, (admissiblePairwiseLabels_iff_admissibleLabels hE T H r).2 hadm, rfl⟩

/-- For a family `E` of dyadic rectangles, the pairwise-intersecting width count
`W_E(T)` agrees with `LabelCounting.widthCount E T`. -/
public theorem pairwiseWidthCount_eq_widthCount {D : ∀ i, CubeGrid (d i)}
    {E : Set (Rectangle d)} (hE : E ⊆ gridRectangles D) (T : ℕ) :
    pairwiseWidthCount E T = LabelCounting.widthCount E T := by
  unfold pairwiseWidthCount
  have hne : {n | ∃ H r, AdmissiblePairwiseLabels E T H r ∧
      ambientWidth (LabelCounting.labelImage r H) = n}.Nonempty :=
    ⟨_, ∅, fun _ _ => 0, admissiblePairwiseLabels_empty _, rfl⟩
  have hbdd : BddAbove {n | ∃ H r, AdmissiblePairwiseLabels E T H r ∧
      ambientWidth (LabelCounting.labelImage r H) = n} :=
    ⟨(T + 1) ^ m, by
      rintro n ⟨H, r, -, rfl⟩
      exact (ambientWidth_le_card _).trans (LabelCounting.card_labelImage_le r H)⟩
  apply le_antisymm
  · obtain ⟨H, r, hadm, hw⟩ := Nat.sSup_mem hne hbdd
    rw [← hw, ambientWidth_eq_width]
    exact LabelCounting.width_labelImage_le_widthCount
      ((admissiblePairwiseLabels_iff_admissibleLabels hE T H r).1 hadm)
  · obtain ⟨H, r, hadm, hw⟩ := LabelCounting.exists_width_eq_widthCount (E := E) (T := T)
    rw [← hw, ← ambientWidth_eq_width]
    exact le_csSup hbdd ⟨H, r, (admissiblePairwiseLabels_iff_admissibleLabels hE T H r).2 hadm, rfl⟩

/-- `N_E(T)` is attained by an admissible pairwise intersecting family and `T`-labelling. -/
public theorem exists_card_eq_pairwiseDistinctCount (E : Set (Rectangle d)) (T : ℕ) :
    ∃ H r, AdmissiblePairwiseLabels E T H r ∧
      (LabelCounting.labelImage r H).card = pairwiseDistinctCount E T := by
  have hne : {n | ∃ H r, AdmissiblePairwiseLabels E T H r ∧
      (LabelCounting.labelImage r H).card = n}.Nonempty :=
    ⟨0, ∅, fun _ _ => 0, admissiblePairwiseLabels_empty _, by simp [LabelCounting.labelImage]⟩
  have hbdd : BddAbove {n | ∃ H r, AdmissiblePairwiseLabels E T H r ∧
      (LabelCounting.labelImage r H).card = n} :=
    ⟨(T + 1) ^ m, by rintro n ⟨H, r, -, rfl⟩; exact LabelCounting.card_labelImage_le r H⟩
  exact Nat.sSup_mem hne hbdd

/-- `W_E(T)` is attained by an admissible pairwise intersecting family and `T`-labelling. -/
public theorem exists_ambientWidth_eq_pairwiseWidthCount (E : Set (Rectangle d)) (T : ℕ) :
    ∃ H r, AdmissiblePairwiseLabels E T H r ∧
      ambientWidth (LabelCounting.labelImage r H) = pairwiseWidthCount E T := by
  have hne : {n | ∃ H r, AdmissiblePairwiseLabels E T H r ∧
      ambientWidth (LabelCounting.labelImage r H) = n}.Nonempty :=
    ⟨_, ∅, fun _ _ => 0, admissiblePairwiseLabels_empty _, rfl⟩
  have hbdd : BddAbove {n | ∃ H r, AdmissiblePairwiseLabels E T H r ∧
      ambientWidth (LabelCounting.labelImage r H) = n} :=
    ⟨(T + 1) ^ m, by
      rintro n ⟨H, r, -, rfl⟩
      exact (ambientWidth_le_card _).trans (LabelCounting.card_labelImage_le r H)⟩
  exact Nat.sSup_mem hne hbdd

/-- Every admissible pairwise labelling has at most `N_E(T)` distinct label vectors. -/
public theorem card_labelImage_le_pairwiseDistinctCount {E : Set (Rectangle d)} {T : ℕ}
    {H : Finset (Rectangle d)} {r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1)}
    (h : AdmissiblePairwiseLabels E T H r) :
    (LabelCounting.labelImage r H).card ≤ pairwiseDistinctCount E T := by
  have hbdd : BddAbove {n | ∃ G s, AdmissiblePairwiseLabels E T G s ∧
      (LabelCounting.labelImage s G).card = n} :=
    ⟨(T + 1) ^ m, by rintro n ⟨G, s, -, rfl⟩; exact LabelCounting.card_labelImage_le s G⟩
  exact le_csSup hbdd ⟨H, r, h, rfl⟩

/-- Every admissible pairwise labelling has ambient label width at most `W_E(T)`. -/
public theorem ambientWidth_labelImage_le_pairwiseWidthCount {E : Set (Rectangle d)}
    {T : ℕ} {H : Finset (Rectangle d)}
    {r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1)}
    (h : AdmissiblePairwiseLabels E T H r) :
    ambientWidth (LabelCounting.labelImage r H) ≤ pairwiseWidthCount E T := by
  have hbdd : BddAbove {n | ∃ G s, AdmissiblePairwiseLabels E T G s ∧
      ambientWidth (LabelCounting.labelImage s G) = n} :=
    ⟨(T + 1) ^ m, by
      rintro n ⟨G, s, -, rfl⟩
      exact (ambientWidth_le_card _).trans (LabelCounting.card_labelImage_le s G)⟩
  exact le_csSup hbdd ⟨H, r, h, rfl⟩

/-- A uniform upper bound over admissible pairwise labellings bounds `N_E(T)`. -/
public theorem pairwiseDistinctCount_le {E : Set (Rectangle d)} {T n : ℕ}
    (h : ∀ H r, AdmissiblePairwiseLabels E T H r → (LabelCounting.labelImage r H).card ≤ n) :
    pairwiseDistinctCount E T ≤ n := by
  have hne : {k | ∃ H r, AdmissiblePairwiseLabels E T H r ∧
      (LabelCounting.labelImage r H).card = k}.Nonempty :=
    ⟨0, ∅, fun _ _ => 0, admissiblePairwiseLabels_empty _, by simp [LabelCounting.labelImage]⟩
  exact csSup_le hne (by rintro _ ⟨H, r, hadm, rfl⟩; exact h H r hadm)

/-- A uniform upper bound on ambient width over admissible pairwise labellings bounds `W_E(T)`. -/
public theorem pairwiseWidthCount_le {E : Set (Rectangle d)} {T n : ℕ}
    (h : ∀ H r, AdmissiblePairwiseLabels E T H r →
      ambientWidth (LabelCounting.labelImage r H) ≤ n) :
    pairwiseWidthCount E T ≤ n := by
  have hne : {k | ∃ H r, AdmissiblePairwiseLabels E T H r ∧
      ambientWidth (LabelCounting.labelImage r H) = k}.Nonempty :=
    ⟨_, ∅, fun _ _ => 0, admissiblePairwiseLabels_empty _, rfl⟩
  exact csSup_le hne (by rintro _ ⟨H, r, hadm, rfl⟩; exact h H r hadm)

/-- The distinct-label count `N_E(T)` is monotone with respect to family inclusion. -/
public theorem pairwiseDistinctCount_mono {E F : Set (Rectangle d)} (hEF : E ⊆ F) (T : ℕ) :
    pairwiseDistinctCount E T ≤ pairwiseDistinctCount F T := by
  exact pairwiseDistinctCount_le fun H r hadm =>
    card_labelImage_le_pairwiseDistinctCount ⟨hadm.1.trans hEF, hadm.2.1, hadm.2.2⟩

/-- The width count `W_E(T)` is monotone with respect to family inclusion. -/
public theorem pairwiseWidthCount_mono {E F : Set (Rectangle d)} (hEF : E ⊆ F) (T : ℕ) :
    pairwiseWidthCount E T ≤ pairwiseWidthCount F T := by
  exact pairwiseWidthCount_le fun H r hadm =>
    ambientWidth_labelImage_le_pairwiseWidthCount ⟨hadm.1.trans hEF, hadm.2.1, hadm.2.2⟩

/-! ## Strict containment and pattern transfer (monotonicity of the labels under containment) -/

/-- **Strict containment from strict label inequality** (monotonicity of the labels under containment):
for an admissible pairwise labelling on a dyadic grid family, `rᵢ(Iⁱ) < rᵢ(Jⁱ)` forces
`Iⁱ ⊊ Jⁱ`. -/
public theorem factorSSubset_of_pairwiseLabel_lt {D : ∀ i, CubeGrid (d i)}
    {E : Set (Rectangle d)} (hE : E ⊆ gridRectangles D) {T : ℕ}
    {H : Finset (Rectangle d)} {r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1)}
    (h : AdmissiblePairwiseLabels E T H r) {I J : Rectangle d} (hI : I ∈ H) (hJ : J ∈ H)
    {i : Fin m} (hlt : r i (I i) < r i (J i)) :
    FactorSSubset I J i := by
  exact ((halfOpenBoxRelations m d I J).2 i).2
    (LabelCounting.ssubset_of_label_lt hE
      ((admissiblePairwiseLabels_iff_admissibleLabels hE T H r).1 h) hI hJ hlt)

/-- Any strict sign pattern excluded by `E` on a coordinate subset `A` is excluded by the
label image of every admissible pairwise labelling. -/
public theorem excludesSigns_labelImage_of_pairwise {D : ∀ i, CubeGrid (d i)}
    {E : Set (Rectangle d)} (hE : E ⊆ gridRectangles D) {T : ℕ}
    {H : Finset (Rectangle d)} {r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1)}
    (h : AdmissiblePairwiseLabels E T H r) {A : Finset (Fin m)} {σ : Fin m → SignType}
    (hσ : ∀ i ∈ A, σ i ≠ 0) (hex : ExcludesPattern E A σ) :
    LabelCounting.ExcludesSigns
      (LabelCounting.labelImage r H : Set (Fin m → Fin (T + 1)))
      A (fun i => decide (σ i = 1)) := by
  intro u hu v hv huv
  obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
  obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
  refine hex I (h.1 hI) J (h.1 hJ) (h.2.1 I hI J hJ) fun i hi => ?_
  have hs := huv i hi
  rcases hσi : σ i with _ | _ | _
  · exact absurd hσi (hσ i hi)
  · have hlt : r i (J i) < r i (I i) := by
      simpa [LabelCounting.StrictSign, hσi, LabelCounting.labelVector] using hs
    exact factorSign_eq_neg_one_iff.2
      (factorSSubset_iff.1 (factorSSubset_of_pairwiseLabel_lt hE h hJ hI hlt))
  · have hlt : r i (I i) < r i (J i) := by
      simpa [LabelCounting.StrictSign, hσi, LabelCounting.labelVector] using hs
    exact factorSign_eq_one_iff.2
      (factorSSubset_iff.1 (factorSSubset_of_pairwiseLabel_lt hE h hI hJ hlt))

/-- If `E` shatters no `k + 1` coordinates, then the label image of every admissible
pairwise labelling excludes a sign pattern on every `(k + 1)`-subset of coordinates. -/
public theorem excludesOnSubsets_labelImage_of_pairwise {D : ∀ i, CubeGrid (d i)}
    {E : Set (Rectangle d)} (hE : E ⊆ gridRectangles D) {T : ℕ}
    {H : Finset (Rectangle d)} {r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1)}
    (h : AdmissiblePairwiseLabels E T H r) {k : ℕ}
    (hk : _root_.Zygmund.DyadicFamilies.ExcludesOnSubsets E k) :
    LabelCounting.ExcludesOnSubsets k
      (LabelCounting.labelImage r H : Set (Fin m → Fin (T + 1))) := by
  intro S hS
  obtain ⟨σ, hσ, hex⟩ := hk S hS
  exact ⟨_, excludesSigns_labelImage_of_pairwise hE h hσ hex⟩

end Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection
