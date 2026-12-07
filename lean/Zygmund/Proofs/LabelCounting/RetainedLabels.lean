module

public import Zygmund.Specification.DensityFibres
import Zygmund.Counting.SignedCounts.Intersection
import Zygmund.Continuous.Comparison
import Mathlib.Tactic

/-! # Counting the retained labels -/

namespace Zygmund.Proofs.LabelCounting
open _root_.Zygmund.Specification
open Density _root_.Zygmund.Specification.LabelCounts
open MeasureTheory
open scoped Classical ENNReal

/-- A retained piece has all labels within budget and fewer than `n` comparable competitors. -/
@[expose] public noncomputable def retainedLabelPiece {m : ℕ} {d : Fin m → ℕ}
    (w : Point d → ℝ) (F : Set (Point d)) (G H : Finset (Rectangle d))
    (I : Rectangle d) (n T : ℕ) : Set (Point d) :=
  {x ∈ F ∩ rectangleIco I | ∀ i, rectangleLabel w F G i (I i) x ≤ T} \
    manyComparableLabels w F G H I n

private theorem label_mono {m : ℕ} {d : Fin m → ℕ} (w : Point d → ℝ)
    (F : Set (Point d)) (G : Finset (Rectangle d)) (i : Fin m) (x : Point d)
    {P Q : BoxIntegral.Box (Fin (d i))} (hPQ : cubeIco P ⊆ cubeIco Q) :
    rectangleLabel w F G i P x ≤ rectangleLabel w F G i Q x := by
  unfold rectangleLabel stoppingOverlap
  apply Finset.card_le_card
  intro S hS
  obtain ⟨hstop, hsub, hx⟩ := Finset.mem_filter.mp hS
  exact Finset.mem_filter.mpr ⟨hstop, Set.ssubset_of_ssubset_of_subset hsub hPQ, hx⟩

private theorem retained_mem {m : ℕ} {d : Fin m → ℕ} (w : Point d → ℝ)
    (F : Set (Point d)) (G H : Finset (Rectangle d)) (I : Rectangle d) (n T : ℕ) (x : Point d) :
    x ∈ retainedLabelPiece w F G H I n T ↔
      x ∈ F ∩ rectangleIco I ∧ (∀ i, rectangleLabel w F G i (I i) x ≤ T) ∧
      (H.filter fun J => x ∈ rectangleIco J ∧
        rectangleLabelVector w F G I x ≤ rectangleLabelVector w F G J x).card < n := by
  constructor
  · rintro ⟨⟨hx, hT⟩, hn⟩
    exact ⟨hx, hT, lt_of_not_ge fun h => hn ⟨hx, h⟩⟩
  · rintro ⟨hx, hT, hn⟩
    exact ⟨⟨hx, hT⟩, fun h => (not_le_of_gt hn) h.2⟩

/-- The two exceptional sets remove at most three quarters of the original mass. -/
public theorem retainedLabelPieceBound :
  ∀ {m : ℕ} {d : Fin m → ℕ} (G H : Finset (Rectangle d)) (w : Point d → ℝ)
    (F : Set (Point d)) (I : Rectangle d) (n T : ℕ),
    let μ := weightedMeasure w
    let mass := μ (F ∩ rectangleIco I)
    IsWeight w → Measurable w → MeasurableSet F →
    μ {x ∈ F ∩ rectangleIco I | ∃ i, T < rectangleLabel w F G i (I i) x} ≤ (1 / 2 : ℝ≥0∞) * mass →
    μ (manyComparableLabels w F G H I n) ≤ (1 / 4 : ℝ≥0∞) * mass →
    (1 / 4 : ℝ≥0∞) * mass ≤ μ (retainedLabelPiece w F G H I n T) := by
  intro m d G H w F I n T μ B hw _ _ hbudget hcompare
  let U := {x ∈ F ∩ rectangleIco I | ∃ i, T < rectangleLabel w F G i (I i) x}
  let V := manyComparableLabels w F G H I n
  let Y := retainedLabelPiece w F G H I n T
  have hcover : F ∩ rectangleIco I ⊆ Y ∪ (U ∪ V) := by
    intro x hx
    by_cases hv : x ∈ V
    · exact Or.inr (Or.inr hv)
    by_cases hu : x ∈ U
    · exact Or.inr (Or.inl hu)
    exact Or.inl ⟨⟨hx, fun i => le_of_not_gt (fun hi => hu ⟨hx, i, hi⟩)⟩, hv⟩
  have hfin : B ≠ ⊤ := by
    exact measure_ne_top_of_subset
      (show F ∩ rectangleIco I ⊆ rectangleIco I from Set.inter_subset_right) (by
      change Zygmund.Weighted.weightedMeasure w
        (Zygmund.RectangleGeometry.rectangleIco I) ≠ ⊤
      rw [Zygmund.DyadicFamilies.Continuous.weightedMeasure_rectangleIco]
      exact Zygmund.DyadicFamilies.Continuous.weightedMeasure_rectangle_ne_top hw.1 I)
  have h : B ≤ μ Y + ((1 / 2 : ℝ≥0∞) + 1 / 4) * B := by
    rw [add_mul]
    exact (measure_mono hcover).trans ((measure_union_le _ _).trans
      (add_le_add le_rfl ((measure_union_le _ _).trans (add_le_add hbudget hcompare))))
  have he : B = ((1 / 2 : ℝ≥0∞) + 1 / 4) * B + (1 / 4 : ℝ≥0∞) * B := by
    rw [← add_mul, show (1 / 2 + 1 / 4 + 1 / 4 : ℝ≥0∞) = 1 by
      rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_ofNat (n := 4),
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
        ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      norm_num, one_mul]
  have hadd : ((1 / 2 : ℝ≥0∞) + 1 / 4) * B + (1 / 4 : ℝ≥0∞) * B ≤
      ((1 / 2 : ℝ≥0∞) + 1 / 4) * B + μ Y := by
    calc
      _ = B := he.symm
      _ ≤ _ := h.trans_eq (add_comm _ _)
  have hf : ((1 / 2 : ℝ≥0∞) + 1 / 4) * B ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨by simp, by simp⟩) hfin
  exact (ENNReal.add_le_add_iff_left hf).mp hadd

/-- Truncating the labels at the budget leaves every label on the retained
rectangles unchanged. Antichain width and multiplicity give the two bounds. -/
public theorem retainedPointwiseCounts :
  ∀ {m : ℕ} {d : Fin m → ℕ} (E : Set (Rectangle d)) (T : ℕ)
    (G H : Finset (Rectangle d)) (w : Point d → ℝ) (F : Set (Point d)) (x : Point d),
    H ⊆ G → (G : Set (Rectangle d)) ⊆ E →
    (∀ R ∈ H, x ∈ rectangleIco R) →
    (∀ R ∈ H, ∀ i, rectangleLabel w F G i (R i) x ≤ T) →
    (∀ I ∈ H, ∀ J ∈ H, ∀ i, cubeIco (I i) ⊆ cubeIco (J i) →
      rectangleLabel w F G i (I i) x ≤ rectangleLabel w F G i (J i) x) →
    ((∀ I ∈ H, ∀ J ∈ H, I ≠ J →
      ¬ rectangleLabelVector w F G I x ≤ rectangleLabelVector w F G J x) →
        H.card ≤ LabelCounts.pairwiseWidthCount E T) ∧
    (∀ n : ℕ, (∀ v : Fin m → ℕ,
      (H.filter fun R => rectangleLabelVector w F G R x = v).card ≤ n) →
      H.card ≤ n * LabelCounts.pairwiseDistinctCount E T) := by
  intro m d E T G H w F x hHG hGE hx hT hm
  let r (i : Fin m) (P : BoxIntegral.Box (Fin (d i))) : Fin (T + 1) :=
    ⟨min T (rectangleLabel w F G i P x), Nat.lt_succ_of_le (min_le_left _ _)⟩
  let l (I : Rectangle d) := rectangleLabelVector w F G I x
  have hr (I) (hI : I ∈ H) (i : Fin m) :
      (r i (I i)).val = l I i := min_eq_right (hT I hI i)
  have hadm : AdmissiblePairwiseLabels E T H r := by
    refine ⟨fun I hI => hGE (hHG hI), fun I hI J hJ => ⟨x, hx I hI, hx J hJ⟩, ?_⟩
    intro i Q hQ P hP hQP
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hQ
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hP
    exact Fin.le_def.mpr (min_le_min_left T (hm I hI J hJ i hQP))
  have hle {I J : Rectangle d} (hI : I ∈ H) (hJ : J ∈ H)
      (hl : labelVector r I ≤ labelVector r J) : l I ≤ l J := by
    intro i
    rw [← hr I hI i, ← hr J hJ i]
    exact Fin.le_def.mp (hl i)
  constructor
  · intro hi
    have hcard : (labelImage r H).card = H.card :=
      Finset.card_image_of_injOn fun I hI J hJ hIJ => by
        by_contra hn
        exact hi I hI J hJ hn (hle hI hJ hIJ.le)
    have ha : IsAntichain (· ≤ ·) (labelImage r H : Set (Fin m → Fin (T + 1))) := by
      intro u hu v hv hne huv
      obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hv
      exact hi I hI J hJ (fun h => hne (congrArg (labelVector r) h)) (hle hI hJ huv)
    rw [← hcard]
    apply (show (labelImage r H).card ≤ ambientWidth (labelImage r H) from ?_).trans
      (Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection.ambientWidth_labelImage_le_pairwiseWidthCount hadm)
    apply le_csSup
    · refine ⟨(labelImage r H).card, ?_⟩
      rintro k ⟨A, hA, _, rfl⟩
      exact Finset.card_le_card hA
    · exact ⟨_, Finset.Subset.rfl, ha, rfl⟩
  · intro n hn
    have hcard : H.card ≤ n * (labelImage r H).card := by
      apply Finset.card_le_mul_card_image
      intro v hv
      obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hv
      refine (Finset.card_le_card
        (t := H.filter fun J => l J = l I) ?_).trans (hn (l I))
      intro J hJ
      obtain ⟨hJH, heq⟩ := Finset.mem_filter.mp hJ
      exact Finset.mem_filter.mpr ⟨hJH, le_antisymm (hle hJH hI heq.le) (hle hI hJH heq.ge)⟩
    exact hcard.trans (Nat.mul_le_mul_left n
      (Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection.card_labelImage_le_pairwiseDistinctCount hadm))

/-- Every other retained rectangle is a competitor at threshold one, so the
retained labels form an antichain and identify the rectangles. -/
public theorem retainedWidthCount :
  ∀ {m : ℕ} {d : Fin m → ℕ} (D : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d)),
    E ⊆ halfOpenGridRectangles D → ∀ (G K : Finset (Rectangle d)), (G : Set _) ⊆ E → K ⊆ G →
    ∀ (w : Point d → ℝ) (F : Set (Point d)) (T : ℕ) (x : Point d),
      let H := K.filter fun I => x ∈ retainedLabelPiece w F G (K.erase I) I 1 T
      let r := fun I => rectangleLabelVector w F G I x
      (H : Set (Rectangle d)).Pairwise (fun I J => ¬ r I ≤ r J) ∧ Set.InjOn r (H : Set _) ∧
        H.card = (H.image r).card ∧ H.card ≤ LabelCounts.pairwiseWidthCount E T := by
  intro m d D E _ G K hG hKG w F T x H r
  have hH {I : Rectangle d} (hI : I ∈ H) :=
    (retained_mem w F G (K.erase I) I 1 T x).mp (Finset.mem_filter.mp hI).2
  have hanti : (H : Set (Rectangle d)).Pairwise (fun I J => ¬ r I ≤ r J) := by
    intro I hI J hJ hne hle
    apply (not_le_of_gt (hH hI).2.2)
    apply Finset.card_pos.mpr
    exact ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
      ⟨hne.symm, (Finset.mem_filter.mp hJ).1⟩, (hH hJ).1.2, hle⟩⟩
  have hi : Set.InjOn r (H : Set (Rectangle d)) := by
    intro I hI J hJ heq
    by_contra hne
    exact hanti hI hJ hne heq.le
  refine ⟨hanti, hi, (Finset.card_image_of_injOn hi).symm, ?_⟩
  exact (retainedPointwiseCounts E T G H w F x (fun _ hI => hKG (Finset.mem_filter.mp hI).1) hG
    (fun _ hI => (hH hI).1.2) (fun _ hI i => (hH hI).2.1 i)
    (fun _ _ _ _ i hij => label_mono w F G i x hij)).1 (fun _ hI _ hJ => hanti hI hJ)

/-- Among all retained occurrences of one label, choose the earliest. Every
other occurrence of that label is counted among its later competitors. -/
public theorem retainedDistinctCount :
  ∀ {m : ℕ} {d : Fin m → ℕ} (D : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d)),
    E ⊆ halfOpenGridRectangles D → ∀ (G K : Finset (Rectangle d)), (G : Set _) ⊆ E → K ⊆ G →
    ∀ (order : K ≃ Fin K.card) (w : Point d → ℝ) (F : Set (Point d)) (n T : ℕ), 1 ≤ n →
    ∀ x : Point d,
      let later (i : K) := (K.attach.filter fun j => order i < order j).image Subtype.val
      let H := K.attach.filter fun i => x ∈ retainedLabelPiece w F G (later i) i.val n T
      let r := fun i : K => rectangleLabelVector w F G i.val x
      (∀ v ∈ H.image r, (H.filter fun i => r i = v).card ≤ n) ∧
        H.card ≤ n * (H.image r).card ∧ H.card ≤ n * LabelCounts.pairwiseDistinctCount E T := by
  intro m d D E _ G K hG hKG order w F n T _ x later H r
  have hH {i : K} (hi : i ∈ H) :=
    (retained_mem w F G (later i) i.val n T x).mp (Finset.mem_filter.mp hi).2
  have hmult (v) (hv : v ∈ H.image r) : (H.filter fun i => r i = v).card ≤ n := by
    let Q := H.filter fun i => r i = v
    obtain ⟨i, hi, hir⟩ := Finset.mem_image.mp hv
    have hQ : Q.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hir⟩⟩
    obtain ⟨i₀, hi₀, hmin⟩ := Set.exists_min_image (Q : Set K) (fun i => (order i).val)
      Q.finite_toSet hQ
    obtain ⟨hiH, hir⟩ := Finset.mem_filter.mp hi₀
    have hsub : (Q.erase i₀).image Subtype.val ⊆
        (later i₀).filter fun J => x ∈ rectangleIco J ∧
          rectangleLabelVector w F G i₀.val x ≤ rectangleLabelVector w F G J x := by
      intro J hJ
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hJ
      have hjQ := Finset.mem_of_mem_erase hj
      obtain ⟨hjH, hjr⟩ := Finset.mem_filter.mp hjQ
      have hij : order i₀ < order j := Fin.lt_def.mpr (lt_of_le_of_ne (hmin j hjQ)
        (fun he => Finset.ne_of_mem_erase hj (order.injective (Fin.ext he)).symm))
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hij⟩, rfl⟩, (hH hjH).1.2, ?_⟩
      exact (hir.trans hjr.symm).le
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at hc
    have hlt := (hH hiH).2.2
    have hsucc := Finset.card_erase_add_one (show i₀ ∈ Q from hi₀)
    change Q.card ≤ n
    omega
  refine ⟨hmult, Finset.card_le_mul_card_image H n hmult, ?_⟩
  let P := H.image Subtype.val
  have hP {I : Rectangle d} (hI : I ∈ P) : ∃ i ∈ H, i.val = I := Finset.mem_image.mp hI
  rw [← Finset.card_image_of_injective H Subtype.val_injective]
  apply (retainedPointwiseCounts E T G P w F x (fun _ hI => by
      obtain ⟨i, _, rfl⟩ := hP hI
      exact hKG i.property) hG (fun _ hI => by
      obtain ⟨i, hi, rfl⟩ := hP hI
      exact (hH hi).1.2) (fun _ hI j => by
      obtain ⟨i, hi, rfl⟩ := hP hI
      exact (hH hi).2.1 j) (fun _ _ _ _ j hij => label_mono w F G j x hij)).2 n
  intro v
  have hcount : (P.filter fun I => rectangleLabelVector w F G I x = v).card =
      (H.filter fun i => r i = v).card := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ Subtype.val_injective]
  rw [hcount]
  by_cases hv : v ∈ H.image r
  · exact hmult v hv
  · have hzero : H.filter (fun i => r i = v) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun i hi =>
        hv (Finset.mem_image.mpr ⟨i, (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩)
    simp [hzero]

end Zygmund.Proofs.LabelCounting
