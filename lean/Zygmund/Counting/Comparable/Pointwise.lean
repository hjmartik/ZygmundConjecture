module

public import Zygmund.Counting.Comparable.Retained
public import Zygmund.DependentSides.Soria.Rectangles.HalfOpenWidth
import Zygmund.Counting.FiniteFamilies.LocalOverlap

/-! The two pointwise counts in the proof of the counting principle use all other rectangles in the width
estimate and the later rectangles of a fixed ordering in the sparse estimate. -/

open BoxIntegral Set
open scoped Classical ENNReal

@[expose] public section

namespace Zygmund.HalfOpen.Density

open Zygmund.RectangleGeometry
open Zygmund.DyadicFamilies.LabelCounting

noncomputable section

variable {m : ℕ} {d : Fin (m + 1) → ℕ}

/-- The finite stopping count increases with the cube of the same projected family. -/
private theorem rectangleLabel_mono (w : Point d → ℝ) (E : Set (Point d))
    (G : Finset (Rectangle d)) (i : Fin (m + 1)) (x : Point d)
    {P Q : Box (Fin (d i))} (hPQ : cubeIco P ⊆ cubeIco Q) :
    Fibre.rectangleLabel w E G i P x ≤ Fibre.rectangleLabel w E G i Q x := by
  unfold Fibre.rectangleLabel stoppingOverlap
  apply Finset.card_le_card
  intro S hS
  obtain ⟨hstop, hsub, hx⟩ := Finset.mem_filter.mp hS
  exact Finset.mem_filter.mpr ⟨hstop, Set.ssubset_of_ssubset_of_subset hsub hPQ, hx⟩

/-- Truncation makes the label a function on all cubes and leaves its value on
every retained rectangle unchanged. -/
private def boundedLabel (w : Point d → ℝ) (E : Set (Point d)) (G : Finset (Rectangle d))
    (T : ℕ) (x : Point d) (i : Fin (m + 1)) (P : Box (Fin (d i))) : Fin (T + 1) :=
  ⟨min T (Fibre.rectangleLabel w E G i P x), Nat.lt_succ_of_le (min_le_left _ _)⟩

private theorem boundedLabel_val {w : Point d → ℝ} {E : Set (Point d)}
    {G H : Finset (Rectangle d)} {I : Rectangle d} {T n : ℕ} {x : Point d}
    (hx : x ∈ retainedLabelSet w E G H I T n) (i : Fin (m + 1)) :
    (boundedLabel w E G T x i (I i)).val = Fibre.rectangleLabel w E G i (I i) x :=
  min_eq_right (((mem_retainedLabelSet_iff w E G H I T n x).mp hx).2.1 i)

private theorem admissible_retained_labels (w : Point d → ℝ) (E : Set (Point d))
    {𝓔 : Set (Rectangle d)} (G : Finset (Rectangle d)) (hG : (G : Set (Rectangle d)) ⊆ 𝓔)
    (H : Rectangle d → Finset (Rectangle d)) (T n : ℕ) (x : Point d) :
    AdmissibleLabels 𝓔 T (G.filter fun I => x ∈ retainedLabelSet w E G (H I) I T n)
      (boundedLabel w E G T x) := by
  apply admissibleLabelsIco_iff.mp
  refine ⟨fun I hI => hG (Finset.mem_filter.mp hI).1, ⟨x, ?_⟩, ?_⟩
  · intro I hI
    exact ((mem_retainedLabelSet_iff w E G (H I) I T n x).mp (Finset.mem_filter.mp hI).2).1.2
  · intro i I _ J _ hij
    exact min_le_min_left T (rectangleLabel_mono w E G i x hij)

/-- For the first choice of competitors the retained rectangles have
pairwise incomparable labels, and their overlap is bounded by the width. -/
theorem retained_width_count (w : Point d → ℝ) (E : Set (Point d))
    {𝓔 : Set (Rectangle d)} (G : Finset (Rectangle d)) (hG : (G : Set (Rectangle d)) ⊆ 𝓔)
    (T : ℕ) (x : Point d) :
    (G.filter fun I => x ∈ retainedLabelSet w E G (G.erase I) I T 1).card ≤ widthCount 𝓔 T := by
  let K := G.filter fun I => x ∈ retainedLabelSet w E G (G.erase I) I T 1
  let r := boundedLabel w E G T x
  have hadm : AdmissibleLabels 𝓔 T K r := admissible_retained_labels w E G hG (fun I => G.erase I) T 1 x
  have hinc : ∀ I ∈ K, ∀ J ∈ K, I ≠ J → ¬ labelVector r I ≤ labelVector r J := by
    intro I hI J hJ hne hle
    obtain ⟨_, hxI⟩ := Finset.mem_filter.mp hI
    obtain ⟨hJG, hxJ⟩ := Finset.mem_filter.mp hJ
    have hlt := ((mem_retainedLabelSet_iff w E G (G.erase I) I T 1 x).mp hxI).2.2
    apply (Nat.not_lt_of_ge (Finset.card_pos.mpr ⟨J, ?_⟩)) hlt
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne.symm, hJG⟩,
      ((mem_retainedLabelSet_iff w E G (G.erase J) J T 1 x).mp hxJ).1.2, fun i => ?_⟩
    have hi : (r i (I i)).val ≤ (r i (J i)).val := hle i
    rwa [boundedLabel_val hxI, boundedLabel_val hxJ] at hi
  have hcard : (labelImage r K).card = K.card :=
    Finset.card_image_of_injOn (fun I hI J hJ heq => by
      by_contra hne
      exact hinc I hI J hJ hne heq.le)
  have hanti : IsAntichain (· ≤ ·) (labelImage r K : Set (Fin (m + 1) → Fin (T + 1))) := by
    intro u hu v hv hne huv
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hv
    exact hinc I hI J hJ (fun h => hne (congrArg (labelVector r) h)) huv
  change K.card ≤ widthCount 𝓔 T
  rw [← hcard]
  exact (show (labelImage r K).card ≤ _root_.Zygmund.IncomparableLabelVectors.width (labelImage r K) by
    unfold _root_.Zygmund.IncomparableLabelVectors.width
    exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hanti⟩)).trans
      (width_labelImage_le_widthCount hadm)

private theorem card_le_mul_labelCount_of_rank {ι V : Type*} [PartialOrder V] [DecidableEq V]
    (K : Finset ι) (rank : ι → ℕ) (hrank : Set.InjOn rank K)
    (label : ι → V) (n : ℕ)
    (hlater : ∀ I ∈ K, (K.filter fun J => rank I < rank J ∧ label I ≤ label J).card < n) :
    K.card ≤ n * (K.image label).card := by
  refine Finset.card_le_mul_card_image K n ?_
  intro v _
  let F := K.filter fun I => label I = v
  change F.card ≤ n
  rcases F.eq_empty_or_nonempty with hF | hF
  · simp [hF]
  · obtain ⟨a, ha, hmin⟩ := Set.exists_min_image (F : Set ι) rank F.finite_toSet hF
    have ⟨haK, hav⟩ := Finset.mem_filter.mp ha
    have hsub : F.erase a ⊆ K.filter fun J => rank a < rank J ∧ label a ≤ label J := by
      intro J hJ
      have hJF := Finset.mem_of_mem_erase hJ
      have ⟨hJK, hJv⟩ := Finset.mem_filter.mp hJF
      refine Finset.mem_filter.mpr ⟨hJK, lt_of_le_of_ne (hmin J hJF) ?_, by rw [hav, hJv]⟩
      exact fun heq => Finset.ne_of_mem_erase hJ (hrank haK hJK heq).symm
    have hcount := Finset.card_le_card hsub
    have hsucc := Finset.card_erase_add_one (show a ∈ F from ha)
    have hlt := hlater a haK
    omega

/-- For the later competitors, each retained label occurs at most `n` times.
The earliest retained rectangle with that label supplies the bound. -/
theorem retained_distinct_count (w : Point d → ℝ) (E : Set (Point d))
    {𝓔 : Set (Rectangle d)} (G : Finset (Rectangle d)) (hG : (G : Set (Rectangle d)) ⊆ 𝓔)
    (rank : Rectangle d → ℕ) (hrank : Set.InjOn rank G) (T n : ℕ) (x : Point d) :
    (G.filter fun I => x ∈ retainedLabelSet w E G (G.filter fun J => rank I < rank J) I T n).card ≤
      n * distinctCount 𝓔 T := by
  let H (I : Rectangle d) := G.filter fun J => rank I < rank J
  let K := G.filter fun I => x ∈ retainedLabelSet w E G (H I) I T n
  let r := boundedLabel w E G T x
  have hadm : AdmissibleLabels 𝓔 T K r := admissible_retained_labels w E G hG H T n x
  let : DecidableEq (Fin (m + 1) → Fin (T + 1)) := Fintype.decidablePiFintype
  refine (card_le_mul_labelCount_of_rank K rank
    (hrank.mono (Finset.filter_subset _ G)) (labelVector r) n ?_).trans
      (Nat.mul_le_mul_left n (by simpa only [labelImage] using card_labelImage_le_distinctCount hadm))
  intro I hI
  obtain ⟨_, hxI⟩ := Finset.mem_filter.mp hI
  refine (Finset.card_le_card (t := (H I).filter fun J => x ∈ rectangleIco J ∧ ∀ i,
      Fibre.rectangleLabel w E G i (I i) x ≤ Fibre.rectangleLabel w E G i (J i) x) ?_).trans_lt
    ((mem_retainedLabelSet_iff w E G (H I) I T n x).mp hxI).2.2
  intro J hJ
  simp only [Finset.mem_filter] at hJ
  obtain ⟨hJK, hlt, hle⟩ := hJ
  obtain ⟨hJG, hxJ⟩ := Finset.mem_filter.mp hJK
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hJG, hlt⟩,
    ((mem_retainedLabelSet_iff w E G (H J) J T n x).mp hxJ).1.2, fun i => ?_⟩
  have hi : (r i (I i)).val ≤ (r i (J i)).val := hle i
  rwa [boundedLabel_val hxI, boundedLabel_val hxJ] at hi

end
end Zygmund.HalfOpen.Density
