module

public import Zygmund.FixedFamily.HalfOpen.Selection

/-! Selection in a prescribed order. The decision belongs to an
occurrence. Two occurrences of the same rectangle can have different decisions. -/

open MeasureTheory Set
open scoped ENNReal

namespace Zygmund.WeightedFamilies.FixedFamily

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification
open Zygmund.DyadicFamilies.FixedFamily

/-- At every prefix of a prescribed sequence, the selected rectangles are
half-sparse, their half-level halo covers each positive-mass member, and the
halo estimate bounds the measure of the entire prefix. Repetitions are allowed.
The recursive test uses the union of the rectangles kept at earlier positions. -/
public theorem orderedSelectionWithRepetitions {m : ℕ} {d : Fin m → ℕ}
    (μ : Measure (Point d)) (S : Rectangle d → Set (Point d)) (E : Set (Rectangle d))
    (r : ℕ → Rectangle d) (n : ℕ) (hr : ∀ j < n, r j ∈ E)
    (hm : ∀ R ∈ E, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤) :
    let H := r '' haloKeptBefore μ S r n
    SetSparse μ S (1 / 2) H ∧
    (⋃ j ∈ {j | j < n ∧ 0 < μ (S (r j))}, S (r j)) ⊆
      {x | 1 / 2 ≤ setAverageMaximal μ S E ((setShadow S H).indicator fun _ => 1) x} ∧
    ∀ K : ℝ, HaloEstimate μ S E K →
      μ (⋃ j ∈ Set.Iio n, S (r j)) ≤ ENNReal.ofReal K * μ (setShadow S H) := by
  classical
  let H := fun k => haloKeptBefore μ S r k
  let U := fun k => ⋃ j ∈ H k, S (r j)
  have memH {i k : ℕ} : i ∈ H k ↔ i < k ∧ HaloKeepIndex μ S r i := by
    simp only [H, haloKeptBefore_eq, mem_ofPred_eq]
  have monoU {i j : ℕ} (h : i ≤ j) : U i ⊆ U j :=
    biUnion_subset_biUnion_left fun _ hi => memH.mpr ⟨lt_of_lt_of_le (memH.mp hi).1 h,
      (memH.mp hi).2⟩
  have measU {k : ℕ} (hk : k ≤ n) : MeasurableSet (U k) :=
    MeasurableSet.biUnion (to_countable _) fun _ hj => (hm _ (hr _ ((memH.mp hj).1.trans_le hk))).1
  have hsh : setShadow S (r '' H n) = U n := by rw [setShadow_eq_biUnion, biUnion_image]
  let pos (R : Rectangle d) := if h : R ∈ r '' H n then h.choose else 0
  have hpos {R : Rectangle d} (h : R ∈ r '' H n) : pos R ∈ H n ∧ r (pos R) = R := by
    simpa only [pos, dite_eq_left h] using h.choose_spec
  have hinc : (⋃ j ∈ {j | j < n ∧ 0 < μ (S (r j))}, S (r j)) ⊆
      {x | 1 / 2 ≤ setAverageMaximal μ S E ((U n).indicator fun _ => 1) x} := by
    intro x hx
    obtain ⟨j, hj, hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨hj, hmass⟩ := hj
    change 1 / 2 ≤ setAverageMaximal μ S E _ x
    unfold setAverageMaximal
    refine le_trans ?_ (le_iSup₂_of_le (r j) (hr _ hj) (le_iSup_of_le hx le_rfl))
    apply half_le_average_indicator (measU le_rfl) hmass.ne' (hm _ (hr _ hj)).2
    by_cases h : HaloKeepIndex μ S r j
    · have hs : S (r j) ⊆ U n := subset_biUnion_of_mem (u := fun i => S (r i)) (memH.mpr ⟨hj, h⟩)
      rw [inter_eq_left.mpr hs, two_mul]
      exact le_add_self
    · exact measure_le_two_mul_inter_of_half_lt ((not_le.mp h).trans_le
        (measure_mono (inter_subset_inter_right _ (monoU hj.le))))
  refine ⟨⟨fun R => S R \ U (pos R), ?_, ?_⟩, hsh ▸ hinc, ?_⟩
  · intro R hR
    obtain ⟨hj, heq⟩ := hpos hR
    obtain ⟨hlt, hkeep⟩ := memH.mp hj
    refine ⟨((hm _ (heq ▸ hr _ hlt)).1.diff (measU hlt.le)).nullMeasurableSet, sdiff_subset, ?_⟩
    apply half_le_measure_sdiff_of_inter_le (measU hlt.le) (hm _ (heq ▸ hr _ hlt)).2
    change μ (S (r (pos R)) ∩ U (pos R)) ≤ 1 / 2 * μ (S (r (pos R))) at hkeep
    rwa [heq] at hkeep
  · intro R hR T hT hne
    have earlier {A B : Rectangle d} (ha : A ∈ r '' H n)
        (hlt : pos A < pos B) : Disjoint (S A \ U (pos A)) (S B \ U (pos B)) := by
      have hs : S A ⊆ U (pos B) := (hpos ha).2 ▸ subset_biUnion_of_mem (u := fun i => S (r i))
        (memH.mpr ⟨hlt, (memH.mp (hpos ha).1).2⟩)
      exact Disjoint.mono_left (sdiff_subset.trans hs) disjoint_sdiff_right
    have hij : pos R ≠ pos T := fun h =>
      hne ((hpos hR).2.symm.trans ((congrArg r h).trans (hpos hT).2))
    rcases lt_or_gt_of_ne hij with h | h
    · exact earlier hR h
    · exact (earlier hT h).symm
  · intro K hhalo
    have hnull : μ (⋃ j ∈ {j | j < n ∧ μ (S (r j)) = 0}, S (r j)) = 0 :=
      (measure_biUnion_null_iff (to_countable _)).2 fun _ hj => hj.2
    have hae : ∀ᵐ x ∂μ, x ∈ ⋃ j ∈ Set.Iio n, S (r j) →
        x ∈ {x | 1 / 2 ≤ setAverageMaximal μ S E ((U n).indicator fun _ => 1) x} := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with x hx h
      obtain ⟨j, hj, hmem⟩ := mem_iUnion₂.mp h
      exact hinc (mem_iUnion₂.mpr ⟨j, ⟨hj, pos_iff_ne_zero.mpr fun hz =>
        hx (mem_iUnion₂.mpr ⟨j, ⟨hj, hz⟩, hmem⟩)⟩, hmem⟩)
    have hfin : (H n).Finite := (Set.finite_Iio n).subset fun _ hj => (memH.mp hj).1
    apply (measure_mono_ae hae).trans
    rw [← hsh]
    apply hhalo _ _ (hfin.image r)
    rintro _ ⟨j, hj, rfl⟩
    exact hr _ (memH.mp hj).1

end Zygmund.WeightedFamilies.FixedFamily
