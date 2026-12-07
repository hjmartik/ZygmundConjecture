module

public import Zygmund.Counting.Comparable.Pointwise
public import Zygmund.Counting.ModularEndpoint
public import Zygmund.Counting.Comparable.OrderedOverlap
import Zygmund.Counting.Fibre.DensitySupply
import Zygmund.Counting.Fibre.LeastBudget
import Zygmund.Counting.FiniteFamilies.LocalOverlap

/-! The finite local bound of the local overlap for sparse families. The ordering makes the
overlap superlevel set small for each rectangle and its later competitors. -/

open MeasureTheory Set
open scoped Classical ENNReal

@[expose] public section

namespace Zygmund.HalfOpen.Density

open Zygmund.RectangleGeometry Zygmund.Weighted
open Zygmund.DyadicFamilies (HalfOpenGrid halfOpenGridRectangles)
open Zygmund.DyadicFamilies.FixedFamily
open Zygmund.DyadicFamilies.LabelCounting
open Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection

variable {m : ℕ} {d : Fin (m + 1) → ℕ}

/-- Raising the allowed budget preserves every existing distinct label. -/
theorem pairwiseDistinctCount_budget_mono (𝓔 : Set (Rectangle d)) :
    Monotone (pairwiseDistinctCount 𝓔) := by
  intro a b hab
  obtain ⟨H, r, hr, hN⟩ := exists_card_eq_pairwiseDistinctCount 𝓔 a
  let e := Fin.castLEOrderEmb (Nat.succ_le_succ hab)
  let v : (Fin (m + 1) → Fin (a + 1)) ↪ (Fin (m + 1) → Fin (b + 1)) :=
    ⟨fun u i => e (u i), fun u w h => funext fun i => e.injective (congrFun h i)⟩
  let r' := fun i Q => e (r i Q)
  have hr' : AdmissiblePairwiseLabels 𝓔 b H r' :=
    ⟨hr.1, hr.2.1, fun i Q hQ Q' hQ' hsub => e.monotone (hr.2.2 i Q hQ Q' hQ' hsub)⟩
  have hsub : (labelImage r H).map v ⊆ labelImage r' H := by
    intro u hu
    obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hu'
    exact Finset.mem_image.mpr ⟨I, hI, rfl⟩
  calc
    pairwiseDistinctCount 𝓔 a = ((labelImage r H).map v).card := by rw [Finset.card_map, hN]
    _ ≤ (labelImage r' H).card := Finset.card_le_card hsub
    _ ≤ pairwiseDistinctCount 𝓔 b := card_labelImage_le_pairwiseDistinctCount hr'

/-- Integrate the multiplicity bound from the earliest retained member of each
label class, using exactly the later competitors in the fixed ordering. -/
theorem sum_density_le_distinct_of_losses {w : Point d → ℝ} (hw : LocallyIntegrable w volume)
    (E : Set (Point d)) (hE : NullMeasurableSet E volume) (G : Finset (Rectangle d))
    {𝓔 : Set (Rectangle d)} (hG : (G : Set (Rectangle d)) ⊆ 𝓔) (T n : ℕ)
    (rank : Rectangle d → ℕ) (hrank : Set.InjOn rank G)
    (hbudget : ∀ I ∈ G, weightedMeasure w
      (Fibre.overBudget (fun i => Fibre.rectangleLabel w E G i (I i)) (E ∩ rectangleIco I) T) ≤
        ENNReal.ofReal (1 / 2) * weightedMeasure w (E ∩ rectangleIco I))
    (hquarter : ∀ I ∈ G, weightedMeasure w
      (comparableLabelSet w E G (G.filter fun J => rank I < rank J) I n) ≤
        ENNReal.ofReal (1 / 4) * weightedMeasure w (E ∩ rectangleIco I)) :
    ∑ I ∈ G, weightedMeasure w (E ∩ rectangleIco I) ≤
      4 * ((n * distinctCount 𝓔 T : ℕ) : ℝ≥0∞) * weightedMeasure w E := by
  apply sum_inter_measure_le_of_retainedLabelSet hw E hE G (fun I => G.filter fun J => rank I < rank J)
    T n _ hbudget hquarter
  exact ae_of_all _ fun x => by
    rw [sum_indicator_eq_card]
    exact_mod_cast retained_distinct_count w E G hG rank hrank T n x

/-- The finite local sparse bound. The budget constant depends only on the
number of factors, and the multiplicity may also depend on the weight bound. -/
theorem localSparseUniform (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (d : Fin (m + 1) → ℕ), (∀ i, 0 < d i) → ∀ (s A : ℝ), 1 < s →
    ∃ n : ℕ, 1 ≤ n ∧
    ∀ (w : Point d → ℝ), IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (𝓔 : Set (Rectangle d)),
      𝓔 ⊆ halfOpenGridRectangles D →
    ∀ (G : Finset (Rectangle d)), (G : Set (Rectangle d)) ⊆ 𝓔 →
      SetSparse (weightedMeasure w) rectangleIco (1 / 2) (G : Set (Rectangle d)) →
    ∀ (E : Set (Point d)), NullMeasurableSet E volume → ∀ K : ℝ, 0 ≤ K →
      let μ := weightedMeasure w
      ∑ I ∈ endpointDensityFamily μ rectangleIco E K G, μ (E ∩ rectangleIco I) ≤
        4 * (n : ℝ≥0∞) * (pairwiseDistinctCount 𝓔 ⌊C * (K + 1)⌋₊ : ℝ≥0∞) * μ E := by
  obtain ⟨C, hC, hT⟩ := Fibre.leastRectangleBudget_for_nullMeasurableSets halfOpenStoppingTail m
  refine ⟨C, hC, fun d hd s A hs => ?_⟩
  obtain ⟨B, δ, ρ, _, _, _, hρ, _, _, hdom⟩ := labelDomination d (by omega) hd (A := A) hs
  obtain ⟨Dμ, _, n, hn, _, hord⟩ := orderedOverlapHalfOpen d hd (A := A) hs hρ
  refine ⟨n, hn, ?_⟩
  intro w hw hchar D 𝓔 h𝓔 G hG hsp E hE K hK μ
  obtain ⟨T, _, _, hhi, hlin, hbudget⟩ := hT K hK
  let F := endpointDensityFamily μ rectangleIco E K G
  have hFG : F ⊆ G := Finset.filter_subset _ _
  have hFE : (F : Set (Rectangle d)) ⊆ 𝓔 := fun I hI => hG (hFG hI)
  have hFD := hFE.trans h𝓔
  have hden : ∀ I ∈ F, ENNReal.ofReal ((2 : ℝ) ^ (-K)) * μ (rectangleIco I) ≤
      μ (E ∩ rectangleIco I) := fun I hI => (Finset.mem_filter.mp hI).2
  have hbudgetF := hbudget d w hw.2 (ae_of_all _ hw.1) E hE D F hFD hden
  have hfibre := Fibre.rectangleStoppingForests hw E hFD
  have hspF : SetSparse μ rectangleIco (1 / 2) (F : Set (Rectangle d)) := by
    obtain ⟨S, hS, hdisj⟩ := hsp
    exact ⟨S, fun I hI => hS I (hFG hI),
      fun I hI J hJ hne => hdisj (hFG hI) (hFG hJ) hne⟩
  obtain ⟨rank, hrank, horder⟩ := hord w hw hchar D F hFD hspF
  let H (I : Rectangle d) := F.filter (fun J => rank I < rank J)
  have hquarter : ∀ I ∈ F, μ (comparableLabelSet w E F (H I) I n) ≤
      ENNReal.ofReal (1 / 4) * μ (E ∩ rectangleIco I) := by
    intro I hI
    have hfor : ∀ᵐ x ∂weightedMeasure w, x ∈ rectangleIco I → FibreStoppingForests w E F x :=
      hfibre.mono fun _ hx _ => hx
    have hsub : H I ⊆ F.erase I := fun J hj => by
      obtain ⟨hJF, hlt⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_erase.mpr ⟨fun h => by simp [h] at hlt, hJF⟩
    exact (hdom w hw hchar D F (H I) I E n hn hE hFD hI hsub hfor).2 (horder I hI).2
  have hright : 𝓔 ⊆ gridRectangles (fun i => (D i).toCubeGrid) := h𝓔
  have hcount : distinctCount 𝓔 T ≤ pairwiseDistinctCount 𝓔 ⌊C * (K + 1)⌋₊ := by
    rw [← pairwiseDistinctCount_eq_distinctCount hright]
    exact pairwiseDistinctCount_budget_mono 𝓔 (Nat.le_floor (hhi.le.trans hlin))
  refine (sum_density_le_distinct_of_losses hw.2 E hE F hFE T n rank hrank hbudgetF hquarter).trans ?_
  rw [Nat.cast_mul, ← mul_assoc]
  exact mul_le_mul' (mul_le_mul' le_rfl (by exact_mod_cast hcount)) le_rfl

/-- The local overlap for sparse families for the actual stopping labels on the half-open rectangles. -/
theorem localSparse (d : Fin (m + 1) → ℕ) (hd : ∀ i, 0 < d i)
    {s A : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, 0 < C ∧ ∃ n : ℕ, 1 ≤ n ∧
    ∀ (w : Point d → ℝ), IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (𝓔 : Set (Rectangle d)),
      𝓔 ⊆ halfOpenGridRectangles D →
    ∀ (G : Finset (Rectangle d)), (G : Set (Rectangle d)) ⊆ 𝓔 →
      SetSparse (weightedMeasure w) rectangleIco (1 / 2) (G : Set (Rectangle d)) →
    ∀ (E : Set (Point d)), NullMeasurableSet E volume → ∀ K : ℝ, 0 ≤ K →
      let μ := weightedMeasure w
      ∑ I ∈ endpointDensityFamily μ rectangleIco E K G, μ (E ∩ rectangleIco I) ≤
        4 * (n : ℝ≥0∞) * (pairwiseDistinctCount 𝓔 ⌊C * (K + 1)⌋₊ : ℝ≥0∞) * μ E := by
  obtain ⟨C, hC, h⟩ := localSparseUniform m
  exact ⟨C, hC, h d hd s A hs⟩

end Zygmund.HalfOpen.Density
