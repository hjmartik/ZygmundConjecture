module

public import Zygmund.Counting.Shadow.Statement
import Zygmund.Counting.FiniteFamilies.Density

open BoxIntegral MeasureTheory
open scoped ENNReal
open Zygmund.RectangleGeometry Zygmund.Weighted Zygmund.DyadicFamilies.LabelCounting

namespace Zygmund.HalfOpen.RectangularShadow

/-- Disjoint maximal qualifying cubes bound the weighted measure of their union.
This gives the one-coordinate estimate for the rectangular density shadow. -/
public theorem measure_qualifyingCubeCover {n : ℕ}
    (ν : Measure (Fin n → ℝ)) (D : CubeGrid n) (Q : Box (Fin n))
    (F : Set (Fin n → ℝ)) (hFQ : F ⊆ (Q : Set (Fin n → ℝ)))
    (hQfin : ν (Q : Set (Fin n → ℝ)) ≠ ⊤)
    (𝒢 : Finset (Box (Fin n)))
    (h𝒢 : ∀ J ∈ 𝒢, (∃ k, J ∈ D.cubes k) ∧ (J : Set (Fin n → ℝ)) ⊆ Q)
    (havg : ∀ J ∈ 𝒢, cubeAverage ν F J ≤ 4 * cubeAverage ν F Q) :
    ν (F ∩ ⋃ J ∈ 𝒢, (J : Set (Fin n → ℝ))) ≤
      4 * (ν (⋃ J ∈ 𝒢, (J : Set (Fin n → ℝ))) / ν (Q : Set (Fin n → ℝ))) * ν F := by
  classical
  let 𝒨 := 𝒢.filter fun J => Maximal (· ∈ 𝒢) J
  have hsub : 𝒨 ⊆ 𝒢 := Finset.filter_subset _ _
  have hcov : (⋃ J ∈ 𝒢, (J : Set (Fin n → ℝ))) = ⋃ J ∈ 𝒨, (J : Set (Fin n → ℝ)) := by
    refine Set.Subset.antisymm ?_ (Set.biUnion_subset_biUnion_left fun J hJ => hsub hJ)
    intro x hx
    obtain ⟨J, hJ, hxJ⟩ := Set.mem_iUnion₂.1 hx
    obtain ⟨P, hJP, hP⟩ := 𝒢.exists_le_maximal hJ
    exact Set.mem_iUnion₂.2
      ⟨P, Finset.mem_filter.2 ⟨hP.1, hP⟩, Box.coe_subset_coe.2 hJP hxJ⟩
  have hdisj : (𝒨 : Set (Box (Fin n))).PairwiseDisjoint (fun J => (J : Set (Fin n → ℝ))) := by
    intro J hJ P hP hne
    obtain ⟨hJG, hJmax⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hJ)
    obtain ⟨hPG, hPmax⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hP)
    obtain ⟨k, hk⟩ := (h𝒢 J hJG).1
    obtain ⟨l, hl⟩ := (h𝒢 P hPG).1
    rcases D.nested k l J P hk hl with h | h | h
    · exact h
    · exact absurd (le_antisymm (Box.coe_subset_coe.1 h)
        (hJmax.2 hPG (Box.coe_subset_coe.1 h))) hne
    · exact absurd (le_antisymm (hPmax.2 hJG (Box.coe_subset_coe.1 h))
        (Box.coe_subset_coe.1 h)) hne
  have hmass : ∀ J ∈ 𝒨, ν (F ∩ (J : Set (Fin n → ℝ))) ≤
      4 * cubeAverage ν F Q * ν (J : Set (Fin n → ℝ)) := by
    intro J hJ
    by_cases hzero : ν (J : Set (Fin n → ℝ)) = 0
    · rw [measure_mono_null Set.inter_subset_right hzero]
      exact bot_le
    have hfin := measure_ne_top_of_subset (h𝒢 J (hsub hJ)).2 hQfin
    have h := mul_le_mul' (havg J (hsub hJ)) (le_refl (ν (J : Set (Fin n → ℝ))))
    rwa [_root_.Zygmund.DyadicFamilies.LabelCounting.cubeAverage, ENNReal.div_mul_cancel hzero hfin] at h
  rw [hcov, Set.inter_iUnion₂]
  calc
    ν (⋃ J ∈ 𝒨, F ∩ (J : Set (Fin n → ℝ))) ≤ ∑ J ∈ 𝒨, ν (F ∩ (J : Set (Fin n → ℝ))) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ J ∈ 𝒨, 4 * cubeAverage ν F Q * ν (J : Set (Fin n → ℝ)) :=
      Finset.sum_le_sum hmass
    _ = 4 * (ν (⋃ J ∈ 𝒨, (J : Set (Fin n → ℝ))) / ν (Q : Set (Fin n → ℝ))) * ν F := by
      rw [← Finset.mul_sum, measure_biUnion_finset hdisj (fun J _ => measurableSet_box_coe J),
        _root_.Zygmund.DyadicFamilies.LabelCounting.cubeAverage, Set.inter_eq_left.2 hFQ, div_eq_mul_inv, div_eq_mul_inv]
      ac_rfl

/-- The estimate on a qualifying cube cover whose shadow is contained in one set
of controlled relative volume. -/
public theorem measure_qualifyingCubeCover_of_upper {n : ℕ}
    (ν : Measure (Fin n → ℝ)) (D : CubeGrid n) (Q : Box (Fin n))
    (F : Set (Fin n → ℝ)) (hFQ : F ⊆ (Q : Set (Fin n → ℝ)))
    (hQfin : ν (Q : Set (Fin n → ℝ)) ≠ ⊤)
    (𝒢 : Finset (Box (Fin n)))
    (h𝒢 : ∀ J ∈ 𝒢, (∃ k, J ∈ D.cubes k) ∧ (J : Set (Fin n → ℝ)) ⊆ Q)
    (havg : ∀ J ∈ 𝒢, cubeAverage ν F J ≤ 4 * cubeAverage ν F Q)
    {S : Set (Fin n → ℝ)} {B δ r : ℝ} (hB : 1 ≤ B) (hδ : 0 < δ) (hr : 0 ≤ r)
    (hGS : (⋃ J ∈ 𝒢, (J : Set (Fin n → ℝ))) ⊆ S)
    (hvol : volume S ≤ ENNReal.ofReal r * volume (Q : Set (Fin n → ℝ)))
    (hupper : ν S ≤ ENNReal.ofReal B * (volume S / volume (Q : Set (Fin n → ℝ))) ^ δ *
      ν (Q : Set (Fin n → ℝ))) :
    ν (F ∩ ⋃ J ∈ 𝒢, (J : Set (Fin n → ℝ))) ≤
      ENNReal.ofReal (4 * B * r ^ δ) * ν F := by
  have hratio : volume S / volume (Q : Set (Fin n → ℝ)) ≤ ENNReal.ofReal r :=
    ENNReal.div_le_of_le_mul hvol
  have hrpow : (volume S / volume (Q : Set (Fin n → ℝ))) ^ δ ≤ ENNReal.ofReal (r ^ δ) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg hr hδ.le]
    exact ENNReal.rpow_le_rpow hratio hδ.le
  have hdiv :
      ν (⋃ J ∈ 𝒢, (J : Set (Fin n → ℝ))) / ν (Q : Set (Fin n → ℝ)) ≤
        ENNReal.ofReal (B * r ^ δ) := by
    rw [ENNReal.ofReal_mul (by linarith : 0 ≤ B)]
    apply ENNReal.div_le_of_le_mul
    exact (measure_mono hGS).trans (hupper.trans
      (mul_le_mul' (mul_le_mul' le_rfl hrpow) le_rfl))
  refine (measure_qualifyingCubeCover ν D Q F hFQ hQfin 𝒢 h𝒢 havg).trans ?_
  rw [mul_assoc (4 : ℝ), ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ)), ENNReal.ofReal_ofNat]
  exact mul_le_mul' (mul_le_mul' le_rfl hdiv) le_rfl

public theorem measurableSet_densityGoodSet {m : ℕ} {d : Fin m → ℕ}
    {w : Point d → ℝ} (hw : Measurable w) (Q : Rectangle d)
    {F : Set (Point d)} (hF : MeasurableSet F)
    {𝒥 : Set (Rectangle d)} (h𝒥 : 𝒥.Countable) :
    MeasurableSet (densityGoodSet w Q F 𝒥) := by
  have : Countable 𝒥 := h𝒥.to_subtype
  have heq : densityGoodSet w Q F 𝒥 =
      ⋃ J : 𝒥, F ∩ rectangle J.1 ∩ ⋂ i,
        {x | cubeAverage (fibreMeasure w i x) (fibreSet F i x) (J.1 i) ≤
          4 * cubeAverage (fibreMeasure w i x) (fibreSet F i x) (Q i)} := by
    ext x
    constructor
    · rintro ⟨hxF, J, hJ, hxJ, hcmp⟩
      exact Set.mem_iUnion.2 ⟨⟨J, hJ⟩, ⟨hxF, hxJ⟩, Set.mem_iInter.2 hcmp⟩
    · intro hx
      obtain ⟨J, ⟨hxF, hxJ⟩, hcmp⟩ := Set.mem_iUnion.1 hx
      exact ⟨hxF, J.1, J.2, hxJ, Set.mem_iInter.1 hcmp⟩
  rw [heq]
  exact MeasurableSet.iUnion fun J => (hF.inter (measurableSet_rectangle J.1)).inter
    (MeasurableSet.iInter fun i => measurableSet_le
      (measurable_cubeAverage_fibre hw hF i (J.1 i))
      (measurable_const.mul (measurable_cubeAverage_fibre hw hF i (Q i))))

end Zygmund.HalfOpen.RectangularShadow
