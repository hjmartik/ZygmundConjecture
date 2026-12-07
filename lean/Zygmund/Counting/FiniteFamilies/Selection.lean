module

public import Zygmund.Counting.FiniteFamilies.Definitions
public import Zygmund.Weights.Definitions
public import Zygmund.Weights.StrongMaximalInduction

/-!
# Selection with small overlap

Rey’s variational argument selects rectangles with small mutual overlap. For a
finite family `ℱ` and `0 < ρ < 1`, choose `𝒢 ⊆ ℱ` maximizing
`Φ(𝒢) = |sh(𝒢)| - (1 - ρ) ∑_{I ∈ 𝒢} |I|` over the finitely many subfamilies.

* Removing `I ∈ 𝒢` cannot increase `Φ`. Since
  `|sh(𝒢)| - |sh(𝒢 ∖ {I})| = |I ∖ sh(𝒢 ∖ {I})|`, this gives
  `|I ∩ sh(𝒢 ∖ {I})| ≤ ρ |I|`, the small mutual overlap condition.
* Adding `I ∈ ℱ ∖ 𝒢` cannot increase `Φ` either, which gives `|I ∩ sh(𝒢)| ≥ ρ |I|`.

All measures here are Lebesgue measure.
-/

open MeasureTheory
open scoped ENNReal Classical

@[expose] public section

namespace Zygmund.DyadicFamilies.LabelCounting

open Zygmund.RectangleGeometry Zygmund.Weighted

variable {m : ℕ} {d : Fin m → ℕ}

namespace Selection

theorem shadow_insert (I : Rectangle d) (G : Set (Rectangle d)) :
    shadow (insert I G) = rectangle I ∪ shadow G := by
  ext x
  simp [mem_shadow_iff]

theorem measurableSet_shadow_finset (G : Finset (Rectangle d)) :
    MeasurableSet (shadow (G : Set (Rectangle d))) :=
  measurableSet_shadow G.countable_toSet

/-- The shadow of a finite family has finite Lebesgue measure. -/
theorem volume_shadow_finset_ne_top (G : Finset (Rectangle d)) :
    volume (shadow (G : Set (Rectangle d))) ≠ ⊤ := by
  rw [shadow_eq_biUnion]
  refine ne_top_of_le_ne_top ?_ (measure_biUnion_finset_le G _)
  exact ENNReal.sum_ne_top.2 fun I _ => volume_rectangle_ne_top I

/-- `|sh(𝒢 ∪ {I})| = |sh(𝒢)| + |I ∖ sh(𝒢)|`. -/
theorem volume_shadow_insert (I : Rectangle d) (G : Finset (Rectangle d)) :
    volume (shadow ((insert I G : Finset (Rectangle d)) : Set (Rectangle d))) =
      volume (shadow (G : Set (Rectangle d))) +
        volume (rectangle I \ shadow (G : Set (Rectangle d))) := by
  rw [Finset.coe_insert, shadow_insert, Set.union_comm, ← Set.union_sdiff_self]
  exact measure_union Set.disjoint_sdiff_right
    ((measurableSet_rectangle I).diff (measurableSet_shadow_finset G))

/-- `|I ∩ S| + |I ∖ S| = |I|` for the shadow `S` of a finite family, in real numbers. -/
theorem toReal_inter_add_diff (I : Rectangle d) (G : Finset (Rectangle d)) :
    (volume (rectangle I ∩ shadow (G : Set (Rectangle d)))).toReal +
        (volume (rectangle I \ shadow (G : Set (Rectangle d)))).toReal =
      (volume (rectangle I)).toReal := by
  rw [← ENNReal.toReal_add (measure_ne_top_of_subset Set.inter_subset_left
      (volume_rectangle_ne_top I))
    (measure_ne_top_of_subset Set.sdiff_subset (volume_rectangle_ne_top I)),
    measure_inter_add_sdiff _ (measurableSet_shadow_finset G)]

/-- The functional `Φ(𝒢) = |sh(𝒢)| - (1 - ρ) ∑_{I ∈ 𝒢} |I|`. -/
noncomputable def functional (ρ : ℝ) (G : Finset (Rectangle d)) : ℝ :=
  (volume (shadow (G : Set (Rectangle d)))).toReal -
    (1 - ρ) * ∑ I ∈ G, (volume (rectangle I)).toReal

/-- `Φ(𝒢 ∪ {I}) = Φ(𝒢) + |I ∖ sh(𝒢)| - (1 - ρ) |I|` for `I ∉ 𝒢`. -/
theorem functional_insert (ρ : ℝ) {I : Rectangle d} {G : Finset (Rectangle d)} (hI : I ∉ G) :
    functional ρ (insert I G) =
      functional ρ G + (volume (rectangle I \ shadow (G : Set (Rectangle d)))).toReal -
        (1 - ρ) * (volume (rectangle I)).toReal := by
  unfold functional
  rw [volume_shadow_insert, ENNReal.toReal_add (volume_shadow_finset_ne_top G)
    (measure_ne_top_of_subset Set.sdiff_subset (volume_rectangle_ne_top I)),
    Finset.sum_insert hI]
  ring

end Selection

open Selection in
/-- A maximizer of
`|sh(𝒢)| - (1 - ρ) ∑_{I ∈ 𝒢} |I|` over subfamilies of `ℱ` satisfies
`|I ∩ sh(𝒢 ∖ {I})| ≤ ρ |I|` for each selected `I` and
`|I ∩ sh(𝒢)| ≥ ρ |I|` for each rejected `I`. -/
theorem variationalSelection : VariationalSelection d := by
  intro ρ hρ hρ1 F
  obtain ⟨G, hGmem, hmax⟩ :=
    F.powerset.exists_max_image (functional ρ) ⟨∅, Finset.empty_mem_powerset F⟩
  have hGF := Finset.mem_powerset.1 hGmem
  refine ⟨G, hGF, ?_, ?_⟩
  · -- Removal: `Φ(𝒢 ∖ {I}) ≤ Φ(𝒢)`.
    intro I hI
    have hI' : I ∈ G := hI
    set G' := G.erase I with hG'
    have hle := hmax G' (Finset.mem_powerset.2 ((Finset.erase_subset I G).trans hGF))
    have hins : insert I G' = G := Finset.insert_erase hI'
    have hnot : I ∉ G' := Finset.notMem_erase I G
    rw [← hins, functional_insert ρ hnot] at hle
    have hsplit := toReal_inter_add_diff I G'
    have hcoe : ((G : Set (Rectangle d)) \ {I}) = (G' : Set (Rectangle d)) := by
      rw [hG', Finset.coe_erase]
    rw [hcoe]
    have hreal : (volume (rectangle I ∩ shadow (G' : Set (Rectangle d)))).toReal ≤
        ρ * (volume (rectangle I)).toReal := by
      linarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top_of_subset Set.inter_subset_left
        (volume_rectangle_ne_top I)),
      ← ENNReal.ofReal_toReal (volume_rectangle_ne_top I), ← ENNReal.ofReal_mul hρ.le]
    exact ENNReal.ofReal_le_ofReal hreal
  · -- Insertion: `Φ(𝒢 ∪ {I}) ≤ Φ(𝒢)` for `I ∈ ℱ ∖ 𝒢`.
    intro I hI
    obtain ⟨hIF, hIG⟩ := Finset.mem_sdiff.1 hI
    have hle := hmax (insert I G)
      (Finset.mem_powerset.2 (Finset.insert_subset hIF hGF))
    rw [functional_insert ρ hIG] at hle
    have hsplit := toReal_inter_add_diff I G
    have hreal : ρ * (volume (rectangle I)).toReal ≤
        (volume (rectangle I ∩ shadow (G : Set (Rectangle d)))).toReal := by
      linarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top_of_subset Set.inter_subset_left
        (volume_rectangle_ne_top I)),
      ← ENNReal.ofReal_toReal (volume_rectangle_ne_top I), ← ENNReal.ofReal_mul hρ.le]
    exact ENNReal.ofReal_le_ofReal hreal

/-! ## The weighted shadow bound

Every rejected rectangle is at least a `ρ`-fraction covered by `sh(𝒢)`, and the selected
ones lie in `sh(𝒢)`. Thus `sh(ℱ) ⊆ {M_𝒟 1_{sh(𝒢)} ≥ ρ}`, where `M_𝒟` uses Lebesgue
averages over all grid rectangles. Weighted Chebyshev and the `L^s(μ)` bound of `M_𝒟`
(`WeightedFullGridBoundAtWeightExponent`) give `μ(sh ℱ) ≤ ρ^{-s} C^s μ(sh 𝒢)`. -/

open Selection in
/-- The halo containment `sh(ℱ) ⊆ {M_𝒟 1_{sh(𝒢)} ≥ ρ}` for the variational selection. -/
theorem shadow_subset_halo {D : ∀ i, CubeGrid (d i)} {F G : Finset (Rectangle d)} {ρ : ℝ}
    (hρ1 : ρ < 1) (hF : (F : Set (Rectangle d)) ⊆ gridRectangles D)
    (hins : ∀ I ∈ F \ G, ENNReal.ofReal ρ * volume (rectangle I) ≤
      volume (rectangle I ∩ shadow (G : Set (Rectangle d)))) :
    shadow (F : Set (Rectangle d)) ⊆
      {x | ENNReal.ofReal ρ ≤ maximal (gridRectangles D)
        ((shadow (G : Set (Rectangle d))).indicator fun _ => (1 : ℝ)) x} := by
  intro x hx
  obtain ⟨I, hI, hxI⟩ := mem_shadow_iff.1 hx
  have hIF : I ∈ F := hI
  refine le_maximal_indicator_of_le_volume_inter (hF hI) hxI (measurableSet_shadow_finset G) ?_
  by_cases hIG : I ∈ G
  · rw [Set.inter_eq_right.2 (rectangle_subset_shadow (show I ∈ (G : Set (Rectangle d)) from hIG))]
    calc ENNReal.ofReal ρ * volume (rectangle I) ≤ 1 * volume (rectangle I) := by
          gcongr; exact ENNReal.ofReal_le_one.2 hρ1.le
      _ = volume (rectangle I) := one_mul _
  · rw [Set.inter_comm]
    exact hins I (Finset.mem_sdiff.2 ⟨hIF, hIG⟩)

open Selection in
/-- Selection with small mutual overlap, using the weighted `L^s(μ)`
bound of the Lebesgue-average maximal operator `M_𝒟`. -/
theorem labelSelection_of_strongMaximal (hsup : WeightedFullGridBoundAtWeightExponent d) :
    LabelSelection d := by
  intro hd s hs A ρ hρ hρ1
  obtain ⟨Cs, hCs⟩ := hsup hd s hs A
  set K : ℝ := max Cs 0 with hKdef
  have hK : 0 ≤ K := le_max_right _ _
  have hs0 : 0 < s := by linarith
  refine ⟨K ^ s * (ρ ^ s)⁻¹, ?_⟩
  intro w hw hA D F hF
  obtain ⟨G, hGF, hsmall, hins⟩ := variationalSelection ρ hρ hρ1 F
  refine ⟨G, hGF, hsmall, ?_⟩
  set μ := weightedMeasure w with hμ
  set S := shadow (G : Set (Rectangle d)) with hS
  have hSm : MeasurableSet S := measurableSet_shadow_finset G
  set g : Point d → ℝ := S.indicator fun _ => (1 : ℝ) with hg
  set M := maximal (gridRectangles D) g with hM
  have hMm : Measurable M := measurable_maximal (gridRectangles_countable D) g
  have hhalo := shadow_subset_halo (D := D) hρ1 hF hins
  have hsne : ENNReal.ofReal s ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hs0
  -- Weighted Chebyshev on the halo.
  have hcheb : ENNReal.ofReal ρ ^ s * μ {x | ENNReal.ofReal ρ ≤ M x} ≤ ∫⁻ x, M x ^ s ∂μ := by
    calc ENNReal.ofReal ρ ^ s * μ {x | ENNReal.ofReal ρ ≤ M x}
        ≤ ENNReal.ofReal ρ ^ s * μ {x | ENNReal.ofReal ρ ^ s ≤ M x ^ s} :=
          mul_le_mul' le_rfl (measure_mono fun x hx => ENNReal.rpow_le_rpow hx hs0.le)
      _ ≤ ∫⁻ x, M x ^ s ∂μ := mul_meas_ge_le_lintegral (hMm.pow_const s) _
  -- The `L^s(μ)` norms.
  have hnorm : ∫⁻ x, M x ^ s ∂μ = eLpNorm M (ENNReal.ofReal s) μ ^ s := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hsne ENNReal.ofReal_ne_top hMm.aestronglyMeasurable,
      ENNReal.toReal_ofReal hs0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hs0.ne',
      ENNReal.rpow_one]
    simp only [eNorm_eq_self]
  have hgnorm : eLpNorm g (ENNReal.ofReal s) μ = μ S ^ (1 / s) := by
    rw [hg, eLpNorm_indicator_const hSm.nullMeasurableSet hsne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hs0.le]
    simp
  have hsup' : eLpNorm M (ENNReal.ofReal s) μ ≤ ENNReal.ofReal K * μ S ^ (1 / s) := by
    rw [← hgnorm]
    exact (hCs w hw hA D g (measurable_const.indicator hSm).aemeasurable).trans
      (by gcongr; exact le_max_left _ _)
  have hpow : eLpNorm M (ENNReal.ofReal s) μ ^ s ≤ ENNReal.ofReal K ^ s * μ S := by
    calc eLpNorm M (ENNReal.ofReal s) μ ^ s ≤ (ENNReal.ofReal K * μ S ^ (1 / s)) ^ s :=
          ENNReal.rpow_le_rpow hsup' hs0.le
      _ = ENNReal.ofReal K ^ s * μ S := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ← ENNReal.rpow_mul,
            one_div_mul_cancel hs0.ne', ENNReal.rpow_one]
  -- Divide by `ρ^s`.
  have ha0 : ENNReal.ofReal ρ ^ s ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hρ) ENNReal.ofReal_ne_top).ne'
  have hatop : ENNReal.ofReal ρ ^ s ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hs0.le ENNReal.ofReal_ne_top
  have hX : μ {x | ENNReal.ofReal ρ ≤ M x} ≤
      (ENNReal.ofReal ρ ^ s)⁻¹ * (ENNReal.ofReal K ^ s * μ S) := by
    calc μ {x | ENNReal.ofReal ρ ≤ M x}
        = (ENNReal.ofReal ρ ^ s)⁻¹ * (ENNReal.ofReal ρ ^ s * μ {x | ENNReal.ofReal ρ ≤ M x}) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel ha0 hatop, one_mul]
      _ ≤ (ENNReal.ofReal ρ ^ s)⁻¹ * (ENNReal.ofReal K ^ s * μ S) :=
          mul_le_mul' le_rfl (hcheb.trans (hnorm ▸ hpow))
  have hconst : ENNReal.ofReal (K ^ s * (ρ ^ s)⁻¹) =
      ENNReal.ofReal K ^ s * (ENNReal.ofReal ρ ^ s)⁻¹ := by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hK s), ENNReal.ofReal_rpow_of_nonneg hK hs0.le,
      ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hρ s),
      ENNReal.ofReal_rpow_of_nonneg hρ.le hs0.le]
  calc μ (shadow (F : Set (Rectangle d))) ≤ μ {x | ENNReal.ofReal ρ ≤ M x} := measure_mono hhalo
    _ ≤ (ENNReal.ofReal ρ ^ s)⁻¹ * (ENNReal.ofReal K ^ s * μ S) := hX
    _ = ENNReal.ofReal (K ^ s * (ρ ^ s)⁻¹) * μ S := by rw [hconst]; ring

/-- Selection with small mutual overlap, using the weighted `L^s(μ)`
bound of `M_𝒟` supplied by `Zygmund.Weighted.weightedFullGridBoundAtWeightExponent`. -/
theorem labelSelection : LabelSelection d :=
  labelSelection_of_strongMaximal (weightedFullGridBoundAtWeightExponent d)

end Zygmund.DyadicFamilies.LabelCounting
