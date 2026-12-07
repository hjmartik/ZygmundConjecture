module

public import Zygmund.DyadicFamilies.EstimateImplications
public import Zygmund.FixedFamily.Implications.LowerWitnesses

/-!
# Endpoint lower bounds by fixing cube factors, in arbitrary block dimensions

For the endpoint lower bound under coordinate-subset exclusions, use
the volume-one family in `k + 1` coordinates and fix the remaining cubes. Fixing cube
factors `Q''` in the last `m - k - 1` blocks turns a family `E'` in the first `k + 1` blocks
into the family `E' × Q''`. For `f` on the first blocks, the average of `|f ⊗ 1_{Q''}|` over
`R' × Q''` is the average of `|f|` over `R'`, so
`|{M_{E'} f > λ}| |Q''| ≤ |{M_{E' × Q''}(f ⊗ 1_{Q''}) > λ}|`, while the logarithmic integral of
`f ⊗ 1_{Q''}` is that of `f` times `|Q''|`. An endpoint estimate for `E' × Q''` therefore gives
the same estimate for `E'`.

If `E'` is incomparable, `E' × Q''` excludes a strict pattern on every set of `k + 1`
coordinates: a set meeting a fixed coordinate excludes the all-plus pattern there, and strict
containment in all of the first `k + 1` coordinates would make one member of `E'` properly
contain another. Hence the endpoint lower bound for incomparable families in `k + 1`
parameters, with the corresponding block dimensions, gives the endpoint lower bound for the
coordinate-subset class in `m` parameters.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.HalfOpen.Witnesses

open Zygmund.RectangleGeometry Zygmund.DyadicFamilies

noncomputable section

/-- **Coordinate-subset endpoint from the incomparable endpoint, arbitrary block dimensions.**
The endpoint lower bound for incomparable families in every number of parameters and every
vector of positive block dimensions (`IncomparableEndpointLowerBlocks`) gives the endpoint lower
bound for families excluding a strict pattern on every set of `k + 1` coordinates
(`SubsetExclusionEndpointLowerBlocks`). -/
def SubsetExclusionEndpointLowerBlocksOfIncomparable : Prop :=
  IncomparableEndpointLowerBlocks → SubsetExclusionEndpointLowerBlocks

end

end Zygmund.DyadicFamilies.HalfOpen.Witnesses

/-! ## Fixing cube factors

For `m = k + n` blocks, a point of `ℝ^d` is the pair `(x', y)` of its first `k` and last `n`
coordinate blocks (`Continuous.splitPoint`), and `R' × Q''` is `Continuous.joinRect d R' Q''`.
The test functions are `(f ⊗ 1_B)(x', y) = f(x') 1_B(y)`, written out with `splitPoint`. -/

namespace Zygmund.DyadicFamilies.HalfOpen.Witnesses

open Zygmund.RectangleGeometry Zygmund.DyadicFamilies Zygmund.DyadicFamilies.FixedFamily
  Zygmund.Endpoint.Specification
open Zygmund.DyadicFamilies.Continuous (firstDims lastDims splitPoint joinRect
  splitPoint_fst joinRect_castAdd joinRect_natAdd volume_splitPoint_preimage
  measurePreserving_splitPoint)
open Zygmund.DyadicFamilies.EstimateImplications (rectangleIco_joinRect excludesPattern_of_fixedFactor)

noncomputable section

section FixedFactors

variable {k n : ℕ} {d : Fin (k + n) → ℕ}

/-- The first coordinate blocks `x'` of `x = (x', y)` depend continuously on `x`. -/
theorem continuous_splitPoint_fst : Continuous fun x : Point d => (splitPoint d x).1 := by
  refine continuous_pi fun q => ?_
  obtain ⟨⟨i, j⟩, rfl⟩ := (finSigmaFinEquiv (n := firstDims d)).surjective q
  simp_rw [splitPoint_fst]
  exact continuous_apply _

/-- Tonelli's theorem over `A' × A''` in the split coordinates:
`∫_{A' × A''} G(x') H(y) = (∫_{A'} G)(∫_{A''} H)`. -/
theorem setLIntegral_splitPoint_mul {A' : Set (Point (firstDims d))}
    {A'' : Set (Point (lastDims d))} {G : Point (firstDims d) → ℝ≥0∞}
    {H : Point (lastDims d) → ℝ≥0∞} (hG : AEMeasurable G (volume.restrict A'))
    (hH : AEMeasurable H (volume.restrict A'')) :
    ∫⁻ x in splitPoint d ⁻¹' (A' ×ˢ A''), G (splitPoint d x).1 * H (splitPoint d x).2 =
      (∫⁻ y in A', G y) * ∫⁻ z in A'', H z := by
  rw [(measurePreserving_splitPoint d).setLIntegral_comp_preimage_emb
      (splitPoint d).measurableEmbedding
      (fun w : Point (firstDims d) × Point (lastDims d) => G w.1 * H w.2),
    Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact lintegral_prod_mul hG hH

/-- `f ⊗ 1_B` is locally integrable when `f` is locally integrable and `B` is a measurable set
of finite measure: near `x = (x', y)` it is integrable on `U × ℝ^{d''}`, where `f` is
integrable on the neighbourhood `U` of `x'`, with integral at most `(∫_U |f|) |B|`. -/
theorem locallyIntegrable_mul_indicator_splitPoint {f : Point (firstDims d) → ℝ}
    (hf : LocallyIntegrable f volume) {B : Set (Point (lastDims d))} (hB : MeasurableSet B)
    (hBtop : volume B ≠ ∞) :
    LocallyIntegrable (fun x : Point d =>
      f (splitPoint d x).1 * B.indicator (fun _ => (1 : ℝ)) (splitPoint d x).2) volume := by
  intro x
  obtain ⟨U, hU, hfU⟩ := hf (splitPoint d x).1
  have hpre : splitPoint d ⁻¹' (U ×ˢ Set.univ) =
      (fun y : Point d => (splitPoint d y).1) ⁻¹' U := by
    ext y
    simp
  refine ⟨splitPoint d ⁻¹' (U ×ˢ Set.univ), ?_, ?_, ?_⟩
  · rw [hpre]
    exact continuous_splitPoint_fst.continuousAt.preimage_mem_nhds hU
  · have h1 : AEStronglyMeasurable (fun w : Point (firstDims d) × Point (lastDims d) => f w.1)
        (volume.prod volume) := hf.aestronglyMeasurable.comp_fst
    have h2 : AEStronglyMeasurable (fun w : Point (firstDims d) × Point (lastDims d) =>
        B.indicator (fun _ => (1 : ℝ)) w.2) (volume.prod volume) :=
      ((measurable_const.indicator hB).comp measurable_snd).aestronglyMeasurable
    have hg : AEStronglyMeasurable (fun w : Point (firstDims d) × Point (lastDims d) =>
        f w.1 * B.indicator (fun _ => (1 : ℝ)) w.2) (volume.prod volume) := h1.mul h2
    rw [← Measure.volume_eq_prod] at hg
    exact (hg.comp_measurePreserving (measurePreserving_splitPoint d)).restrict
  · have hpt : ∀ y : Point d,
        ‖f (splitPoint d y).1 * B.indicator (fun _ => (1 : ℝ)) (splitPoint d y).2‖ₑ =
          ‖f (splitPoint d y).1‖ₑ * B.indicator (fun _ => (1 : ℝ≥0∞)) (splitPoint d y).2 := by
      intro y
      by_cases hy : (splitPoint d y).2 ∈ B <;> simp [hy]
    unfold HasFiniteIntegral
    simp_rw [hpt]
    rw [setLIntegral_splitPoint_mul hfU.1.eNorm (measurable_const.indicator hB).aemeasurable,
      Measure.restrict_univ, lintegral_indicator_const hB, one_mul]
    exact ENNReal.mul_lt_top hfU.2 hBtop.lt_top

/-- The average of `|f ⊗ 1_B|` over `A' × B` is the average of `|f|` over `A'`, for `B` of
positive finite measure. -/
theorem average_mul_indicator_splitPoint {A' : Set (Point (firstDims d))}
    {B : Set (Point (lastDims d))} (hB : MeasurableSet B) (h0 : volume B ≠ 0)
    (htop : volume B ≠ ∞) {f : Point (firstDims d) → ℝ} (hf : AEMeasurable f volume) :
    (∫⁻ x in splitPoint d ⁻¹' (A' ×ˢ B), ENNReal.ofReal
        |f (splitPoint d x).1 * B.indicator (fun _ => (1 : ℝ)) (splitPoint d x).2|) /
        volume (splitPoint d ⁻¹' (A' ×ˢ B)) =
      (∫⁻ y in A', ENNReal.ofReal |f y|) / volume A' := by
  have hpt : ∀ x : Point d,
      ENNReal.ofReal |f (splitPoint d x).1 * B.indicator (fun _ => (1 : ℝ)) (splitPoint d x).2| =
        ENNReal.ofReal |f (splitPoint d x).1| *
          B.indicator (fun _ => (1 : ℝ≥0∞)) (splitPoint d x).2 := by
    intro x
    by_cases hx : (splitPoint d x).2 ∈ B <;> simp [hx]
  simp_rw [hpt]
  have hG : AEMeasurable (fun y => ENNReal.ofReal |f y|) (volume.restrict A') :=
    (continuous_abs.measurable.comp_aemeasurable hf).ennreal_ofReal.restrict
  rw [setLIntegral_splitPoint_mul hG (measurable_const.indicator hB).aemeasurable,
    lintegral_indicator_const hB, one_mul, Measure.restrict_apply hB, Set.inter_self,
    volume_splitPoint_preimage, ENNReal.mul_div_mul_right _ _ h0 htop]

/-- **Fixing cube factors** (proof of the maximal bounds under coordinate exclusions, endpoint part). An endpoint
estimate with power `α` and constant `K` for the rectangles `R' × Q''`, `R' ∈ E'`, gives the same
estimate for `E'`. For `f` on the first blocks test `f ⊗ 1_{Q''}`: the average of
`|f ⊗ 1_{Q''}|` over `R' × Q''` is the average of `|f|` over `R'`, so
`|{M_{E'} f > λ}| |Q''| ≤ |{M (f ⊗ 1_{Q''}) > λ}|`, and the logarithmic integral of
`f ⊗ 1_{Q''}` is that of `f` times `|Q''|`. -/
theorem endpointEstimate_of_joinRect {E' : Set (Rectangle (firstDims d))}
    (Q'' : Rectangle (lastDims d)) {α K : ℝ}
    (hK : EndpointEstimate volume rectangleIco ((fun R' => joinRect d R' Q'') '' E') α K) :
    EndpointEstimate volume rectangleIco E' α K := by
  intro f hf lam hlam
  set B : Set (Point (lastDims d)) := rectangleIco Q'' with hB_def
  have hBm : MeasurableSet B := measurableSet_rectangleIco Q''
  have hB0 : volume B ≠ 0 := by
    rw [hB_def, Endpoint.measure_rectangleIco Measure.AbsolutelyContinuous.rfl]
    exact Weighted.volume_rectangle_ne_zero Q''
  have hBtop : volume B ≠ ⊤ := by
    rw [hB_def, Endpoint.measure_rectangleIco Measure.AbsolutelyContinuous.rfl]
    exact Weighted.volume_rectangle_ne_top Q''
  have hfm : AEMeasurable f volume := hf.aestronglyMeasurable.aemeasurable
  set F : Point d → ℝ := fun x =>
    f (splitPoint d x).1 * B.indicator (fun _ => (1 : ℝ)) (splitPoint d x).2 with hF_def
  have hF : LocallyIntegrable F volume :=
    locallyIntegrable_mul_indicator_splitPoint hf hBm hBtop
  set L := {x' | ENNReal.ofReal lam < setAverageMaximal volume rectangleIco E' f x'} with hL_def
  set I := ∫⁻ x', ENNReal.ofReal (logPowerOrlicz α (|f x'| / lam)) with hI_def
  -- The level set of `M_{E'} f`, times `Q''`, lies in the level set of `M (f ⊗ 1_{Q''})`.
  have hlevel : splitPoint d ⁻¹' (L ×ˢ B) ⊆
      {x | ENNReal.ofReal lam < setAverageMaximal volume rectangleIco
        ((fun R' => joinRect d R' Q'') '' E') F x} := by
    rintro x ⟨hx1, hx2⟩
    simp only [hL_def, Set.mem_ofPred_eq, setAverageMaximal] at hx1 ⊢
    obtain ⟨R', hR'⟩ := lt_iSup_iff.1 hx1
    obtain ⟨hR'E, hR'2⟩ := lt_iSup_iff.1 hR'
    obtain ⟨hxR', hlt⟩ := lt_iSup_iff.1 hR'2
    refine hlt.trans_le (le_iSup₂_of_le (joinRect d R' Q'') ⟨R', hR'E, rfl⟩
      (le_iSup_of_le ?_ (le_of_eq ?_)))
    · rw [rectangleIco_joinRect]
      exact ⟨hxR', hx2⟩
    · rw [rectangleIco_joinRect]
      exact (average_mul_indicator_splitPoint hBm hB0 hBtop hfm).symm
  -- The logarithmic integral of `f ⊗ 1_{Q''}` is that of `f` times `|Q''|`.
  have hint : ∫⁻ x, ENNReal.ofReal (logPowerOrlicz α (|F x| / lam)) = I * volume B := by
    have hpt : ∀ x, ENNReal.ofReal (logPowerOrlicz α (|F x| / lam)) =
        ENNReal.ofReal (logPowerOrlicz α (|f (splitPoint d x).1| / lam)) *
          B.indicator (fun _ => (1 : ℝ≥0∞)) (splitPoint d x).2 := by
      intro x
      by_cases hx : (splitPoint d x).2 ∈ B <;> simp [hF_def, hx, logPowerOrlicz]
    have hΦ : Measurable fun u : ℝ => logPowerOrlicz α u := by
      unfold logPowerOrlicz
      fun_prop
    have hG : AEMeasurable (fun x' => ENNReal.ofReal (logPowerOrlicz α (|f x'| / lam)))
        volume :=
      (hΦ.comp_aemeasurable
        ((continuous_abs.measurable.comp_aemeasurable hfm).div_const lam)).ennreal_ofReal
    simp_rw [hpt]
    have h := setLIntegral_splitPoint_mul (d := d) (A' := Set.univ) (A'' := Set.univ)
      (H := B.indicator fun _ => (1 : ℝ≥0∞)) (hG.restrict)
      (measurable_const.indicator hBm).aemeasurable
    rw [Set.univ_prod_univ, Set.preimage_univ, Measure.restrict_univ, Measure.restrict_univ,
      Measure.restrict_univ, lintegral_indicator_const hBm, one_mul] at h
    exact h
  have h := (measure_mono hlevel).trans (hK F hF lam hlam)
  rw [volume_splitPoint_preimage, hint] at h
  have h' : volume B * volume L ≤ volume B * (ENNReal.ofReal K * I) :=
    calc volume B * volume L = volume L * volume B := mul_comm _ _
      _ ≤ ENNReal.ofReal K * (I * volume B) := h
      _ = volume B * (ENNReal.ofReal K * I) := by ring
  exact (ENNReal.mul_le_mul_iff_right hB0 hBtop).1 h'

end FixedFactors

section IncomparableSlab

variable {k n : ℕ}

/-- If `E'` is incomparable, the rectangles `R' × Q''`, `R' ∈ E'`, with fixed factors `Q''` in
the last `n` blocks exclude a strict pattern on every set of `k + 1` coordinates. A set meeting
one of the last `n` coordinates excludes the all-plus pattern there, since the factor is fixed.
The only other set is that of the first `k + 1` coordinates, and strict containment in all of
them would make one member of `E'` properly contain another. -/
theorem excludesOnSubsets_joinRect {d : Fin (k + 1 + n) → ℕ}
    {E' : Set (Rectangle (firstDims d))} (hE' : Incomparable E') (Q'' : Rectangle (lastDims d)) :
    ExcludesOnSubsets ((fun R' => joinRect d R' Q'') '' E') k := by
  intro A hA
  have h10 : (1 : SignType) ≠ 0 := by decide
  refine ⟨fun _ => 1, fun _ _ => h10, ?_⟩
  by_cases hfix : ∃ i ∈ A, k + 1 ≤ (i : ℕ)
  · obtain ⟨i, hiA, hik⟩ := hfix
    refine excludesPattern_of_fixedFactor (F := {i | k + 1 ≤ (i : ℕ)})
      (Q := joinRect d (fun _ => default) Q'') ?_ ⟨i, hiA, hik, h10⟩
    rintro _ ⟨R', -, rfl⟩ i hi
    induction i using Fin.addCases with
    | left i =>
      have := i.2
      simp only [Set.mem_ofPred_eq, Fin.val_castAdd] at hi
      omega
    | right j => simp only [joinRect_natAdd]
  · push Not at hfix
    -- Every one of the first `k + 1` coordinates lies in `A`.
    have hall : ∀ i : Fin (k + 1), Fin.castAdd n i ∈ A := by
      intro i
      by_contra hi
      have hsub : A.image (fun i : Fin (k + 1 + n) => (i : ℕ)) ⊆
          (Finset.range (k + 1)).erase i := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
        refine Finset.mem_erase.2 ⟨fun h => hi ?_, Finset.mem_range.2 (hfix j hj)⟩
        have hj' : j = Fin.castAdd n i := Fin.ext h
        exact hj' ▸ hj
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ Fin.val_injective,
        Finset.card_erase_of_mem (Finset.mem_range.2 i.2), Finset.card_range, hA] at hcard
      omega
    rintro _ ⟨R', hR', rfl⟩ _ ⟨S', hS', rfl⟩ - h
    have hplus : ∀ i : Fin (k + 1), cubeIco (R' i) ⊂ cubeIco (S' i) := by
      intro i
      have h1 := h _ (hall i)
      simp only [factorSign] at h1
      split_ifs at h1 with h2 h3
      · unfold FactorSSubset at h2
        rwa [joinRect_castAdd, joinRect_castAdd] at h2
    have hRS : R' = S' := hE' R' hR' S' hS'
      (rectangle_subset_iff.2 fun i => cubeIco_subset_iff.1 (hplus i).subset)
    subst hRS
    exact ssubset_irrefl _ (hplus 0)

end IncomparableSlab

/-- **Coordinate-subset endpoint from the incomparable endpoint** (proof of
the maximal bounds under coordinate exclusions, endpoint part, in arbitrary block dimensions). Write
`m = (k + 1) + n`. An endpoint estimate for the coordinate-subset class, uniform over grids,
applies to the families `E' × Q''` with `E'` incomparable in the first `k + 1` blocks and `Q''`
fixed standard grid cubes in the last `n` blocks (`excludesOnSubsets_joinRect`), and fixing the
cubes transfers it to `E'` (`endpointEstimate_of_joinRect`). So it would give a uniform endpoint
estimate for incomparable families in `k + 1` parameters with the same power, which
`IncomparableEndpointLowerBlocks` excludes for `α < k`. -/
theorem subsetExclusionEndpointLowerBlocksOfIncomparable :
    SubsetExclusionEndpointLowerBlocksOfIncomparable := by
  intro hInc m d k hk1 hkm hd α hα hαk ⟨K, hK⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = k + 1 + n := ⟨m - (k + 1), by omega⟩
  refine hInc (k + 1) (firstDims d) (by omega) (fun i => hd _) α hα
    (by push_cast; linarith) ⟨K, fun G' E' hE' hinc => ?_⟩
  -- Fixed standard grid cubes of side `1` in the last `n` blocks.
  choose Q'' hQ'' _ using fun j : Fin n =>
    (_root_.Zygmund.DyadicFamilies.EstimateImplications.standardHalfOpenGrid (lastDims d j)).covers 0 0
  -- The product of the grids `G'` in the first `k + 1` blocks with the standard grids.
  let G : ∀ i, HalfOpenGrid (d i) := fun i =>
    Fin.addCases (motive := fun i => HalfOpenGrid (d i)) G'
      (fun j => _root_.Zygmund.DyadicFamilies.EstimateImplications.standardHalfOpenGrid (lastDims d j)) i
  have hsub : (fun R' => joinRect d R' Q'') '' E' ⊆ halfOpenGridRectangles G := by
    rintro _ ⟨R', hR', rfl⟩ i
    induction i using Fin.addCases with
    | left i =>
      obtain ⟨l, hl⟩ := hE' hR' i
      refine ⟨l, ?_⟩
      simp only [G, Fin.addCases_left, joinRect_castAdd]
      exact hl
    | right j =>
      refine ⟨0, ?_⟩
      simp only [G, Fin.addCases_right, joinRect_natAdd]
      exact hQ'' j
  exact endpointEstimate_of_joinRect Q''
    (hK G _ hsub (excludesOnSubsets_joinRect hinc Q''))

end

end Zygmund.DyadicFamilies.HalfOpen.Witnesses
