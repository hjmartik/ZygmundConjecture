module

public import Zygmund.Slicing.SingletonAndIndependentSideStatements
public import Zygmund.Slicing.WeightedEndpoint
public import Zygmund.FixedFamily.ProductFactors.TensorUpper
public import Zygmund.ChangeOfMeasure.MeasureBoundary
public import Zygmund.FixedFamily.Selection
public import Zygmund.Weights.RectangularWeights
public import Zygmund.Weights.FiniteExhaustion
public import Zygmund.Weights.DistributionComparison

/-!
# Adjoining an independent side

The endpoint bound after adjoining an independent side follows from the overlap moments
on selected slices. We use half-open dyadic rectangles and `dμ = ϱ dx` with `ϱ` locally integrable and positive almost everywhere.

Let `E'` be a family of half-open dyadic rectangles in the first `m - 1` factors with the
Lebesgue bound `‖M_{E'}‖_{L^p → L^p} ≤ B (p')^β` for `1 < p ≤ 2`, and let `ϱ` satisfy
the uniform rectangular weight condition on complementary slices with `j = m`.

* **Slice maximal bound.** For almost every `t` the slice density `ϱ(·, t)` has rectangular
  `A_s` characteristic at most `A`. The change of measure,
  applied directly to the family `E'` in the first `m - 1` factors with the slice weight
  (`weightedMaximalTransfer_fixed`, valid for every number of factors), gives
  `‖M_{E', μ_t}‖_{L^p(μ_t) → L^p(μ_t)} ≤ C (p')^β` for all `1 < p < ∞`, with one constant
  for all block dimensions of a given total dimension (`exists_weightedSliceMaximal_direct`,
  uniformity by `Zygmund.DyadicFamilies.Slicing.exists_uniform_of_dims`).
* **Selected slices.** For a Córdoba–Fefferman selection `G` from `E' × 𝒟^m`, each slice
  `G_t` lies in `E'` (`sliceFamilyIco_subset`) and is `η`-sparse for `μ_t`,
  `η = 2^{-s} A^{-1}`, for almost every `t` (`selectedSliceSparse`).
* **Strong bound to overlap.** Strong-to-sparse duality
  (`eLpNorm_setOverlap_le_of_maximalBound`, through
  `Zygmund.DyadicFamilies.HalfOpen.Factors.TensorUpper.sparseMoment_of_strongBound_all_p`) gives
  `η ‖h_{G_t}‖_{L^q(μ_t)} ≤ ‖M_{E', μ_t}‖_{L^{q'} → L^{q'}} μ_t(sh G_t)^{1/q} ≤ C q^β μ_t(sh G_t)^{1/q}`,
  which is the overlap moment estimate on selected slices with constant `C/η`.
* The selected-slice moment estimate now gives the endpoint bound (`selectedSliceEndpoint`).

Boundary conventions. The change of measure and the slice maximal bound concern the maximal
operators of the `(lower, upper]` rectangles: in the slice maximal bound the half-open
Lebesgue hypothesis on `E'` is converted to the `(lower, upper]` hypothesis
(`Zygmund.DyadicFamilies.Continuous.strongBound_rectangleIco_iff`, the family being countable), and its
conclusion remains a `MaximalBound` for the `(lower, upper]` maximal operator. Half-open
statements are recovered only in the strong-to-overlap step: on each slice, for the measure
`μ_t ≪ dx'`, the half-open and the `(lower, upper]` rectangles differ by null sets, so
half-open sparse pieces give sparse pieces inside the `(lower, upper]` rectangles
(`Zygmund.DyadicFamilies.HalfOpen.MeasureComparison.measureSparse_of_setSparse_rectangleIco`), the overlaps agree
almost everywhere and the shadows have the same measure.
-/

open MeasureTheory Set
open scoped ENNReal

public section

namespace Zygmund.SingletonSlices

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification
open Zygmund.DyadicFamilies.FixedFamily Zygmund.DyadicFamilies

noncomputable section

namespace IndependentSide

/-! ## The family `E' × 𝒟^m` and its slices -/

section Family

variable {n : ℕ} {d : Fin (n + 1) → ℕ}

/-- `E' × 𝒟^m` is the product family `E' × H` of `Zygmund.FixedFamily.ProductFactors.TensorUpper` with
`H` the set of all cubes of `𝒟^m`. This identification is not used in the proof of
`independentSideEndpoint`. -/
theorem independentSideFamily_eq_productFamily
    (E' : Set (Rectangle (fun i : Fin n => d i.castSucc))) (Dm : CubeGrid (d (Fin.last n))) :
    independentSideFamily E' Dm =
      _root_.Zygmund.DyadicFamilies.HalfOpen.Factors.TensorUpper.productFamily E'
        (_root_.Zygmund.DyadicFamilies.HalfOpen.Factors.TensorUpper.allGridCubes Dm) :=
  rfl

/-- If `E'` consists of products of cubes of the first `m - 1` grids, then `E' × 𝒟^m`
consists of products of cubes of all `m` grids. -/
theorem independentSideFamily_subset_gridRectangles {D : ∀ i, CubeGrid (d i)}
    {E' : Set (Rectangle (fun i : Fin n => d i.castSucc))}
    (hE' : E' ⊆ gridRectangles (fun i : Fin n => D i.castSucc)) :
    independentSideFamily E' (D (Fin.last n)) ⊆ gridRectangles D := by
  intro R hR i
  induction i using Fin.lastCases with
  | last => exact hR.2
  | cast i => exact hE' hR.1 i

/-- Each slice of a subfamily of `E' × 𝒟^m` lies in `E'`: the slice `G_t` consists of the
first `m - 1` factors `I'` of the members `I ∈ G`, and `I' ∈ E'` by definition of the family. -/
theorem sliceFamilyIco_subset {E' : Set (Rectangle (fun i : Fin n => d i.castSucc))}
    {Dm : CubeGrid (d (Fin.last n))} {G : Set (Rectangle d)}
    (hG : G ⊆ independentSideFamily E' Dm) (t : Fin (d (Fin.last n)) → ℝ) :
    sliceFamilyIco G t ⊆ E' := by
  rintro _ ⟨R, ⟨hR, -⟩, rfl⟩
  exact (hG hR).1

end Family

/-! ## Change of measure in any number of parameters

The change of measure applies in any number of factors. We use it for `E'` in the
first `m - 1` factors, which is a one-parameter family when `m = 2`.
To compare the weighted and Lebesgue maximal operators, use Lebesgue measure and
list the rectangles of `F = {R ∈ G : ⟨f⟩^μ_R > λ}` in any order.
Selection in that order gives a `1/2`-sparse
`S ⊆ F` with `sh(F) ⊆ {M_𝒟 1_{sh(S)} ≥ 1/2}`.

The library's level-set comparison `Weighted.weightedMeasure_lt_measureMaximal_le` obtains
`S` from the ordered slice selection `Weighted.cordobaFeffermanSelection` and requires
`1 ≤ n`; so does `Weighted.weightedMaximalComparison_of_fullGrid_reverseHolder` (`2 ≤ m`), which uses it.
Here `exists_fixedSelection_volume` uses the ordered selection
`Zygmund.DyadicFamilies.FixedFamily.orderedHalfSparseSelection`, whose halo containment
holds only almost everywhere. The library's halo step `Weighted.measure_shadow_le_of_halo`
holds for every number of factors but requires the containment everywhere, so the halo step
is restated with an almost-everywhere containment (`measure_shadow_le_of_ae_halo`). The
level-set comparison (`weightedMeasure_lt_measureMaximal_le_fixed`), the passage to all
subfamilies (`eLpNorm_measureMaximal_le_of_subset_fixed`) and the comparison with its
constants (`weightedMaximalComparison_fixed`) are the library's arguments with this selection
and without `1 ≤ n`; they use the library's good pieces `Weighted.exists_goodPiece` and
layer-cake integration `Weighted.eLpNorm_le_of_meas_lt_le`. Finally
`weightedMaximalTransfer_fixed` applies the library's interpolation step
`Weighted.weightedMaximalTransfer_of_comparison`, which holds for every number of factors.
The maximal functions and `MaximalBound` conclusions of this section are those of the
`(lower, upper]` rectangles. -/

section ChangeOfMeasure

/-- The Lebesgue bound `‖M_F‖_{L² → L²} ≤ A` for the maximal operators of the
`(lower, upper]` rectangles of every subfamily `F` of the products of cubes of the grids `D`,
with one constant `A`: the dyadic strong maximal estimate, the case `w = 1`, `s = 2` of the
weighted strong maximal estimate `Weighted.weightedFullGridBoundAtWeightExponent`. This is only used
to meet the `L²` hypothesis of the formal statement of the selection in a prescribed order, whose halo
containment does not depend on it. -/
theorem exists_strongBound_two_of_subset_grid {m : ℕ} {d : Fin m → ℕ} (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i)) :
    ∃ A : ℝ, ∀ F ⊆ gridRectangles D, StrongBound volume rectangle F 2 A := by
  obtain ⟨C, hC⟩ := Weighted.weightedFullGridBoundAtWeightExponent d hd 2 one_lt_two 1
  refine ⟨C, fun F hF f hf => ?_⟩
  have hchar : Weighted.rectangularCharacteristic 2 (fun _ : Point d => (1 : ℝ)) ≤
      ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_one]
    exact Weighted.rectangularCharacteristic_one_le 2
  have h := hC (fun _ => (1 : ℝ)) Weighted.isWeight_one hchar D f hf
  rw [Weighted.weightedMeasure_one] at h
  have hFm : Measurable (setAverageMaximal volume rectangle F f) :=
    measurable_setAverageMaximal ((Weighted.gridRectangles_countable D).mono hF)
      (fun R _ => Weighted.measurableSet_rectangle R) f
  refine le_trans (eLpNorm_mono_eNorm hFm.aestronglyMeasurable fun x => ?_) h
  simp only [eNorm_eq_self]
  exact setAverageMaximal_mono hF f x

/-- For any number of factors, selection in a prescribed order with Lebesgue measure
takes a finite family `F` of products of `(lower, upper]` grid cubes to a
`1/2`-sparse `S` with `sh(F) ⊆ {M_𝒟 1_{sh(S)} ≥ 1/2}` up to a Lebesgue-null set. The members
of `F` are listed in the order of `hF.toFinset.toList`, an arbitrary order, and
`Zygmund.DyadicFamilies.FixedFamily.orderedHalfSparseSelection` is applied to that list; its halo is for the
maximal function of `F`, which is at most `M_𝒟`. -/
theorem exists_fixedSelection_volume {m : ℕ} {d : Fin m → ℕ} (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i)) {F : Set (Rectangle d)} (hFD : F ⊆ gridRectangles D)
    (hF : F.Finite) :
    ∃ S ⊆ F, Sparse (1 / 2) S ∧ ∀ᵐ x ∂volume, x ∈ shadow F →
      1 / 2 ≤ maximal (gridRectangles D) ((shadow S).indicator fun _ => 1) x := by
  classical
  obtain ⟨A, hA⟩ := exists_strongBound_two_of_subset_grid hd D
  set l : List (Rectangle d) := hF.toFinset.toList with hl_def
  have hl : ∀ R, R ∈ l ↔ R ∈ F := fun R => by simp [l]
  have hset : {R | R ∈ l} = F := Set.ext hl
  have hmeas : ∀ R ∈ F, MeasurableSet (rectangle R) ∧ volume (rectangle R) ≠ ⊤ :=
    fun R _ => ⟨Weighted.measurableSet_rectangle R, Weighted.volume_rectangle_ne_top R⟩
  have hex : FiniteExhaustion volume rectangle F := fun _ =>
    ⟨fun _ => F, monotone_const, fun _ => ⟨subset_rfl, hF⟩,
      Filter.Eventually.of_forall fun _ => iSup_const.symm⟩
  obtain ⟨keep, -, hsp, hhalo⟩ := orderedHalfSparseSelection m d volume rectangle F A hmeas hex
    (hA F hFD) l (Finset.nodup_toList _) fun R hR => (hl R).1 hR
  have hSF : {R | R ∈ l ∧ keep R} ⊆ F := fun R (hR : R ∈ l ∧ keep R) => (hl R).1 hR.1
  refine ⟨{R | R ∈ l ∧ keep R}, hSF, hsp, ?_⟩
  have h := (hhalo l.length).1
  rw [List.take_length, hset] at h
  filter_upwards [h] with x hx hxF
  exact (hx hxF).trans (setAverageMaximal_mono (hset ▸ hFD) _ x)

/-- **The halo step** in the proof of the comparison of weighted and Lebesgue maximal operators,
`μ(sh F) ≤ 2^s ‖M_𝒟 1_{sh(S)}‖_{L^s(μ)}^s ≲ μ(sh S)`, with the halo containment required
only up to a Lebesgue-null set (the library's `Weighted.measure_shadow_le_of_halo` requires
it everywhere): for `μ ≪ dx`, if `sh(F) ⊆ {M_𝒟 1_{sh(S)} ≥ 1/2}` almost everywhere and
`‖M_𝒟 1_{sh(S)}‖_{L^s(μ)} ≤ C ‖1_{sh(S)}‖_{L^s(μ)}`, then `μ(sh F) ≤ 2^s C^s μ(sh S)`. Shadows
and maximal functions are those of the `(lower, upper]` rectangles. -/
theorem measure_shadow_le_of_ae_halo {m : ℕ} {d : Fin m → ℕ} {μ : Measure (Point d)}
    (hμ : μ ≪ volume) {𝒟 F S : Set (Rectangle d)} {s C : ℝ} (hs : 0 < s) (hC : 0 ≤ C)
    (hS : S.Countable)
    (hM : eLpNorm (maximal 𝒟 ((shadow S).indicator fun _ => (1 : ℝ))) (ENNReal.ofReal s) μ ≤
      ENNReal.ofReal C * eLpNorm ((shadow S).indicator fun _ => (1 : ℝ)) (ENNReal.ofReal s) μ)
    (hhalo : ∀ᵐ x ∂volume, x ∈ shadow F →
      1 / 2 ≤ maximal 𝒟 ((shadow S).indicator fun _ => 1) x) :
    μ (shadow F) ≤ ENNReal.ofReal (2 ^ s * C ^ s) * μ (shadow S) := by
  have hp0 : ENNReal.ofReal s ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact hs
  have hcheb := meas_ge_le_mul_pow_eLpNorm_eNorm μ hp0 ENNReal.ofReal_ne_top
    (f := maximal 𝒟 ((shadow S).indicator fun _ => (1 : ℝ))) (ε := 1 / 2) (by norm_num)
    (fun h => absurd h (by norm_num))
  simp only [eNorm_eq_self, ENNReal.toReal_ofReal hs.le] at hcheb
  rw [eLpNorm_indicator_const (Weighted.measurableSet_shadow hS).nullMeasurableSet hp0
    ENNReal.ofReal_ne_top, eNorm_one, one_mul, ENNReal.toReal_ofReal hs.le] at hM
  calc μ (shadow F)
      ≤ μ {x | 1 / 2 ≤ maximal 𝒟 ((shadow S).indicator fun _ => 1) x} :=
        measure_mono_ae (hμ.ae_le hhalo)
    _ ≤ (1 / 2)⁻¹ ^ s * eLpNorm (maximal 𝒟 ((shadow S).indicator fun _ => (1 : ℝ)))
          (ENNReal.ofReal s) μ ^ s := hcheb
    _ ≤ (1 / 2)⁻¹ ^ s * (ENNReal.ofReal C * μ (shadow S) ^ (1 / s)) ^ s := by
        gcongr
    _ = ENNReal.ofReal (2 ^ s * C ^ s) * μ (shadow S) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hs.ne', ENNReal.rpow_one,
          ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
          ← ENNReal.ofReal_rpow_of_nonneg hC hs.le,
          ← ENNReal.ofReal_rpow_of_nonneg (by norm_num) hs.le, one_div, inv_inv,
          ENNReal.ofReal_ofNat, mul_assoc]

variable {n : ℕ} {d : Fin (n + 1) → ℕ}

/-- **Level-set comparison for weighted and Lebesgue maximal operators.** For
`dμ = w dx`, every number `n + 1 ≥ 1` of factors and the `(lower, upper]` rectangles, with
the ordered selection (`exists_fixedSelection_volume`): under the weighted
strong maximal bound on `L^s(μ)` (`hSM`), the lower rectangular weight density bound for
measurable pieces `E ⊆ R` with `|E| ≥ |R|/2` (`hpieces`), and the bound
`μ(B) ≤ (η / 2) μ(R)` for measurable `B ⊆ R` with `K |B| ≤ |R|` (`hbad`, from the upper
density bound), every finite `G ⊆ 𝒟` and every `t` satisfy
`μ{M_{G,μ} f > t} ≤ 2^s C^s (η / 2)⁻¹ μ{w⁻¹ M_G(w f) > t / K}`. -/
theorem weightedMeasure_lt_measureMaximal_le_fixed (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i)) {w : Point d → ℝ} (hw : Weighted.IsWeight w)
    {s C η K : ℝ} (hs : 1 < s) (hC : 0 ≤ C) (hη : 0 < η) (hK : 0 < K)
    (hSM : ∀ g : Point d → ℝ, AEMeasurable g volume →
      eLpNorm (maximal (gridRectangles D) g) (ENNReal.ofReal s) (Weighted.weightedMeasure w) ≤
        ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal s) (Weighted.weightedMeasure w))
    (hpieces : ∀ R ∈ gridRectangles D, ∀ E : Set (Point d), MeasurableSet E →
      E ⊆ rectangle R → ENNReal.ofReal (1 / 2) * volume (rectangle R) ≤ volume E →
        ENNReal.ofReal η * Weighted.weightedMeasure w (rectangle R) ≤
          Weighted.weightedMeasure w E)
    (hbad : ∀ R ∈ gridRectangles D, ∀ B : Set (Point d), MeasurableSet B → B ⊆ rectangle R →
      ENNReal.ofReal K * volume B ≤ volume (rectangle R) →
        Weighted.weightedMeasure w B ≤
          ENNReal.ofReal (η / 2) * Weighted.weightedMeasure w (rectangle R))
    {G : Set (Rectangle d)} (hGD : G ⊆ gridRectangles D) (hG : G.Finite) (f : Point d → ℝ)
    (t : ℝ) :
    Weighted.weightedMeasure w
        {x | ENNReal.ofReal t < Weighted.measureMaximal (Weighted.weightedMeasure w) G f x} ≤
      ENNReal.ofReal (2 ^ s * C ^ s * (η / 2)⁻¹) *
        Weighted.weightedMeasure w {x | ENNReal.ofReal (t / K) <
          (ENNReal.ofReal (w x))⁻¹ * maximal G (fun y => w y * f y) x} := by
  set μ := Weighted.weightedMeasure w with hμ
  set T := {x | ENNReal.ofReal (t / K) <
    (ENNReal.ofReal (w x))⁻¹ * maximal G (fun y => w y * f y) x} with hT
  set F := {R | R ∈ G ∧
    ENNReal.ofReal t < Weighted.measureAverage μ R (fun y => ENNReal.ofReal |f y|)} with hFdef
  have hFG : F ⊆ G := fun R hR => hR.1
  have hF : F.Finite := hG.subset hFG
  -- Select from the Lebesgue family in any order.
  obtain ⟨S, hSF, hSsp, hhalo⟩ := exists_fixedSelection_volume hd D (hFG.trans hGD) hF
  have hSfin : S.Finite := hF.subset hSF
  obtain ⟨E, hE, hEdisj⟩ := hSsp
  -- The good pieces.
  have hgood : ∀ R ∈ S, ∃ E' ⊆ E R, MeasurableSet E' ∧
      ENNReal.ofReal (η / 2) * μ (rectangle R) ≤ μ E' ∧
      ∀ x ∈ E', ENNReal.ofReal (w x) ≤
        ENNReal.ofReal K * (μ (rectangle R) / volume (rectangle R)) := by
    intro R hR
    obtain ⟨hEn, hER, hEvol⟩ := hE R hR
    obtain ⟨E₀, hE₀E, hE₀m, hE₀ae⟩ := hEn.exists_measurable_subset_ae_eq
    have hRD : R ∈ gridRectangles D := hGD (hFG (hSF hR))
    have hvol : volume E₀ = volume (E R) := measure_congr hE₀ae
    obtain ⟨E', hE'E₀, hE'm, hE'μ, hE'w⟩ :=
      Weighted.exists_goodPiece hw hη.le hE₀m (hE₀E.trans hER)
        (hpieces R hRD E₀ hE₀m (hE₀E.trans hER) (hvol ▸ hEvol)) (hbad R hRD)
    exact ⟨E', hE'E₀.trans hE₀E, hE'm, hE'μ, hE'w⟩
  choose! E' hE'E hE'm hE'μ hE'w using hgood
  -- On `E*_R`: `w⁻¹ M_G(w f) ≥ ⟨|f|⟩^μ_R / K > t / K`.
  have hlevel : ∀ R ∈ S, E' R ⊆ T := by
    intro R hR x hx
    have hRF := hSF hR
    have hxR : x ∈ rectangle R := (hE R hR).2.1 (hE'E R hR hx)
    refine lt_of_lt_of_le ?_
      (Weighted.measureAverage_div_le_inv_mul_maximal hw hK hRF.1 hxR (hE'w R hR x hx) f)
    rw [ENNReal.ofReal_div_of_pos hK]
    exact ENNReal.div_lt_div_right (ENNReal.ofReal_pos.2 hK).ne' ENNReal.ofReal_ne_top hRF.2
  have hdisj : (↑hSfin.toFinset : Set (Rectangle d)).PairwiseDisjoint E' := by
    intro R hR R' hR' hne
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hR hR'
    exact (hEdisj hR hR' hne).mono (hE'E R hR) (hE'E R' hR')
  have hsh : shadow S = ⋃ R ∈ hSfin.toFinset, rectangle R := by
    rw [Endpoint.shadow_eq_biUnion]
    simp only [Set.Finite.mem_toFinset]
  -- The halo step.
  have hcover : μ (shadow F) ≤ ENNReal.ofReal (2 ^ s * C ^ s) * μ (shadow S) :=
    measure_shadow_le_of_ae_halo (withDensity_absolutelyContinuous _ _) (by linarith) hC
      hSfin.countable
      (hSM _ (measurable_const.indicator
        (Weighted.measurableSet_shadow hSfin.countable)).aemeasurable)
      hhalo
  have hη2 : 0 < η / 2 := by linarith
  calc μ {x | ENNReal.ofReal t < Weighted.measureMaximal μ G f x}
      = μ (shadow F) := by rw [Weighted.setOf_lt_measureMaximal_eq_shadow]
    _ ≤ ENNReal.ofReal (2 ^ s * C ^ s) * μ (shadow S) := hcover
    _ ≤ ENNReal.ofReal (2 ^ s * C ^ s) * ∑ R ∈ hSfin.toFinset, μ (rectangle R) := by
        rw [hsh]
        gcongr
        exact measure_biUnion_finset_le _ _
    _ ≤ ENNReal.ofReal (2 ^ s * C ^ s) *
          ∑ R ∈ hSfin.toFinset, ENNReal.ofReal (η / 2)⁻¹ * μ (E' R) := by
        gcongr with R hR
        exact Weighted.le_ofReal_inv_mul_of_ofReal_mul_le hη2
          (hE'μ R ((Set.Finite.mem_toFinset hSfin).1 hR))
    _ = ENNReal.ofReal (2 ^ s * C ^ s) *
          (ENNReal.ofReal (η / 2)⁻¹ * μ (⋃ R ∈ hSfin.toFinset, E' R)) := by
        rw [← Finset.mul_sum, measure_biUnion_finset hdisj fun R hR =>
          hE'm R ((Set.Finite.mem_toFinset hSfin).1 hR)]
    _ ≤ ENNReal.ofReal (2 ^ s * C ^ s) * (ENNReal.ofReal (η / 2)⁻¹ * μ T) := by
        gcongr
        exact Set.iUnion₂_subset fun R hR => hlevel R ((Set.Finite.mem_toFinset hSfin).1 hR)
    _ = ENNReal.ofReal (2 ^ s * C ^ s * (η / 2)⁻¹) * μ T := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

/-- **The passage to all subfamilies of `𝒟`**, for every number of factors: the
layer-cake integration (`Weighted.eLpNorm_le_of_meas_lt_le`) of the level-set comparison
for finite subfamilies, then increasing finite subfamilies and monotone convergence, giving
`‖M_{G,μ} f‖_{L^p(μ)} ≤ max(2^s C^s (η / 2)⁻¹, 1) K ‖w⁻¹ M_G(w f)‖_{L^p(μ)}` for every
`G ⊆ 𝒟` and `p > 1`. -/
theorem eLpNorm_measureMaximal_le_of_subset_fixed (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i)) {w : Point d → ℝ} (hw : Weighted.IsWeight w)
    {s C η K : ℝ} (hs : 1 < s) (hC : 0 ≤ C) (hη : 0 < η) (hK : 0 < K)
    (hSM : ∀ g : Point d → ℝ, AEMeasurable g volume →
      eLpNorm (maximal (gridRectangles D) g) (ENNReal.ofReal s) (Weighted.weightedMeasure w) ≤
        ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal s) (Weighted.weightedMeasure w))
    (hpieces : ∀ R ∈ gridRectangles D, ∀ E : Set (Point d), MeasurableSet E →
      E ⊆ rectangle R → ENNReal.ofReal (1 / 2) * volume (rectangle R) ≤ volume E →
        ENNReal.ofReal η * Weighted.weightedMeasure w (rectangle R) ≤
          Weighted.weightedMeasure w E)
    (hbad : ∀ R ∈ gridRectangles D, ∀ B : Set (Point d), MeasurableSet B → B ⊆ rectangle R →
      ENNReal.ofReal K * volume B ≤ volume (rectangle R) →
        Weighted.weightedMeasure w B ≤
          ENNReal.ofReal (η / 2) * Weighted.weightedMeasure w (rectangle R))
    {G : Set (Rectangle d)} (hGD : G ⊆ gridRectangles D)
    {p : ℝ} (hp : 1 < p) (f : Point d → ℝ) :
    eLpNorm (Weighted.measureMaximal (Weighted.weightedMeasure w) G f) (ENNReal.ofReal p)
        (Weighted.weightedMeasure w) ≤
      ENNReal.ofReal (max (2 ^ s * C ^ s * (η / 2)⁻¹) 1 * K) *
        eLpNorm (fun x => (ENNReal.ofReal (w x))⁻¹ * maximal G (fun y => w y * f y) x)
          (ENNReal.ofReal p) (Weighted.weightedMeasure w) := by
  -- The finite case: integrate the level-set comparison.
  have hfin : ∀ G' ⊆ gridRectangles D, G'.Finite →
      eLpNorm (Weighted.measureMaximal (Weighted.weightedMeasure w) G' f) (ENNReal.ofReal p)
          (Weighted.weightedMeasure w) ≤
        ENNReal.ofReal (max (2 ^ s * C ^ s * (η / 2)⁻¹) 1 * K) *
          eLpNorm (fun x => (ENNReal.ofReal (w x))⁻¹ * maximal G' (fun y => w y * f y) x)
            (ENNReal.ofReal p) (Weighted.weightedMeasure w) := fun G' hG'D hG' =>
    Weighted.eLpNorm_le_of_meas_lt_le
      (Weighted.measurable_measureMaximal _ hG'.countable f).aemeasurable
      (Weighted.aemeasurable_inv_mul_maximal hw hG'.countable f) (by positivity) hK hp.le
      fun t _ => weightedMeasure_lt_measureMaximal_le_fixed hd D hw hs hC hη hK hSM hpieces
        hbad hG'D hG' f t
  have hGc : G.Countable := (Weighted.gridRectangles_countable D).mono hGD
  rcases G.eq_empty_or_nonempty with rfl | hne
  · have h0 : Weighted.measureMaximal (Weighted.weightedMeasure w) ∅ f = 0 := by
      funext x
      simp [Weighted.measureMaximal]
    rw [h0, eLpNorm_zero]
    exact zero_le
  -- Increasing finite subfamilies `G_N = {e 0, …, e (N - 1)}` exhausting `G`.
  obtain ⟨e, he⟩ := hGc.exists_eq_range hne
  set GN : ℕ → Set (Rectangle d) := fun N => e '' Set.Iio N with hGN
  have hGN_fin : ∀ N, (GN N).Finite := fun N => (Set.finite_Iio N).image e
  have hGN_sub : ∀ N, GN N ⊆ G := by
    rintro N _ ⟨i, -, rfl⟩
    rw [he]
    exact Set.mem_range_self i
  have hGN_mono : Monotone GN := fun N M h => Set.image_mono (Set.Iio_subset_Iio h)
  have hsup : Weighted.measureMaximal (Weighted.weightedMeasure w) G f =
      fun x => ⨆ N, Weighted.measureMaximal (Weighted.weightedMeasure w) (GN N) f x := by
    funext x
    refine le_antisymm ?_ (iSup_le fun N => Weighted.measureMaximal_mono (hGN_sub N) f x)
    refine iSup₂_le fun R hR => iSup_le fun hxR => ?_
    rw [he] at hR
    obtain ⟨i, rfl⟩ := hR
    exact le_iSup_of_le (i + 1)
      (Weighted.measureAverage_le_measureMaximal (G := GN (i + 1))
        (Set.mem_image_of_mem e (Set.mem_Iio.2 (Nat.lt_succ_self i))) hxR f)
  rw [hsup]
  refine Weighted.eLpNorm_iSup_le_of_monotone
    (fun N => Weighted.measurable_measureMaximal _ (hGN_fin N).countable f)
    (fun N M h x => Weighted.measureMaximal_mono (hGN_mono h) f x) (by linarith) fun N => ?_
  refine (hfin (GN N) ((hGN_sub N).trans hGD) (hGN_fin N)).trans ?_
  gcongr 1
  refine eLpNorm_mono_eNorm
    (Weighted.aemeasurable_inv_mul_maximal hw (hGN_fin N).countable f).aestronglyMeasurable
    fun x => ?_
  simp only [eNorm_eq_self]
  gcongr
  exact Weighted.maximal_mono (hGN_sub N) _ x

/-- **Comparison of weighted and Lebesgue maximal operators on the same family** for every number of
factors, from the weighted strong maximal estimate `Weighted.weightedFullGridBoundAtWeightExponent`
and the reverse Hölder inequality `Weighted.rectangularReverseHolderPrinciple`, with the same constants
as `Weighted.weightedMaximalComparison_of_fullGrid_reverseHolder`. -/
theorem weightedMaximalComparison_fixed (d : Fin (n + 1) → ℕ) :
    Weighted.WeightedMaximalComparison d := by
  intro hd s hs A
  obtain ⟨C₀, hC₀⟩ := Weighted.weightedFullGridBoundAtWeightExponent d hd s hs A
  obtain ⟨ε, Crh, hε, hRH'⟩ := Weighted.rectangularReverseHolderPrinciple d hd s hs A
  set C := max C₀ 0 with hCdef
  set η := (1 / 2 : ℝ) ^ s / max A 1 with hηdef
  set K := (2 * max Crh 1 / η) ^ ((1 + ε) / ε) with hKdef
  have hA1 : 0 < max A 1 := lt_of_lt_of_le one_pos (le_max_right A 1)
  have hη : 0 < η := div_pos (Real.rpow_pos_of_pos (by norm_num) s) hA1
  have hK : 0 < K := Real.rpow_pos_of_pos
    (div_pos (mul_pos two_pos (lt_of_lt_of_le one_pos (le_max_right Crh 1))) hη) _
  refine ⟨max (2 ^ s * C ^ s * (η / 2)⁻¹) 1 * K, fun w hw hA D G hGD p hp f _ => ?_⟩
  exact eLpNorm_measureMaximal_le_of_subset_fixed hd D hw hs (le_max_right C₀ 0) hη hK
    (fun g hg => (hC₀ w hw hA D g hg).trans
      (by gcongr; exact le_max_left C₀ 0))
    (fun R hR E hE hER hhalf => Weighted.ofReal_mul_weightedMeasure_le_of_half hw hs hA
      (Weighted.gridRectangles_subset_cubeRectangles D hR) hE hER hhalf)
    (fun R hR B hB hBR hKB => Weighted.weightedMeasure_le_of_reverseHolder hw hε hη
      (hRH' w hw hA R (Weighted.gridRectangles_subset_cubeRectangles D hR)) hB hBR hKB)
    hGD hp f

/-- **Change of measure** for every number `n + 1 ≥ 1` of
factors, for the maximal operators of the `(lower, upper]` rectangles of `G ⊆ 𝒟`: a Lebesgue
bound `‖M_G‖_p ≤ C₀ (p')^k` for `1 < p ≤ 2` gives `‖M_{G,μ}‖_{L^p(μ)} ≤ C (p')^k` for
`1 < p < ∞` and `dμ = w dx` with `[w]_{A_s} ≤ A`, where `C` depends only on `d, s, A, C₀, k`.
This is the library's interpolation step `Weighted.weightedMaximalTransfer_of_comparison`
applied to `weightedMaximalComparison_fixed`. -/
theorem weightedMaximalTransfer_fixed (d : Fin (n + 1) → ℕ) :
    Weighted.WeightedMaximalTransfer d :=
  Weighted.weightedMaximalTransfer_of_comparison d (weightedMaximalComparison_fixed d)
    (Weighted.weightedFullGridBoundAtWeightExponent d) (Weighted.rectangularReverseHolderPrinciple d)

end ChangeOfMeasure

/-! ## The strong bound on the slices -/

/-- **The slice maximal bound** in the proof of the estimates after adjoining an independent side, by
the change of measure (`weightedMaximalTransfer_fixed`) applied directly to the
family `E'` in the first `m - 1` factors with the slice weight `v`. The hypothesis
`‖M_{E'}‖_{L^p → L^p} ≤ B (p')^β` for `1 < p ≤ 2` is for the half-open rectangles and
Lebesgue measure; it is converted to the `(lower, upper]` rectangles by
`Zygmund.DyadicFamilies.Continuous.strongBound_rectangleIco_iff`. The conclusion
`‖M_{E', v dx'}‖_{L^p → L^p} ≤ C (p')^β` for all `1 < p < ∞`, whenever `[v]_{A_s} ≤ A`, is a
`MaximalBound` for the `(lower, upper]` maximal operator. The constant depends only on `m`,
the total dimension `N`, `s`, `A`, `B` and `β` (`Zygmund.DyadicFamilies.Slicing.exists_uniform_of_dims`). -/
theorem exists_weightedSliceMaximal_direct {n : ℕ} (hn : 1 ≤ n) (N : ℕ) (s A B β : ℝ)
    (hs : 1 < s) (hβ : 0 ≤ β) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
      ∀ (D' : ∀ i : Fin n, CubeGrid (d i.castSucc)),
      ∀ E' ⊆ gridRectangles D', StrongEstimate volume rectangleIco E' β B →
        ∀ v : Point (fun i : Fin n => d i.castSucc) → ℝ, Weighted.IsWeight v →
          ApBound s A v →
          ∀ p : ℝ, 1 < p →
            Weighted.MaximalBound (Weighted.weightedMeasure v) E' p (C * (p / (p - 1)) ^ β) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨C, hC⟩ := _root_.Zygmund.DyadicFamilies.Slicing.exists_uniform_of_dims N
    (fun (d : Fin (k + 1 + 1) → ℕ) (C : ℝ) =>
      ∀ (D' : ∀ i : Fin (k + 1), CubeGrid (d i.castSucc))
        (E' : Set (Rectangle (fun i : Fin (k + 1) => d i.castSucc))),
        E' ⊆ gridRectangles D' → StrongEstimate volume rectangle E' β B →
        ∀ v : Point (fun i : Fin (k + 1) => d i.castSucc) → ℝ, Weighted.IsWeight v →
          Weighted.rectangularCharacteristic s v ≤ ENNReal.ofReal A →
          ∀ p : ℝ, 1 < p →
            Weighted.MaximalBound (Weighted.weightedMeasure v) E' p (C * (p / (p - 1)) ^ β))
    (by
      intro d C C' hCC' h D' E' hE' hst v hv hA p hp f hf
      refine (h D' E' hE' hst v hv hA p hp f hf).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_)
        le_rfl)
      exact mul_le_mul_of_nonneg_right hCC'
        (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) β))
    (fun d hd => by
      -- The change of measure in the `k + 1 = m - 1` factors of `E'`.
      obtain ⟨C, hC⟩ := weightedMaximalTransfer_fixed (fun i : Fin (k + 1) => d i.castSucc)
        (fun i => hd i.castSucc) s hs A B β hβ
      exact ⟨C, fun D' E' hE' hst v hv hA p hp =>
        hC D' E' hE' (fun r hr hr2 => hst r hr hr2) v hv hA p hp⟩)
  refine ⟨max C 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro d hd hN D' E' hE' hst v hv hAp p hp f hf
  -- The half-open Lebesgue bound is the `(lower, upper]` bound, the grid family being countable.
  have hst' : StrongEstimate volume rectangle E' β B :=
    (_root_.Zygmund.DyadicFamilies.Continuous.strongBound_rectangleIco_iff Measure.AbsolutelyContinuous.rfl
      ((Weighted.gridRectangles_countable D').mono hE')).1 hst
  refine (hC d hd hN D' E' hE' hst' v hv (Endpoint.apBound_iff_characteristic.1 hAp) p hp f
    hf).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  exact mul_le_mul_of_nonneg_right (le_max_left _ _)
    (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) β)

/-- The measure `v dx` of a locally integrable density is locally finite. -/
theorem isLocallyFiniteMeasure_weightedMeasure {m : ℕ} {d : Fin m → ℕ} {v : Point d → ℝ}
    (hv : LocallyIntegrable v volume) :
    IsLocallyFiniteMeasure (Weighted.weightedMeasure v) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨U, hU, hint⟩ := hv x
  obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.1 hU
  refine ⟨V, hVopen.mem_nhds hxV, ?_⟩
  rw [Weighted.weightedMeasure, withDensity_apply _ hVopen.measurableSet]
  exact (hint.mono_set hVU).lintegral_lt_top

/-- **An alternative slice maximal bound**, with the same conclusion as
`exists_weightedSliceMaximal_direct`, through the product family `E' × {Q}`: lift `E'` by a
single cube in the last factor, extend the slice weight constantly in the last variable,
apply the change of measure in `m` factors and descend by the tensor norm identity
(`Zygmund.DyadicFamilies.HalfOpen.Factors.TensorUpper.weightedSliceMaximal_of_lebesgueStrong`). -/
theorem exists_weightedSliceMaximal {n : ℕ} (hn : 1 ≤ n) (N : ℕ) (s A B β : ℝ) (hs : 1 < s)
    (hβ : 0 ≤ β) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
      ∀ (D' : ∀ i : Fin n, CubeGrid (d i.castSucc)),
      ∀ E' ⊆ gridRectangles D', StrongEstimate volume rectangleIco E' β B →
        ∀ v : Point (fun i : Fin n => d i.castSucc) → ℝ, Weighted.IsWeight v →
          ApBound s A v →
          ∀ p : ℝ, 1 < p →
            Weighted.MaximalBound (Weighted.weightedMeasure v) E' p (C * (p / (p - 1)) ^ β) := by
  obtain ⟨C, hC⟩ := _root_.Zygmund.DyadicFamilies.Slicing.exists_uniform_of_dims N
    (fun (d : Fin (n + 1) → ℕ) (C : ℝ) =>
      ∀ (D' : ∀ i : Fin n, CubeGrid (d i.castSucc))
        (E' : Set (Rectangle (fun i : Fin n => d i.castSucc))),
        E' ⊆ gridRectangles D' → StrongEstimate volume rectangle E' β B →
        ∀ v : Point (fun i : Fin n => d i.castSucc) → ℝ, Weighted.IsWeight v →
          Weighted.rectangularCharacteristic s v ≤ ENNReal.ofReal A →
          ∀ p : ℝ, 1 < p →
            Weighted.MaximalBound (Weighted.weightedMeasure v) E' p (C * (p / (p - 1)) ^ β))
    (by
      intro d C C' hCC' h D' E' hE' hst v hv hA p hp f hf
      refine (h D' E' hE' hst v hv hA p hp f hf).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_)
        le_rfl)
      exact mul_le_mul_of_nonneg_right hCC'
        (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) β))
    (fun d hd => by
      obtain ⟨C, -, hC⟩ :=
        _root_.Zygmund.DyadicFamilies.HalfOpen.Factors.TensorUpper.weightedSliceMaximal_of_lebesgueStrong hn d hd
          s A B β hs hβ
      exact ⟨C, hC⟩)
  refine ⟨max C 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro d hd hN D' E' hE' hst v hv hAp p hp f hf
  -- The half-open Lebesgue bound is the `(lower, upper]` bound, the grid family being countable.
  have hst' : StrongEstimate volume rectangle E' β B :=
    (_root_.Zygmund.DyadicFamilies.Continuous.strongBound_rectangleIco_iff Measure.AbsolutelyContinuous.rfl
      ((Weighted.gridRectangles_countable D').mono hE')).1 hst
  refine (hC d hd hN D' E' hE' hst' v hv (Endpoint.apBound_iff_characteristic.1 hAp) p hp f
    hf).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  exact mul_le_mul_of_nonneg_right (le_max_left _ _)
    (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) β)

/-- **From the strong bound to sparse overlap** for a locally
finite measure `ν ≪ dx`. The hypothesis `‖M_{E,ν}‖_{L^p(ν) → L^p(ν)} ≤ C (p')^β` for all
`1 < p < ∞` is a `MaximalBound` for the `(lower, upper]` maximal operator; the sparseness of
`G` and the conclusion concern the half-open rectangles. Every finite `G ⊆ E` that is
`η`-sparse for `ν` satisfies
`η ‖h_G‖_{L^q(ν)} ≤ ‖M_{E,ν}‖_{L^{q'} → L^{q'}} ν(sh G)^{1/q} ≤ C q^β ν(sh G)^{1/q}`, that is,
`‖h_G‖_{L^q(ν)} ≤ (C/η) q^β ν(sh G)^{1/q}` for `1 < q < ∞`. The duality argument for the
`(lower, upper]` rectangles is `Zygmund.DyadicFamilies.HalfOpen.Factors.TensorUpper.sparseMoment_of_strongBound_all_p`;
the half-open sparse pieces, overlap and shadow are compared with the `(lower, upper]` ones up
to `ν`-null sets. -/
theorem eLpNorm_setOverlap_le_of_maximalBound {m : ℕ} {d : Fin m → ℕ} {ν : Measure (Point d)}
    (hνfin : IsLocallyFiniteMeasure ν) (hν : ν ≪ volume) {E : Set (Rectangle d)}
    (hE : E.Countable)
    {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 ≤ β)
    (hmax : ∀ p : ℝ, 1 < p → Weighted.MaximalBound ν E p (C * (p / (p - 1)) ^ β))
    {G : Set (Rectangle d)} (hGE : G ⊆ E) (hG : G.Finite) {η : ℝ} (hη : 0 < η)
    (hsp : SetSparse ν rectangleIco η G) {q : ℝ} (hq : 1 < q) :
    eLpNorm (setOverlap rectangleIco G) (ENNReal.ofReal q) ν ≤
      ENNReal.ofReal (C / η * q ^ β) * ν (setShadow rectangleIco G) ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  have hqne : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq0).ne'
  have hGc : G.Countable := hG.countable
  -- The passage from strong L^p to sparse overlap for the `(lower, upper]` rectangles: `‖η h_G‖_q ≤ C q^β ν(sh G)^{1/q}`.
  have hmom := _root_.Zygmund.DyadicFamilies.HalfOpen.Factors.TensorUpper.sparseMoment_of_strongBound_all_p ν hE hC hβ
    hmax hGE hG hη (_root_.Zygmund.DyadicFamilies.HalfOpen.MeasureComparison.measureSparse_of_setSparse_rectangleIco hν hsp)
    hq
  have hmul : eLpNorm (fun x => ENNReal.ofReal η * overlap G x) (ENNReal.ofReal q) ν =
      ENNReal.ofReal η * eLpNorm (overlap G) (ENNReal.ofReal q) ν := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqne ENNReal.ofReal_ne_top
        ((Weighted.measurable_overlap hGc).const_mul _).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hqne ENNReal.ofReal_ne_top
        (Weighted.measurable_overlap hGc).aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le]
    simp only [eNorm_eq_self]
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
  rw [hmul] at hmom
  -- The half-open overlap and shadow agree with the `(lower, upper]` ones up to `ν`-null sets.
  rw [eLpNorm_congr_ae (_root_.Zygmund.DyadicFamilies.HalfOpen.MeasureComparison.setOverlap_rectangleIco_ae_eq hν hGc),
    measure_congr (_root_.Zygmund.DyadicFamilies.HalfOpen.MeasureComparison.setShadow_rectangleIco_ae_eq hν hGc)]
  have hinv : ENNReal.ofReal η⁻¹ * ENNReal.ofReal η = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hη.le), inv_mul_cancel₀ hη.ne', ENNReal.ofReal_one]
  calc eLpNorm (overlap G) (ENNReal.ofReal q) ν
      = ENNReal.ofReal η⁻¹ * (ENNReal.ofReal η * eLpNorm (overlap G) (ENNReal.ofReal q) ν) := by
        rw [← mul_assoc, hinv, one_mul]
    _ ≤ ENNReal.ofReal η⁻¹ * (ENNReal.ofReal (C * q ^ β) * ν (shadow G) ^ (1 / q)) :=
        mul_le_mul' le_rfl hmom
    _ = ENNReal.ofReal (C / η * q ^ β) * ν (shadow G) ^ (1 / q) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hη.le),
          show η⁻¹ * (C * q ^ β) = C / η * q ^ β by ring]

/-- The weighted maximal bound on slices after adjoining an independent side: for `m = n + 1 ≥ 2`
there is a constant `C > 0` depending only on `n, N, s, A, B, β` with
`‖M_{E', v dx'}‖_{L^p → L^p} ≤ C (p')^β` for `1 < p < ∞`, for every `E'` with the Lebesgue
bound `B (p')^β` on `1 < p ≤ 2` and every weight `v` with `[v]_{A_s} ≤ A`. The Lebesgue
hypothesis is for the half-open rectangles; the conclusion is a `MaximalBound` for the
`(lower, upper]` maximal operator. -/
def UniformWeightedSliceMaximalBounds : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ N : ℕ, ∀ s A B β : ℝ, 1 < s → 0 ≤ β →
    ∃ C : ℝ, 0 < C ∧ ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
      ∀ (D' : ∀ i : Fin n, CubeGrid (d i.castSucc)),
      ∀ E' ⊆ gridRectangles D', StrongEstimate volume rectangleIco E' β B →
        ∀ v : Point (fun i : Fin n => d i.castSucc) → ℝ, Weighted.IsWeight v →
          ApBound s A v →
          ∀ p : ℝ, 1 < p →
            Weighted.MaximalBound (Weighted.weightedMeasure v) E' p (C * (p / (p - 1)) ^ β)

end IndependentSide

/-! ## The estimates after adjoining an independent side -/

/-- **Adjoining an independent side using a slice maximal bound**.

If `A ≤ 0`, no positive weight satisfies the slice bound (`Endpoint.pos_of_sliceApBound`,
applied to a positive representative). Otherwise put `η = 2^{-s} A^{-1}` and let `C₀` be the
slice maximal constant. For a selection `G`
from a finite `F ⊆ E' × 𝒟^m`, and almost every `t`, the slice `G_t ⊆ E'` is `η`-sparse for
`μ_t` (`selectedSliceSparse`), `μ_t` is `v dx'` for the slice `v` of a positive representative
of `ϱ`, which satisfies `[v]_{A_s} ≤ A`, and the passage from strong L^p to sparse overlap gives
`‖h_{G_t}‖_{L^q(μ_t)} ≤ (C₀/η) q^β μ_t(sh G_t)^{1/q}` for every `q ≥ 2`. This is
the required slice moment bound with `B = C₀/η`. Integrating these moments gives
the endpoint estimate with the same power `β`. -/
theorem independentSideEndpoint_of_sliceMaximal (hmax : IndependentSide.UniformWeightedSliceMaximalBounds) :
    IndependentSideEndpoint := by
  intro n hn N s A B β hs hβ
  by_cases hA : 0 < A
  swap
  · refine ⟨0, fun d hd hN D hD E' hE' hstr w hwpos hw hslice => ?_⟩
    obtain ⟨hr, hsr, -⟩ := Endpoint.positiveRepresentative_slice_data hwpos hw hslice
    exact absurd (Endpoint.pos_of_sliceApBound hs hr.1 hr.2 hsr) hA
  -- The slice maximal bound (the change of measure), uniform in the dimensions.
  obtain ⟨C₀, hC₀, hC₀max⟩ := hmax n hn N s A B β hs hβ
  set η : ℝ := (2 : ℝ) ^ (-s) * A⁻¹ with hη_def
  have hη : 0 < η := mul_pos (Real.rpow_pos_of_pos two_pos _) (inv_pos.2 hA)
  -- The endpoint from overlap on the selected slices with the moment constant `C₀/η`.
  obtain ⟨C, hC⟩ := selectedSliceEndpoint n hn N s A (C₀ / η) β hs (div_pos hC₀ hη) hβ
  refine ⟨C, fun d hd hN D hD E' hE' hstr w hwpos hw hslice => ?_⟩
  have hfam := IndependentSide.independentSideFamily_subset_gridRectangles (D := D) hE'
  refine hC d hd hN D hD w hwpos hw hslice _ hfam ?_
  -- The overlap moment estimate on selected slices for every selection.
  intro F hF hFfin G hsel q hq
  have hsparse := selectedSliceSparse n hn d hd s A hs D hD w hwpos hw hslice F G
    (hF.trans hfam) hsel
  obtain ⟨hGF, -, -, -⟩ := hsel
  have hGfin : G.Finite := hFfin.subset hGF
  have hE'c : E'.Countable := (Weighted.gridRectangles_countable _).mono hE'
  obtain ⟨hr, hsr, -⟩ := Endpoint.positiveRepresentative_slice_data hwpos hw hslice
  have he : Weighted.positiveRepresentative w =ᵐ[volume] w :=
    Weighted.positiveRepresentative_ae_eq hwpos
  filter_upwards [hsparse, hsr, Endpoint.ae_locallyIntegrable_slice hr.2,
    Endpoint.ae_slice_ae_eq he] with t hsp hAp hloc heq
  -- On the slice, `μ_t = v dx'` with `v` the slice of the positive representative.
  set v : Point (fun i : Fin n => d i.castSucc) → ℝ :=
    fun x' => Weighted.positiveRepresentative w (appendLastPoint x' t) with hv_def
  have hμt : sliceMeasure w t = Weighted.weightedMeasure v :=
    (withDensity_congr_ae (heq.fun_comp ENNReal.ofReal)).symm
  have hv : Weighted.IsWeight v := ⟨fun _ => hr.1 _, hloc⟩
  rw [hμt] at hsp ⊢
  -- The passage from strong L^p to sparse overlap on the slice, with `G_t ⊆ E'`.
  exact IndependentSide.eLpNorm_setOverlap_le_of_maximalBound
    (IndependentSide.isLocallyFiniteMeasure_weightedMeasure hloc)
    (withDensity_absolutelyContinuous _ _) hE'c hC₀.le hβ
    (hC₀max d hd hN _ E' hE' hstr v hv hAp)
    (IndependentSide.sliceFamilyIco_subset (hGF.trans hF) t)
    (sliceFamilyIco_finite hGfin t) hη hsp (by linarith)

/-- Adjoining an independent side. Apply the change of measure to the projected family
with the slice weight. -/
theorem independentSideEndpoint : IndependentSideEndpoint :=
  independentSideEndpoint_of_sliceMaximal fun _ hn N s A B β hs hβ =>
    IndependentSide.exists_weightedSliceMaximal_direct hn N s A B β hs hβ

/-- The endpoint after adjoining an independent side, using the slice maximal bound on the product family
`E' × {Q}` (`IndependentSide.exists_weightedSliceMaximal`). -/
theorem independentSideEndpoint_of_productLift : IndependentSideEndpoint :=
  independentSideEndpoint_of_sliceMaximal fun _ hn N s A B β hs hβ =>
    IndependentSide.exists_weightedSliceMaximal hn N s A B β hs hβ

end

end Zygmund.SingletonSlices
