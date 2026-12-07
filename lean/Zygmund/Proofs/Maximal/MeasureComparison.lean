module

import Zygmund.Proofs.GridConversions
public import Zygmund.Specification.WeightedComparison
public import Zygmund.Specification.ContinuousTransfer
public import Zygmund.Proofs.RectangularCharacteristic
import Zygmund.Slicing.IndependentSideEndpoint
import Zygmund.Weights.Specification.AverageAndSparsityIdentities
import Zygmund.Measures.Reflection
import Zygmund.Measures.Weighted
import Zygmund.Weights.SetDensity
import Zygmund.Continuous.Slicing.SlicingUpper

/-! # Rectangular densities and weighted maximal comparison

The estimates compare rectangle averages for a density with the corresponding Lebesgue averages.
-/

open MeasureTheory BoxIntegral
open scoped BigOperators Classical ENNReal

namespace Zygmund.Proofs

open Zygmund.Specification

/-- The comparison on the same half-open family for every number of coordinate blocks. -/
public theorem weightedMaximalComparison : WeightedMaximalComparison := by
  intro m N hm s A hs
  have ⟨n, hmn⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  subst m
  let P (d : Fin (n + 1) → ℕ) (C : ℝ) : Prop :=
    ∀ w : Point d → ℝ, IsWeight w → ApBound s A w →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (G : Set (Rectangle d)), G ⊆ halfOpenGridRectangles D →
    ∀ p : ℝ, 1 < p → ∀ f : Point d → ℝ, LocallyIntegrable f (weightedMeasure w) →
      eLpNorm (setAverageMaximal (weightedMeasure w) rectangleIco G f) (ENNReal.ofReal p)
          (weightedMeasure w) ≤
        ENNReal.ofReal C * eLpNorm (fun x => (ENNReal.ofReal (w x))⁻¹ *
          setAverageMaximal volume rectangleIco G (w * f) x) (ENNReal.ofReal p) (weightedMeasure w)
  have hmono (d : Fin (n + 1) → ℕ) (C C' : ℝ) (hle : C ≤ C') (hC : P d C) : P d C' :=
    fun w hw hwA D G hG p hp f hf => (hC w hw hwA D G hG p hp f hf).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal hle) le_rfl)
  obtain ⟨C, hC⟩ := Zygmund.DyadicFamilies.Slicing.exists_uniform_of_dims N P hmono (fun d hd => by
    obtain ⟨C, h⟩ := Zygmund.Weighted.WeightedMaximalComparison.of_ae_pos
      (Zygmund.SingletonSlices.IndependentSide.weightedMaximalComparison_fixed d) hd s hs A
    refine ⟨C, fun w hw hwA D G hG p hp f hf => ?_⟩
    let D' := fun i => (D i).toProofGrid.toCubeGrid
    have hc := (Zygmund.Weighted.gridRectangles_countable D').mono hG
    have hμ : weightedMeasure w ≪ volume := withDensity_absolutelyContinuous _ _
    have hL := Zygmund.DyadicFamilies.Continuous.setAverageMaximal_rectangleIco_ae_eq_measureMaximal hμ hc f
    have hR := (Zygmund.DyadicFamilies.Continuous.setAverageMaximal_rectangleIco_ae_eq_measureMaximal
      Measure.AbsolutelyContinuous.rfl hc (w * f)).filter_mono hμ.ae_le
    have hprod := hR.mono fun x hx => congrArg ((ENNReal.ofReal (w x))⁻¹ * ·) hx
    change eLpNorm (Zygmund.Endpoint.Specification.setAverageMaximal
      (weightedMeasure w) Zygmund.RectangleGeometry.rectangleIco G f) _ _ ≤
      _ * eLpNorm (fun x => (ENNReal.ofReal (w x))⁻¹ *
        Zygmund.Endpoint.Specification.setAverageMaximal volume
          Zygmund.RectangleGeometry.rectangleIco G (w * f) x) _ _
    rw [eLpNorm_congr_ae hL, eLpNorm_congr_ae hprod, Zygmund.Weighted.measureMaximal_volume]
    exact h w hw.2 hw.1 ((rectangularCharacteristic_eq_library _ _).ge.trans hwA)
      D' G hG p hp f hf.aestronglyMeasurable.aemeasurable)
  refine ⟨max C 1, lt_max_of_lt_right zero_lt_one, ?_⟩
  intro d hd hN D G hG w hw hwA p hp f hf
  exact hmono d C _ (le_max_left _ _) (hC d hd hN) w hw hwA D G hG p hp f hf

private theorem openRectangle_ae_eq {m : ℕ} {d : Fin m → ℕ} {μ : Measure (Point d)}
    (hμ : μ ≪ volume) (R : Rectangle d) :
    openRectangle R =ᵐ[μ] Zygmund.RectangleGeometry.rectangle R := by
  change Zygmund.DyadicFamilies.Continuous.openRectangle R =ᵐ[μ] _
  rw [Zygmund.DyadicFamilies.Continuous.openRectangle_eq_interior]
  exact Zygmund.Endpoint.interior_rectangle_ae_eq_rectangle hμ R

private theorem open_weighted_ratios {m : ℕ} {d : Fin m → ℕ} {w : Point d → ℝ}
    {R : Rectangle d} {E : Set (Point d)} (hER : E ⊆ openRectangle R)
    (hE : NullMeasurableSet E volume) :
    ∃ F ⊆ Zygmund.RectangleGeometry.rectangle R, MeasurableSet F ∧
      volume E / volume (openRectangle R) =
        volume F / volume (Zygmund.RectangleGeometry.rectangle R) ∧
      weightedMeasure w E / weightedMeasure w (openRectangle R) =
        weightedMeasure w F / weightedMeasure w (Zygmund.RectangleGeometry.rectangle R) := by
  let F := toMeasurable volume E ∩ Zygmund.RectangleGeometry.rectangle R
  have hμ : weightedMeasure w ≪ volume := withDensity_absolutelyContinuous _ _
  have hAE : E =ᵐ[(volume : Measure (Point d))] F := by
    exact (Set.inter_eq_left.mpr hER : E ∩ openRectangle R = E) ▸
      hE.toMeasurable_ae_eq.symm.inter (openRectangle_ae_eq Measure.AbsolutelyContinuous.rfl R)
  refine ⟨F, Set.inter_subset_right, (measurableSet_toMeasurable _ _).inter
    (Zygmund.Weighted.measurableSet_rectangle R), ?_, ?_⟩
  · rw [measure_congr hAE, measure_congr (openRectangle_ae_eq Measure.AbsolutelyContinuous.rfl R)]
  · rw [measure_congr (hAE.filter_mono hμ.ae_le), measure_congr (openRectangle_ae_eq hμ R)]

/-- The lower density bound on a product of open cubes, with the actual characteristic. -/
public theorem rectangularLowerDensity {m : ℕ} {d : Fin m → ℕ} {s A : ℝ} (hs : 1 < s)
    {w : Point d → ℝ} (hw : IsWeight w) (hA : ApBound s A w)
    {R : Rectangle d} (hR : R ∈ cubeRectangles d) {E : Set (Point d)}
    (hER : E ⊆ openRectangle R) (hE : NullMeasurableSet E volume) :
    (rectangularCharacteristic s w)⁻¹ * (volume E / volume (openRectangle R)) ^ s ≤
      weightedMeasure w E / weightedMeasure w (openRectangle R) := by
  let v := Zygmund.Weighted.positiveRepresentative w
  have hv := Zygmund.Weighted.isWeight_positiveRepresentative hw.2 hw.1
  have he := Zygmund.Weighted.positiveRepresentative_ae_eq hw.2
  have hμ := Zygmund.Weighted.weightedMeasure_congr_ae he
  have hchar := (Zygmund.Weighted.rectangularCharacteristic_congr_ae s he).trans
    (rectangularCharacteristic_eq_library s w).symm
  have hb : Zygmund.Weighted.rectangularCharacteristic s v ≠ ⊤ :=
    (hchar.le.trans hA |>.trans_lt ENNReal.ofReal_lt_top).ne
  have hl := Zygmund.Weighted.volume_div_rpow_le_rectangularCharacteristic_mul hv hs
    (R := R) hR (Zygmund.Weighted.measurableSet_rectangle R) (Set.Subset.rfl)
  rw [ENNReal.div_self (Zygmund.Weighted.volume_rectangle_ne_zero R)
    (Zygmund.Weighted.volume_rectangle_ne_top R), ENNReal.one_rpow,
    ENNReal.div_self (Zygmund.Weighted.weightedMeasure_rectangle_ne_zero hv R)
      (Zygmund.Weighted.weightedMeasure_rectangle_ne_top hv.2 R), mul_one] at hl
  obtain ⟨F, hFR, hFm, hvol, hwvol⟩ := open_weighted_ratios (w := w) hER hE
  rw [← hchar, hvol, hwvol]
  change _ ≤ Zygmund.Weighted.weightedMeasure w F /
    Zygmund.Weighted.weightedMeasure w (Zygmund.RectangleGeometry.rectangle R)
  rw [← hμ, ENNReal.inv_mul_le_iff (zero_lt_one.trans_le hl).ne' hb]
  exact Zygmund.Weighted.volume_div_rpow_le_rectangularCharacteristic_mul hv hs hR hFm hFR

/-- Rectangular density comparison with constants uniform at fixed total dimension. -/
public theorem rectangularDensityComparison : RectangularDensityComparison := by
  intro m N _ s A hs
  let P (d : Fin m → ℕ) (C : ℝ) : Prop :=
    1 ≤ C ∧ ∀ w : Point d → ℝ, IsWeight w → ApBound s A w →
      ∀ R ∈ cubeRectangles d, ∀ E ⊆ openRectangle R, NullMeasurableSet E volume →
        weightedMeasure w E / weightedMeasure w (openRectangle R) ≤
          ENNReal.ofReal C * (volume E / volume (openRectangle R)) ^ C⁻¹
  have hmon (d : Fin m → ℕ) (C C' : ℝ) (hle : C ≤ C') (h : P d C) : P d C' := by
    refine ⟨h.1.trans hle, fun w hw hA R hR E hER hE => (h.2 w hw hA R hR E hER hE).trans ?_⟩
    have hratio : volume E / volume (openRectangle R) ≤ 1 := (ENNReal.div_le_div_right (measure_mono hER) _).trans ENNReal.div_self_le_one
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hle)
      (ENNReal.rpow_le_rpow_of_exponent_ge hratio (inv_anti₀ (zero_lt_one.trans_le h.1) hle))
  obtain ⟨C, hC⟩ := Zygmund.DyadicFamilies.Slicing.exists_uniform_of_dims N P hmon (fun d hd => by
    obtain ⟨ε, B, hε, hB⟩ := Zygmund.DyadicFamilies.HalfOpen.Measures.rectangularReverseHolderPrinciple_of_cubeReverseHolder
      d (Zygmund.DyadicFamilies.HalfOpen.Measures.cubeReverseHolder _) hd s hs A
    let δ := ε / (1 + ε)
    let C := max (max B 1) δ⁻¹
    have hC : 1 ≤ C := (le_max_right B 1).trans (le_max_left _ _)
    have hδ : 0 < δ := div_pos hε (by linarith)
    have hexp : C⁻¹ ≤ δ := by
      rw [← inv_inv δ]
      exact inv_anti₀ (inv_pos.mpr hδ) (le_max_right _ _)
    refine ⟨C, hC, fun w hw hA R hR E hER hE => ?_⟩
    let v := Zygmund.Weighted.positiveRepresentative w
    have hv := Zygmund.Weighted.isWeight_positiveRepresentative hw.2 hw.1
    have he := Zygmund.Weighted.positiveRepresentative_ae_eq hw.2
    have hμ := Zygmund.Weighted.weightedMeasure_congr_ae he
    have hchar := (Zygmund.Weighted.rectangularCharacteristic_congr_ae s he).trans
      (rectangularCharacteristic_eq_library s w).symm
    obtain ⟨F, hFR, hFm, hvol, hwvol⟩ := open_weighted_ratios (w := w) hER hE
    have hcoef : B ≤ C := (le_max_left _ _).trans (le_max_left _ _)
    have hratio : volume F / volume (Zygmund.RectangleGeometry.rectangle R) ≤ 1 :=
      (ENNReal.div_le_div_right (measure_mono hFR) _).trans ENNReal.div_self_le_one
    rw [hvol, hwvol]
    change Zygmund.Weighted.weightedMeasure w F / Zygmund.Weighted.weightedMeasure w _ ≤ _
    rw [← hμ]
    exact (Zygmund.Weighted.weightedMeasure_div_le_of_reverseHolder hv hε
      (hB v hv (hchar.le.trans hA) R hR) hFm hFR).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal hcoef) (ENNReal.rpow_le_rpow_of_exponent_ge hratio hexp)))
  refine ⟨max C 1, (max C 1)⁻¹, lt_max_of_lt_right zero_lt_one,
    inv_pos.mpr (lt_max_of_lt_right zero_lt_one), ?_⟩
  intro d hd hN w hw hA R hR E hER hE
  exact ⟨rectangularLowerDensity hs hw hA hR hER hE, (hmon d C _ (le_max_left _ _)
    (hC d hd hN)).2 w hw hA R hR E hER hE⟩

/-- The lower density bound on the double gives the family doubling constant. -/
public theorem rectangularWeightFamilyDoubling : RectangularWeightFamilyDoubling := by
  intro m d _ s A hs w hw hA S R hR
  let Q : Rectangle d := fun i =>
    ⟨fun j => (3 * (R i).lower j - (R i).upper j) / 2,
     fun j => (3 * (R i).upper j - (R i).lower j) / 2,
     fun j => by linarith [(R i).lower_lt_upper j]⟩
  have hQ : Q ∈ cubeRectangles d := by
    obtain ⟨u, _, hu⟩ := hR
    intro i j k
    dsimp [Q]
    linarith [hu i j, hu i k]
  have hdouble : concentricDilate 2 R = openRectangle Q := by
    ext x
    change (∀ i j, |x (finSigmaFinEquiv (n := d) ⟨i, j⟩) -
      ((R i).lower j + (R i).upper j) / 2| < 2 * (((R i).upper j - (R i).lower j) / 2)) ↔
      _
    constructor
    · intro h i j
      have h' := abs_lt.mp (h i j)
      dsimp [Q]
      constructor <;> linarith [h'.1, h'.2]
    · intro h i j
      have h' := h i j
      dsimp [Q] at h'
      exact abs_lt.mpr ⟨by linarith [h'.1], by linarith [h'.2]⟩
  have hsub : openRectangle R ⊆ openRectangle Q := by
    intro x hx i j
    have hx' := hx i j
    dsimp [Q]
    constructor <;> linarith [hx'.1, hx'.2, (R i).lower_lt_upper j]
  have hmeas : MeasurableSet (openRectangle R) := by
    change MeasurableSet (Zygmund.DyadicFamilies.Continuous.openRectangle R)
    rw [Zygmund.DyadicFamilies.Continuous.openRectangle_eq_interior]
    exact isOpen_interior.measurableSet
  let L : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ ∑ i, d i)
  let K : ℝ≥0∞ := L ^ s
  have hL₀ : L ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hLfinite : L ≠ ⊤ := ENNReal.ofReal_ne_top
  have hK₀ : K ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hL₀) hLfinite).ne'
  have hKfinite : K ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) hLfinite
  have hvol₀ : volume (openRectangle R) ≠ 0 := by
    rw [measure_congr (openRectangle_ae_eq Measure.AbsolutelyContinuous.rfl R)]
    exact Zygmund.Weighted.volume_rectangle_ne_zero R
  have hvolfinite : volume (openRectangle R) ≠ ⊤ := by
    rw [measure_congr (openRectangle_ae_eq Measure.AbsolutelyContinuous.rfl R)]
    exact Zygmund.Weighted.volume_rectangle_ne_top R
  have hvQ : volume (openRectangle Q) ≤ L * volume (openRectangle R) := by
    rw [← hdouble]
    exact Zygmund.DyadicFamilies.HalfOpen.Continuous.SlicingUpper.familyDoubling_volume d
      (scaleRectangles S) R hR
  have hratio : L⁻¹ ≤ volume (openRectangle R) / volume (openRectangle Q) := by
    refine (ENNReal.div_le_div_left hvQ _).trans_eq' ?_
    rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hL₀) (Or.inl hLfinite), mul_assoc,
      ENNReal.inv_mul_cancel hvol₀ hvolfinite, mul_one]
  have hpow : K⁻¹ ≤ (volume (openRectangle R) / volume (openRectangle Q)) ^ s := by
    rw [show K⁻¹ = L⁻¹ ^ s by
      change (L ^ s)⁻¹ = L⁻¹ ^ s
      rw [← ENNReal.rpow_neg, ← ENNReal.rpow_neg_one, ← ENNReal.rpow_mul, neg_one_mul]]
    exact ENNReal.rpow_le_rpow hratio (by linarith)
  have hdensity := (mul_le_mul' le_rfl hpow).trans
    (rectangularLowerDensity hs hw hA hQ hsub hmeas.nullMeasurableSet)
  have hν := Zygmund.Weighted.weightedMeasure_congr_ae
    (Zygmund.Weighted.positiveRepresentative_ae_eq hw.2)
  have hv := Zygmund.Weighted.isWeight_positiveRepresentative hw.2 hw.1
  have hac : weightedMeasure w ≪ volume := withDensity_absolutelyContinuous _ _
  have hμQ₀ : weightedMeasure w (openRectangle Q) ≠ 0 := by
    rw [measure_congr (openRectangle_ae_eq hac Q)]
    change Zygmund.Weighted.weightedMeasure w _ ≠ 0
    rw [← hν]
    exact Zygmund.Weighted.weightedMeasure_rectangle_ne_zero hv Q
  have hμQfin : weightedMeasure w (openRectangle Q) ≠ ⊤ := by
    rw [measure_congr (openRectangle_ae_eq hac Q)]
    change Zygmund.Weighted.weightedMeasure w _ ≠ ⊤
    rw [← hν]
    exact Zygmund.Weighted.weightedMeasure_rectangle_ne_top hv.2 Q
  have hinv : (K * ENNReal.ofReal A)⁻¹ * weightedMeasure w (openRectangle Q) ≤
      weightedMeasure w (openRectangle R) := by
    have hscale : (K * ENNReal.ofReal A)⁻¹ ≤ (rectangularCharacteristic s w)⁻¹ * K⁻¹ := by
      rw [ENNReal.mul_inv (Or.inl hK₀) (Or.inl hKfinite), mul_comm K⁻¹]
      exact mul_le_mul' (ENNReal.inv_le_inv.mpr hA) le_rfl
    exact (mul_le_mul' hscale le_rfl).trans
      ((ENNReal.le_div_iff_mul_le (Or.inl hμQ₀) (Or.inl hμQfin)).mp hdensity)
  have hA₀ : ENNReal.ofReal A ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero, ENNReal.inv_zero, ENNReal.top_mul hμQ₀] at hinv
    exact hμQfin (top_unique (hinv.trans (measure_mono hsub)))
  have hbound := (ENNReal.inv_mul_le_iff (mul_ne_zero hK₀ hA₀)
    (ENNReal.mul_ne_top hKfinite ENNReal.ofReal_ne_top)).mp hinv
  rw [hdouble]
  have hconst : K * ENNReal.ofReal A = ENNReal.ofReal ((2 : ℝ) ^ (((∑ i, d i : ℕ) : ℝ) * s) * A) := by
    unfold K L
    rw [ENNReal.ofReal_rpow_of_pos (show 0 < (2 : ℝ) ^ ∑ i, d i by positivity),
      ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_mul (by positivity)]
  exact hconst ▸ hbound

end Zygmund.Proofs
