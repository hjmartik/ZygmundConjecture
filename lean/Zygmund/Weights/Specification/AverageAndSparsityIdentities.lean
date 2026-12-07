module

public import Zygmund.Weights.Specification.Statements
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Weighted averages and sparsity

For Lebesgue measure, `measureMaximal` and `MeasureSparse` agree with
`maximal` and `Sparse`. The average is zero on rectangles of zero
measure. Grid rectangles are products of cubes and each coordinate
box has positive finite Lebesgue measure.

The constant weight `1` gives Lebesgue measure and has rectangular
characteristic at most `1` for every `s > 1`. The uniform estimates for
`[w]_{A_s} ≤ A` apply to each fixed rectangular `A_∞` weight by
choosing one such `s` and taking `A = [w]_{A_s}`.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.Weighted

open Zygmund.RectangleGeometry

variable {m : ℕ} {d : Fin m → ℕ}

/-! ## Lebesgue measure and the common definitions -/

theorem measureMaximal_volume (G : Set (Rectangle d)) (f : Point d → ℝ) :
    measureMaximal volume G f = maximal G f :=
  rfl

theorem measureSparse_volume_iff (eta : ℝ) (G : Set (Rectangle d)) :
    MeasureSparse volume eta G ↔ Sparse eta G :=
  Iff.rfl

theorem maximalBound_volume_iff (G : Set (Rectangle d)) (p B : ℝ) :
    MaximalBound volume G p B ↔
      ∀ f : Point d → ℝ, AEMeasurable f volume →
        eLpNorm (maximal G f) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal p) volume :=
  Iff.rfl

/-- The average `⟨F⟩^μ_R` vanishes when `μ(R) = 0`. -/
theorem measureAverage_of_measure_eq_zero {μ : Measure (Point d)} {R : Rectangle d}
    (hR : μ (rectangle R) = 0) (F : Point d → ℝ≥0∞) : measureAverage μ R F = 0 := by
  have h : (μ.restrict (rectangle R)) = 0 := Measure.restrict_eq_zero.mpr hR
  simp [measureAverage, h]

/-! ## Rectangles as coordinate boxes -/

/-- A rectangle is the coordinate box whose scalar coordinate with block index `i` and
position `j` ranges over `((R i).lower j, (R i).upper j]`. -/
theorem rectangle_eq_pi (R : Rectangle d) :
    rectangle R = Set.univ.pi fun k : Fin (∑ i, d i) =>
      Set.Ioc ((R (finSigmaFinEquiv.symm k).1).lower (finSigmaFinEquiv.symm k).2)
        ((R (finSigmaFinEquiv.symm k).1).upper (finSigmaFinEquiv.symm k).2) := by
  ext x
  simp only [rectangle, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies,
    Set.mem_Ioc]
  constructor
  · intro h k
    have := h (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2
    simpa using this
  · intro h i j
    have := h (finSigmaFinEquiv ⟨i, j⟩)
    rw [Equiv.symm_apply_apply] at this
    exact this

theorem measurableSet_rectangle (R : Rectangle d) : MeasurableSet (rectangle R) := by
  rw [rectangle_eq_pi]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc

theorem volume_rectangle (R : Rectangle d) :
    volume (rectangle R) = ∏ k : Fin (∑ i, d i),
      ENNReal.ofReal ((R (finSigmaFinEquiv.symm k).1).upper (finSigmaFinEquiv.symm k).2 -
        (R (finSigmaFinEquiv.symm k).1).lower (finSigmaFinEquiv.symm k).2) := by
  rw [rectangle_eq_pi, Real.volume_pi_Ioc]

theorem volume_rectangle_ne_zero (R : Rectangle d) : volume (rectangle R) ≠ 0 := by
  rw [volume_rectangle]
  refine Finset.prod_ne_zero_iff.mpr fun k _ => ?_
  rw [Ne, ENNReal.ofReal_eq_zero, not_le, sub_pos]
  exact (R _).lower_lt_upper _

theorem volume_rectangle_ne_top (R : Rectangle d) : volume (rectangle R) ≠ ⊤ := by
  rw [volume_rectangle]
  exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top

/-- Grid rectangles are products of cubes. -/
theorem gridRectangles_subset_cubeRectangles (D : ∀ i, CubeGrid (d i)) :
    gridRectangles D ⊆ cubeRectangles d := by
  intro R hR i j j'
  obtain ⟨k, hk⟩ := hR i
  rw [(D i).side_length k (R i) hk j, (D i).side_length k (R i) hk j']

/-! ## The constant weight -/

theorem weightedMeasure_one : weightedMeasure (fun _ : Point d => (1 : ℝ)) = volume := by
  simp [weightedMeasure]

theorem isWeight_one : IsWeight (fun _ : Point d => (1 : ℝ)) :=
  ⟨fun _ => one_pos, locallyIntegrable_const 1⟩

theorem measureAverage_volume_one (R : Rectangle d) :
    measureAverage volume R (fun _ => 1) = 1 := by
  simp only [measureAverage, lintegral_const, Measure.restrict_apply_univ, one_mul]
  exact ENNReal.div_self (volume_rectangle_ne_zero R) (volume_rectangle_ne_top R)

theorem rectangularCharacteristic_one_le (s : ℝ) :
    rectangularCharacteristic s (fun _ : Point d => (1 : ℝ)) ≤ 1 := by
  refine iSup₂_le fun R _ => ?_
  simp only [Real.one_rpow, ENNReal.ofReal_one, measureAverage_volume_one, ENNReal.one_rpow,
    mul_one, le_refl]

theorem rectangularAp_one {s : ℝ} (hs : 1 < s) :
    RectangularAp s (fun _ : Point d => (1 : ℝ)) :=
  ⟨hs, isWeight_one, (rectangularCharacteristic_one_le s).trans_lt ENNReal.one_lt_top⟩

/-! ## Dependence on a fixed weight

The uniform estimates have one constant for all weights with
`[w]_{A_s} ≤ A`. For a fixed rectangular `A_s` weight take
`A = [w]_{A_s}`. -/

theorem characteristic_le_ofReal_toReal {s : ℝ} {w : Point d → ℝ}
    (hw : RectangularAp s w) :
    rectangularCharacteristic s w ≤ ENNReal.ofReal (rectangularCharacteristic s w).toReal := by
  rw [ENNReal.ofReal_toReal hw.2.2.ne]

theorem WeightedMaximalComparison.of_rectangularAInfty (h : WeightedMaximalComparison d)
    (hd : ∀ i, 0 < d i) {w : Point d → ℝ} (hw : RectangularAInfty w) :
    ∃ C : ℝ, ∀ (D : ∀ i, CubeGrid (d i)) (G : Set (Rectangle d)), G ⊆ gridRectangles D →
      ∀ p : ℝ, 1 < p → ∀ f : Point d → ℝ, AEMeasurable f (weightedMeasure w) →
        eLpNorm (measureMaximal (weightedMeasure w) G f) (ENNReal.ofReal p)
            (weightedMeasure w) ≤
          ENNReal.ofReal C *
            eLpNorm (fun x => (ENNReal.ofReal (w x))⁻¹ * maximal G (fun y => w y * f y) x)
              (ENNReal.ofReal p) (weightedMeasure w) := by
  obtain ⟨s, hw'⟩ := hw
  obtain ⟨C, hC⟩ := h hd s hw'.1 (rectangularCharacteristic s w).toReal
  exact ⟨C, hC w hw'.2.1 (characteristic_le_ofReal_toReal hw')⟩

theorem WeightedMaximalTransfer.of_rectangularAInfty (h : WeightedMaximalTransfer d)
    (hd : ∀ i, 0 < d i) {w : Point d → ℝ} (hw : RectangularAInfty w) (C₀ k : ℝ)
    (hk : 0 ≤ k) :
    ∃ C : ℝ, ∀ (D : ∀ i, CubeGrid (d i)) (G : Set (Rectangle d)), G ⊆ gridRectangles D →
      (∀ p : ℝ, 1 < p → p ≤ 2 → MaximalBound volume G p (C₀ * (p / (p - 1)) ^ k)) →
      ∀ p : ℝ, 1 < p → MaximalBound (weightedMeasure w) G p (C * (p / (p - 1)) ^ k) := by
  obtain ⟨s, hw'⟩ := hw
  obtain ⟨C, hC⟩ := h hd s hw'.1 (rectangularCharacteristic s w).toReal C₀ k hk
  exact ⟨C, fun D G hG hM => hC D G hG hM w hw'.2.1 (characteristic_le_ofReal_toReal hw')⟩

theorem WeightedWeaklyIncomparableMaximal.of_rectangularAInfty
    (h : WeightedWeaklyIncomparableMaximal d) (hm : 2 ≤ m) (hd : ∀ i, 0 < d i)
    {w : Point d → ℝ} (hw : RectangularAInfty w) :
    ∃ C : ℝ, ∀ (D : ∀ i, CubeGrid (d i)) (G : Set (Rectangle d)), G ⊆ gridRectangles D →
      WeaklyIncomparable G → ∀ p : ℝ, 1 < p →
        MaximalBound (weightedMeasure w) G p (C * (p / (p - 1)) ^ ((m : ℝ) - 1)) := by
  obtain ⟨s, hw'⟩ := hw
  obtain ⟨C, hC⟩ := h hm hd s hw'.1 (rectangularCharacteristic s w).toReal
  exact ⟨C, hC w hw'.2.1 (characteristic_le_ofReal_toReal hw')⟩

theorem WeightedSparseOverlap.of_rectangularAInfty (h : WeightedSparseOverlap d)
    (hm : 2 ≤ m) (hd : ∀ i, 0 < d i) {w : Point d → ℝ} (hw : RectangularAInfty w) :
    ∃ C c : ℝ, 0 < c ∧
      ∀ (D : ∀ i, CubeGrid (d i)) (G : Set (Rectangle d)), G ⊆ gridRectangles D →
      WeaklyIncomparable G →
      ∀ eta : ℝ, 0 < eta → eta ≤ 1 → MeasureSparse (weightedMeasure w) eta G →
        (∀ q : ℝ, 1 ≤ q →
          eLpNorm (overlap G) (ENNReal.ofReal q) (weightedMeasure w) ≤
            ENNReal.ofReal (C * eta⁻¹ * q ^ ((m : ℝ) - 1)) *
              weightedMeasure w (shadow G) ^ (1 / q)) ∧
        ∫⁻ x in shadow G,
            exp (ENNReal.ofReal c * (ENNReal.ofReal eta * overlap G x) ^ (1 / ((m : ℝ) - 1)))
              ∂(weightedMeasure w) ≤
          ENNReal.ofReal C * weightedMeasure w (shadow G) := by
  obtain ⟨s, hw'⟩ := hw
  obtain ⟨C, c, hc, hC⟩ := h hm hd s hw'.1 (rectangularCharacteristic s w).toReal
  exact ⟨C, c, hc, hC w hw'.2.1 (characteristic_le_ofReal_toReal hw')⟩

/-! ## Weights positive almost everywhere

A locally integrable function `w` that is positive almost everywhere
has an everywhere positive representative. The function
`positiveRepresentative w` equals `w` where `w > 0` and equals `1`
elsewhere. The two functions give the same characteristic, density
measure, maximal functions and norms, so the estimates hold with the
same constants. -/

/-- The positive representative: `w` where `w > 0`, and `1` elsewhere. -/
noncomputable def positiveRepresentative (w : Point d → ℝ) : Point d → ℝ :=
  fun x => if 0 < w x then w x else 1

theorem positiveRepresentative_pos (w : Point d → ℝ) (x : Point d) :
    0 < positiveRepresentative w x := by
  unfold positiveRepresentative
  split_ifs with h
  · exact h
  · exact one_pos

theorem positiveRepresentative_ae_eq {w : Point d → ℝ} (hw : ∀ᵐ x, 0 < w x) :
    positiveRepresentative w =ᵐ[volume] w := by
  filter_upwards [hw] with x hx
  simp [positiveRepresentative, hx]

theorem isWeight_positiveRepresentative {w : Point d → ℝ} (hw : ∀ᵐ x, 0 < w x)
    (hloc : LocallyIntegrable w volume) : IsWeight (positiveRepresentative w) :=
  ⟨positiveRepresentative_pos w, hloc.congr (positiveRepresentative_ae_eq hw).symm⟩

theorem measureAverage_congr_ae {μ : Measure (Point d)} {R : Rectangle d}
    {F F' : Point d → ℝ≥0∞} (h : F =ᵐ[μ] F') :
    measureAverage μ R F = measureAverage μ R F' := by
  simp only [measureAverage]
  rw [lintegral_congr_ae (ae_restrict_of_ae h)]

theorem measureMaximal_congr_ae {μ : Measure (Point d)} (G : Set (Rectangle d))
    {f f' : Point d → ℝ} (h : f =ᵐ[μ] f') : measureMaximal μ G f = measureMaximal μ G f' := by
  funext x
  unfold measureMaximal
  refine iSup_congr fun R => iSup_congr fun _ => iSup_congr fun _ => measureAverage_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hy]

theorem maximal_congr_ae (G : Set (Rectangle d)) {f f' : Point d → ℝ}
    (h : f =ᵐ[volume] f') : maximal G f = maximal G f' := by
  rw [← measureMaximal_volume, ← measureMaximal_volume, measureMaximal_congr_ae G h]

theorem weightedMeasure_congr_ae {w w' : Point d → ℝ} (h : w =ᵐ[volume] w') :
    weightedMeasure w = weightedMeasure w' := by
  unfold weightedMeasure
  refine withDensity_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

theorem rectangularCharacteristic_congr_ae (s : ℝ) {w w' : Point d → ℝ}
    (h : w =ᵐ[volume] w') : rectangularCharacteristic s w = rectangularCharacteristic s w' := by
  unfold rectangularCharacteristic
  refine iSup_congr fun R => iSup_congr fun _ => ?_
  have h1 : measureAverage volume R (fun x => ENNReal.ofReal (w x)) =
      measureAverage volume R (fun x => ENNReal.ofReal (w' x)) :=
    measureAverage_congr_ae (by filter_upwards [h] with x hx; rw [hx])
  have h2 : measureAverage volume R (fun x => ENNReal.ofReal (w x ^ (-(s - 1)⁻¹))) =
      measureAverage volume R (fun x => ENNReal.ofReal (w' x ^ (-(s - 1)⁻¹))) :=
    measureAverage_congr_ae (by filter_upwards [h] with x hx; rw [hx])
  rw [h1, h2]

/-- The right side of the same-family comparison is unchanged, as an element of
`L^p(μ)`, when `w` is replaced by an almost everywhere equal function. -/
theorem comparison_rhs_congr_ae {w w' : Point d → ℝ} (h : w =ᵐ[volume] w')
    (G : Set (Rectangle d)) (f : Point d → ℝ) (p : ℝ≥0∞) :
    eLpNorm (fun x => (ENNReal.ofReal (w x))⁻¹ * maximal G (fun y => w y * f y) x) p
        (weightedMeasure w) =
      eLpNorm (fun x => (ENNReal.ofReal (w' x))⁻¹ * maximal G (fun y => w' y * f y) x) p
        (weightedMeasure w') := by
  have hmax : maximal G (fun y => w y * f y) = maximal G (fun y => w' y * f y) :=
    maximal_congr_ae G (by filter_upwards [h] with y hy; rw [hy])
  rw [← weightedMeasure_congr_ae h, hmax]
  refine eLpNorm_congr_ae ?_
  have hac : weightedMeasure w ≪ volume := withDensity_absolutelyContinuous _ _
  filter_upwards [hac.ae_le h] with x hx
  rw [hx]

/-! ### Source-facing forms for weights positive almost everywhere -/

theorem WeightedMaximalComparison.of_ae_pos (h : WeightedMaximalComparison d)
    (hd : ∀ i, 0 < d i) (s : ℝ) (hs : 1 < s) (A : ℝ) :
    ∃ C : ℝ, ∀ w : Point d → ℝ, (∀ᵐ x, 0 < w x) → LocallyIntegrable w volume →
      rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, CubeGrid (d i)) (G : Set (Rectangle d)), G ⊆ gridRectangles D →
      ∀ p : ℝ, 1 < p → ∀ f : Point d → ℝ, AEMeasurable f (weightedMeasure w) →
        eLpNorm (measureMaximal (weightedMeasure w) G f) (ENNReal.ofReal p)
            (weightedMeasure w) ≤
          ENNReal.ofReal C *
            eLpNorm (fun x => (ENNReal.ofReal (w x))⁻¹ * maximal G (fun y => w y * f y) x)
              (ENNReal.ofReal p) (weightedMeasure w) := by
  obtain ⟨C, hC⟩ := h hd s hs A
  refine ⟨C, fun w hw hloc hA D G hG p hp f hf => ?_⟩
  have he := positiveRepresentative_ae_eq hw
  have hμ := weightedMeasure_congr_ae he
  have hchar := rectangularCharacteristic_congr_ae s he
  rw [← comparison_rhs_congr_ae he G f, ← hμ]
  rw [← hμ] at hf
  exact hC _ (isWeight_positiveRepresentative hw hloc) (hchar ▸ hA) D G hG p hp f hf

theorem WeightedMaximalTransfer.of_ae_pos (h : WeightedMaximalTransfer d)
    (hd : ∀ i, 0 < d i) (s : ℝ) (hs : 1 < s) (A C₀ k : ℝ) (hk : 0 ≤ k) :
    ∃ C : ℝ, ∀ (D : ∀ i, CubeGrid (d i)) (G : Set (Rectangle d)), G ⊆ gridRectangles D →
      (∀ p : ℝ, 1 < p → p ≤ 2 → MaximalBound volume G p (C₀ * (p / (p - 1)) ^ k)) →
      ∀ w : Point d → ℝ, (∀ᵐ x, 0 < w x) → LocallyIntegrable w volume →
      rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ p : ℝ, 1 < p → MaximalBound (weightedMeasure w) G p (C * (p / (p - 1)) ^ k) := by
  obtain ⟨C, hC⟩ := h hd s hs A C₀ k hk
  refine ⟨C, fun D G hG hM w hw hloc hA p hp => ?_⟩
  have he := positiveRepresentative_ae_eq hw
  rw [← weightedMeasure_congr_ae he]
  exact hC D G hG hM _ (isWeight_positiveRepresentative hw hloc)
    (rectangularCharacteristic_congr_ae s he ▸ hA) p hp

theorem WeightedWeaklyIncomparableMaximal.of_ae_pos (h : WeightedWeaklyIncomparableMaximal d)
    (hm : 2 ≤ m) (hd : ∀ i, 0 < d i) (s : ℝ) (hs : 1 < s) (A : ℝ) :
    ∃ C : ℝ, ∀ w : Point d → ℝ, (∀ᵐ x, 0 < w x) → LocallyIntegrable w volume →
      rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, CubeGrid (d i)) (G : Set (Rectangle d)), G ⊆ gridRectangles D →
      WeaklyIncomparable G → ∀ p : ℝ, 1 < p →
        MaximalBound (weightedMeasure w) G p (C * (p / (p - 1)) ^ ((m : ℝ) - 1)) := by
  obtain ⟨C, hC⟩ := h hm hd s hs A
  refine ⟨C, fun w hw hloc hA D G hG hwi p hp => ?_⟩
  have he := positiveRepresentative_ae_eq hw
  rw [← weightedMeasure_congr_ae he]
  exact hC _ (isWeight_positiveRepresentative hw hloc)
    (rectangularCharacteristic_congr_ae s he ▸ hA) D G hG hwi p hp

/-- The endpoint-facing bounds extend to weights positive almost everywhere. -/
theorem WeightedOverlapBound.of_ae_pos {s A C c : ℝ} (h : WeightedOverlapBound d s A C c)
    (w : Point d → ℝ) (hw : ∀ᵐ x, 0 < w x) (hloc : LocallyIntegrable w volume)
    (hA : rectangularCharacteristic s w ≤ ENNReal.ofReal A)
    (D : ∀ i, CubeGrid (d i)) (G : Set (Rectangle d)) (hG : G ⊆ gridRectangles D)
    (hwi : WeaklyIncomparable G) (eta : ℝ) (heta : 0 < eta) (heta1 : eta ≤ 1)
    (hsp : MeasureSparse (weightedMeasure w) eta G) :
    (∀ q : ℝ, 1 ≤ q →
      eLpNorm (overlap G) (ENNReal.ofReal q) (weightedMeasure w) ≤
        ENNReal.ofReal (C * eta⁻¹ * q ^ ((m : ℝ) - 1)) *
          weightedMeasure w (shadow G) ^ (1 / q)) ∧
    ∫⁻ x in shadow G,
        exp (ENNReal.ofReal c * (ENNReal.ofReal eta * overlap G x) ^ (1 / ((m : ℝ) - 1)))
          ∂(weightedMeasure w) ≤
      ENNReal.ofReal C * weightedMeasure w (shadow G) := by
  have he := positiveRepresentative_ae_eq hw
  have hμ := weightedMeasure_congr_ae he
  rw [← hμ] at hsp ⊢
  exact h _ (isWeight_positiveRepresentative hw hloc)
    (rectangularCharacteristic_congr_ae s he ▸ hA) D G hG hwi eta heta heta1 hsp

theorem WeightedSparseOverlap.of_ae_pos (h : WeightedSparseOverlap d) (hm : 2 ≤ m)
    (hd : ∀ i, 0 < d i) (s : ℝ) (hs : 1 < s) (A : ℝ) :
    ∃ C c : ℝ, 0 < c ∧ ∀ w : Point d → ℝ, (∀ᵐ x, 0 < w x) → LocallyIntegrable w volume →
      rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, CubeGrid (d i)) (G : Set (Rectangle d)), G ⊆ gridRectangles D →
      WeaklyIncomparable G →
      ∀ eta : ℝ, 0 < eta → eta ≤ 1 → MeasureSparse (weightedMeasure w) eta G →
        (∀ q : ℝ, 1 ≤ q →
          eLpNorm (overlap G) (ENNReal.ofReal q) (weightedMeasure w) ≤
            ENNReal.ofReal (C * eta⁻¹ * q ^ ((m : ℝ) - 1)) *
              weightedMeasure w (shadow G) ^ (1 / q)) ∧
        ∫⁻ x in shadow G,
            exp (ENNReal.ofReal c * (ENNReal.ofReal eta * overlap G x) ^ (1 / ((m : ℝ) - 1)))
              ∂(weightedMeasure w) ≤
          ENNReal.ofReal C * weightedMeasure w (shadow G) := by
  obtain ⟨C, c, hc, hC⟩ := h hm hd s hs A
  exact ⟨C, c, hc, fun w hw hloc hA => hC.of_ae_pos w hw hloc hA⟩

end Zygmund.Weighted
