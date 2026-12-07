module

public import Zygmund.MaximalEstimates.Dyadic.Statements
public import Zygmund.MaximalEstimates.Dyadic.WeightedTransfer
public import Zygmund.Weights.RectangularWeights
public import Zygmund.MaximalEstimates.Dyadic.Unweighted
public import Zygmund.Measures.Constants

/-!
# Maximal estimates and sparse overlap: change of measure and the weighted maximal estimate

The results of maximal estimates and sparse overlap (the change of measure) for a measure `dμ = ϱ dx` with a
rectangular `A_∞` density, in the forms stated in `Zygmund.MaximalEstimates.Dyadic.Statements`:

* `selection`: the ordered Córdoba–Fefferman selection;
* `rectangularDensity`: the rectangular weight density inequalities;
* `weightedComparison`: comparison of weighted and Lebesgue maximal operators on the same family;
* `weightedTransfer`: the change of measure;
* `weightedMaximal_of_maximalEstimate`: the uniform weighted bounds from the Lebesgue maximal estimate, obtained from the
  unweighted maximal estimate for weakly incomparable families and the change of measure with `β = m - 1`;
* `weightedMaximal`: the uniform weighted bounds from the Lebesgue maximal estimate, with the maximal estimate for weakly incomparable families supplied by
  `Zygmund.DyadicFamilies.Maximal.maximalEstimate`.

The rectangular reverse Hölder inequality used in these four results is obtained as in
the rectangular weight density inequalities: each factor of a product of cubes `R` is dilated so that `R` becomes a
cube, the rescaled density has cube `A_s` characteristic at most `[ϱ]_{A_s}`, and the cube
reverse Hölder inequality of Coifman and Fefferman (`CubeReverseHolder`) applies:

* `rectangularReverseHolderPrinciple_of_cubeReverseHolder`: the dilation argument, from the cube
  inequality on `ℝ^{d_1+⋯+d_m}` to products of cubes;
* `cubeReverseHolder`: the cube inequality itself, as the one-block case of the library's
  rectangular reverse Hölder inequality;
* `weightedTransfer_of_cubeReverseHolder`, `weightedMaximal_of_cubeReverseHolder`: the change
  of measure and the uniform weighted bounds from the Lebesgue maximal estimate for any proof of the cube inequality.

The weighted strong maximal estimate on `L^s(μ)` is `weightedFullGridBoundAtWeightExponent`, proved by iterating the
one-parameter weighted bound over the coordinate blocks.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.HalfOpen.Measures

open Zygmund.RectangleGeometry Zygmund.Weighted

noncomputable section

/-- **Córdoba–Fefferman selection**, for `m = n + 1 ≥ 2`, with slices in
the last coordinate block. The inclusion-maximal members `I_j` of `F` are ordered by
nonincreasing `ℓ(I_j^m)`, and `I_j` is kept exactly when `|A_j| ≤ |I_j'| / 2`. -/
theorem selection : Maximal.Selection := fun _ hn d => cordobaFeffermanSelection hn d

/-! ## Boxes of `ℝ^{d_1+⋯+d_m}` and products of boxes

A box `Q` of `ℝ^N`, `N = d_1 + ⋯ + d_m`, is the product of the boxes `boxFactors Q i` of the
coordinate blocks, and a tuple of block boxes `R` is the box `rectangleBox R` of `ℝ^N`; the
scalar coordinates are listed block by block through `finSigmaFinEquiv`, as in `rectangle`.
A cube of `ℝ^N` is a product of cubes, and for at most one block the converse holds. -/

section Boxes

variable {m : ℕ} {d : Fin m → ℕ}

/-- The factors in the coordinate blocks of a box `Q` of `ℝ^{d_1+⋯+d_m}`. -/
def boxFactors (Q : BoxIntegral.Box (Fin (∑ i, d i))) : Rectangle d := fun i =>
  { lower := fun j => Q.lower (finSigmaFinEquiv ⟨i, j⟩)
    upper := fun j => Q.upper (finSigmaFinEquiv ⟨i, j⟩)
    lower_lt_upper := fun j => Q.lower_lt_upper (finSigmaFinEquiv ⟨i, j⟩) }

/-- The box of `ℝ^{d_1+⋯+d_m}` whose factor in the block `i` is `R i`. -/
def rectangleBox (R : Rectangle d) : BoxIntegral.Box (Fin (∑ i, d i)) where
  lower k := (R (finSigmaFinEquiv.symm k).1).lower (finSigmaFinEquiv.symm k).2
  upper k := (R (finSigmaFinEquiv.symm k).1).upper (finSigmaFinEquiv.symm k).2
  lower_lt_upper k := (R (finSigmaFinEquiv.symm k).1).lower_lt_upper _

theorem rectangleBox_lower_apply (R : Rectangle d) (i : Fin m) (j : Fin (d i)) :
    (rectangleBox R).lower (finSigmaFinEquiv ⟨i, j⟩) = (R i).lower j := by
  have h : finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨i, j⟩ : (i : Fin m) × Fin (d i))) =
      ⟨i, j⟩ := Equiv.symm_apply_apply _ _
  simp only [rectangleBox]
  rw [h]

theorem rectangleBox_upper_apply (R : Rectangle d) (i : Fin m) (j : Fin (d i)) :
    (rectangleBox R).upper (finSigmaFinEquiv ⟨i, j⟩) = (R i).upper j := by
  have h : finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨i, j⟩ : (i : Fin m) × Fin (d i))) =
      ⟨i, j⟩ := Equiv.symm_apply_apply _ _
  simp only [rectangleBox]
  rw [h]

/-- `Q` is the product of its block factors. -/
theorem rectangle_boxFactors (Q : BoxIntegral.Box (Fin (∑ i, d i))) :
    rectangle (boxFactors Q) = (Q : Set (Point d)) := by
  ext x
  simp only [rectangle, Set.mem_ofPred_eq, BoxIntegral.Box.mem_coe, BoxIntegral.Box.mem_def,
    Set.mem_Ioc, boxFactors]
  constructor
  · intro h k
    obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective k
    exact h i j
  · intro h i j
    exact h _

/-- The product of the block boxes `R i` is the box `rectangleBox R`. -/
theorem rectangle_eq_rectangleBox (R : Rectangle d) :
    rectangle R = (rectangleBox R : Set (Point d)) := by
  ext x
  simp only [rectangle, Set.mem_ofPred_eq, BoxIntegral.Box.mem_coe, BoxIntegral.Box.mem_def,
    Set.mem_Ioc]
  constructor
  · intro h k
    obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective k
    rw [rectangleBox_lower_apply, rectangleBox_upper_apply]
    exact h i j
  · intro h i j
    have hk := h (finSigmaFinEquiv ⟨i, j⟩)
    rwa [rectangleBox_lower_apply, rectangleBox_upper_apply] at hk

theorem boxAverage_eq_measureAverage (Q : BoxIntegral.Box (Fin (∑ i, d i)))
    (F : Point d → ℝ≥0∞) : boxAverage Q F = measureAverage volume (boxFactors Q) F := by
  unfold boxAverage measureAverage
  rw [rectangle_boxFactors]

theorem measureAverage_eq_boxAverage (R : Rectangle d) (F : Point d → ℝ≥0∞) :
    measureAverage volume R F = boxAverage (rectangleBox R) F := by
  unfold boxAverage measureAverage
  rw [rectangle_eq_rectangleBox]

/-- A cube of `ℝ^{d_1+⋯+d_m}` is a product of cubes. -/
theorem boxFactors_mem_cubeRectangles {Q : BoxIntegral.Box (Fin (∑ i, d i))}
    (hQ : Q ∈ euclideanCubes (∑ i, d i)) : boxFactors Q ∈ cubeRectangles d :=
  fun i j j' => hQ (finSigmaFinEquiv ⟨i, j⟩) (finSigmaFinEquiv ⟨i, j'⟩)

/-- For at most one block, a product of cubes is a cube. -/
theorem rectangleBox_mem_euclideanCubes (hm : m ≤ 1) {R : Rectangle d}
    (hR : R ∈ cubeRectangles d) : rectangleBox R ∈ euclideanCubes (∑ i, d i) := by
  intro k k'
  obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective k
  obtain ⟨⟨i', j'⟩, rfl⟩ := finSigmaFinEquiv.surjective k'
  have hii : i = i' := Fin.ext (by have := i.isLt; have := i'.isLt; omega)
  subst hii
  rw [rectangleBox_lower_apply, rectangleBox_upper_apply, rectangleBox_lower_apply,
    rectangleBox_upper_apply]
  exact hR i j j'

/-- The unit cube `(0, 1]^N` of `ℝ^N`, the product of the unit cubes of the blocks. -/
theorem rectangleBox_unit_mem_euclideanCubes :
    rectangleBox (fun _ => standardCube 0 0 : Rectangle d) ∈ euclideanCubes (∑ i, d i) := by
  intro k k'
  simp [rectangleBox, standardCube]

end Boxes

/-! ## Dilation of a product of cubes -/

section Dilation

variable {m : ℕ} {d : Fin m → ℕ}

/-- The coordinatewise affine map `affineMap R : y ↦ a + c y`, which carries the unit cube onto
the product of cubes `R`, as a homeomorphism of `ℝ^N`; its inverse is `x ↦ (x - a) / c`. -/
def affineMapHomeomorph (R : Rectangle d) : Point d ≃ₜ Point d where
  toFun := affineMap R
  invFun x k := (x k - affineShift R k) / affineScale R k
  left_inv y := by
    funext k
    simp only [affineMap]
    field_simp [(affineScale_pos R k).ne']
    ring
  right_inv x := by
    funext k
    simp only [affineMap]
    field_simp [(affineScale_pos R k).ne']
    ring
  continuous_toFun :=
    continuous_pi fun k => continuous_const.add (continuous_const.mul (continuous_apply k))
  continuous_invFun :=
    continuous_pi fun k => ((continuous_apply k).sub continuous_const).div_const _

/-- The rescaled density `w ∘ affineMap R` of a locally integrable `w` is locally integrable:
`affineMap R` is a homeomorphism multiplying Lebesgue measure by a finite constant. -/
theorem locallyIntegrable_comp_affineMap (R : Rectangle d) {w : Point d → ℝ}
    (hw : LocallyIntegrable w volume) :
    LocallyIntegrable (fun y => w (affineMap R y)) volume := by
  obtain ⟨K, -, hKt, hmap⟩ := exists_map_affineMap_volume R
  have hK : LocallyIntegrable w (Measure.map (affineMapHomeomorph R) volume) := by
    change LocallyIntegrable w (Measure.map (affineMap R) volume)
    rw [hmap]
    intro x
    obtain ⟨U, hU, hint⟩ := hw x
    refine ⟨U, hU, ?_⟩
    rw [IntegrableOn, Measure.restrict_smul]
    exact Integrable.smul_measure hint hKt
  exact (locallyIntegrable_map_homeomorph (affineMapHomeomorph R)).1 hK

end Dilation

/-! ## The reverse Hölder inequality on products of cubes -/

/-- **Reverse Hölder inequality on products of cubes, by dilation** (the rectangular weight density inequalities,
the upper bound). Let `R` be a product of cubes. The map `affineMap R` carries the unit cube
`(0, 1]^N` onto `R`; equivalently, its inverse dilates each factor of `R` (and translates)
so that `R` becomes a cube. Each cube `Q` of `ℝ^N` is carried to the product of cubes
`affineRect R Q` (each cube pulls back to a product of cubes), and averages are preserved,
`⟨ϱ ∘ affineMap R⟩_Q = ⟨ϱ⟩_{affineRect R Q}`. Hence the rescaled density has cube
characteristic at most `[ϱ]_{A_s}`. The cube reverse Hölder inequality of Coifman and
Fefferman on the unit cube, transported back by the same identity of averages, gives
`⟨ϱ^{1+ε}⟩_R^{1/(1+ε)} ≤ C ⟨ϱ⟩_R`, with the constants `ε, C` of the cube inequality. -/
theorem rectangularReverseHolderPrinciple_of_cubeReverseHolder {m : ℕ} (d : Fin m → ℕ)
    (h : CubeReverseHolder (∑ i, d i)) : Weighted.RectangularReverseHolderPrinciple d := by
  intro _ s hs A
  obtain ⟨ε, C, hε, hRH⟩ := h s hs A
  refine ⟨ε, C, hε, fun w hw hA R hR => ?_⟩
  -- pass to a measurable positive representative `w'` of `w`
  obtain ⟨w', hw'm, hw'0, hw'e⟩ := hw.exists_measurable_pos_ae_eq
  rw [← rectangularCharacteristic_congr_ae s hw'e] at hA
  have hcongr : ∀ p : ℝ, measureAverage volume R (fun x => ENNReal.ofReal (w x ^ p)) =
      measureAverage volume R (fun x => ENNReal.ofReal (w' x ^ p)) := by
    intro p
    unfold measureAverage
    congr 1
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hw'e] with x hx
    rw [hx]
  have hcongr1 : measureAverage volume R (fun x => ENNReal.ofReal (w x)) =
      measureAverage volume R (fun x => ENNReal.ofReal (w' x)) := by
    simpa only [Real.rpow_one] using hcongr 1
  rw [hcongr (1 + ε), hcongr1]
  have hw'loc : LocallyIntegrable w' volume := fun x => by
    obtain ⟨U, hU, hint⟩ := hw.2 x
    exact ⟨U, hU, Integrable.congr hint (ae_restrict_of_ae hw'e.symm)⟩
  -- the rescaled density `v = w' ∘ affineMap R` is a weight on `ℝ^N`
  have hv0 : ∀ y, 0 < w' (affineMap R y) := fun y => hw'0 _
  have hvloc := locallyIntegrable_comp_affineMap R hw'loc
  -- each cube `Q` pulls back to the product of cubes `affineRect R Q`
  have hchar : cubeCharacteristic s (fun y => w' (affineMap R y)) ≤ ENNReal.ofReal A := by
    refine iSup₂_le fun Q hQ => ?_
    rw [boxAverage_eq_measureAverage Q, boxAverage_eq_measureAverage Q,
      measureAverage_comp_affineMap R (boxFactors Q) (F := fun x => ENNReal.ofReal (w' x))
        hw'm.ennreal_ofReal,
      measureAverage_comp_affineMap R (boxFactors Q)
        (F := fun x => ENNReal.ofReal (w' x ^ (-(s - 1)⁻¹))) (hw'm.pow_const _).ennreal_ofReal]
    exact le_trans (le_iSup₂_of_le (affineRect R (boxFactors Q))
      (affineRect_mem_cubeRectangles hR (boxFactors_mem_cubeRectangles hQ)) le_rfl) hA
  -- the cube reverse Hölder inequality on the unit cube, carried back to `R`
  have key := hRH (fun y => w' (affineMap R y)) hv0 hvloc hchar _
    (rectangleBox_unit_mem_euclideanCubes (d := d))
  rw [← measureAverage_eq_boxAverage, ← measureAverage_eq_boxAverage,
    measureAverage_comp_affineMap R _ (F := fun x => ENNReal.ofReal (w' x ^ (1 + ε)))
      (hw'm.pow_const _).ennreal_ofReal,
    measureAverage_comp_affineMap R _ (F := fun x => ENNReal.ofReal (w' x))
      hw'm.ennreal_ofReal,
    measureAverage_congr_rectangle (rectangle_affineRect_unit R),
    measureAverage_congr_rectangle (rectangle_affineRect_unit R)] at key
  exact key

/-! ## The cube reverse Hölder inequality

The reverse Hölder inequality for cube `A_s` weights is the one-coordinate case of the rectangular inequality `Weighted.rectangularReverseHolderPrinciple`, which the
weighted library proves through Gehring's lemma on the standard dyadic grid. For at most one
block the products of cubes are exactly the cubes, so the two characteristics agree. -/

/-- For at most one coordinate block, the rectangular reverse Hölder inequality is the cube
reverse Hölder inequality on `ℝ^{d_1+⋯+d_m}`. -/
theorem cubeReverseHolder_of_rectangularReverseHolder {m : ℕ} (hm : m ≤ 1) (d : Fin m → ℕ)
    (hd : ∀ i, 0 < d i) (h : Weighted.RectangularReverseHolderPrinciple d) :
    CubeReverseHolder (∑ i, d i) := by
  intro s hs A
  obtain ⟨ε, C, hε, hRH⟩ := h hd s hs A
  refine ⟨ε, C, hε, fun v hv0 hvloc hA Q hQ => ?_⟩
  have hrect : rectangularCharacteristic s v ≤ ENNReal.ofReal A := by
    refine le_trans (iSup₂_le fun R hR => ?_) hA
    rw [measureAverage_eq_boxAverage R, measureAverage_eq_boxAverage R]
    exact le_iSup₂_of_le (rectangleBox R) (rectangleBox_mem_euclideanCubes hm hR) le_rfl
  have key := hRH v ⟨hv0, hvloc⟩ hrect (boxFactors Q) (boxFactors_mem_cubeRectangles hQ)
  rw [← boxAverage_eq_measureAverage, ← boxAverage_eq_measureAverage] at key
  exact key

/-- **Reverse Hölder inequality for cube `A_s` weights on `ℝ^n`** (Coifman–Fefferman), the
standard fact cited in the rectangular weight density inequalities: the one-block case `d = (n)` of the library's
rectangular reverse Hölder inequality (`ℝ^0` is the case of no blocks). -/
theorem cubeReverseHolder (n : ℕ) : CubeReverseHolder n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h := cubeReverseHolder_of_rectangularReverseHolder (d := fun _ : Fin 0 => 0)
      zero_le_one (fun i => i.elim0) (rectangularReverseHolderPrinciple _)
    have hsum : (∑ _i : Fin 0, (0 : ℕ)) = 0 := Finset.sum_const_zero
    rw [hsum] at h
    exact h
  · have h := cubeReverseHolder_of_rectangularReverseHolder (d := fun _ : Fin 1 => n)
      le_rfl (fun _ => hn) (rectangularReverseHolderPrinciple _)
    have hsum : (∑ _i : Fin 1, n) = n := by simp
    rw [hsum] at h
    exact h

/-! ## The density comparison and the change of measure

In each result below the rectangular reverse Hölder inequality is
`rectangularReverseHolderPrinciple_of_cubeReverseHolder d (cubeReverseHolder _)`: the cube inequality on
`ℝ^{d_1+⋯+d_m}` followed by the dilation of the rectangular weight density inequalities. -/

/-- **Rectangular weight density inequalities**: for `ϱ ∈ A_s`,
`[ϱ]_{A_s}⁻¹ (|E|/|R|)^s ≤ μ(E)/μ(R) ≲_μ (|E|/|R|)^δ` for every product of cubes `R` and
measurable `E ⊂ R`. The lower bound is Hölder's inequality
`|E| = ∫_E ϱ^{1/s} ϱ^{-1/s} ≤ μ(E)^{1/s} (∫_R ϱ^{-1/(s-1)})^{1/s'}`. The upper bound, with
`δ = ε/(1+ε)`, is Hölder's inequality `μ(E) ≤ (∫_R ϱ^{1+ε})^{1/(1+ε)} |E|^{δ}` combined with
the reverse Hölder inequality `⟨ϱ^{1+ε}⟩_R^{1/(1+ε)} ≲ ⟨ϱ⟩_R`, obtained by dilating `R` to a
cube. -/
theorem rectangularDensity : Maximal.RectangularDensity := by
  intro m d hd s hs A
  obtain ⟨ε, CRH, hε, hRH⟩ :=
    rectangularReverseHolderPrinciple_of_cubeReverseHolder d (cubeReverseHolder _) hd s hs A
  refine ⟨CRH, ε / (1 + ε), div_pos hε (by linarith), ?_⟩
  intro w hw hA R hR E hER hE
  have hV0 := volume_rectangle_ne_zero R
  have hVt := volume_rectangle_ne_top R
  have hW0 := weightedMeasure_rectangle_ne_zero hw R
  have hWt := weightedMeasure_rectangle_ne_top hw.2 R
  refine ⟨?_, ?_⟩
  · -- the lower bound: Hölder's inequality and the `A_s` characteristic
    exact Maximal.rpow_mul_le_of_div_rpow_le (by linarith) hV0 hVt hW0 hWt
      (volume_div_rpow_le_rectangularCharacteristic_mul hw hs hR hE hER)
  · -- the upper bound: Hölder's inequality and the reverse Hölder inequality on `R`
    exact Maximal.mul_rpow_le_of_div_le_rpow (div_nonneg hε.le (by linarith)) hV0 hVt hW0 hWt
      (weightedMeasure_div_le_of_reverseHolder hw hε (hRH w hw hA R hR) hE hER)

/-- **Same-family comparison** (the comparison of weighted and Lebesgue maximal operators):
`‖M_{G,μ} f‖_{L^p(μ)} ≲_μ ‖ϱ⁻¹ M_G(ϱ f)‖_{L^p(μ)}` for `G ⊂ 𝒟` and `1 < p < ∞`. The
distribution function of `M_{G,μ} f` is bounded through the selection, the density
comparison with `η = 2^{-s}[ϱ]_{A_s}⁻¹`, the weighted strong maximal estimate on `L^s(μ)`
and the removal of the sets `B_R = {ϱ > K ⟨ϱ⟩_R}`; finite families are exhausted. -/
theorem weightedComparison : Maximal.WeightedComparison :=
  fun _ hm d => weightedMaximalComparison_of_strongMaximal_reverseHolder hm d
    (weightedFullGridBoundAtWeightExponent d) (rectangularReverseHolderPrinciple_of_cubeReverseHolder d
      (cubeReverseHolder _))

/-- **Change of measure** with the rectangular reverse
Hölder inequality obtained from the cube inequality by dilation
(`rectangularReverseHolderPrinciple_of_cubeReverseHolder`), and the weighted strong maximal estimate. -/
theorem weightedTransfer_of_cubeReverseHolder (h : ∀ n, CubeReverseHolder n) :
    Maximal.WeightedTransfer :=
  fun _ hm d => weightedMaximalTransfer_of_strongMaximal_reverseHolder hm d
    (weightedFullGridBoundAtWeightExponent d) (rectangularReverseHolderPrinciple_of_cubeReverseHolder d (h _))

/-- **Change of measure**: a Lebesgue bound
`‖M_G f‖_p ≤ C₀ (p')^β ‖f‖_p`, `1 < p ≤ 2`, gives
`‖M_{G,μ} f‖_{L^p(μ)} ≲_{μ,C₀,β} (p')^β ‖f‖_{L^p(μ)}` for `1 < p < ∞`. For `1 < p ≤ q` the
comparison reduces the estimate to `L^p(ϱ^{1-p})`, where the hypothesis at `p₀` is
interpolated with the weighted strong maximal estimate on `L^q(ϱ^{1-r})`; for `p ≥ q`,
Hölder's inequality on each rectangle applies. -/
theorem weightedTransfer : Maximal.WeightedTransfer :=
  weightedTransfer_of_cubeReverseHolder cubeReverseHolder

/-! ## The weighted maximal estimate -/

/-- The Lebesgue maximal estimate for weakly incomparable families, restricted to `1 < p ≤ 2`, is the
Lebesgue bound required by the change of measure with `β = m - 1`. This
maximal estimate assumes `f ∈ L^p`. For measurable `f` with `‖f‖_p = ∞` the bound holds
because its coefficient is positive. -/
theorem lebesgueWeaklyIncomparableMaximalBound_of_maximalEstimate (h : Maximal.MaximalEstimate) {m : ℕ}
    (d : Fin m → ℕ) : LebesgueWeaklyIncomparableMaximalBound d := by
  intro hm hd
  obtain ⟨C, hC, hbound⟩ := h m (∑ i, d i) hm
  refine ⟨C, ?_⟩
  intro D G hG hweak p hp _hp2
  rw [maximalBound_volume_iff]
  intro f _hf
  have hpdiv : 0 < p / (p - 1) := div_pos (by linarith) (by linarith)
  by_cases hnorm : eLpNorm f (ENNReal.ofReal p) volume = ⊤
  · -- An input of infinite norm: the right side is `∞`.
    have hcoef : 0 < C * (p / (p - 1)) ^ ((m : ℝ) - 1) :=
      mul_pos hC (Real.rpow_pos_of_pos hpdiv _)
    rw [hnorm, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hcoef).ne']
    exact le_top
  · have hmem : MemLp f (ENNReal.ofReal p) volume := lt_top_iff_ne_top.mpr hnorm
    have hexp : (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ m)]
      norm_num
    have hpow : (p / (p - 1)) ^ ((m : ℝ) - 1) = (p / (p - 1)) ^ (m - 1) := by
      rw [hexp, Real.rpow_natCast]
    simpa only [hpow] using hbound d hd rfl D G hG hweak p hp f hmem

/-- **Weighted maximal estimate** from the unweighted bound
for weakly incomparable families. Apply `weightedTransfer` with `C₀ = C_{m,d}` and
`β = m - 1` to the given family. -/
theorem weightedMaximal_of_maximalEstimate (h : Maximal.MaximalEstimate) :
    Maximal.WeightedMaximal :=
  fun m d hm => weightedWeaklyIncomparableMaximal_of_transfer d (weightedTransfer m hm d)
    (lebesgueWeaklyIncomparableMaximalBound_of_maximalEstimate h d) hm

/-- **Weighted maximal estimate** from the unweighted maximal estimate
for weakly incomparable families and the change of measure `weightedTransfer_of_cubeReverseHolder`, with
`β = m - 1`. -/
theorem weightedMaximal_of_cubeReverseHolder (h : ∀ n, CubeReverseHolder n) :
    Maximal.WeightedMaximal :=
  fun m d hm => weightedWeaklyIncomparableMaximal_of_transfer d
    (weightedTransfer_of_cubeReverseHolder h m hm d)
    (lebesgueWeaklyIncomparableMaximalBound_of_maximalEstimate Maximal.maximalEstimate d) hm

/-- **Weighted maximal estimate**: for `m ≥ 2`, weakly incomparable
`G ⊂ 𝒟` and `dμ = ϱ dx` with `ϱ ∈ A_∞`,
`‖M_{G,μ} f‖_{L^p(μ)} ≲_μ (p')^(m-1) ‖f‖_{L^p(μ)}` for `1 < p < ∞`. -/
theorem weightedMaximal : Maximal.WeightedMaximal :=
  weightedMaximal_of_cubeReverseHolder cubeReverseHolder

end

end Zygmund.DyadicFamilies.HalfOpen.Measures
