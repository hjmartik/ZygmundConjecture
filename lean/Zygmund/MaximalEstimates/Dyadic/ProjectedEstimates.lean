module

public import Zygmund.MaximalEstimates.Dyadic.Statements
public import Zygmund.MartingaleEstimates.ProjectionAverages
public import Zygmund.MartingaleEstimates.ProjectedSquare
public import Zygmund.MaximalEstimates.GlobalCoordinateEstimate
public import Zygmund.MaximalEstimates.FiniteProductFamilies
public import Zygmund.DyadicGeometry.ProductLp
public import Zygmund.DyadicGeometry.ProductMean
public import Zygmund.MartingaleProjection.FiniteFamilies
public import Zygmund.WeightedSquareFunctions.EnergyHolder
public import Zygmund.WeightedSquareFunctions.MaximalAbsorption
public import Zygmund.MaximalEstimates.PartialReduction
public import Zygmund.MaximalEstimates.PartialSigned
public import Zygmund.DyadicGeometry.FiniteSquare
public import Zygmund.DyadicGeometry.PartialSquareFunctions
public import Zygmund.MaximalEstimates.Dyadic.Projection

/-!
# Square-function and maximal estimates for the projection

The finite setting `(𝒟, I₀, k, f)` and a family `G ⊂ 𝒟₀` are fixed; `F = F_G` is the
projection and `ℬ` the averaging rectangles.

* `projectedSquare`: the projected square-function estimate.
* `preservedAverages`: `E_R f = E_R F_G` for `R ∈ G` when `G` is weakly incomparable
  (the preserved averages).
* `productMaximal_eq_familySignedMaximal`: since `f > 0` on `I₀`, the average of `|f|`
  over `R ∈ 𝒟₀` is `E_R f(x)` for `x ∈ R`; hence `M_H f = 𝓜_H g` for every family
  `H ⊂ 𝒟₀` on which `g` has the averages of `f`.
* `finiteMaximal_of_projectedMaximal`: the finite maximal estimate from the projected maximal estimate
  for `p ≤ 3/2`, and from the ordinary product maximal bound (the product of one-parameter dyadic maximal bounds)
  for `p > 3/2`.
* `projectedMaximal_of_maximalToSquare`: the projected maximal estimate follows from
  the reduction to square functions, the projected square-function estimate, the control
  `M_ℬ f = 𝓜_ℬ F ≤ 𝓜_Ĝ F` (the auxiliary maximal bound), Hölder's inequality
  (the Hölder estimate and absorption) and absorption.
-/

open BoxIntegral MeasureTheory
open scoped BigOperators ENNReal Classical

@[expose] public section

namespace Zygmund.DyadicFamilies.Maximal

open Zygmund.RectangleGeometry Zygmund.Dyadic.Specification
open Zygmund.Dyadic Zygmund.Dyadic.Geometry Zygmund.Dyadic.Projection

noncomputable section

variable {m : ℕ} {d : Fin m → ℕ}

/-- The square-function estimate for the projected function. -/
theorem projectedSquare : ProjectedSquare :=
  projected_square_function_estimate

/-- **Preserved averages**: for weakly incomparable `G ⊂ 𝒟₀`,
every removed difference `Δ_L f` has zero average on each `R ∈ G`. -/
theorem preservedAverages : PreservedAverages :=
  projection_preserves_averages

/-! ## Positive averages as averaging operators -/

/-- In the finite setting, a member `R` of `𝒟₀` lies in `I₀`. -/
theorem productRectangle_subset_top {D : ∀ i, CubeGrid (d i)} {I : Rectangle d} {k : ℤ}
    {R : Rectangle d} (hR : R ∈ finiteRectangles D I k) :
    productRectangle R ⊆ productRectangle I := by
  intro x hx i
  exact (hR i).2 (hx i)

/-- A member of `𝒟₀` is a grid rectangle. -/
theorem mem_gridRectangles_of_mem_finiteRectangles {D : ∀ i, CubeGrid (d i)}
    {I : Rectangle d} {k : ℤ} {R : Rectangle d} (hR : R ∈ finiteRectangles D I k) :
    R ∈ gridRectangles D := by
  intro i
  obtain ⟨⟨l, _, hl⟩, _⟩ := hR i
  exact ⟨l, hl⟩

/-- In the finite setting, for `R ∈ 𝒟₀` and `x ∈ R`, the average of `|f|` over `R` is
`E_R f(x)`: `f > 0` on `I₀ ⊃ R`, and the composed coordinate averages of the bounded step
function `f` compute its average over the product rectangle. -/
theorem lintegral_average_eq_fullAverage {D : ∀ i, CubeGrid (d i)} {I : Rectangle d}
    {k : ℤ} {f : ProductPoint d → ℝ} (hset : FiniteSetting D I k f)
    {R : Rectangle d} (hR : R ∈ finiteRectangles D I k)
    {x : ProductPoint d} (hx : x ∈ productRectangle R) :
    (∫⁻ y in productRectangle R, ENNReal.ofReal |f y| ∂volume) /
        volume (productRectangle R) =
      ENNReal.ofReal |fullAverage R f x| := by
  choose l hI hcut using hset.top
  let N := fun i => (l i + k).toNat
  have hfl : ProductLeafConstant I N f :=
    (constantOnBottomRectangles_iff D hI hcut f).mp hset.const
  let u := finiteInput I N f hfl
  have hu : u.1 = f := finiteInput_eq I N f hfl hset.support
  have hRI := productRectangle_subset_top hR
  have hi : IntegrableOn f (productRectangle R) volume := by
    let : IsFiniteMeasure (volume.restrict (productRectangle R)) :=
      isFiniteMeasure_restrict.mpr (productRectangle_volume_lt_top R).ne
    obtain ⟨C, _, hC⟩ := u.2.2
    rw [← hu]
    exact (integrable_const C).mono' u.2.1.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun y => by
        simpa only [Real.norm_eq_abs] using hC y))
  have hmean : (∫⁻ y in productRectangle R, ENNReal.ofReal |f y| ∂volume) /
      volume (productRectangle R) =
      ENNReal.ofReal ((∫ y in productRectangle R, |f y|) /
        volume.real (productRectangle R)) := by
    rw [ENNReal.ofReal_div_of_pos (productRectangle_volume_pos R),
      ofReal_integral_eq_lintegral_ofReal hi.abs
        (Filter.Eventually.of_forall (fun y => abs_nonneg (f y))),
      Measure.real, ENNReal.ofReal_toReal (productRectangle_volume_lt_top R).ne]
  have habs : (∫ y in productRectangle R, |f y|) = ∫ y in productRectangle R, f y := by
    apply setIntegral_congr_fun (measurableSet_productRectangle R)
    intro y hy
    exact abs_of_pos (hset.pos y (hRI hy))
  have hfull : fullAverage R f x =
      (∫ y in productRectangle R, f y) / volume.real (productRectangle R) := by
    have h := productAverageMap_univ_eq_integral R u x
    rw [Set.indicator_of_mem hx, ← fullAverage_eq_productAverageMap R u, hu] at h
    exact h
  have hnn : 0 ≤ (∫ y in productRectangle R, f y) / volume.real (productRectangle R) :=
    div_nonneg (setIntegral_nonneg (measurableSet_productRectangle R)
      (fun y hy => (hset.pos y (hRI hy)).le)) measureReal_nonneg
  rw [hmean, habs, hfull, abs_of_nonneg hnn]

/-- If `g` has the averages of `f` on every member of `H ⊂ 𝒟₀`, then the maximal function
of `f` over `H` is the signed maximal function of `g` over `H`: `M_H f = 𝓜_H g`. -/
theorem productMaximal_eq_familySignedMaximal {D : ∀ i, CubeGrid (d i)} {I : Rectangle d}
    {k : ℤ} {f : ProductPoint d → ℝ} (hset : FiniteSetting D I k f)
    {H : Set (Rectangle d)} (hH : H ⊆ finiteRectangles D I k) (g : ProductPoint d → ℝ)
    (hg : ∀ R ∈ H, fullAverage R f = fullAverage R g) :
    productMaximal H f = familySignedMaximal H g := by
  funext x
  unfold productMaximal familySignedMaximal
  refine iSup_congr fun R => iSup_congr fun hR => iSup_congr fun hx => ?_
  rw [lintegral_average_eq_fullAverage hset (hH hR) hx, hg R hR]

/-! ## The finite maximal estimate -/

/-- An input of the finite setting lies in every `L^p`, `0 < p < ∞`. -/
theorem memLp_of_finiteSetting {D : ∀ i, CubeGrid (d i)} {I : Rectangle d} {k : ℤ}
    {f : ProductPoint d → ℝ} (hset : FiniteSetting D I k f) (p : ℝ) (hp : 0 < p) :
    MemLp f (ENNReal.ofReal p) volume := by
  choose l hI hcut using hset.top
  let N := fun i => (l i + k).toNat
  have hfl : ProductLeafConstant I N f :=
    (constantOnBottomRectangles_iff D hI hcut f).mp hset.const
  have hind : (productRectangle I).indicator f = f := by
    funext x
    by_cases hx : x ∈ productRectangle I
    · exact Set.indicator_of_mem hx f
    · rw [Set.indicator_of_notMem hx, hset.support x hx]
  rw [← hind]
  exact (memLp_indicator_iff_restrict
    (measurableSet_productRectangle I).nullMeasurableSet).mpr
    (memLp_productLeafConstant I N f hfl p hp)

/-- For `p ≥ 3/2`, `p' ≤ 3`, so `(p')^m ≤ 3 (p')^(m-1)`. -/
theorem conjugate_pow_le_three_mul {p : ℝ} (hp : 3 / 2 ≤ p) {m : ℕ} (hm : 1 ≤ m) :
    (p / (p - 1)) ^ m ≤ 3 * (p / (p - 1)) ^ (m - 1) := by
  have hp1 : 0 < p - 1 := by linarith
  have hq : p / (p - 1) ≤ 3 := by
    rw [div_le_iff₀ hp1]
    linarith
  have hq0 : 0 ≤ p / (p - 1) := div_nonneg (by linarith) hp1.le
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [pow_succ, Nat.add_sub_cancel, mul_comm]
  exact mul_le_mul_of_nonneg_right hq (pow_nonneg hq0 n)

/-- **Finite maximal estimate** from the projected maximal
estimate. For `1 < p ≤ 3/2`, weak incomparability gives
`M_G f = 𝓜_G F_G` (the preserved averages); for `p > 3/2` the ordinary product maximal
bound (the product of one-parameter dyadic maximal bounds) gives `‖M_G f‖_p ≤ (p')^m ‖f‖_p ≤ 3 (p')^(m-1) ‖f‖_p`. -/
theorem finiteMaximal_of_projectedMaximal (h : ProjectedMaximal) : FiniteMaximal := by
  intro m totalDim hm
  obtain ⟨C, hC, hPM⟩ := h m totalDim hm
  refine ⟨C + 3, by linarith, ?_⟩
  intro d hd hdim D I k f hset G hG hweak p hp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 ≤ (p / (p - 1)) ^ (m - 1) :=
    pow_nonneg (div_nonneg hp0.le (sub_pos.mpr hp).le) _
  by_cases hp3 : p ≤ 3 / 2
  · have hpres := preservedAverages m hm d hd D I k hset.top f hset.support hset.pos
      hset.const G hG hweak
    rw [productMaximal_eq_familySignedMaximal hset hG _ hpres]
    exact (hPM d hd hdim D I k f hset G hG p hp hp3).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (by linarith) hq0)) le_rfl)
  · have hp3' : 3 / 2 ≤ p := (lt_of_not_ge hp3).le
    have hord := Specification.ordinary_product_maximal_estimate m (by omega) d hd D p hp f
      (memLp_of_finiteSetting hset p hp0)
    have hmono : eLpNorm (productMaximal G f) (ENNReal.ofReal p) volume ≤
        eLpNorm (productMaximal (gridRectangles D) f) (ENNReal.ofReal p) volume := by
      have hmeas : AEStronglyMeasurable (productMaximal G f) volume :=
        (measurable_productMaximal G ((countable_gridRectangles D).mono
          (fun R hR => mem_gridRectangles_of_mem_finiteRectangles (hG hR))) f).aestronglyMeasurable
      refine eLpNorm_mono_eNorm hmeas ?_
      intro x
      simp only [eNorm_eq_self]
      exact biSup_mono (fun R hR => mem_gridRectangles_of_mem_finiteRectangles (hG hR))
    refine hmono.trans (hord.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl))
    calc
      (p / (p - 1)) ^ m ≤ 3 * (p / (p - 1)) ^ (m - 1) :=
        conjugate_pow_le_three_mul hp3' (by omega)
      _ ≤ (C + 3) * (p / (p - 1)) ^ (m - 1) :=
        mul_le_mul_of_nonneg_right (by linarith) hq0

/-! ## The projected maximal estimate -/

/-- Monotonicity of `‖·‖_p` for `[0, ∞]`-valued functions; the smaller one is measurable. -/
theorem eLpNorm_mono_ennreal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g h : α → ℝ≥0∞} (hg : AEStronglyMeasurable g μ) (hgh : ∀ x, g x ≤ h x) (p : ℝ≥0∞) :
    eLpNorm g p μ ≤ eLpNorm h p μ :=
  eLpNorm_mono_eNorm hg (fun x => by simpa only [eNorm_eq_self] using hgh x)

/-- The signed maximal function over a countable family is measurable when the averages
`E_R g` are. -/
theorem measurable_familySignedMaximal (H : Set (Rectangle d)) (hH : H.Countable)
    (g : ProductPoint d → ℝ) (hg : ∀ R ∈ H, Measurable (fullAverage R g)) :
    Measurable (familySignedMaximal H g) := by
  have heq : familySignedMaximal H g = fun x => ⨆ R ∈ H,
      (productRectangle R).indicator (fun y => ENNReal.ofReal |fullAverage R g y|) x := by
    funext x
    unfold familySignedMaximal
    refine iSup_congr fun R => iSup_congr fun _ => ?_
    by_cases hx : x ∈ productRectangle R
    · simp [hx]
    · simp [hx]
  rw [heq]
  exact Measurable.biSup H hH fun R hR =>
    ((continuous_abs.measurable.comp (hg R hR)).ennreal_ofReal).indicator
      (measurableSet_productRectangle R)

/-- For a nonnegative function supported on `I₀` and constant on the smallest product
cubes, `‖g‖_p = (∫_{I₀} g^p)^(1/p)`. -/
theorem eLpNorm_eq_rootLp (I : Rectangle d) (N : Fin m → ℕ) (g : ProductPoint d → ℝ)
    (hg : ProductLeafConstant I N g) (hg0 : ∀ x, 0 ≤ g x)
    (hgs : ∀ x ∉ productRectangle I, g x = 0) (p : ℝ) (hp : 0 < p) :
    eLpNorm g (ENNReal.ofReal p) volume =
      ENNReal.ofReal (Real.rpow (∫ x in productRectangle I, Real.rpow (g x) p) (1 / p)) := by
  have hind : (productRectangle I).indicator g = g := by
    funext x
    by_cases hx : x ∈ productRectangle I
    · exact Set.indicator_of_mem hx g
    · rw [Set.indicator_of_notMem hx, hgs x hx]
  have h1 : eLpNorm g (ENNReal.ofReal p) volume =
      eLpNorm g (ENNReal.ofReal p) (volume.restrict (productRectangle I)) := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict
      (measurableSet_productRectangle I).nullMeasurableSet, hind]
  rw [h1, ← ofReal_lpNorm (memLp_productLeafConstant I N g hg p hp),
    lpNorm_productLeafConstant_eq I N g hg p hp]
  simp only [abs_of_nonneg (hg0 _)]

/-- The same for the `[0, ∞]`-valued embedding of `g`. -/
theorem eLpNorm_ofReal_eq_rootLp (I : Rectangle d) (N : Fin m → ℕ) (g : ProductPoint d → ℝ)
    (hg : ProductLeafConstant I N g) (hg0 : ∀ x, 0 ≤ g x)
    (hgs : ∀ x ∉ productRectangle I, g x = 0) (p : ℝ) (hp : 0 < p) :
    eLpNorm (fun x => ENNReal.ofReal (g x)) (ENNReal.ofReal p) volume =
      ENNReal.ofReal (Real.rpow (∫ x in productRectangle I, Real.rpow (g x) p) (1 / p)) := by
  change eLpNorm (ENNReal.ofReal ∘ g) (ENNReal.ofReal p) volume = _
  rw [eLpNorm_ofReal g (Filter.Eventually.of_forall hg0)]
  exact eLpNorm_eq_rootLp I N g hg hg0 hgs p hp

private theorem holder_root_bound {A B C K p : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hK : 0 ≤ K) (hp : 0 < p)
    (h : A ≤ Real.rpow (K * B) (p / 2) * Real.rpow C (1 - p / 2)) :
    Real.rpow A (1 / p) ≤
      Real.sqrt K * Real.rpow B (1 / 2 : ℝ) * Real.rpow C ((2 - p) / (2 * p)) := by
  have hhalf : (p / 2) * (1 / p) = (1 / 2 : ℝ) :=
    div_mul_div_cancel₀' hp.ne' 2 1
  have hother : (1 - p / 2) * (1 / p) = (2 - p) / (2 * p) := by
    rw [show 1 - p / 2 = (2 - p) / 2 by ring, div_mul_div_comm, mul_one]
  calc
    _ ≤ Real.rpow (Real.rpow (K * B) (p / 2) * Real.rpow C (1 - p / 2)) (1 / p) :=
      Real.rpow_le_rpow hA h (one_div_nonneg.mpr hp.le)
    _ = _ := by
      simp only [Real.rpow_eq_pow]
      rw [Real.mul_rpow (Real.rpow_nonneg (mul_nonneg hK hB) _)
        (Real.rpow_nonneg hC _), ← Real.rpow_mul (mul_nonneg hK hB),
        ← Real.rpow_mul hC, hhalf, hother, Real.mul_rpow hK hB, Real.sqrt_eq_rpow]

private theorem sqrt_mul_pow (A q : ℝ) (hA : 0 ≤ A) (hq : 0 ≤ q) (k : ℕ) :
    Real.sqrt (A * q ^ k) = Real.sqrt A * Real.rpow q ((k : ℝ) / 2) := by
  have hhalf : (k : ℝ) * (1 / 2 : ℝ) = (k : ℝ) / 2 := by ring
  simp only [Real.sqrt_eq_rpow, Real.rpow_eq_pow]
  rw [Real.mul_rpow hA (pow_nonneg hq k), ← Real.rpow_natCast_mul hq, hhalf]

private theorem norm_half_power {a p : ℝ} (ha : 0 ≤ a) (hp : 0 < p) :
    Real.rpow (Real.rpow a (1 / p)) (p / 2) = Real.rpow a (1 / 2 : ℝ) := by
  have hexp : (1 / p) * (p / 2) = (1 / 2 : ℝ) := by
    rw [mul_comm]
    exact div_mul_div_cancel₀' hp.ne' 2 1
  simp only [Real.rpow_eq_pow]
  rw [← Real.rpow_mul ha, hexp]

private theorem norm_complement_power {a : ℝ} (ha : 0 ≤ a) (p : ℝ) :
    Real.rpow (Real.rpow a (1 / p)) (1 - p / 2) =
      Real.rpow a ((2 - p) / (2 * p)) := by
  have hexp : (1 / p) * (1 - p / 2) = (2 - p) / (2 * p) := by
    rw [mul_comm, show 1 - p / 2 = (2 - p) / 2 by ring,
      div_mul_div_comm, mul_one]
  simp only [Real.rpow_eq_pow]
  rw [← Real.rpow_mul ha, hexp]

/-- **Maximal estimate for the projected function**, from the
reduction to square functions. With `X = ‖𝓜_Ĝ F‖_p`,
`Y = ‖f‖_p`, the reduction gives `X ≤ C₀ (p')^(m-2) Y + C₀ ‖W F‖_p`; Hölder's inequality
with exponent `2/p` and the square-function estimate for the projected function give
`‖W F‖_p ≤ (C₁ (p')^(m-1))^(1/2) Y^(p/2) ‖M_ℬ f‖_p^(1-p/2)`; and
`M_ℬ f = 𝓜_ℬ F ≤ 𝓜_Ĝ F` (the auxiliary maximal bound). The two-case absorption then
gives `X ≲ (p')^(m-1) Y`, and `𝓜_G F ≤ 𝓜_Ĝ F`. -/
theorem projectedMaximal_of_maximalToSquare (hMS : MaximalToSquare) : ProjectedMaximal := by
  intro m totalDim hm
  obtain ⟨C0, hC0, hred⟩ := hMS m totalDim hm
  obtain ⟨C1, hC1, hsq⟩ := projectedSquare m totalDim hm
  let C : ℝ := 1 + C0 + C0 * Real.sqrt C1
  have hsC1 : 0 ≤ Real.sqrt C1 := Real.sqrt_nonneg C1
  have hC0s : 0 ≤ C0 * Real.sqrt C1 := mul_nonneg hC0.le hsC1
  have hCge1 : 1 ≤ C := by dsimp only [C]; linarith
  have hC0C : C0 ≤ C := by dsimp only [C]; linarith
  have hC0sC : C0 * Real.sqrt C1 ≤ C := by dsimp only [C]; linarith
  refine ⟨(2 * C) ^ 2, by positivity, ?_⟩
  intro d hd hdim D I k f hset G hG p hp hp3
  have hp0 : 0 < p := zero_lt_one.trans hp
  let q := p / (p - 1)
  have hq0 : 0 ≤ q := div_nonneg hp0.le (sub_pos.mpr hp).le
  -- The finite model of the setting.
  choose l hI hcut using hset.top
  let N := fun i => (l i + k).toNat
  have hfl : ProductLeafConstant I N f :=
    (constantOnBottomRectangles_iff D hI hcut f).mp hset.const
  let u := finiteInput I N f hfl
  have hu : u.1 = f := finiteInput_eq I N f hfl hset.support
  have hul : ProductLeafConstant I N u.1 := by rw [hu]; exact hfl
  have hus : ∀ x ∉ productRectangle I, u.1 x = 0 := by rw [hu]; exact hset.support
  have hup : ∀ x ∈ productRectangle I, 0 < u.1 x := by rw [hu]; exact hset.pos
  have hf0 : ∀ x, 0 ≤ f x := by
    intro x
    by_cases hx : x ∈ productRectangle I
    · exact (hset.pos x hx).le
    · rw [hset.support x hx]
  let Gfin := (Projection.finite_of_subset_finiteRectangles D hd hI hcut hG).toFinset
  have hGfin : (Gfin : Set (Rectangle d)) = G := Set.Finite.coe_toFinset _
  have hdesc : Gfin ⊆ Projection.productDescendants I N := by
    intro R hR
    have h := hG (by simpa only [← hGfin, Finset.mem_coe] using hR)
    rwa [Projection.finiteRectangles_eq_productDescendants D hd hI hcut] at h
  let Bfin := Projection.averagingRectangles I N Gfin
  let P := Projection.finiteProjectionMap I N Gfin u
  let Md := _root_.Zygmund.Dyadic.finiteFamilyMaximal Bfin u
  let Wd := finiteComplementSquareFunction I N P
  have hB : Specification.averagingRectangles D I k G = (Bfin : Set (Rectangle d)) := by
    rw [← hGfin]
    exact Projection.averagingRectangles_eq_finiteAveragingRectangles D hd hI hcut Gfin
  have hP : projection D I k G f = P.1 := by
    rw [← hGfin, ← hu]
    exact Projection.projection_eq_finiteProjectionMap D hd hI hcut Gfin u
  have hmaxB : productMaximal (Specification.averagingRectangles D I k G) f =
      fun x => ENNReal.ofReal (Md x) := by
    rw [hB, ← hu]
    exact _root_.Zygmund.Dyadic.productMaximal_eq_ofReal_finiteFamilyMaximal Bfin u
  have hW : combinedSquareFunction D I k (projection D I k G f) =
      fun x => ENNReal.ofReal (Wd x) := by
    rw [hP]
    funext x
    exact combinedSquareFunction_eq_ofReal D hI hcut hd P x
  have hBdesc := Projection.averagingRectangles_subset_productDescendants I N Gfin
  have hMleaf : ProductLeafConstant I N Md :=
    _root_.Zygmund.Dyadic.productLeafConstant_finiteFamilyMaximal I N Bfin hBdesc u
  have hPstep := Projection.finiteProjectionMap_productStep_closure I N Gfin u hul hus
  have hWleaf : ProductLeafConstant I N Wd :=
    productLeafConstant_finiteComplementSquareFunction I N P hPstep.1 hPstep.2
  have hMpos (x) (hx : x ∈ productRectangle I) : 0 < Md x :=
    _root_.Zygmund.Dyadic.averagingFamilyMaximal_pos (by omega) I N Gfin hdesc u hup x hx
  have hM0 (x) : 0 ≤ Md x := _root_.Zygmund.Dyadic.finiteFamilyMaximal_nonneg Bfin u x
  have hW0 (x) : 0 ≤ Wd x := Real.sqrt_nonneg _
  have hMs : ∀ x ∉ productRectangle I, Md x = 0 :=
    fun x hx => _root_.Zygmund.Dyadic.finiteFamilyMaximal_eq_zero_of_notMem_root I N Bfin hBdesc u x hx
  -- `W F` vanishes outside `I₀`, since every partial difference of `F` does.
  have hWs : ∀ x ∉ productRectangle I, Wd x = 0 := by
    intro x hx
    change Real.sqrt _ = 0
    rw [Finset.sum_eq_zero (fun j _ => Finset.sum_eq_zero (fun Q hQ => by
      rw [(productDifferenceMap_productStep_closure I N P hPstep.1 hPstep.2 _ Q
        (fun i hi => partialInterior_mem_selected hQ hi)).2 x hx]
      norm_num)), Real.sqrt_zero]
  -- The real norms on `I₀`.
  let Fp := ∫ x in productRectangle I, Real.rpow (f x) p
  let Wp := ∫ x in productRectangle I, Real.rpow (Wd x) p
  let Mp := ∫ x in productRectangle I, Real.rpow (Md x) p
  let E := ∫ x in productRectangle I, (Wd x) ^ 2 / Real.rpow (Md x) (2 - p)
  let Yr := Real.rpow Fp (1 / p)
  let Zr := Real.rpow Wp (1 / p)
  let XBr := Real.rpow Mp (1 / p)
  have hFp : 0 ≤ Fp := integral_nonneg (fun x => Real.rpow_nonneg (hf0 x) p)
  have hWp : 0 ≤ Wp := integral_nonneg (fun x => Real.rpow_nonneg (hW0 x) p)
  have hMp : 0 ≤ Mp := integral_nonneg (fun x => Real.rpow_nonneg (hM0 x) p)
  have hYr : 0 ≤ Yr := Real.rpow_nonneg hFp _
  have hXBr : 0 ≤ XBr := Real.rpow_nonneg hMp _
  have hY : eLpNorm f (ENNReal.ofReal p) volume = ENNReal.ofReal Yr :=
    eLpNorm_eq_rootLp I N f hfl hf0 hset.support p hp0
  have hZ : eLpNorm (combinedSquareFunction D I k (projection D I k G f))
      (ENNReal.ofReal p) volume = ENNReal.ofReal Zr := by
    rw [hW]
    exact eLpNorm_ofReal_eq_rootLp I N Wd hWleaf hW0 hWs p hp0
  have hXB : eLpNorm (productMaximal (Specification.averagingRectangles D I k G) f)
      (ENNReal.ofReal p) volume = ENNReal.ofReal XBr := by
    rw [hmaxB]
    exact eLpNorm_ofReal_eq_rootLp I N Md hMleaf hM0 hMs p hp0
  -- The square-function estimate for the projected function in real form: `E ≤ C₁ (p')^(m-1) ∫_{I₀} f^p`.
  have henergy : IntegrableOn (fun x => Wd x ^ 2 / (Md x) ^ (2 - p))
      (productRectangle I) volume := by
    apply integrableOn_productLeafConstant I N
    intro Q hQ x hx y hy
    dsimp only
    rw [hWleaf Q hQ x hx y hy, hMleaf Q hQ x hx y hy]
  have henergy0 : 0 ≤ᵐ[volume.restrict (productRectangle I)]
      (fun x => Wd x ^ 2 / (Md x) ^ (2 - p)) := by
    filter_upwards [self_mem_ae_restrict (measurableSet_productRectangle I)] with x hx
    exact div_nonneg (sq_nonneg _) (Real.rpow_pos_of_pos (hMpos x hx) _).le
  have hElint : (∫⁻ x in productRectangle I,
      combinedSquareFunction D I k (projection D I k G f) x ^ 2 /
        productMaximal (Specification.averagingRectangles D I k G) f x ^ (2 - p)) =
      ENNReal.ofReal E := by
    rw [hW, hmaxB]
    calc
      _ = ∫⁻ x in productRectangle I, ENNReal.ofReal (Wd x ^ 2 / (Md x) ^ (2 - p)) := by
        apply lintegral_congr_ae
        filter_upwards [self_mem_ae_restrict (measurableSet_productRectangle I)] with x hx
        rw [← ENNReal.ofReal_pow (hW0 x) 2,
          ENNReal.ofReal_rpow_of_nonneg (hM0 x) (by linarith : 0 ≤ 2 - p),
          ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos (hMpos x hx) _)]
      _ = ENNReal.ofReal (∫ x in productRectangle I, Wd x ^ 2 / (Md x) ^ (2 - p)) :=
        (ofReal_integral_eq_lintegral_ofReal henergy henergy0).symm
      _ = ENNReal.ofReal E := rfl
  have hYp : eLpNorm f (ENNReal.ofReal p) volume ^ p = ENNReal.ofReal Fp := by
    rw [hY, ENNReal.ofReal_rpow_of_nonneg hYr hp0.le]
    congr 1
    simp only [Yr, Real.rpow_eq_pow]
    rw [← Real.rpow_mul hFp, one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hK : 0 ≤ C1 * q ^ (m - 1) := mul_nonneg hC1.le (pow_nonneg hq0 _)
  have hEr : E ≤ (C1 * q ^ (m - 1)) * Fp := by
    have h : (∫⁻ x in productRectangle I,
        combinedSquareFunction D I k (projection D I k G f) x ^ 2 /
          productMaximal (Specification.averagingRectangles D I k G) f x ^ (2 - p)) ≤
        ENNReal.ofReal (C1 * (p / (p - 1)) ^ (m - 1)) *
          eLpNorm f (ENNReal.ofReal p) volume ^ p :=
      hsq d hd hdim D I k hset.top f hset.support hset.pos hset.const G hG p hp (by linarith)
    rw [hElint, hYp, ← ENNReal.ofReal_mul hK] at h
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK hFp)).mp h
  -- Hölder's inequality with exponent `2/p` (the Hölder estimate and absorption).
  have hHol : Wp ≤ Real.rpow ((C1 * q ^ (m - 1)) * Fp) (p / 2) *
      Real.rpow Mp (1 - p / 2) := by
    have h := _root_.Zygmund.Dyadic.Weighted.weighted_energy_holder I N Wd Md hWleaf hMleaf
      (fun x _ => hW0 x) hMpos p hp (by linarith)
    have hE0 : 0 ≤ E := integral_nonneg (fun x => div_nonneg (sq_nonneg _)
      (Real.rpow_nonneg (hM0 x) _))
    exact h.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hE0 hEr (by linarith)) (Real.rpow_nonneg hMp _))
  have hZr : Zr ≤ Real.sqrt C1 * Real.rpow q (((m - 1 : ℕ) : ℝ) / 2) *
      Real.rpow Yr (p / 2) * Real.rpow XBr (1 - p / 2) := by
    have h := holder_root_bound hWp hFp hMp hK hp0 hHol
    rw [sqrt_mul_pow C1 q hC1.le hq0 (m - 1),
      ← norm_half_power hFp hp0, ← norm_complement_power hMp p] at h
    exact h
  -- The reduction to square functions, in real form.
  let X := eLpNorm (familySignedMaximal (G ∪ Specification.averagingRectangles D I k G)
    (projection D I k G f)) (ENNReal.ofReal p) volume
  have hq2 : 0 ≤ C0 * q ^ (m - 2) := mul_nonneg hC0.le (pow_nonneg hq0 _)
  have hX : X ≤ ENNReal.ofReal (C0 * q ^ (m - 2) * Yr + C0 * Zr) := by
    have h : X ≤ ENNReal.ofReal (C0 * (p / (p - 1)) ^ (m - 2)) *
          eLpNorm f (ENNReal.ofReal p) volume +
        ENNReal.ofReal C0 * eLpNorm (combinedSquareFunction D I k (projection D I k G f))
          (ENNReal.ofReal p) volume :=
      hred d hd hdim D I k f hset G hG p hp hp3
    have hZr0 : 0 ≤ Zr := Real.rpow_nonneg hWp _
    rw [hY, hZ, ← ENNReal.ofReal_mul hq2, ← ENNReal.ofReal_mul hC0.le] at h
    rw [ENNReal.ofReal_add (mul_nonneg hq2 hYr) (mul_nonneg hC0.le hZr0)]
    exact h
  have hXtop : X ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hX
  let Xr := X.toReal
  have hXr0 : 0 ≤ Xr := ENNReal.toReal_nonneg
  have hXeq : X = ENNReal.ofReal Xr := (ENNReal.ofReal_toReal hXtop).symm
  have hXr : Xr ≤ C0 * q ^ (m - 2) * Yr + C0 * Zr := by
    have hZr0 : 0 ≤ Zr := Real.rpow_nonneg hWp _
    rw [hXeq] at hX
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg hq2 hYr)
      (mul_nonneg hC0.le hZr0))).mp hX
  -- `M_ℬ f = 𝓜_ℬ F ≤ 𝓜_Ĝ F` (the auxiliary maximal bound).
  have hBsub : Specification.averagingRectangles D I k G ⊆ finiteRectangles D I k :=
    fun R hR => hR.1
  have hcontrol : ∀ x, productMaximal (Specification.averagingRectangles D I k G) f x ≤
      familySignedMaximal (G ∪ Specification.averagingRectangles D I k G)
        (projection D I k G f) x := by
    intro x
    rw [productMaximal_eq_familySignedMaximal hset hBsub (projection D I k G f)
      (fun R hR => (averaging_preserved hd D I k f hset G hG R hR).symm)]
    unfold familySignedMaximal
    exact biSup_mono fun R hR => Or.inr hR
  have hBcount : (Specification.averagingRectangles D I k G).Countable := by
    rw [hB]
    exact Bfin.countable_toSet
  have hXBX : XBr ≤ Xr := by
    have h := eLpNorm_mono_ennreal (μ := volume)
      (measurable_productMaximal _ hBcount f).aestronglyMeasurable hcontrol (ENNReal.ofReal p)
    rw [hXB] at h
    change ENNReal.ofReal XBr ≤ X at h
    rw [hXeq] at h
    exact (ENNReal.ofReal_le_ofReal_iff hXr0).mp h
  -- Absorption.
  have hcombined : Xr ≤ C * q ^ (m - 2) * Yr +
      C * Real.rpow q (((m - 1 : ℕ) : ℝ) / 2) * Real.rpow Yr (p / 2) *
        Real.rpow Xr (1 - p / 2) := by
    have hqh : 0 ≤ Real.rpow q (((m - 1 : ℕ) : ℝ) / 2) := Real.rpow_nonneg hq0 _
    have hYh : 0 ≤ Real.rpow Yr (p / 2) := Real.rpow_nonneg hYr _
    have hXBh : Real.rpow XBr (1 - p / 2) ≤ Real.rpow Xr (1 - p / 2) :=
      Real.rpow_le_rpow hXBr hXBX (by linarith)
    calc
      Xr ≤ C0 * q ^ (m - 2) * Yr + C0 * Zr := hXr
      _ ≤ C0 * q ^ (m - 2) * Yr + C0 * (Real.sqrt C1 *
          Real.rpow q (((m - 1 : ℕ) : ℝ) / 2) * Real.rpow Yr (p / 2) *
            Real.rpow Xr (1 - p / 2)) := by
        gcongr
        exact hZr.trans (mul_le_mul_of_nonneg_left hXBh
          (mul_nonneg (mul_nonneg hsC1 hqh) hYh))
      _ = C0 * q ^ (m - 2) * Yr + (C0 * Real.sqrt C1) *
          Real.rpow q (((m - 1 : ℕ) : ℝ) / 2) * Real.rpow Yr (p / 2) *
            Real.rpow Xr (1 - p / 2) := by ring
      _ ≤ _ := by
        have hXh : 0 ≤ Real.rpow Xr (1 - p / 2) := Real.rpow_nonneg hXr0 _
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC0C (pow_nonneg hq0 _)) hYr
        · apply mul_le_mul_of_nonneg_right _ hXh
          apply mul_le_mul_of_nonneg_right _ hYh
          exact mul_le_mul_of_nonneg_right hC0sC hqh
  have habs := _root_.Zygmund.Dyadic.Weighted.weighted_absorption_conjugate m hm p C Xr Yr hp hp3 hCge1
    hXr0 hYr hcombined
  -- `𝓜_G F ≤ 𝓜_Ĝ F`.
  have hsub : eLpNorm (familySignedMaximal G (projection D I k G f)) (ENNReal.ofReal p)
      volume ≤ X := by
    have hGcount : G.Countable :=
      (Projection.finite_of_subset_finiteRectangles D hd hI hcut hG).countable
    have hmeas : Measurable (familySignedMaximal G (projection D I k G f)) := by
      apply measurable_familySignedMaximal G hGcount
      intro R _
      rw [hP, fullAverage_eq_productAverageMap R P]
      exact (productAverageMap Finset.univ R P).2.1
    refine eLpNorm_mono_ennreal hmeas.aestronglyMeasurable ?_ _
    intro x
    unfold familySignedMaximal
    exact biSup_mono fun R hR => Or.inl hR
  have hcoef : 0 ≤ (2 * C) ^ 2 * q ^ (m - 1) := by positivity
  calc
    _ ≤ X := hsub
    _ = ENNReal.ofReal Xr := hXeq
    _ ≤ ENNReal.ofReal ((2 * C) ^ 2 * q ^ (m - 1) * Yr) := ENNReal.ofReal_le_ofReal habs
    _ = _ := by rw [ENNReal.ofReal_mul hcoef, hY]

/-! ## Reduction to square functions -/

private theorem complement_square_leaf
    (I : ∀ i, Box (Fin (d i))) (N : Fin m → ℕ)
    (F : boundedMeasurableFunctions d) (hf : ProductLeafConstant I N F.1)
    (hs : ∀ x, x ∉ productRectangle I → F.1 x = 0) :
    ProductLeafConstant I N (finiteComplementSquareFunction I N F) := by
  intro Q hQ x hx y hy
  simp only [finiteComplementSquareFunction_eq_partial]
  apply congrArg Real.sqrt
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun v : ℝ => v ^ 2)
    (productLeafConstant_finiteSquareFunction I N (Finset.univ.erase j) F hf hs
      Q hQ x hx y hy)

private theorem partial_square_le_complement
    (I : ∀ i, Box (Fin (d i))) (N : Fin m → ℕ)
    (F : boundedMeasurableFunctions d) (j : Fin m) (x : ProductPoint d) :
    finiteSquareFunction I N (Finset.univ.erase j) F x ≤
      finiteComplementSquareFunction I N F x := by
  rw [finiteComplementSquareFunction_eq_partial]
  have h := Real.sqrt_le_sqrt
    (Finset.single_le_sum
      (fun k (_ : k ∈ (Finset.univ : Finset (Fin m))) =>
        sq_nonneg (finiteSquareFunction I N (Finset.univ.erase k) F x))
      (Finset.mem_univ j))
  simpa only [Real.sqrt_sq_eq_abs,
    abs_of_nonneg (show 0 ≤ finiteSquareFunction I N (Finset.univ.erase j) F x
      from Real.sqrt_nonneg _)] using h

/-- `‖S_{A_j} F‖_p ≤ ‖W F‖_p`, since `S_{A_j} F ≤ W F` pointwise. -/
private theorem partial_square_norm_le_complement
    (I : ∀ i, Box (Fin (d i))) (N : Fin m → ℕ)
    (F : boundedMeasurableFunctions d) (hf : ProductLeafConstant I N F.1)
    (hs : ∀ x, x ∉ productRectangle I → F.1 x = 0) (j : Fin m) (p : ℝ) (hp : 0 < p) :
    Real.rpow (∫ x in productRectangle I,
      Real.rpow (finiteSquareFunction I N (Finset.univ.erase j) F x) p) (1 / p) ≤
      Real.rpow (∫ x in productRectangle I,
        Real.rpow (finiteComplementSquareFunction I N F x) p) (1 / p) := by
  have hS0 (x : ProductPoint d) :
      0 ≤ finiteSquareFunction I N (Finset.univ.erase j) F x := Real.sqrt_nonneg _
  have hW0 (x : ProductPoint d) :
      0 ≤ finiteComplementSquareFunction I N F x := Real.sqrt_nonneg _
  have h := rootLp_mono I N
    (finiteSquareFunction I N (Finset.univ.erase j) F)
    (finiteComplementSquareFunction I N F)
    (productLeafConstant_finiteSquareFunction I N (Finset.univ.erase j) F hf hs)
    (complement_square_leaf I N F hf hs)
    (fun x _ => by
      rw [abs_of_nonneg (hS0 x), abs_of_nonneg (hW0 x)]
      exact partial_square_le_complement I N F j x) p hp
  simpa only [abs_of_nonneg (hS0 _), abs_of_nonneg (hW0 _)] using h

/-- Outside `I₀` the signed partial maxima of a function supported on `I₀` vanish. -/
theorem finiteSignedPartialMaximal_eq_zero_of_notMem (I : Rectangle d) (N : Fin m → ℕ)
    (A : Finset (Fin m)) (F : boundedMeasurableFunctions d)
    (hf : ProductLeafConstant I N F.1) (hs : ∀ x, x ∉ productRectangle I → F.1 x = 0)
    (x : ProductPoint d) (hx : x ∉ productRectangle I) :
    finiteSignedPartialMaximal I N A F x = 0 := by
  apply le_antisymm _ (finiteSignedPartialMaximal_nonneg I N A F x)
  apply Finset.sup'_le
  intro Q hQ
  rw [(productAverageMap_productStep_closure I N F hf hs A Q
    (fun i _ => Projection.mem_productDescendants.mp hQ i)).2 x hx, abs_zero]

/-- **Reduction to square functions.** The formula in fewer coordinates gives
`𝓜_Ĝ F ≤ 2^m ∑_j 𝓜_{A_j} F`, where
`𝓜_{A_j}` is the signed maximal function over `𝒟₀^{A_j}`; the smallest cubes let it bound
the averages in fewer coordinates. For each `j`, the decomposition by top-scale
averages splits `F` into the difference sum `g_j`, estimated fiberwise
by the product maximal square-function estimate, and the top averages of `f`, estimated by the
ordinary maximal bound in the remaining `≤ m - 2` coordinates:
`‖𝓜_{A_j} F‖_p ≤ 2^(6d+10) ‖S_{A_j} F‖_p + (2^(m-1) - 1) (p')^(m-2) ‖f‖_p`. -/
theorem maximalToSquare : MaximalToSquare := by
  intro m totalDim hm
  let C : ℝ := (m : ℝ) * (2 : ℝ) ^ m *
    ((2 : ℝ) ^ (6 * totalDim + 10) + (2 : ℝ) ^ (m - 1))
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro d hd hdim D I k f hset G hG p hp hp3
  dsimp only
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 ≤ (p / (p - 1)) ^ (m - 2) :=
    pow_nonneg (div_nonneg hp0.le (sub_pos.mpr hp).le) _
  -- The finite model of the setting.
  choose l hI hcut using hset.top
  let N := fun i => (l i + k).toNat
  have hfl : ProductLeafConstant I N f :=
    (constantOnBottomRectangles_iff D hI hcut f).mp hset.const
  let u := finiteInput I N f hfl
  have hu : u.1 = f := finiteInput_eq I N f hfl hset.support
  have hul : ProductLeafConstant I N u.1 := by rw [hu]; exact hfl
  have hus : ∀ x ∉ productRectangle I, u.1 x = 0 := by rw [hu]; exact hset.support
  have hf0 : ∀ x, 0 ≤ f x := by
    intro x
    by_cases hx : x ∈ productRectangle I
    · exact (hset.pos x hx).le
    · rw [hset.support x hx]
  let Gfin := (Projection.finite_of_subset_finiteRectangles D hd hI hcut hG).toFinset
  have hGfin : (Gfin : Set (Rectangle d)) = G := Set.Finite.coe_toFinset _
  let P := Projection.finiteProjectionMap I N Gfin u
  let Wd := finiteComplementSquareFunction I N P
  have hP : projection D I k G f = P.1 := by
    rw [← hGfin, ← hu]
    exact Projection.projection_eq_finiteProjectionMap D hd hI hcut Gfin u
  have hW : combinedSquareFunction D I k (projection D I k G f) =
      fun x => ENNReal.ofReal (Wd x) := by
    rw [hP]
    funext x
    exact combinedSquareFunction_eq_ofReal D hI hcut hd P x
  have hPstep := Projection.finiteProjectionMap_productStep_closure I N Gfin u hul hus
  have hWleaf : ProductLeafConstant I N Wd :=
    productLeafConstant_finiteComplementSquareFunction I N P hPstep.1 hPstep.2
  have hW0 (x) : 0 ≤ Wd x := Real.sqrt_nonneg _
  have hWs : ∀ x ∉ productRectangle I, Wd x = 0 := by
    intro x hx
    change Real.sqrt _ = 0
    rw [Finset.sum_eq_zero (fun j _ => Finset.sum_eq_zero (fun Q hQ => by
      rw [(productDifferenceMap_productStep_closure I N P hPstep.1 hPstep.2 _ Q
        (fun i hi => partialInterior_mem_selected hQ hi)).2 x hx]
      norm_num)), Real.sqrt_zero]
  let Ghat := G ∪ Specification.averagingRectangles D I k G
  have hGhat : Ghat ⊆ finiteRectangles D I k := by
    intro Q hQ
    rcases hQ with hQ | hQ
    · exact hG hQ
    · exact hQ.1
  have hGhatdesc : ∀ R ∈ Ghat, R ∈ Projection.productDescendants I N := by
    intro R hR
    have h := hGhat hR
    rw [Projection.finiteRectangles_eq_productDescendants D hd hI hcut] at h
    exact h
  -- The signed maxima `𝓜_{A_j} F` in the finite model.
  let V : Fin m → ProductPoint d → ℝ := fun j =>
    finiteSignedPartialMaximal I N (Finset.univ.erase j) P
  let S : ProductPoint d → ℝ := fun x => (2 : ℝ) ^ m * ∑ j, V j x
  have hV0 : ∀ j x, 0 ≤ V j x := fun j x => finiteSignedPartialMaximal_nonneg I N _ P x
  have hVleaf : ∀ j, ProductLeafConstant I N (V j) := fun j =>
    productLeafConstant_finiteSignedPartialMaximal I N _ P hPstep.1 hPstep.2
  have hsumleaf : ProductLeafConstant I N (fun x => ∑ j, V j x) := by
    intro Q hQ x hx y hy
    exact Finset.sum_congr rfl (fun j _ => hVleaf j Q hQ x hx y hy)
  have hS0 : ∀ x, 0 ≤ S x := fun x =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hV0 j x)
  have hSleaf : ProductLeafConstant I N S := by
    intro Q hQ x hx y hy
    exact congrArg (fun v => (2 : ℝ) ^ m * v) (hsumleaf Q hQ x hx y hy)
  have hSs : ∀ x ∉ productRectangle I, S x = 0 := by
    intro x hx
    change (2 : ℝ) ^ m * ∑ j, V j x = 0
    rw [Finset.sum_eq_zero (fun j _ => finiteSignedPartialMaximal_eq_zero_of_notMem I N _ P
      hPstep.1 hPstep.2 x hx), mul_zero]
  -- The maximal bound from the formula in fewer coordinates: `𝓜_Ĝ F ≤ 2^m ∑_j 𝓜_{A_j} F` pointwise.
  have hpt : ∀ x, familySignedMaximal Ghat (projection D I k G f) x ≤
      ENNReal.ofReal (S x) := by
    intro x
    unfold familySignedMaximal
    refine iSup_le fun R => iSup_le fun hR => iSup_le fun hx => ENNReal.ofReal_le_ofReal ?_
    have hxI : x ∈ productRectangle I := productRectangle_subset_top (hGhat hR) hx
    have hRd := hGhatdesc R hR
    have hrep := (representation m hm d hd D I k f hset G hG).1 R hR x hx
    rw [hrep]
    let T := (Finset.univ : Finset (Fin m)).ssubsets
    have hterm : ∀ B ∈ T, |(-1 : ℝ) ^ (m + 1 + B.card) *
        partialAverage B (fun i => R i) (projection D I k G f) x| ≤ ∑ j, V j x := by
      intro B hB
      have hne : B ≠ Finset.univ := (Finset.mem_ssubsets.mp hB).ne
      obtain ⟨j, hj⟩ : ∃ j, j ∉ B := by
        by_contra h
        push Not at h
        exact hne (Finset.eq_univ_of_forall h)
      have hBj : B ⊆ Finset.univ.erase j := fun i hi =>
        Finset.mem_erase.mpr ⟨ne_of_mem_of_not_mem hi hj, Finset.mem_univ i⟩
      simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      rw [hP, partialAverage_eq_productAverageMap B R P]
      calc
        |(productAverageMap B R P).1 x| ≤ finiteSignedPartialMaximal I N B P x :=
          Finset.le_sup' (fun Q => |(productAverageMap B Q P).1 x|) hRd
        _ ≤ V j x := finiteSignedPartialMaximal_mono I N P hPstep.1 hPstep.2 B _ hBj x hxI
        _ ≤ ∑ j, V j x := Finset.single_le_sum (fun j _ => hV0 j x) (Finset.mem_univ j)
    have hcard : (T.card : ℝ) ≤ (2 : ℝ) ^ m := by
      have h : T.card ≤ (Finset.univ : Finset (Fin m)).powerset.card :=
        Finset.card_le_card (fun B hB =>
          Finset.mem_powerset.mpr (Finset.mem_ssubsets.mp hB).subset)
      rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin] at h
      exact_mod_cast h
    calc
      _ ≤ ∑ B ∈ T, |(-1 : ℝ) ^ (m + 1 + B.card) *
          partialAverage B (fun i => R i) (projection D I k G f) x| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _B ∈ T, ∑ j, V j x := Finset.sum_le_sum hterm
      _ = (T.card : ℝ) * ∑ j, V j x := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ S x := mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun j _ => hV0 j x)
  -- Taking `L^p` norms.
  have hGhatcount : Ghat.Countable :=
    (Projection.finite_of_subset_finiteRectangles D hd hI hcut hGhat).countable
  have hmeasX : Measurable (familySignedMaximal Ghat (projection D I k G f)) := by
    apply measurable_familySignedMaximal Ghat hGhatcount
    intro R _
    rw [hP, fullAverage_eq_productAverageMap R P]
    exact (productAverageMap Finset.univ R P).2.1
  have hX1 : eLpNorm (familySignedMaximal Ghat (projection D I k G f)) (ENNReal.ofReal p)
      volume ≤
      ENNReal.ofReal (Real.rpow (∫ x in productRectangle I, Real.rpow (S x) p) (1 / p)) := by
    rw [← eLpNorm_ofReal_eq_rootLp I N S hSleaf hS0 hSs p hp0]
    exact eLpNorm_mono_ennreal hmeasX.aestronglyMeasurable hpt _
  -- The real norm estimate.
  let Yr := Real.rpow (∫ x in productRectangle I, Real.rpow (f x) p) (1 / p)
  let Wr := Real.rpow (∫ x in productRectangle I, Real.rpow (Wd x) p) (1 / p)
  let c : ℝ := (2 : ℝ) ^ (6 * totalDim + 10)
  let b : ℝ := (2 : ℝ) ^ (m - 1)
  have hYr : 0 ≤ Yr := Real.rpow_nonneg
    (integral_nonneg (fun x => Real.rpow_nonneg (hf0 x) p)) _
  have hWr : 0 ≤ Wr := Real.rpow_nonneg
    (integral_nonneg (fun x => Real.rpow_nonneg (hW0 x) p)) _
  have hb1 : 1 ≤ b := one_le_pow₀ (by norm_num)
  have hc0 : 0 ≤ c := by positivity
  have habsu : Real.rpow (∫ x in productRectangle I, Real.rpow |u.1 x| p) (1 / p) = Yr := by
    rw [hu]
    congr 1
    apply setIntegral_congr_fun (measurableSet_productRectangle I)
    intro x _
    dsimp only
    rw [abs_of_nonneg (hf0 x)]
  have hVj : ∀ j, Real.rpow (∫ x in productRectangle I, Real.rpow (V j x) p) (1 / p) ≤
      c * Wr + (b - 1) * (p / (p - 1)) ^ (m - 2) * Yr := by
    intro j
    have h := finite_projected_partial_maximal_norm hm I N hd Gfin u hul hus j p hp hp3
    rw [hdim, habsu] at h
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left
      (partial_square_norm_le_complement I N P hPstep.1 hPstep.2 j p hp0) hc0) le_rfl)
  have hSr : Real.rpow (∫ x in productRectangle I, Real.rpow (S x) p) (1 / p) ≤
      (2 : ℝ) ^ m * ∑ j : Fin m,
        Real.rpow (∫ x in productRectangle I, Real.rpow (V j x) p) (1 / p) := by
    have hmul := rootLp_const_mul I N (fun x => ∑ j, V j x) hsumleaf ((2 : ℝ) ^ m) p hp0
    have hsum := rootLp_sum_le I N Finset.univ V (fun j _ => hVleaf j) p hp.le
    have hS' : (fun x => Real.rpow (S x) p) =
        fun x => Real.rpow |(2 : ℝ) ^ m * ∑ j, V j x| p := by
      funext x
      rw [abs_of_nonneg (hS0 x)]
    rw [hS', hmul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [abs_of_nonneg (hV0 _ _)] using hsum
  have hreal : Real.rpow (∫ x in productRectangle I, Real.rpow (S x) p) (1 / p) ≤
      C * (p / (p - 1)) ^ (m - 2) * Yr + C * Wr := by
    calc
      _ ≤ (2 : ℝ) ^ m * ∑ _j : Fin m, (c * Wr + (b - 1) * (p / (p - 1)) ^ (m - 2) * Yr) :=
        hSr.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hVj j)
          (by positivity))
      _ = ((m : ℝ) * (2 : ℝ) ^ m * (b - 1)) * (p / (p - 1)) ^ (m - 2) * Yr +
          ((m : ℝ) * (2 : ℝ) ^ m * c) * Wr := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      _ ≤ _ := by
        have ha : 0 ≤ (m : ℝ) * (2 : ℝ) ^ m := by positivity
        apply add_le_add
        · apply mul_le_mul_of_nonneg_right _ hYr
          apply mul_le_mul_of_nonneg_right _ hq0
          exact mul_le_mul_of_nonneg_left (by linarith) ha
        · apply mul_le_mul_of_nonneg_right _ hWr
          exact mul_le_mul_of_nonneg_left (by linarith) ha
  have hY : eLpNorm f (ENNReal.ofReal p) volume = ENNReal.ofReal Yr :=
    eLpNorm_eq_rootLp I N f hfl hf0 hset.support p hp0
  have hZ : eLpNorm (combinedSquareFunction D I k (projection D I k G f))
      (ENNReal.ofReal p) volume = ENNReal.ofReal Wr := by
    rw [hW]
    exact eLpNorm_ofReal_eq_rootLp I N Wd hWleaf hW0 hWs p hp0
  have hCq : 0 ≤ C * (p / (p - 1)) ^ (m - 2) := mul_nonneg hC.le hq0
  rw [hY, hZ, ← ENNReal.ofReal_mul hCq, ← ENNReal.ofReal_mul hC.le,
    ← ENNReal.ofReal_add (mul_nonneg hCq hYr) (mul_nonneg hC.le hWr)]
  exact hX1.trans (ENNReal.ofReal_le_ofReal hreal)

/-- **Maximal estimate for the projected function**. -/
theorem projectedMaximal : ProjectedMaximal :=
  projectedMaximal_of_maximalToSquare maximalToSquare

/-- **Finite maximal estimate**. -/
theorem finiteMaximal : FiniteMaximal :=
  finiteMaximal_of_projectedMaximal projectedMaximal

end

end Zygmund.DyadicFamilies.Maximal
