module

public import Zygmund.Continuous.PrescribedCover
public import Zygmund.Slicing.Geometry

/-!
# Block dilations and block permutations of rectangle families

Two changes of variables on `ℝ^d = ℝ^{d₁} × ⋯ × ℝ^{d_m}` that carry rectangles to rectangles.

* The block dilation `δ_λ x = (λ₁ x₁, …, λ_m x_m)`, with `λᵢ > 0`, multiplies Lebesgue measure
  by the constant `∏ᵢ λᵢ^{dᵢ}` and maps each rectangle `R` onto the rectangle `δ_λ R` whose
  `i`th factor is the cube `λᵢ Rᵢ`. Hence `M_{δ_λ F}(f ∘ δ_λ⁻¹)(δ_λ x) = M_F f(x)`, and both
  sides of an `L^p` estimate scale by the same power of that constant: an `L^p` bound for
  `M_{δ_λ F}` gives the same bound for `M_F`.
* The block permutation `x ↦ (x_{σ 1}, …, x_{σ m})` (`permPoint`, `permRect`) preserves Lebesgue
  measure. For open rectangles it carries the maximal function, operator norm lower bounds,
  weighted endpoint estimates, the rectangular characteristic `[w]_{A_s}` and the families
  `𝓡(S)` to their permuted counterparts.

Both rest on one change-of-variables identity for `setAverageMaximal` along a measurable
equivalence `e` carrying the sets of a family onto the sets of the image family.
-/

open BoxIntegral MeasureTheory Set
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.HalfOpen.Uncoupled

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification Zygmund.Weighted
  Zygmund.DyadicFamilies.Continuous Zygmund.DyadicFamilies.Slicing

noncomputable section

/-! ## Change of variables for the maximal function -/

section ChangeOfVariables

variable {m m' : ℕ} {d : Fin m → ℕ} {d' : Fin m' → ℕ}

/-- Let `e : ℝ^d → ℝ^{d'}` be a measurable equivalence with `e⁻¹(S' (T R)) = S R` for every
rectangle `R`. Then averages over `S R` for `μ` equal averages over `S' (T R)` for the image
measure, so `M_{T(E), e_*μ}(f ∘ e⁻¹)(e x) = M_{E,μ} f(x)`. -/
theorem setAverageMaximal_map_equiv (μ : Measure (Point d)) (e : Point d ≃ᵐ Point d')
    (S : Rectangle d → Set (Point d)) (S' : Rectangle d' → Set (Point d'))
    (T : Rectangle d → Rectangle d') (hT : ∀ R, e ⁻¹' S' (T R) = S R)
    (E : Set (Rectangle d)) (f : Point d → ℝ) (x : Point d) :
    setAverageMaximal (μ.map e) S' (T '' E) (f ∘ e.symm) (e x) =
      setAverageMaximal μ S E f x := by
  unfold setAverageMaximal
  rw [iSup_image]
  refine iSup_congr fun R => iSup_congr fun _ => ?_
  have hmem : e x ∈ S' (T R) ↔ x ∈ S R := by rw [← hT R, Set.mem_preimage]
  rw [MeasurableEquiv.restrict_map, lintegral_map_equiv, MeasurableEquiv.map_apply, hT R]
  simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply]
  exact iSup_congr_Prop hmem fun _ => rfl

/-- Averages, and hence the maximal function, do not change when the measure is multiplied by
a constant `c ∈ (0, ∞)`. -/
theorem setAverageMaximal_smul_measure (μ : Measure (Point d)) {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hc : c ≠ ⊤) (S : Rectangle d → Set (Point d)) (G : Set (Rectangle d))
    (f : Point d → ℝ) (x : Point d) :
    setAverageMaximal (c • μ) S G f x = setAverageMaximal μ S G f x := by
  unfold setAverageMaximal
  refine iSup_congr fun R => iSup_congr fun _ => iSup_congr fun _ => ?_
  rw [Measure.restrict_smul, lintegral_smul_measure, smul_apply, smul_eq_mul,
    smul_eq_mul, ENNReal.mul_div_mul_left _ _ hc0 hc]

/-- If `e_* (dx) = c dx`, then `‖g ∘ e‖_{L^p} = c^{1/p} ‖g‖_{L^p}`. -/
theorem eLpNorm_comp_of_map_eq_smul {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    (e : Point d ≃ᵐ Point d') {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (he : (volume : Measure (Point d)).map e = c • volume) (g : Point d' → ε) (q : ℝ≥0∞) :
    eLpNorm (g ∘ e) q volume = c ^ (1 / q).toReal * eLpNorm g q volume := by
  rw [← e.measurableEmbedding.eLpNorm_map_measure, he, eLpNorm_smul_measure_of_ne_zero hc0,
    smul_eq_mul]

/-- Transfer of `L^p` bounds along a change of variables `e` with `e_* (dx) = c dx`,
`0 < c < ∞`, carrying `S R` onto `S' (T R)`: an `L^p` bound with constant `B` for the image
family `T(E)` gives the same bound for `E`. -/
theorem lpBound_of_lpBound_image (e : Point d ≃ᵐ Point d') {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hc : c ≠ ⊤) (he : (volume : Measure (Point d)).map e = c • volume)
    (S : Rectangle d → Set (Point d)) (S' : Rectangle d' → Set (Point d'))
    (T : Rectangle d → Rectangle d') (hT : ∀ R, e ⁻¹' S' (T R) = S R)
    (E : Set (Rectangle d)) (p B : ℝ)
    (h : ∀ g : Point d' → ℝ, MemLp g (ENNReal.ofReal p) volume →
      eLpNorm (setAverageMaximal volume S' (T '' E) g) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal B * eLpNorm g (ENNReal.ofReal p) volume)
    (f : Point d → ℝ) (hf : MemLp f (ENNReal.ofReal p) volume) :
    eLpNorm (setAverageMaximal volume S E f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal p) volume := by
  have hgf : (f ∘ e.symm) ∘ e = f := funext fun x => by simp
  -- `g = f ∘ e⁻¹` lies in `L^p(e_* dx) = L^p(c dx) = L^p(dx)`.
  have hg_map : MemLp (f ∘ e.symm) (ENNReal.ofReal p) (volume.map e) := by
    rw [e.measurableEmbedding.memLp_map_measure_iff, hgf]
    exact hf
  have hg : MemLp (f ∘ e.symm) (ENNReal.ofReal p) volume := by
    rw [he] at hg_map
    have h' := hg_map.smul_measure (c := c⁻¹) (ENNReal.inv_ne_top.2 hc0)
    rwa [smul_smul, ENNReal.inv_mul_cancel hc0 hc, one_smul] at h'
  -- `M_E f = M_{T(E)} g ∘ e`.
  have hM : setAverageMaximal volume S E f =
      setAverageMaximal volume S' (T '' E) (f ∘ e.symm) ∘ e := by
    funext x
    rw [Function.comp_apply, ← setAverageMaximal_map_equiv volume e S S' T hT E f x, he,
      setAverageMaximal_smul_measure _ hc0 hc]
  calc eLpNorm (setAverageMaximal volume S E f) (ENNReal.ofReal p) volume
      = c ^ (1 / ENNReal.ofReal p).toReal *
          eLpNorm (setAverageMaximal volume S' (T '' E) (f ∘ e.symm)) (ENNReal.ofReal p)
            volume := by
        rw [hM, eLpNorm_comp_of_map_eq_smul e hc0 he]
    _ ≤ c ^ (1 / ENNReal.ofReal p).toReal *
          (ENNReal.ofReal B * eLpNorm (f ∘ e.symm) (ENNReal.ofReal p) volume) := by
        gcongr
        exact h _ hg
    _ = ENNReal.ofReal B *
          (c ^ (1 / ENNReal.ofReal p).toReal * eLpNorm (f ∘ e.symm) (ENNReal.ofReal p) volume) :=
        mul_left_comm _ _ _
    _ = ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal p) volume := by
        rw [← eLpNorm_comp_of_map_eq_smul e hc0 he, hgf]

/-- Transfer of `L^p` bounds in the opposite direction, for a measure-preserving change of
variables: an `L^p` bound with constant `B` for `E` gives the same bound for `T(E)`. -/
theorem lpBound_image_of_lpBound (e : Point d ≃ᵐ Point d')
    (he : MeasurePreserving e volume volume)
    (S : Rectangle d → Set (Point d)) (S' : Rectangle d' → Set (Point d'))
    (T : Rectangle d → Rectangle d') (hT : ∀ R, e ⁻¹' S' (T R) = S R)
    (E : Set (Rectangle d)) (p B : ℝ)
    (h : ∀ f : Point d → ℝ, MemLp f (ENNReal.ofReal p) volume →
      eLpNorm (setAverageMaximal volume S E f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal p) volume)
    (g : Point d' → ℝ) (hg : MemLp g (ENNReal.ofReal p) volume) :
    eLpNorm (setAverageMaximal volume S' (T '' E) g) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal B * eLpNorm g (ENNReal.ofReal p) volume := by
  have hfg : (g ∘ e) ∘ e.symm = g := funext fun y => by simp
  have hf : MemLp (g ∘ e) (ENNReal.ofReal p) volume := by
    rw [← e.measurableEmbedding.memLp_map_measure_iff, he.map_eq]
    exact hg
  have hM : setAverageMaximal volume S' (T '' E) g ∘ e = setAverageMaximal volume S E (g ∘ e) := by
    funext x
    have hx := setAverageMaximal_map_equiv volume e S S' T hT E (g ∘ e) x
    rwa [he.map_eq, hfg] at hx
  have hnorm : ∀ {ε : Type _} [TopologicalSpace ε] [ContinuousENorm ε] (G : Point d' → ε),
      eLpNorm (G ∘ e) (ENNReal.ofReal p) volume = eLpNorm G (ENNReal.ofReal p) volume := by
    intro ε _ _ G
    rw [← e.measurableEmbedding.eLpNorm_map_measure, he.map_eq]
  calc eLpNorm (setAverageMaximal volume S' (T '' E) g) (ENNReal.ofReal p) volume
      = eLpNorm (setAverageMaximal volume S E (g ∘ e)) (ENNReal.ofReal p) volume := by
        rw [← hM, hnorm]
    _ ≤ ENNReal.ofReal B * eLpNorm (g ∘ e) (ENNReal.ofReal p) volume := h _ hf
    _ = ENNReal.ofReal B * eLpNorm g (ENNReal.ofReal p) volume := by rw [hnorm]

end ChangeOfVariables

/-! ## Block dilations -/

section Dilation

variable {m : ℕ} {d : Fin m → ℕ}

/-- The box `c Q = {c y : y ∈ Q}`, with both corners multiplied by `c > 0`. -/
def dilateBox {ι : Type*} (c : ℝ) (hc : 0 < c) (Q : Box ι) : Box ι where
  lower j := c * Q.lower j
  upper j := c * Q.upper j
  lower_lt_upper j := mul_lt_mul_of_pos_left (Q.lower_lt_upper j) hc

@[simp]
theorem dilateBox_lower {ι : Type*} (c : ℝ) (hc : 0 < c) (Q : Box ι) (j : ι) :
    (dilateBox c hc Q).lower j = c * Q.lower j := rfl

@[simp]
theorem dilateBox_upper {ι : Type*} (c : ℝ) (hc : 0 < c) (Q : Box ι) (j : ι) :
    (dilateBox c hc Q).upper j = c * Q.upper j := rfl

/-- The rectangle `δ_λ R` with factors `λ₁ R₁, …, λ_m R_m`. -/
def dilateRect (lam : Fin m → ℝ) (hlam : ∀ i, 0 < lam i) (R : Rectangle d) : Rectangle d :=
  fun i => dilateBox (lam i) (hlam i) (R i)

/-- The factor `λᵢ` attached to a scalar coordinate of `ℝ^d` lying in block `i`. -/
def blockFactor (lam : Fin m → ℝ) (q : Fin (∑ i, d i)) : ℝ :=
  lam ((finSigmaFinEquiv (n := d)).symm q).1

theorem blockFactor_finSigmaFinEquiv (lam : Fin m → ℝ) (i : Fin m) (l : Fin (d i)) :
    blockFactor (d := d) lam (finSigmaFinEquiv ⟨i, l⟩) = lam i := by
  simp [blockFactor]

theorem blockFactor_pos {lam : Fin m → ℝ} (hlam : ∀ i, 0 < lam i) (q : Fin (∑ i, d i)) :
    0 < blockFactor (d := d) lam q :=
  hlam _

/-- The block dilation `δ_λ x = (λ₁ x₁, …, λ_m x_m)` of `ℝ^d`, a measurable equivalence. -/
def dilatePoint (lam : Fin m → ℝ) (hlam : ∀ i, 0 < lam i) : Point d ≃ᵐ Point d where
  toFun x q := blockFactor lam q * x q
  invFun y q := (blockFactor lam q)⁻¹ * y q
  left_inv x := funext fun q => by
    simp only
    rw [← mul_assoc, inv_mul_cancel₀ (blockFactor_pos hlam q).ne', one_mul]
  right_inv y := funext fun q => by
    simp only
    rw [← mul_assoc, mul_inv_cancel₀ (blockFactor_pos hlam q).ne', one_mul]
  measurable_toFun := Measurable.of_eval fun q => (measurable_pi_apply q).const_mul _
  measurable_invFun := Measurable.of_eval fun q => (measurable_pi_apply q).const_mul _

theorem dilatePoint_apply (lam : Fin m → ℝ) (hlam : ∀ i, 0 < lam i) (x : Point d)
    (q : Fin (∑ i, d i)) : dilatePoint lam hlam x q = blockFactor lam q * x q := rfl

theorem dilatePoint_finSigmaFinEquiv (lam : Fin m → ℝ) (hlam : ∀ i, 0 < lam i) (x : Point d)
    (i : Fin m) (l : Fin (d i)) :
    dilatePoint lam hlam x (finSigmaFinEquiv (n := d) ⟨i, l⟩) =
      lam i * x (finSigmaFinEquiv (n := d) ⟨i, l⟩) := by
  rw [dilatePoint_apply, blockFactor_finSigmaFinEquiv]

/-- `δ_λ` is the linear map with diagonal matrix `diag(λ_{block(q)})`. -/
theorem coe_dilatePoint_eq_toLin' (lam : Fin m → ℝ) (hlam : ∀ i, 0 < lam i) :
    ⇑(dilatePoint (d := d) lam hlam) = Matrix.toLin' (Matrix.diagonal (blockFactor lam)) := by
  funext x q
  rw [Matrix.toLin'_apply, Matrix.mulVec_diagonal, dilatePoint_apply]

/-- The determinant of `δ_λ`: block `i` contributes `dᵢ` diagonal entries equal to `λᵢ`. -/
theorem prod_blockFactor (lam : Fin m → ℝ) :
    ∏ q, blockFactor (d := d) lam q = ∏ i, lam i ^ d i := by
  rw [← (finSigmaFinEquiv (n := d)).prod_comp (blockFactor lam), Fintype.prod_sigma]
  simp [blockFactor_finSigmaFinEquiv]

/-- `δ_λ` multiplies Lebesgue measure by the constant `∏ᵢ λᵢ^{dᵢ}`: the image of `dx` under
`δ_λ` is `(∏ᵢ λᵢ^{dᵢ})⁻¹ dx`. -/
theorem map_dilatePoint_volume (lam : Fin m → ℝ) (hlam : ∀ i, 0 < lam i) :
    (volume : Measure (Point d)).map (dilatePoint lam hlam) =
      ENNReal.ofReal (∏ i, lam i ^ d i)⁻¹ • volume := by
  have hpos : 0 < ∏ q, blockFactor (d := d) lam q :=
    Finset.prod_pos fun q _ => blockFactor_pos hlam q
  rw [coe_dilatePoint_eq_toLin', Real.map_matrix_volume_pi_eq_smul_volume_pi, Matrix.det_diagonal,
    abs_of_pos (inv_pos.2 hpos), prod_blockFactor]
  rw [Matrix.det_diagonal]
  exact hpos.ne'

theorem dilatePoint_scale_ne_zero (lam : Fin m → ℝ) (hlam : ∀ i, 0 < lam i) :
    ENNReal.ofReal (∏ i, lam i ^ d i)⁻¹ ≠ 0 := by
  rw [Ne, ENNReal.ofReal_eq_zero, not_le]
  exact inv_pos.2 (Finset.prod_pos fun i _ => pow_pos (hlam i) _)

theorem dilatePoint_mem_rectangle_iff (lam : Fin m → ℝ) (hlam : ∀ i, 0 < lam i)
    {R : Rectangle d} {x : Point d} :
    dilatePoint lam hlam x ∈ rectangle (dilateRect lam hlam R) ↔ x ∈ rectangle R := by
  simp only [rectangle, Set.mem_ofPred_eq, dilatePoint_finSigmaFinEquiv, dilateRect,
    dilateBox_lower, dilateBox_upper]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  exact ⟨fun h => ⟨lt_of_mul_lt_mul_left h.1 (hlam i).le, le_of_mul_le_mul_left h.2 (hlam i)⟩,
    fun h => ⟨mul_lt_mul_of_pos_left h.1 (hlam i), mul_le_mul_of_nonneg_left h.2 (hlam i).le⟩⟩

theorem preimage_dilatePoint_rectangle (lam : Fin m → ℝ) (hlam : ∀ i, 0 < lam i)
    (R : Rectangle d) :
    dilatePoint lam hlam ⁻¹' rectangle (dilateRect lam hlam R) = rectangle R :=
  Set.ext fun _ => dilatePoint_mem_rectangle_iff lam hlam

theorem dilatePoint_mem_openRectangle_iff (lam : Fin m → ℝ) (hlam : ∀ i, 0 < lam i)
    {R : Rectangle d} {x : Point d} :
    dilatePoint lam hlam x ∈ openRectangle (dilateRect lam hlam R) ↔ x ∈ openRectangle R := by
  simp only [openRectangle, Set.mem_ofPred_eq, dilatePoint_finSigmaFinEquiv, dilateRect,
    dilateBox_lower, dilateBox_upper]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  exact ⟨fun h => ⟨lt_of_mul_lt_mul_left h.1 (hlam i).le, lt_of_mul_lt_mul_left h.2 (hlam i).le⟩,
    fun h => ⟨mul_lt_mul_of_pos_left h.1 (hlam i), mul_lt_mul_of_pos_left h.2 (hlam i)⟩⟩

theorem preimage_dilatePoint_openRectangle (lam : Fin m → ℝ) (hlam : ∀ i, 0 < lam i)
    (R : Rectangle d) :
    dilatePoint lam hlam ⁻¹' openRectangle (dilateRect lam hlam R) = openRectangle R :=
  Set.ext fun _ => dilatePoint_mem_openRectangle_iff lam hlam

/-- The `i`th factor of `δ_λ R` has side `λᵢ` times the side of `Rᵢ`: if `R` has side tuple
`s`, then `δ_λ R` has side tuple `(λ₁ s₁, …, λ_m s_m)`. -/
theorem hasSides_dilateRect (lam : Fin m → ℝ) (hlam : ∀ i, 0 < lam i) {R : Rectangle d}
    {s : Fin m → ℝ} (h : HasSides R s) :
    HasSides (dilateRect lam hlam R) (fun i => lam i * s i) := by
  intro i j
  simp only [dilateRect, dilateBox_lower, dilateBox_upper]
  rw [← mul_sub, h i j]

/-- Dilating a product of cubes gives a product of cubes. -/
theorem dilateRect_mem_cubeRectangles (lam : Fin m → ℝ) (hlam : ∀ i, 0 < lam i)
    {R : Rectangle d} (h : R ∈ cubeRectangles d) :
    dilateRect lam hlam R ∈ cubeRectangles d := by
  intro i j j'
  simp only [dilateRect, dilateBox_lower, dilateBox_upper]
  rw [← mul_sub, ← mul_sub, h i j j']

/-- Dilating a product of cubes gives a product of cubes (`IsCubeProduct` form). -/
theorem isCubeProduct_dilateRect (lam : Fin m → ℝ) (hlam : ∀ i, 0 < lam i)
    {R : Rectangle d} (h : IsCubeProduct R) : IsCubeProduct (dilateRect lam hlam R) :=
  dilateRect_mem_cubeRectangles lam hlam h

/-- Dilation invariance of `L^p` bounds (half-open rectangles): an `L^p` bound with constant
`B` for the maximal operator of the dilated family `δ_λ F` gives the same bound for `F`. -/
theorem lpBound_of_lpBound_dilateRect (lam : Fin m → ℝ) (hlam : ∀ i, 0 < lam i)
    {F : Set (Rectangle d)} {p B : ℝ}
    (h : ∀ f : Point d → ℝ, MemLp f (ENNReal.ofReal p) volume →
      eLpNorm (setAverageMaximal volume rectangle (dilateRect lam hlam '' F) f)
          (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal p) volume) :
    ∀ f : Point d → ℝ, MemLp f (ENNReal.ofReal p) volume →
      eLpNorm (setAverageMaximal volume rectangle F f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal p) volume :=
  lpBound_of_lpBound_image (dilatePoint lam hlam) (dilatePoint_scale_ne_zero lam hlam)
    ENNReal.ofReal_ne_top (map_dilatePoint_volume lam hlam) rectangle rectangle
    (dilateRect lam hlam) (preimage_dilatePoint_rectangle lam hlam) F p B h

/-- Dilation invariance of `L^p` bounds for open rectangles. -/
theorem lpBound_of_lpBound_dilateRect_open (lam : Fin m → ℝ) (hlam : ∀ i, 0 < lam i)
    {F : Set (Rectangle d)} {p B : ℝ}
    (h : ∀ f : Point d → ℝ, MemLp f (ENNReal.ofReal p) volume →
      eLpNorm (setAverageMaximal volume openRectangle (dilateRect lam hlam '' F) f)
          (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal p) volume) :
    ∀ f : Point d → ℝ, MemLp f (ENNReal.ofReal p) volume →
      eLpNorm (setAverageMaximal volume openRectangle F f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal p) volume :=
  lpBound_of_lpBound_image (dilatePoint lam hlam) (dilatePoint_scale_ne_zero lam hlam)
    ENNReal.ofReal_ne_top (map_dilatePoint_volume lam hlam) openRectangle openRectangle
    (dilateRect lam hlam) (preimage_dilatePoint_openRectangle lam hlam) F p B h

/-- A lower bound for the `L^p` operator norm of `M_F` is also a lower bound for that of
`M_{δ_λ F}` (half-open rectangles). -/
theorem normLowerBound_dilateRect (lam : Fin m → ℝ) (hlam : ∀ i, 0 < lam i)
    {F : Set (Rectangle d)} {p c : ℝ} (h : NormLowerBound volume rectangle F p c) :
    NormLowerBound volume rectangle (dilateRect lam hlam '' F) p c :=
  fun B hB => h B (lpBound_of_lpBound_dilateRect lam hlam hB)

/-- A lower bound for the `L^p` operator norm of `M_F` is also a lower bound for that of
`M_{δ_λ F}` (open rectangles). -/
theorem normLowerBound_dilateRect_open (lam : Fin m → ℝ) (hlam : ∀ i, 0 < lam i)
    {F : Set (Rectangle d)} {p c : ℝ} (h : NormLowerBound volume openRectangle F p c) :
    NormLowerBound volume openRectangle (dilateRect lam hlam '' F) p c :=
  fun B hB => h B (lpBound_of_lpBound_dilateRect_open lam hlam hB)

end Dilation

/-! ## Block permutations of open rectangles -/

section PermutationOpen

variable {m : ℕ} {d : Fin m → ℕ} (σ : Equiv.Perm (Fin m))

theorem permPoint_mem_openRectangle_iff {R : Rectangle d} {x : Point d} :
    permPoint σ x ∈ openRectangle (permRect σ R) ↔ x ∈ openRectangle R := by
  simp only [openRectangle, Set.mem_ofPred_eq, permPoint_finSigmaFinEquiv, permRect]
  exact (σ.surjective.forall (p := fun k => ∀ l : Fin (d k),
    (R k).lower l < x (finSigmaFinEquiv (n := d) ⟨k, l⟩) ∧
      x (finSigmaFinEquiv (n := d) ⟨k, l⟩) < (R k).upper l)).symm

theorem preimage_permPoint_openRectangle (R : Rectangle d) :
    permPoint σ ⁻¹' openRectangle (permRect σ R) = openRectangle R :=
  Set.ext fun _ => permPoint_mem_openRectangle_iff σ

/-- The maximal function `M_{E,μ}` over open rectangles is carried to the maximal function of
the permuted family and the image measure. -/
theorem setAverageMaximal_openRectangle_map_permPoint (μ : Measure (Point d))
    (E : Set (Rectangle d)) (f : Point d → ℝ) (x : Point d) :
    setAverageMaximal (μ.map (permPoint σ)) openRectangle (permRect σ '' E)
        (f ∘ (permPoint σ).symm) (permPoint σ x) =
      setAverageMaximal μ openRectangle E f x :=
  setAverageMaximal_map_equiv μ (permPoint σ) openRectangle openRectangle (permRect σ)
    (preimage_permPoint_openRectangle σ) E f x

/-- Every rectangle of `ℝ^{d ∘ σ}` is a permuted rectangle `permRect σ R`. -/
theorem permRect_surjective : Function.Surjective (permRect (d := d) σ) := fun R' =>
  ⟨Equiv.piCongrLeft (fun k => Box (Fin (d k))) σ R', funext fun i => by simp [permRect]⟩

/-- `permRect σ R` has side tuple `s ∘ σ` exactly when `R` has side tuple `s`. -/
theorem hasSides_permRect_iff {R : Rectangle d} {s : Fin m → ℝ} :
    HasSides (permRect σ R) (s ∘ σ) ↔ HasSides R s := by
  simp only [HasSides, permRect, Function.comp_apply]
  exact (σ.surjective.forall (p := fun k => ∀ j : Fin (d k),
    (R k).upper j - (R k).lower j = s k)).symm

/-- Permuting the factors of the rectangles of `𝓡(S)` gives `𝓡` of the permuted side tuples
`{s ∘ σ : s ∈ S}`. -/
theorem image_permRect_scaleRectangles (S : Set (Fin m → ℝ)) :
    permRect σ '' scaleRectangles (d := d) S =
      scaleRectangles (d := fun i => d (σ i)) ((fun s => s ∘ σ) '' S) := by
  ext R'
  constructor
  · rintro ⟨R, ⟨s, hs, hR⟩, rfl⟩
    exact ⟨s ∘ σ, ⟨s, hs, rfl⟩, (hasSides_permRect_iff σ).2 hR⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, hR'⟩
    obtain ⟨R, rfl⟩ := permRect_surjective σ R'
    exact ⟨R, ⟨s, hs, (hasSides_permRect_iff σ).1 hR'⟩, rfl⟩

/-- An `L^p` bound for the permuted open family gives the same bound for the original one. -/
theorem lpBound_of_lpBound_permRect {E : Set (Rectangle d)} {p B : ℝ}
    (h : ∀ g : Point (fun i => d (σ i)) → ℝ, MemLp g (ENNReal.ofReal p) volume →
      eLpNorm (setAverageMaximal volume openRectangle (permRect σ '' E) g)
          (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal B * eLpNorm g (ENNReal.ofReal p) volume) :
    ∀ f : Point d → ℝ, MemLp f (ENNReal.ofReal p) volume →
      eLpNorm (setAverageMaximal volume openRectangle E f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal p) volume := by
  refine lpBound_of_lpBound_image (permPoint σ) one_ne_zero ENNReal.one_ne_top ?_
    openRectangle openRectangle (permRect σ) (preimage_permPoint_openRectangle σ) E p B h
  rw [(measurePreserving_permPoint σ).map_eq, one_smul]

/-- An `L^p` bound for the open family `E` gives the same bound for the permuted family. -/
theorem lpBound_permRect_of_lpBound {E : Set (Rectangle d)} {p B : ℝ}
    (h : ∀ f : Point d → ℝ, MemLp f (ENNReal.ofReal p) volume →
      eLpNorm (setAverageMaximal volume openRectangle E f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal p) volume) :
    ∀ g : Point (fun i => d (σ i)) → ℝ, MemLp g (ENNReal.ofReal p) volume →
      eLpNorm (setAverageMaximal volume openRectangle (permRect σ '' E) g)
          (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal B * eLpNorm g (ENNReal.ofReal p) volume :=
  lpBound_image_of_lpBound (permPoint σ) (measurePreserving_permPoint σ) openRectangle
    openRectangle (permRect σ) (preimage_permPoint_openRectangle σ) E p B h

/-- A lower bound for the `L^p` operator norm of the permuted open family is a lower bound for
the original family. -/
theorem normLowerBound_of_perm {E : Set (Rectangle d)} {p c : ℝ}
    (h : NormLowerBound (d := fun i => d (σ i)) volume openRectangle (permRect σ '' E) p c) :
    NormLowerBound volume openRectangle E p c :=
  fun B hB => h B (lpBound_permRect_of_lpBound σ hB)

/-- A lower bound for the `L^p` operator norm of the open family `E` is a lower bound for the
permuted family. -/
theorem normLowerBound_perm {E : Set (Rectangle d)} {p c : ℝ}
    (h : NormLowerBound volume openRectangle E p c) :
    NormLowerBound (d := fun i => d (σ i)) volume openRectangle (permRect σ '' E) p c :=
  fun B hB => h B (lpBound_of_lpBound_permRect σ hB)

/-- `permRect σ R` is a product of cubes exactly when `R` is. -/
theorem permRect_mem_cubeRectangles_iff {R : Rectangle d} :
    permRect σ R ∈ cubeRectangles (fun i => d (σ i)) ↔ R ∈ cubeRectangles d := by
  simp only [cubeRectangles, Set.mem_ofPred_eq, permRect]
  exact (σ.surjective.forall (p := fun k => ∀ j j' : Fin (d k),
    (R k).upper j - (R k).lower j = (R k).upper j' - (R k).lower j')).symm

/-- Lebesgue averages over permuted rectangles. -/
theorem measureAverage_permRect (R : Rectangle d) (F : Point (fun i => d (σ i)) → ℝ≥0∞) :
    measureAverage volume (permRect σ R) F = measureAverage volume R (F ∘ permPoint σ) := by
  unfold measureAverage
  have hmap := (measurePreserving_permPoint (d := d) σ).map_eq
  have h1 : ∫⁻ y in rectangle (permRect σ R), F y =
      ∫⁻ x in rectangle R, F (permPoint σ x) := by
    conv_lhs => rw [← hmap]
    rw [MeasurableEquiv.restrict_map, lintegral_map_equiv, preimage_permPoint_rectangle]
  have h2 : volume (rectangle (permRect σ R)) = volume (rectangle R) := by
    conv_lhs => rw [← hmap]
    rw [MeasurableEquiv.map_apply, preimage_permPoint_rectangle]
  rw [h1, h2]
  rfl

/-- The rectangular characteristic is invariant under block permutations:
`[w ∘ σ⁻¹]_{A_s} = [w]_{A_s}`. -/
theorem rectangularCharacteristic_comp_permPoint_symm (s : ℝ) (w : Point d → ℝ) :
    rectangularCharacteristic (d := fun i => d (σ i)) s (w ∘ (permPoint σ).symm) =
      rectangularCharacteristic s w := by
  unfold rectangularCharacteristic
  have hav₁ : ∀ R : Rectangle d,
      measureAverage volume (permRect σ R)
          (fun x => ENNReal.ofReal ((w ∘ (permPoint σ).symm) x)) =
        measureAverage volume R (fun x => ENNReal.ofReal (w x)) := by
    intro R
    rw [measureAverage_permRect]
    congr 1
    funext x
    simp
  have hav₂ : ∀ R : Rectangle d,
      measureAverage volume (permRect σ R)
          (fun x => ENNReal.ofReal ((w ∘ (permPoint σ).symm) x ^ (-(s - 1)⁻¹))) =
        measureAverage volume R (fun x => ENNReal.ofReal (w x ^ (-(s - 1)⁻¹))) := by
    intro R
    rw [measureAverage_permRect]
    congr 1
    funext x
    simp
  refine le_antisymm (iSup₂_le fun R' hR' => ?_) (iSup₂_le fun R hR => ?_)
  · obtain ⟨R, rfl⟩ := permRect_surjective σ R'
    rw [hav₁ R, hav₂ R]
    exact le_iSup₂ (f := fun R (_ : R ∈ cubeRectangles d) =>
      measureAverage volume R (fun x => ENNReal.ofReal (w x)) *
        measureAverage volume R (fun x => ENNReal.ofReal (w x ^ (-(s - 1)⁻¹))) ^ (s - 1))
      R ((permRect_mem_cubeRectangles_iff σ).1 hR')
  · refine le_iSup₂_of_le (permRect σ R) ((permRect_mem_cubeRectangles_iff σ).2 hR) ?_
    rw [hav₁ R, hav₂ R]

end PermutationOpen

/-! ## Weighted endpoint estimates along block permutations -/

section PermutationEndpoint

variable {n : ℕ} {d : Fin (n + 1) → ℕ} (σ : Equiv.Perm (Fin (n + 1)))

/-- The weighted endpoint estimate for the permuted open family and the weight `w ∘ σ⁻¹`
gives the endpoint estimate for the original family and weight, with the same power and
constant. -/
theorem endpointBound_of_perm {w : Point d → ℝ} {E : Set (Rectangle d)} {α C : ℝ}
    (h : EndpointBound (d := fun i => d (σ i))
      (weightedMeasure (w ∘ (permPoint σ).symm)) openRectangle (permRect σ '' E) α C) :
    EndpointBound (weightedMeasure w) openRectangle E α C := by
  intro f hf lam hlam
  rw [weightedMeasure_comp_permPoint_symm] at h
  have h' := h (f ∘ (permPoint σ).symm) (locallyIntegrable_comp_permPoint_symm σ hf) lam hlam
  rw [MeasurableEquiv.map_apply, lintegral_map_equiv] at h'
  simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply] at h'
  have hset : permPoint σ ⁻¹' {y | ENNReal.ofReal lam <
      setAverageMaximal ((weightedMeasure w).map (permPoint σ)) openRectangle
        (permRect σ '' E) (f ∘ (permPoint σ).symm) y} =
      {x | ENNReal.ofReal lam < setAverageMaximal (weightedMeasure w) openRectangle E f x} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, setAverageMaximal_openRectangle_map_permPoint]
  rw [← hset]
  exact h'

end PermutationEndpoint

end

end Zygmund.DyadicFamilies.HalfOpen.Uncoupled
