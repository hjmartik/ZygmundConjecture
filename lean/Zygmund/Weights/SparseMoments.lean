module

public import Zygmund.Weights.Definitions
public import Zygmund.Weights.ExponentialIntegral

/-!
# Overlap moments from a maximal bound

The proof of the sparse overlap on an arbitrary measure `μ` on `Point d`. Let `G` be a countable
family that is `η`-sparse with respect to `μ`, and suppose that the maximal function
`M_{G,μ}` over the same family satisfies `‖M_{G,μ} f‖_{L^p(μ)} ≤ B (p')^k ‖f‖_{L^p(μ)}` for
every `1 < p < ∞`. Then the overlap `h_G` satisfies

* `‖h_G‖_{L^q(μ)} ≤ max(B, 1) η⁻¹ q^k μ(sh G)^{1/q}` for `1 ≤ q < ∞`, and
* `∫_{sh G} exp(c (η h_G)^{1/k}) dμ ≤ (1 + e⁴) μ(sh G)` for `k > 0`, with `c` depending
  only on `B` and `k`.

For `1 < q < ∞` and `g ≥ 0`, choose disjoint `E_I ⊆ I` with `μ(E_I) ≥ η μ(I)`; then
`∫ h_G g dμ = ∑_{I ∈ G} μ(I) ⟨g⟩^μ_I ≤ η⁻¹ ∑_I ∫_{E_I} M_{G,μ} g dμ
  ≤ η⁻¹ μ(sh G)^{1/q} ‖M_{G,μ} g‖_{L^{q'}(μ)}`,
and the maximal bound at `p = q'` (where `p' = q`) followed by duality gives the moment
bound. For `q = 1`, sum `μ(I) ≤ η⁻¹ μ(E_I)`. The exponential bound follows from the
moments of `H = η h_G` by the optimized Chebyshev inequality of
`Zygmund.Weights.ExponentialTail` and the layer integral of
`Zygmund.Weights.ExponentialIntegral`.

The weighted measure `w dx` of a locally integrable `w` is finite on rectangles and
s-finite, so these bounds apply to it.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.Weighted

open Zygmund.RectangleGeometry

variable {m : ℕ} {d : Fin m → ℕ}

noncomputable section

/-! ## The weighted measure on rectangles -/

/-- `w dx` is s-finite, as a measure with density with respect to Lebesgue measure. -/
instance sFinite_weightedMeasure (w : Point d → ℝ) : SFinite (weightedMeasure w) := by
  unfold weightedMeasure
  infer_instance

/-- For locally integrable `w`, `μ(R) = ∫_R w dx` is finite on every rectangle `R`: the
rectangle lies in the compact closed box with the same corners. -/
theorem weightedMeasure_rectangle_ne_top {w : Point d → ℝ} (hw : LocallyIntegrable w volume)
    (R : Rectangle d) : weightedMeasure w (rectangle R) ≠ ⊤ := by
  set K : Set (Point d) := Set.univ.pi fun k : Fin (∑ i, d i) =>
    Set.Icc ((R (finSigmaFinEquiv.symm k).1).lower (finSigmaFinEquiv.symm k).2)
      ((R (finSigmaFinEquiv.symm k).1).upper (finSigmaFinEquiv.symm k).2) with hK
  have hKc : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hRK : rectangle R ⊆ K := by
    rw [rectangle_eq_pi]
    exact Set.pi_mono fun _ _ => Set.Ioc_subset_Icc_self
  have hint : IntegrableOn w (rectangle R) volume :=
    (hw.integrableOn_isCompact hKc).mono_set hRK
  rw [weightedMeasure, withDensity_apply _ (measurableSet_rectangle R)]
  exact hint.lintegral_lt_top.ne

/-! ## The overlap integral -/

/-- `∫ h_G g dμ = ∑_{I ∈ G} ∫_I g dμ`. -/
theorem lintegral_overlap_mul {μ : Measure (Point d)} {G : Set (Rectangle d)} (hG : G.Countable)
    {g : Point d → ℝ≥0∞} (hg : AEMeasurable g μ) :
    ∫⁻ x, overlap G x * g x ∂μ = ∑' R : G, ∫⁻ x in rectangle R.1, g x ∂μ := by
  have : Countable G := hG.to_subtype
  simp only [overlap, ← ENNReal.tsum_mul_right]
  rw [lintegral_tsum (f := fun (R : G) x => (rectangle R.1).indicator (fun _ => (1 : ℝ≥0∞)) x * g x)
    fun R => (aemeasurable_const.indicator (measurableSet_rectangle R.1)).mul hg]
  refine tsum_congr fun R => ?_
  rw [← lintegral_indicator (measurableSet_rectangle R.1)]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ rectangle R.1 <;> simp [hx]

/-- `∫ h_G dμ = ∑_{I ∈ G} μ(I)`. -/
theorem lintegral_overlap {μ : Measure (Point d)} {G : Set (Rectangle d)} (hG : G.Countable) :
    ∫⁻ x, overlap G x ∂μ = ∑' R : G, μ (rectangle R.1) := by
  have h := lintegral_overlap_mul (μ := μ) hG (g := fun _ => 1) aemeasurable_const
  simpa only [mul_one, setLIntegral_one] using h

/-- The overlap vanishes outside the shadow, so its support has measure at most `μ(sh G)`. -/
theorem setOf_overlap_ne_zero_subset (G : Set (Rectangle d)) :
    {x | overlap G x ≠ 0} ⊆ shadow G := fun _ hx => by
  by_contra h
  exact hx (overlap_eq_zero_of_notMem_shadow h)

/-! ## Sparse pieces -/

/-- From `η μ(I) ≤ μ(E_I)`: `μ(I) ≤ η⁻¹ μ(E_I)`. -/
theorem le_ofReal_inv_mul_of_ofReal_mul_le {a b : ℝ≥0∞} {eta : ℝ} (heta : 0 < eta)
    (h : ENNReal.ofReal eta * a ≤ b) : a ≤ ENNReal.ofReal eta⁻¹ * b := by
  calc a = ENNReal.ofReal eta⁻¹ * (ENNReal.ofReal eta * a) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 heta.le), inv_mul_cancel₀ heta.ne',
          ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal eta⁻¹ * b := by gcongr

/-- One rectangle of the duality estimate: if `E ⊆ I ∈ G` and `η μ(I) ≤ μ(E)` with
`μ(I) < ∞`, then `∫_I |f| dμ = μ(I) ⟨|f|⟩^μ_I ≤ η⁻¹ ∫_E M_{G,μ} f dμ`. If `μ(I) = 0`, both
the integral and the average vanish. -/
theorem setLIntegral_rectangle_le_measureMaximal {μ : Measure (Point d)} {G : Set (Rectangle d)}
    (hG : G.Countable) {R : Rectangle d} (hR : R ∈ G) {E : Set (Point d)}
    (hE : E ⊆ rectangle R) {eta : ℝ} (heta : 0 < eta)
    (hEm : ENNReal.ofReal eta * μ (rectangle R) ≤ μ E) (hRtop : μ (rectangle R) ≠ ⊤)
    (f : Point d → ℝ) :
    ∫⁻ x in rectangle R, ENNReal.ofReal |f x| ∂μ ≤
      ENNReal.ofReal eta⁻¹ * ∫⁻ x in E, measureMaximal μ G f x ∂μ := by
  rcases eq_or_ne (μ (rectangle R)) 0 with h0 | h0
  · rw [Measure.restrict_eq_zero.2 h0, lintegral_zero_measure]
    exact zero_le
  set a := measureAverage μ R fun y => ENNReal.ofReal |f y| with ha
  have hint : ∫⁻ x in rectangle R, ENNReal.ofReal |f x| ∂μ = μ (rectangle R) * a := by
    rw [ha, measureAverage, ENNReal.mul_div_cancel h0 hRtop]
  calc ∫⁻ x in rectangle R, ENNReal.ofReal |f x| ∂μ
      = μ (rectangle R) * a := hint
    _ ≤ (ENNReal.ofReal eta⁻¹ * μ E) * a := by
        gcongr
        exact le_ofReal_inv_mul_of_ofReal_mul_le heta hEm
    _ = ENNReal.ofReal eta⁻¹ * ∫⁻ x in E, a ∂μ := by
        rw [setLIntegral_const, mul_comm a, mul_assoc]
    _ ≤ ENNReal.ofReal eta⁻¹ * ∫⁻ x in E, measureMaximal μ G f x ∂μ := by
        gcongr ENNReal.ofReal eta⁻¹ * ?_
        exact setLIntegral_mono (measurable_measureMaximal μ hG f)
          fun x hx => measureAverage_le_measureMaximal hR (hE hx) f

/-- **The duality estimate of the sparse overlap.** If `G` is `η`-sparse with respect to `μ` and
`μ(sh G) < ∞`, then
`∫ h_G |f| dμ = ∑_{I ∈ G} μ(I) ⟨|f|⟩^μ_I ≤ η⁻¹ ∑_I ∫_{E_I} M_{G,μ} f dμ
  ≤ η⁻¹ ∫_{sh G} M_{G,μ} f dμ`. -/
theorem lintegral_overlap_mul_le {μ : Measure (Point d)} {G : Set (Rectangle d)}
    (hG : G.Countable) {eta : ℝ} (heta : 0 < eta) (hsp : MeasureSparse μ eta G)
    (hS : μ (shadow G) ≠ ⊤) {f : Point d → ℝ} (hf : AEMeasurable f μ) :
    ∫⁻ x, overlap G x * ENNReal.ofReal |f x| ∂μ ≤
      ENNReal.ofReal eta⁻¹ * ∫⁻ x in shadow G, measureMaximal μ G f x ∂μ := by
  have : Countable G := hG.to_subtype
  obtain ⟨E, hE, hdisj⟩ := hsp
  have hfm : AEMeasurable (fun x => ENNReal.ofReal |f x|) μ :=
    (hf.norm.ennreal_ofReal).congr (ae_of_all _ fun x => by simp [Real.norm_eq_abs])
  have hdisj' : Pairwise (Function.onFun (AEDisjoint μ) fun R : G => E R.1) := fun R S hRS =>
    (hdisj R.2 S.2 fun h => hRS (Subtype.ext h)).aedisjoint
  have hunion : (⋃ R : G, E R.1) ⊆ shadow G := Set.iUnion_subset fun R =>
    ((hE R.1 R.2).2.1).trans (rectangle_subset_shadow R.2)
  calc ∫⁻ x, overlap G x * ENNReal.ofReal |f x| ∂μ
      = ∑' R : G, ∫⁻ x in rectangle R.1, ENNReal.ofReal |f x| ∂μ := lintegral_overlap_mul hG hfm
    _ ≤ ∑' R : G, ENNReal.ofReal eta⁻¹ * ∫⁻ x in E R.1, measureMaximal μ G f x ∂μ :=
        tsum_le_tsum fun R =>
          setLIntegral_rectangle_le_measureMaximal hG R.2 (hE R.1 R.2).2.1 heta
            (hE R.1 R.2).2.2
            (ne_top_of_le_ne_top hS (measure_mono (rectangle_subset_shadow R.2))) f
    _ = ENNReal.ofReal eta⁻¹ * ∫⁻ x in ⋃ R : G, E R.1, measureMaximal μ G f x ∂μ := by
        rw [ENNReal.tsum_mul_left, lintegral_iUnion₀ (s := fun R : G => E R.1) (fun R => (hE R.1 R.2).1) hdisj']
    _ ≤ ENNReal.ofReal eta⁻¹ * ∫⁻ x in shadow G, measureMaximal μ G f x ∂μ :=
        by gcongr ENNReal.ofReal eta⁻¹ * ?_; exact lintegral_mono_set hunion

/-- **The case `q = 1`.** `∫ h_G dμ = ∑_{I ∈ G} μ(I) ≤ η⁻¹ ∑_I μ(E_I) ≤ η⁻¹ μ(sh G)`. -/
theorem lintegral_overlap_le {μ : Measure (Point d)} {G : Set (Rectangle d)}
    (hG : G.Countable) {eta : ℝ} (heta : 0 < eta) (hsp : MeasureSparse μ eta G) :
    ∫⁻ x, overlap G x ∂μ ≤ ENNReal.ofReal eta⁻¹ * μ (shadow G) := by
  have : Countable G := hG.to_subtype
  obtain ⟨E, hE, hdisj⟩ := hsp
  have hdisj' : Pairwise (Function.onFun (AEDisjoint μ) fun R : G => E R.1) := fun R S hRS =>
    (hdisj R.2 S.2 fun h => hRS (Subtype.ext h)).aedisjoint
  have hunion : (⋃ R : G, E R.1) ⊆ shadow G := Set.iUnion_subset fun R =>
    ((hE R.1 R.2).2.1).trans (rectangle_subset_shadow R.2)
  calc ∫⁻ x, overlap G x ∂μ = ∑' R : G, μ (rectangle R.1) := lintegral_overlap hG
    _ ≤ ∑' R : G, ENNReal.ofReal eta⁻¹ * μ (E R.1) :=
        tsum_le_tsum fun R => le_ofReal_inv_mul_of_ofReal_mul_le heta (hE R.1 R.2).2.2
    _ = ENNReal.ofReal eta⁻¹ * μ (⋃ R : G, E R.1) := by
        rw [ENNReal.tsum_mul_left, measure_iUnion₀ (f := fun R : G => E R.1) hdisj' fun R => (hE R.1 R.2).1]
    _ ≤ ENNReal.ofReal eta⁻¹ * μ (shadow G) := by
        gcongr ENNReal.ofReal eta⁻¹ * ?_
        exact measure_mono hunion

/-! ## Moments -/

/-- The conjugate exponent of `q' = q / (q - 1)` is `q' / (q' - 1) = q`. -/
theorem div_sub_one_div_div_sub_one {q : ℝ} (hq : 1 < q) :
    q / (q - 1) / (q / (q - 1) - 1) = q := by
  have h1 : q - 1 ≠ 0 := by linarith
  have h2 : q / (q - 1) - 1 = 1 / (q - 1) := by
    field_simp
    ring
  rw [h2]
  field_simp

theorem one_lt_div_sub_one {q : ℝ} (hq : 1 < q) : 1 < q / (q - 1) :=
  (one_lt_div (by linarith)).2 (by linarith)

/-- **Moments for `1 < q < ∞`.** If `0 < μ(sh G) < ∞`, then
`‖h_G‖_{L^q(μ)} ≤ η⁻¹ μ(sh G)^{1/q} B q^k`. For a test function `g ≥ 0` with
`‖g‖_{L^{q'}(μ)} < ∞`, so that `g < ∞` almost everywhere, the duality estimate, Hölder's
inequality on `sh G` and the maximal bound at `p = q'` (where `p' = q`) give
`∫ h_G g dμ ≤ η⁻¹ μ(sh G)^{1/q} ‖M_{G,μ} g‖_{L^{q'}(μ)} ≤ η⁻¹ μ(sh G)^{1/q} B q^k ‖g‖_{L^{q'}(μ)}`;
duality concludes. -/
theorem eLpNorm_overlap_le_of_one_lt {μ : Measure (Point d)} {G : Set (Rectangle d)}
    (hG : G.Countable) {B k eta : ℝ} (hB : 0 < B) (heta : 0 < eta)
    (hsp : MeasureSparse μ eta G)
    (hmax : ∀ p : ℝ, 1 < p → MaximalBound μ G p (B * (p / (p - 1)) ^ k))
    (hS0 : μ (shadow G) ≠ 0) (hS : μ (shadow G) ≠ ⊤) {q : ℝ} (hq : 1 < q) :
    eLpNorm (overlap G) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal eta⁻¹ * μ (shadow G) ^ (1 / q) * ENNReal.ofReal (B * q ^ k) := by
  have hq0 : 0 < q := by linarith
  have hq'1 : 1 < q / (q - 1) := one_lt_div_sub_one hq
  have hq'0 : 0 < q / (q - 1) := by linarith
  have hC0 : ENNReal.ofReal eta⁻¹ * μ (shadow G) ^ (1 / q) * ENNReal.ofReal (B * q ^ k) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · exact (ENNReal.ofReal_pos.2 (inv_pos.2 heta)).ne'
    · exact (ENNReal.rpow_pos (pos_iff_ne_zero.2 hS0) hS).ne'
    · exact (ENNReal.ofReal_pos.2 (mul_pos hB (Real.rpow_pos_of_pos hq0 k))).ne'
  refine eLpNorm_le_of_forall_test (measurable_overlap hG).aemeasurable hq
    (ne_top_of_le_ne_top hS (measure_mono (setOf_overlap_ne_zero_subset G))) fun g hg => ?_
  rcases eq_or_ne (eLpNorm g (ENNReal.ofReal (q / (q - 1))) μ) ⊤ with hgn | hgn
  · rw [hgn, ENNReal.mul_top hC0]
    exact le_top
  -- `g` is finite almost everywhere; replace it by the real function `f = g.toReal`.
  have hgfin : ∀ᵐ x ∂μ, g x ≠ ⊤ := by
    have h1 : ∫⁻ x, g x ^ (q / (q - 1)) ∂μ ≠ ⊤ := by
      intro htop
      apply hgn
      rw [eLpNorm_ofReal_eq_lintegral hg hq'0, htop,
        ENNReal.top_rpow_of_pos (one_div_pos.2 hq'0)]
    filter_upwards [ae_lt_top' (hg.pow_const (q / (q - 1))) h1] with x hx hgx
    rw [hgx, ENNReal.top_rpow_of_pos hq'0] at hx
    exact lt_irrefl _ hx
  have hfm : AEMeasurable (fun x => (g x).toReal) μ := hg.ennreal_toReal
  have hfg : ∀ᵐ x ∂μ, ENNReal.ofReal |(g x).toReal| = g x := by
    filter_upwards [hgfin] with x hx
    rw [abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx]
  have hnorm : eLpNorm (fun x => (g x).toReal) (ENNReal.ofReal (q / (q - 1))) μ =
      eLpNorm g (ENNReal.ofReal (q / (q - 1))) μ := by
    have hae : ∀ᵐ x ∂μ, ‖(g x).toReal‖ₑ = ‖g x‖ₑ := by
      filter_upwards [hfg] with x hx
      rw [Real.eNorm_eq_ofReal_abs, hx, eNorm_eq_self]
    have hne : ENNReal.ofReal (q / (q - 1)) ≠ 0 := by simpa using hq'0
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hne ENNReal.ofReal_ne_top hfm.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hne ENNReal.ofReal_ne_top hg.aestronglyMeasurable]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx]
  have hM := measurable_measureMaximal μ hG fun x => (g x).toReal
  have hexp : 1 / (q / (q - 1)) = (q - 1) / q := one_div_div _ _
  calc ∫⁻ x, overlap G x * g x ∂μ
      = ∫⁻ x, overlap G x * ENNReal.ofReal |(g x).toReal| ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hfg] with x hx
        rw [hx]
    _ ≤ ENNReal.ofReal eta⁻¹ *
          ∫⁻ x in shadow G, measureMaximal μ G (fun x => (g x).toReal) x ∂μ :=
        lintegral_overlap_mul_le hG heta hsp hS hfm
    _ ≤ ENNReal.ofReal eta⁻¹ * (μ (shadow G) ^ (1 / q) *
          eLpNorm (measureMaximal μ G fun x => (g x).toReal) (ENNReal.ofReal (q / (q - 1))) μ) := by
        gcongr ENNReal.ofReal eta⁻¹ * ?_
        rw [eLpNorm_ofReal_eq_lintegral hM.aemeasurable hq'0, hexp]
        exact setLIntegral_le_measure_rpow_mul hM.aemeasurable hq
    _ ≤ ENNReal.ofReal eta⁻¹ * (μ (shadow G) ^ (1 / q) * (ENNReal.ofReal (B * q ^ k) *
          eLpNorm (fun x => (g x).toReal) (ENNReal.ofReal (q / (q - 1))) μ)) := by
        gcongr
        have h := hmax (q / (q - 1)) hq'1 (fun x => (g x).toReal) hfm
        rwa [div_sub_one_div_div_sub_one hq] at h
    _ = ENNReal.ofReal eta⁻¹ * μ (shadow G) ^ (1 / q) * ENNReal.ofReal (B * q ^ k) *
          eLpNorm g (ENNReal.ofReal (q / (q - 1))) μ := by
        rw [hnorm]
        ring

/-- The constant `max(B, 1)` of the moment bound. -/
def overlapMomentConst (B : ℝ) : ℝ := max B 1

theorem one_le_overlapMomentConst (B : ℝ) : 1 ≤ overlapMomentConst B := le_max_right _ _

theorem overlapMomentConst_pos (B : ℝ) : 0 < overlapMomentConst B :=
  lt_of_lt_of_le one_pos (one_le_overlapMomentConst B)

/-- **Overlap moments** (the sparse overlap moment bound). If `G` is countable and `η`-sparse with
respect to `μ`, and `‖M_{G,μ} f‖_{L^p(μ)} ≤ B (p')^k ‖f‖_{L^p(μ)}` for every `1 < p < ∞`,
then `‖h_G‖_{L^q(μ)} ≤ max(B, 1) η⁻¹ q^k μ(sh G)^{1/q}` for every `1 ≤ q < ∞`. The bound
is trivial if `μ(sh G) = ∞`; if `μ(sh G) = 0`, then `h_G = 0` almost everywhere. -/
theorem eLpNorm_overlap_le_of_maximalBound {μ : Measure (Point d)} {G : Set (Rectangle d)}
    (hG : G.Countable) {B k eta : ℝ} (hB : 0 < B) (heta : 0 < eta)
    (hsp : MeasureSparse μ eta G)
    (hmax : ∀ p : ℝ, 1 < p → MaximalBound μ G p (B * (p / (p - 1)) ^ k)) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (overlap G) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (overlapMomentConst B * eta⁻¹ * q ^ k) * μ (shadow G) ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  have heta' : 0 < eta⁻¹ := inv_pos.2 heta
  have hpos : 0 < overlapMomentConst B * eta⁻¹ * q ^ k :=
    mul_pos (mul_pos (overlapMomentConst_pos B) heta') (Real.rpow_pos_of_pos hq0 k)
  rcases eq_or_ne (μ (shadow G)) ⊤ with hS | hS
  · rw [hS, ENNReal.top_rpow_of_pos (one_div_pos.2 hq0),
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hpos).ne']
    exact le_top
  rcases eq_or_ne (μ (shadow G)) 0 with hS0 | hS0
  · have h0 : overlap G =ᵐ[μ] 0 :=
      ae_iff.2 (measure_mono_null (setOf_overlap_ne_zero_subset G) hS0)
    rw [eLpNorm_congr_ae h0, eLpNorm_zero]
    exact zero_le
  rcases eq_or_lt_of_le hq with h1 | h1
  · -- `q = 1`.
    subst h1
    rw [eLpNorm_ofReal_eq_lintegral (measurable_overlap hG).aemeasurable one_pos]
    simp only [ENNReal.rpow_one, div_one, Real.one_rpow, mul_one]
    calc ∫⁻ x, overlap G x ∂μ ≤ ENNReal.ofReal eta⁻¹ * μ (shadow G) :=
          lintegral_overlap_le hG heta hsp
      _ ≤ ENNReal.ofReal (overlapMomentConst B * eta⁻¹) * μ (shadow G) := by
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
          nlinarith [one_le_overlapMomentConst B]
  · -- `1 < q`.
    calc eLpNorm (overlap G) (ENNReal.ofReal q) μ
        ≤ ENNReal.ofReal eta⁻¹ * μ (shadow G) ^ (1 / q) * ENNReal.ofReal (B * q ^ k) :=
          eLpNorm_overlap_le_of_one_lt hG hB heta hsp hmax hS0 hS h1
      _ = ENNReal.ofReal (eta⁻¹ * (B * q ^ k)) * μ (shadow G) ^ (1 / q) := by
          rw [ENNReal.ofReal_mul heta'.le]
          ring
      _ ≤ ENNReal.ofReal (overlapMomentConst B * eta⁻¹ * q ^ k) * μ (shadow G) ^ (1 / q) := by
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
          have hx : 0 ≤ eta⁻¹ * q ^ k := mul_nonneg heta'.le (Real.rpow_nonneg hq0.le k)
          calc eta⁻¹ * (B * q ^ k) = (eta⁻¹ * q ^ k) * B := by ring
            _ ≤ (eta⁻¹ * q ^ k) * overlapMomentConst B :=
                mul_le_mul_of_nonneg_left (le_max_left _ _) hx
            _ = overlapMomentConst B * eta⁻¹ * q ^ k := by ring

/-! ## Exponential integrability -/

/-- `‖c h‖_{L^q(μ)} = c ‖h‖_{L^q(μ)}` for `h ≥ 0`, `c ≥ 0` and `0 < q < ∞`. -/
theorem eLpNorm_ofReal_mul {μ : Measure (Point d)} {h : Point d → ℝ≥0∞} (hh : AEMeasurable h μ)
    (c : ℝ) {q : ℝ} (hq : 0 < q) :
    eLpNorm (fun x => ENNReal.ofReal c * h x) (ENNReal.ofReal q) μ =
      ENNReal.ofReal c * eLpNorm h (ENNReal.ofReal q) μ := by
  rw [eLpNorm_ofReal_eq_lintegral (hh.const_mul _) hq, eLpNorm_ofReal_eq_lintegral hh hq]
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top),
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hq).le, ← ENNReal.rpow_mul,
    mul_one_div_cancel hq.ne', ENNReal.rpow_one]

/-- The exponent `c = expConst (max(B, 1)) k` of the exponential bound. -/
def overlapExpConst (B k : ℝ) : ℝ := expConst (overlapMomentConst B) k

theorem overlapExpConst_pos (B k : ℝ) : 0 < overlapExpConst B k :=
  expConst_pos (overlapMomentConst_pos B) k

/-- **Overlap bounds from a maximal bound** (the sparse overlap, for an arbitrary s-finite
measure `μ`). If `G` is countable and `η`-sparse with respect to `μ`, and
`‖M_{G,μ} f‖_{L^p(μ)} ≤ B (p')^k ‖f‖_{L^p(μ)}` for every `1 < p < ∞`, then

* `‖h_G‖_{L^q(μ)} ≤ max(B, 1) η⁻¹ q^k μ(sh G)^{1/q}` for `1 ≤ q < ∞`, and
* `∫_{sh G} exp(c (η h_G)^{1/k}) dμ ≤ (1 + e⁴) μ(sh G)` with `c = overlapExpConst B k > 0`.

The constants depend only on `B` and `k`. The exponential bound applies the moments of
`H = η h_G`, `‖H‖_{L^q(μ)} ≤ max(B, 1) q^k μ(sh G)^{1/q}`. -/
theorem overlap_bounds_of_maximalBound {μ : Measure (Point d)} [SFinite μ]
    {G : Set (Rectangle d)} (hG : G.Countable) {B k eta : ℝ} (hB : 0 < B) (hk : 0 < k)
    (heta : 0 < eta) (hsp : MeasureSparse μ eta G)
    (hmax : ∀ p : ℝ, 1 < p → MaximalBound μ G p (B * (p / (p - 1)) ^ k)) :
    (∀ q : ℝ, 1 ≤ q → eLpNorm (overlap G) (ENNReal.ofReal q) μ ≤
        ENNReal.ofReal (overlapMomentConst B * eta⁻¹ * q ^ k) * μ (shadow G) ^ (1 / q)) ∧
    ∫⁻ x in shadow G, exp (ENNReal.ofReal (overlapExpConst B k) *
        (ENNReal.ofReal eta * overlap G x) ^ (1 / k)) ∂μ ≤
      ENNReal.ofReal expBound * μ (shadow G) := by
  have hmom : ∀ q : ℝ, 1 ≤ q → eLpNorm (overlap G) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (overlapMomentConst B * eta⁻¹ * q ^ k) * μ (shadow G) ^ (1 / q) :=
    fun q hq => eLpNorm_overlap_le_of_maximalBound hG hB heta hsp hmax hq
  refine ⟨hmom, ?_⟩
  refine setLIntegral_exp_le_of_eLpNorm_le (measurableSet_shadow hG)
    ((measurable_overlap hG).const_mul _).aemeasurable (overlapMomentConst_pos B) hk
    fun q hq => ?_
  have hq0 : 0 < q := by linarith
  rw [eLpNorm_ofReal_mul (measurable_overlap hG).aemeasurable eta hq0]
  calc ENNReal.ofReal eta * eLpNorm (overlap G) (ENNReal.ofReal q) μ
      ≤ ENNReal.ofReal eta * (ENNReal.ofReal (overlapMomentConst B * eta⁻¹ * q ^ k) *
          μ (shadow G) ^ (1 / q)) := by
        gcongr
        exact hmom q hq
    _ = ENNReal.ofReal (overlapMomentConst B * q ^ k) * μ (shadow G) ^ (1 / q) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul heta.le, mul_comm (overlapMomentConst B) eta⁻¹,
          mul_assoc eta⁻¹, ← mul_assoc eta, mul_inv_cancel₀ heta.ne', one_mul]

end

end Zygmund.Weighted
