module

public import Zygmund.Endpoint.SliceIntegration
public import Zygmund.Endpoint.SparseOverlap

/-!
# Shadows of the selected family

The first half of the proof of the weighted dyadic Zygmund endpoint. Let `G ⊆ F` be the ordered selection of
the Córdoba–Fefferman selection: for every `t` the slice `G_t` is `1/2`-sparse and
`sh(F_t) ⊆ {M_{D'} 1_{sh(G_t)} ≥ 1/2}` (the ordered selection halo on the complementary slices). For almost every `t`, the slice
weight `w(·, t)` satisfies `[w(·, t)]_{A_s} ≤ A`, so the fixed-family estimates apply to
`dμ_t = w(·, t) dx'`:

* Chebyshev's inequality and the strong maximal bound give
  `μ_t(sh(F_t)) ≤ 2^s ‖M_{D'} 1_{sh(G_t)}‖_{L^s(μ_t)}^s ≤ 2^s C₁ μ_t(sh(G_t))`, and integration
  in `t` gives comparison of the shadows of the original and selected families, `μ(sh(F)) ≤ 2^s C₁ μ(sh(G))`;
* the lower density bound of the rectangular weight density inequalities turns the `1/2`-sparse slices into
  `η`-sparse slices for `μ_t`, with `η = 2^{-s} A^{-1}`;
* with weakly incomparable slices and the slice overlap identity, the slice
  overlap estimate and Fubini's theorem give the exponential overlap estimate for the selected family,
  `∫_{sh(G)} exp(c h_G^{1/(m-2)}) dμ ≤ C₂ μ(sh(G))`, with `c = c₂ η^{1/(m-2)}`.

Here `m - 2 = n - 1`, where `n` is the number of free factors.
-/

open BoxIntegral MeasureTheory Set
open scoped ENNReal

public section

namespace Zygmund.Endpoint

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification

noncomputable section

/-! ## Elementary facts about grid families and weighted measures -/

/-- The exponential on `[0, ∞]` is monotone, hence measurable. -/
theorem measurable_exp : Measurable exp :=
  Monotone.measurable fun _ _ h => EReal.exp_monotone (EReal.coe_ennreal_le_coe_ennreal_iff.2 h)

/-- The slice of a finite family is finite. -/
theorem sliceFamily_finite {n : ℕ} {d : Fin (n + 1) → ℕ} {F : Set (Rectangle d)} (hF : F.Finite)
    (t : Fin (d (Fin.last n)) → ℝ) : (sliceFamily F t).Finite :=
  (hF.subset (t := {R | R ∈ F ∧ t ∈ R (Fin.last n)}) fun _ hR => hR.1).image _

/-- The slice of a family of grid rectangles consists of grid rectangles of the first `n` grids. -/
theorem sliceFamily_subset_gridRectangles {n : ℕ} {d : Fin (n + 1) → ℕ}
    {D : ∀ i, CubeGrid (d i)} {F : Set (Rectangle d)} (hF : F ⊆ gridRectangles D)
    (t : Fin (d (Fin.last n)) → ℝ) :
    sliceFamily F t ⊆ gridRectangles fun i : Fin n => D i.castSucc := by
  rintro _ ⟨R, ⟨hR, -⟩, rfl⟩ i
  exact hF hR i.castSucc

/-- A grid rectangle is a product of cubes. -/
theorem isCubeProduct_of_mem_gridRectangles {m : ℕ} {d : Fin m → ℕ} {D : ∀ i, CubeGrid (d i)}
    {R : Rectangle d} (hR : R ∈ gridRectangles D) : IsCubeProduct R := by
  intro i j j'
  obtain ⟨k, hk⟩ := hR i
  rw [(D i).side_length k _ hk j, (D i).side_length k _ hk j']

/-- For a locally integrable weight `v`, every rectangle has finite `v dx`-measure. -/
theorem withDensity_rectangle_ne_top {m : ℕ} {d : Fin m → ℕ} {v : Point d → ℝ}
    (hv : LocallyIntegrable v volume) (R : Rectangle d) :
    (volume.withDensity fun x => ENNReal.ofReal (v x)) (rectangle R) ≠ ∞ := by
  have hK : IsCompact (univ.pi fun k => Icc (lowerCoord R k) (upperCoord R k)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : rectangle R ⊆ univ.pi fun k => Icc (lowerCoord R k) (upperCoord R k) := by
    rw [rectangle_eq_pi]
    exact pi_mono fun _ _ => Ioc_subset_Icc_self
  refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
  rw [withDensity_apply _ hK.isClosed.measurableSet]
  exact (hv.integrableOn_isCompact hK).setLIntegral_lt_top.ne

/-! ## The halo estimate on one slice -/

/-- Chebyshev's inequality with the strong maximal bound: if `S ⊆ {M_D 1_E ≥ 1/2}`, then
`ν(S) ≤ 2^s ‖M_D 1_E‖_{L^s(ν)}^s ≤ 2^s C ν(E)` for `ν = v dx`. -/
theorem measure_le_of_halo {m : ℕ} {d : Fin m → ℕ} {s C : ℝ} (hs : 0 < s) {v : Point d → ℝ}
    (hM : StrongMaximalBound s C v) (D : ∀ i, CubeGrid (d i)) {S E : Set (Point d)}
    (hS : MeasurableSet S) (hE : MeasurableSet E)
    (hSE : S ⊆ {x | (2 : ℝ≥0∞)⁻¹ ≤
      maximal (gridRectangles D) (E.indicator fun _ => (1 : ℝ)) x}) :
    (volume.withDensity fun x => ENNReal.ofReal (v x)) S ≤
      ENNReal.ofReal (2 ^ s * C) * (volume.withDensity fun x => ENNReal.ofReal (v x)) E := by
  have h0 : (2 : ℝ≥0∞) ^ s ≠ 0 := (ENNReal.rpow_pos (by norm_num) ENNReal.ofNat_ne_top).ne'
  have htop : (2 : ℝ≥0∞) ^ s ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hs.le ENNReal.ofNat_ne_top
  have hcheb : ((2 : ℝ≥0∞) ^ s)⁻¹ * (volume.withDensity fun x => ENNReal.ofReal (v x)) S ≤
      ∫⁻ x, maximal (gridRectangles D) (E.indicator fun _ => (1 : ℝ)) x ^ s
        ∂(volume.withDensity fun x => ENNReal.ofReal (v x)) := by
    calc ((2 : ℝ≥0∞) ^ s)⁻¹ * (volume.withDensity fun x => ENNReal.ofReal (v x)) S
        = ∫⁻ _ in S, ((2 : ℝ≥0∞) ^ s)⁻¹
            ∂(volume.withDensity fun x => ENNReal.ofReal (v x)) := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in S, maximal (gridRectangles D) (E.indicator fun _ => (1 : ℝ)) x ^ s
            ∂(volume.withDensity fun x => ENNReal.ofReal (v x)) := by
          refine setLIntegral_mono' hS fun x hx => ?_
          rw [← ENNReal.inv_rpow]
          exact ENNReal.rpow_le_rpow (hSE hx) hs.le
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have hofReal : ENNReal.ofReal (2 ^ s * C) = (2 : ℝ≥0∞) ^ s * ENNReal.ofReal C := by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _),
      ← ENNReal.ofReal_rpow_of_nonneg zero_le_two hs.le, ENNReal.ofReal_ofNat]
  calc (volume.withDensity fun x => ENNReal.ofReal (v x)) S
      = (2 : ℝ≥0∞) ^ s *
          (((2 : ℝ≥0∞) ^ s)⁻¹ * (volume.withDensity fun x => ENNReal.ofReal (v x)) S) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel h0 htop, one_mul]
    _ ≤ (2 : ℝ≥0∞) ^ s * (ENNReal.ofReal C * (volume.withDensity fun x => ENNReal.ofReal (v x)) E) :=
        mul_le_mul' le_rfl (hcheb.trans (hM D E hE))
    _ = _ := by rw [hofReal, mul_assoc]

/-- Comparison of the shadows of the original and selected families. For the ordered selection `G` of a finite family `F`,
`μ(sh(F)) ≤ 2^s C₁ μ(sh(G))`. For almost every `t` the slice weight `w(·, t)` is positive,
locally integrable and satisfies `[w(·, t)]_{A_s} ≤ A`, so `measure_le_of_halo` and the slice
halo containment give `μ_t(sh(F_t)) ≤ 2^s C₁ μ_t(sh(G_t))`; integrate
in `t`, using `{x' : (x', t) ∈ sh(F)} = sh(F_t)`. -/
theorem measure_shadow_le_of_selection {n : ℕ} {d : Fin (n + 1) → ℕ}
    {s A C₁ c₂ C₂ : ℝ} (hs : 1 < s) {w : Point d → ℝ} (hw0 : ∀ x, 0 < w x)
    (hw : LocallyIntegrable w volume) (hslice : SliceApBound s A w)
    (hsup : DensityMaximalAndOverlapOnSlices n (fun i => d i.castSucc) s A C₁ c₂ C₂)
    (D : ∀ i, CubeGrid (d i)) {F G : Set (Rectangle d)} (hF : F.Finite) (hG : G.Finite)
    (hhalo : ∀ t, shadow (sliceFamily F t) ⊆
      {x' | (2 : ℝ≥0∞)⁻¹ ≤ maximal (gridRectangles fun i : Fin n => D i.castSucc)
        ((shadow (sliceFamily G t)).indicator fun _ => (1 : ℝ)) x'}) :
    (volume.withDensity fun x => ENNReal.ofReal (w x)) (shadow F) ≤
      ENNReal.ofReal (2 ^ s * C₁) *
        (volume.withDensity fun x => ENNReal.ofReal (w x)) (shadow G) := by
  have hwm := hw.aestronglyMeasurable
  rw [measure_withDensity_slice hwm (measurableSet_shadow hF.countable),
    measure_withDensity_slice hwm (measurableSet_shadow hG.countable),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hslice, ae_locallyIntegrable_slice hw] with t hAp hloc
  rw [shadow_slice, shadow_slice]
  exact measure_le_of_halo (by linarith) (hsup _ (fun _ => hw0 _) hloc hAp).2.1 _
    (measurableSet_shadow (sliceFamily_finite hF t).countable)
    (measurableSet_shadow (sliceFamily_finite hG t).countable) (hhalo t)

/-! ## Sparseness of the slices with respect to `μ_t` -/

/-- The first inequality of the rectangular weight density inequalities turns `1/2`-sparseness for Lebesgue measure
into `η`-sparseness for `ν = v dx`, with `η = 2^{-s} A^{-1}`, using the same sets `E_R`:
`ν(E_R)/ν(R) ≥ A^{-1} (|E_R|/|R|)^s ≥ A^{-1} 2^{-s}`. -/
theorem measureSparse_of_sparse {m : ℕ} {d : Fin m → ℕ} {s A : ℝ} (hs : 0 < s)
    {v : Point d → ℝ} (hv : LocallyIntegrable v volume) (hlow : LowerDensity s A v)
    {D : ∀ i, CubeGrid (d i)} {G : Set (Rectangle d)} (hGD : G ⊆ gridRectangles D)
    (hsp : Sparse (1 / 2) G) :
    MeasureSparse (volume.withDensity fun x => ENNReal.ofReal (v x)) ((2 : ℝ) ^ (-s) * A⁻¹) G := by
  obtain ⟨E, hE, hdisj⟩ := hsp
  refine ⟨E, fun R hR => ?_, hdisj⟩
  obtain ⟨hEm, hER, hEvol⟩ := hE R hR
  refine ⟨hEm, hER, ?_⟩
  have hlowR := hlow R (isCubeProduct_of_mem_gridRectangles (hGD hR)) (E R) hER hEm
  have hR0 := (volume_rectangle_pos R).ne'
  have hRtop := volume_rectangle_ne_top R
  have hνR := withDensity_rectangle_ne_top hv R
  have h1 : ENNReal.ofReal (1 / 2) ≤ volume (E R) / volume (rectangle R) :=
    (ENNReal.le_div_iff_mul_le (Or.inl hR0) (Or.inl hRtop)).2 hEvol
  have h2 : ENNReal.ofReal ((2 : ℝ) ^ (-s)) ≤ (volume (E R) / volume (rectangle R)) ^ s := by
    have : ENNReal.ofReal ((2 : ℝ) ^ (-s)) = ENNReal.ofReal (1 / 2) ^ s := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by norm_num) hs.le, one_div,
        Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]
    rw [this]
    exact ENNReal.rpow_le_rpow h1 hs.le
  have h3 : ENNReal.ofReal ((2 : ℝ) ^ (-s) * A⁻¹) ≤
      (volume.withDensity fun x => ENNReal.ofReal (v x)) (E R) /
        (volume.withDensity fun x => ENNReal.ofReal (v x)) (rectangle R) := by
    calc ENNReal.ofReal ((2 : ℝ) ^ (-s) * A⁻¹)
        = ENNReal.ofReal A⁻¹ * ENNReal.ofReal ((2 : ℝ) ^ (-s)) := by
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _), mul_comm]
      _ ≤ ENNReal.ofReal A⁻¹ * (volume (E R) / volume (rectangle R)) ^ s := mul_le_mul' le_rfl h2
      _ ≤ _ := hlowR
  rcases eq_or_ne ((volume.withDensity fun x => ENNReal.ofReal (v x)) (rectangle R)) 0 with
    h0 | h0
  · rw [h0, mul_zero]
    exact zero_le
  · exact (ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl hνR)).1 h3

/-- For almost every `t`, the `1/2`-sparse slice `G_t` of a family of grid rectangles is
`η`-sparse with respect to `μ_t`, with `η = 2^{-s} A^{-1}` (proof of the weighted dyadic Zygmund endpoint,
from the `A_s` inequality in the rectangular weight density inequalities). -/
theorem ae_measureSparse_sliceFamily {n : ℕ} {d : Fin (n + 1) → ℕ}
    {s A C₁ c₂ C₂ : ℝ} (hs : 1 < s) {w : Point d → ℝ} (hw0 : ∀ x, 0 < w x)
    (hw : LocallyIntegrable w volume) (hslice : SliceApBound s A w)
    (hsup : DensityMaximalAndOverlapOnSlices n (fun i => d i.castSucc) s A C₁ c₂ C₂)
    {D : ∀ i, CubeGrid (d i)} {G : Set (Rectangle d)} (hGD : G ⊆ gridRectangles D)
    (hGsp : ∀ t, Sparse (1 / 2) (sliceFamily G t)) :
    ∀ᵐ t ∂(volume : Measure (Fin (d (Fin.last n)) → ℝ)),
      MeasureSparse (sliceMeasure w t) ((2 : ℝ) ^ (-s) * A⁻¹) (sliceFamily G t) := by
  filter_upwards [hslice, ae_locallyIntegrable_slice hw] with t hAp hloc
  exact measureSparse_of_sparse (by linarith) hloc (hsup _ (fun _ => hw0 _) hloc hAp).1
    (sliceFamily_subset_gridRectangles hGD t) (hGsp t)

/-! ## The exponential estimate for the selected family -/

/-- The exponential overlap estimate for the selected family. Let `G` be a finite family of grid rectangles whose slices are
`1/2`-sparse and weakly incomparable and satisfy the slice overlap identity.
Then, with `η = 2^{-s} A^{-1}` and `c = c₂ η^{1/(m-2)}`,
`∫_{sh(G)} exp(c h_G^{1/(m-2)}) dμ = ∫ ∫_{sh(G_t)} exp(c₂ (η h_{G_t})^{1/(m-2)}) dμ_t dt
  ≤ C₂ ∫ μ_t(sh(G_t)) dt = C₂ μ(sh(G))`.
For almost every `t` the slice overlap estimate applies to `G_t` and `μ_t`, which is
`η`-sparse by `measureSparse_of_sparse`. Here `m - 2 = n - 1`. -/
theorem lintegral_exp_overlap_le_of_slices {n : ℕ} (hn : 2 ≤ n) {d : Fin (n + 1) → ℕ}
    {s A C₁ c₂ C₂ : ℝ} (hs : 1 < s) (hA : 0 < A) {w : Point d → ℝ} (hw0 : ∀ x, 0 < w x)
    (hw : LocallyIntegrable w volume) (hslice : SliceApBound s A w)
    (hsup : DensityMaximalAndOverlapOnSlices n (fun i => d i.castSucc) s A C₁ c₂ C₂)
    (D : ∀ i, CubeGrid (d i)) {G : Set (Rectangle d)} (hG : G.Finite)
    (hGD : G ⊆ gridRectangles D) (hGsp : ∀ t, Sparse (1 / 2) (sliceFamily G t))
    (hGslice : ∀ t, WeaklyIncomparable (sliceFamily G t) ∧
      ∀ x', overlap G (appendLastPoint x' t) = overlap (sliceFamily G t) x') :
    ∫⁻ x in shadow G,
        exp (ENNReal.ofReal (c₂ * ((2 : ℝ) ^ (-s) * A⁻¹) ^ (((n - 1 : ℕ) : ℝ)⁻¹)) *
          overlap G x ^ (((n - 1 : ℕ) : ℝ)⁻¹))
        ∂(volume.withDensity fun x => ENNReal.ofReal (w x)) ≤
      ENNReal.ofReal C₂ * (volume.withDensity fun x => ENNReal.ofReal (w x)) (shadow G) := by
  set p : ℝ := ((n - 1 : ℕ) : ℝ)⁻¹ with hp_def
  set η : ℝ := (2 : ℝ) ^ (-s) * A⁻¹ with hη_def
  have hp : p = ((n : ℝ) - 1)⁻¹ := by
    rw [hp_def, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hp0 : 0 ≤ p := inv_nonneg.2 (Nat.cast_nonneg _)
  have hη : 0 ≤ η := mul_nonneg (Real.rpow_nonneg zero_le_two _) (inv_nonneg.2 hA.le)
  have hwm := hw.aestronglyMeasurable
  have hsh := measurableSet_shadow hG.countable
  set f : Point d → ℝ≥0∞ := fun x => exp (ENNReal.ofReal (c₂ * η ^ p) * overlap G x ^ p)
    with hf_def
  have hfm : Measurable f :=
    measurable_exp.comp (((measurable_overlap hG.countable).pow_const p).const_mul _)
  have hgm : Measurable ((shadow G).indicator f) := hfm.indicator hsh
  calc ∫⁻ x in shadow G, f x ∂(volume.withDensity fun x => ENNReal.ofReal (w x))
      = ∫⁻ x, (shadow G).indicator f x ∂(volume.withDensity fun x => ENNReal.ofReal (w x)) :=
        (lintegral_indicator hsh _).symm
    _ = ∫⁻ t, ∫⁻ x', (shadow G).indicator f (appendLastPoint x' t) ∂(sliceMeasure w t) :=
        lintegral_withDensity_slice hwm _ hgm.aemeasurable
    _ ≤ ∫⁻ t, ENNReal.ofReal C₂ * sliceMeasure w t {x' | appendLastPoint x' t ∈ shadow G} := by
        refine lintegral_mono_ae ?_
        filter_upwards [hslice, ae_locallyIntegrable_slice hw] with t hAp hloc
        obtain ⟨hlow, -, hexp⟩ := hsup _ (fun _ => hw0 _) hloc hAp
        have hGt := sliceFamily_finite hG t
        have hGtD := sliceFamily_subset_gridRectangles hGD t
        have key := hexp _ _ hGtD hGt (hGslice t).1
          (measureSparse_of_sparse (by linarith) hloc hlow hGtD (hGsp t))
        rw [shadow_slice]
        refine le_trans (le_of_eq ?_) key
        rw [← lintegral_indicator (measurableSet_shadow hGt.countable)]
        refine lintegral_congr fun x' => ?_
        have hmem : appendLastPoint x' t ∈ shadow G ↔ x' ∈ shadow (sliceFamily G t) := by
          rw [← shadow_slice]
          rfl
        by_cases hx : x' ∈ shadow (sliceFamily G t)
        · rw [indicator_of_mem (hmem.2 hx), indicator_of_mem hx, hf_def]
          dsimp only
          rw [(hGslice t).2 x', ← hp, ENNReal.mul_rpow_of_nonneg _ _ hp0,
            ENNReal.ofReal_rpow_of_nonneg hη hp0, ENNReal.ofReal_mul' (Real.rpow_nonneg hη _),
            mul_assoc]
        · rw [indicator_of_notMem (fun h => hx (hmem.1 h)), indicator_of_notMem hx]
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, measure_withDensity_slice hwm hsh]

end

end Zygmund.Endpoint
