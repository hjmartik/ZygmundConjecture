module

public import Zygmund.Slicing.Endpoint
public import Zygmund.MaximalEstimates.Dyadic.WeightedTransfer
public import Zygmund.FixedFamily.HalfOpen.Moments
public import Zygmund.FixedFamily.EndpointConverse
public import Zygmund.Continuous.FreeScaleLower
public import Zygmund.Endpoint.ShiftedGrid

/-!
# Adjoining an independent dyadic factor: tensor norm identity and weighted endpoint

The proof uses the tensor norm identity (`maximalOpNorm_productFamily`), weighted
slice bounds (`weightedSliceMaximal_of_lebesgueStrong`), and integrated overlap
moments (`lintegral_overlap_rpow_le_of_sliced`). The endpoint is
`independentFactor_endpoint`.

Let `m = n + 1 ≥ 2`, `E' ⊆ 𝒟¹ × ⋯ × 𝒟^{m-1}` and `H` be a countable family of cubes in the
last factor `ℝ^{d_m}`. For a locally finite Borel measure `ν` on the first `m - 1` factors,
iterated averaging gives `M_{E' × H, ν ⊗ dy} f ≤ M_{E', ν}(M_H f)`, and testing on tensor
products `g(x') h(y)` gives the exact `Lᵖ` operator norm identity

  `‖M_{E' × H, ν ⊗ dy}‖_{p → p} = ‖M_{E', ν}‖_{p → p} · ‖M_H‖_{p → p}`.

For a single cube `Q`, `‖M_{Q}‖_{p → p} = 1`. Extending each slice weight `ϱ(·, t)` constantly
in the last coordinate preserves its rectangular `A_s` characteristic, so
the change of measure (`Maximal.weightedTransfer`) and the norm identity transfer
`‖M_{E'}‖_{p → p} ≤ B (p')^β` (`1 < p ≤ 2`, `β ≥ 0`) to the weighted slice estimate
`‖M_{E', μ_t}‖_{p → p} ≲ (p')^β` for all `1 < p < ∞`.

For `dμ = ϱ dx` satisfying the uniform rectangular weight condition on complementary slices in the last factor, Córdoba–Fefferman
selection, sparse duality on slices, the slice overlap identity and integration in `t` yield
`∫ h_G^q dμ ≤ (C q^β)^q μ(sh G)` for all `1 ≤ q < ∞`. For `β > 0`, exponential integrability and Young's inequality give the `L log^β L` endpoint.
For `β = 0`, letting
`q → ∞` yields `h_G ≤ C` almost everywhere and the weak-type `(1, 1)` bound. Finite exhaustion
completes the forward direction of the estimates after adjoining an independent side.
-/

open BoxIntegral MeasureTheory Set
open scoped ENNReal BigOperators

namespace Zygmund.DyadicFamilies.HalfOpen.Factors.TensorUpper

open Zygmund.RectangleGeometry

/-! ## Product rectangles, product measures and operator norms -/

/-- The projection of `x ∈ ℝ^{d₁+⋯+d_{n+1}}` onto the first `n` coordinate blocks. -/
@[expose] public def initialPoint {n : ℕ} {d : Fin (n + 1) → ℕ} (x : Point d) :
    Point (fun i : Fin n => d i.castSucc) :=
  fun j => x (Fin.cast (Fin.sum_univ_castSucc d).symm (Fin.castAdd (d (Fin.last n)) j))

/-- The projection of `x ∈ ℝ^{d₁+⋯+d_{n+1}}` onto the last coordinate block. -/
@[expose] public def lastPoint {n : ℕ} {d : Fin (n + 1) → ℕ} (x : Point d) :
    Fin (d (Fin.last n)) → ℝ :=
  fun j => x (Fin.cast (Fin.sum_univ_castSucc d).symm
    (Fin.natAdd (∑ i : Fin n, d i.castSucc) j))

/-- Combine a rectangle `R'` in the first `n` factors with a box `Q` in the last factor to form
the product rectangle `R' × Q`. -/
@[expose] public def appendLastRect {n : ℕ} {d : Fin (n + 1) → ℕ}
    (R' : Rectangle (fun i : Fin n => d i.castSucc))
    (Q : Box (Fin (d (Fin.last n)))) : Rectangle d :=
  Fin.lastCases (motive := fun i => Box (Fin (d i))) Q R'

/-- All cubes of a dyadic cube grid, across all integer scales. -/
@[expose] public def allGridCubes {k : ℕ} (D : CubeGrid k) : Set (Box (Fin k)) :=
  {Q | ∃ l : ℤ, Q ∈ D.cubes l}

/-- The product rectangle family `E' × H`: rectangles whose projection onto the first `n`
factors lies in `E'` and whose last factor lies in `H`. -/
@[expose] public def productFamily {n : ℕ} {d : Fin (n + 1) → ℕ}
    (E' : Set (Rectangle (fun i : Fin n => d i.castSucc)))
    (H : Set (Box (Fin (d (Fin.last n))))) : Set (Rectangle d) :=
  {R | initialProjection R ∈ E' ∧ R (Fin.last n) ∈ H}

/-- The product measure `ν ⊗ dy` on `Point d`, obtained by transporting the product of `ν` on
the first `n` blocks and Lebesgue measure on the last block along `appendLastPoint`. -/
@[expose] public noncomputable def prodLastMeasure {n : ℕ} {d : Fin (n + 1) → ℕ}
    (ν : Measure (Point (fun i : Fin n => d i.castSucc))) : Measure (Point d) :=
  (ν.prod (volume : Measure (Fin (d (Fin.last n)) → ℝ))).map
    (fun p => appendLastPoint p.1 p.2)

/-- Extend a function `v` on the first `n` coordinate blocks constantly in the last variable:
`(x', t) ↦ v(x')`. -/
@[expose] public def extendLastConst {n : ℕ} {d : Fin (n + 1) → ℕ}
    (v : Point (fun i : Fin n => d i.castSucc) → ℝ) : Point d → ℝ :=
  fun x => v (initialPoint x)

/-- The Lebesgue-average maximal operator `M_H` for a family `H` of boxes in `ℝ^k`:
`M_H g(y) = sup_{Q ∈ H, y ∈ Q} ⟨|g|⟩_Q`. -/
@[expose] public noncomputable def cubeFamilyMaximal {k : ℕ}
    (H : Set (Box (Fin k))) (g : (Fin k → ℝ) → ℝ) (y : Fin k → ℝ) : ℝ≥0∞ :=
  ⨆ Q ∈ H, ⨆ (_ : y ∈ (Q : Set (Fin k → ℝ))),
    (∫⁻ z in (Q : Set (Fin k → ℝ)), ENNReal.ofReal |g z| ∂volume) /
      volume (Q : Set (Fin k → ℝ))

/-- The maximal operator `M_{G,μ}` acting on `[0, ∞]`-valued functions:
`M_{G,μ} F(x) = sup_{R ∈ G, x ∈ R} ⟨F⟩_R^μ`. -/
@[expose] public noncomputable def measureMaximalENNReal {m : ℕ} {d : Fin m → ℕ}
    (μ : Measure (Point d)) (G : Set (Rectangle d)) (F : Point d → ℝ≥0∞)
    (x : Point d) : ℝ≥0∞ :=
  ⨆ R ∈ G, ⨆ (_ : x ∈ rectangle R), Weighted.measureAverage μ R F

/-- The `Lᵖ(μ) → Lᵖ(μ)` operator norm of `M_{G,μ}` in `[0, ∞]`, as the supremum of
`‖M_{G,μ} f‖_{Lᵖ(μ)} / ‖f‖_{Lᵖ(μ)}` over `μ`-measurable `f`. -/
@[expose] public noncomputable def maximalOpNorm {m : ℕ} {d : Fin m → ℕ}
    (μ : Measure (Point d)) (G : Set (Rectangle d)) (p : ℝ) : ℝ≥0∞ :=
  ⨆ (f : Point d → ℝ) (_ : AEMeasurable f μ),
    eLpNorm (Weighted.measureMaximal μ G f) (ENNReal.ofReal p) μ /
      eLpNorm f (ENNReal.ofReal p) μ

/-- The `Lᵖ → Lᵖ` operator norm of `M_H` on `ℝ^k` (with Lebesgue measure) in `[0, ∞]`. -/
@[expose] public noncomputable def cubeFamilyOpNorm {k : ℕ}
    (H : Set (Box (Fin k))) (p : ℝ) : ℝ≥0∞ :=
  ⨆ (h : (Fin k → ℝ) → ℝ) (_ : AEMeasurable h volume),
    eLpNorm (cubeFamilyMaximal H h) (ENNReal.ofReal p) volume /
      eLpNorm h (ENNReal.ofReal p) volume

/-! ## Iterated averaging and the tensor-product norm identity -/

/-- Iterated averaging on `R' × Q` with respect to `ν ⊗ dy`: for `y ∈ Q ∈ H`,
`⟨|f|⟩_{R' × Q}^{ν ⊗ dy} = ⟨x' ↦ ⟨|f(x', ·)|⟩_Q⟩_{R'}^ν ≤ ⟨M_H f(·, y)⟩_{R'}^ν`. -/
public theorem iterated_measureAverage_le {n : ℕ} {d : Fin (n + 1) → ℕ}
    (ν : Measure (Point (fun i : Fin n => d i.castSucc))) [IsLocallyFiniteMeasure ν]
    (H : Set (Box (Fin (d (Fin.last n)))))
    (R' : Rectangle (fun i : Fin n => d i.castSucc))
    {Q : Box (Fin (d (Fin.last n)))} (hQ : Q ∈ H)
    {y : Fin (d (Fin.last n)) → ℝ} (hy : y ∈ (Q : Set (Fin (d (Fin.last n)) → ℝ)))
    {f : Point d → ℝ} (hf : AEMeasurable f (prodLastMeasure ν)) :
    Weighted.measureAverage (prodLastMeasure ν) (appendLastRect R' Q)
        (fun z => ENNReal.ofReal |f z|) =
      Weighted.measureAverage ν R' (fun x' =>
        (∫⁻ z in (Q : Set (Fin (d (Fin.last n)) → ℝ)),
          ENNReal.ofReal |f (appendLastPoint x' z)| ∂volume) /
          volume (Q : Set (Fin (d (Fin.last n)) → ℝ))) ∧
    Weighted.measureAverage (prodLastMeasure ν) (appendLastRect R' Q)
        (fun z => ENNReal.ofReal |f z|) ≤
      Weighted.measureAverage ν R' (fun x' =>
        cubeFamilyMaximal H (fun z => f (appendLastPoint x' z)) y) := by
  have hinit_app : initialProjection (appendLastRect R' Q) = R' := by
    funext i
    simp [initialProjection, appendLastRect]
  have hlast_app : appendLastRect R' Q (Fin.last n) = Q := by
    simp [appendLastRect]
  have hpre : Endpoint.appendLastEquiv ⁻¹' rectangle (appendLastRect R' Q) =
      rectangle R' ×ˢ (Q : Set (Fin (d (Fin.last n)) → ℝ)) := by
    ext ⟨x', t⟩
    simp only [mem_preimage, Endpoint.coe_appendLastEquiv,
      Endpoint.mem_rectangle_appendLastPoint, hinit_app, hlast_app, mem_prod, Box.mem_coe]
  have hmap : prodLastMeasure ν =
      (ν.prod (volume : Measure (Fin (d (Fin.last n)) → ℝ))).map Endpoint.appendLastEquiv := by
    rw [prodLastMeasure, ← Endpoint.coe_appendLastEquiv]
  have hmeas_prod : prodLastMeasure ν (rectangle (appendLastRect R' Q)) =
      ν (rectangle R') * volume (Q : Set (Fin (d (Fin.last n)) → ℝ)) := by
    rw [hmap, MeasurableEquiv.map_apply, hpre, Measure.prod_prod]
  have hmp : MeasurePreserving (Endpoint.appendLastEquiv (d := d))
      (ν.prod (volume : Measure (Fin (d (Fin.last n)) → ℝ))) (prodLastMeasure ν) := by
    refine ⟨Endpoint.appendLastEquiv.measurable, hmap.symm⟩
  have hf_prod : AEMeasurable
      (fun p : Point (fun i : Fin n => d i.castSucc) × (Fin (d (Fin.last n)) → ℝ) =>
        ENNReal.ofReal |f (appendLastPoint p.1 p.2)|)
      (ν.prod (volume : Measure (Fin (d (Fin.last n)) → ℝ))) := by
    have h1 : AEMeasurable (fun z => ENNReal.ofReal |f z|) (prodLastMeasure ν) :=
      (continuous_abs.measurable.comp_aemeasurable hf).ennreal_ofReal
    have h2 := h1.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
    simpa only [Function.comp_def, Endpoint.coe_appendLastEquiv] using h2
  have hnum : ∫⁻ z in rectangle (appendLastRect R' Q), ENNReal.ofReal |f z| ∂(prodLastMeasure ν) =
      ∫⁻ x' in rectangle R',
        ∫⁻ z in (Q : Set (Fin (d (Fin.last n)) → ℝ)),
          ENNReal.ofReal |f (appendLastPoint x' z)| ∂volume ∂ν := by
    rw [← lintegral_indicator (Weighted.measurableSet_rectangle (appendLastRect R' Q)),
      hmap, lintegral_map_equiv]
    have hind : ∀ p : Point (fun i : Fin n => d i.castSucc) × (Fin (d (Fin.last n)) → ℝ),
        (rectangle (appendLastRect R' Q)).indicator (fun z => ENNReal.ofReal |f z|)
          (Endpoint.appendLastEquiv p) =
        (rectangle R' ×ˢ (Q : Set (Fin (d (Fin.last n)) → ℝ))).indicator
          (fun p => ENNReal.ofReal |f (appendLastPoint p.1 p.2)|) p := by
      rintro ⟨x', t⟩
      have hmem_iff : Endpoint.appendLastEquiv (x', t) ∈ rectangle (appendLastRect R' Q) ↔
          (x', t) ∈ rectangle R' ×ˢ (Q : Set (Fin (d (Fin.last n)) → ℝ)) := by
        change (x', t) ∈ Endpoint.appendLastEquiv ⁻¹' rectangle (appendLastRect R' Q) ↔ _
        rw [hpre]
      by_cases hxt : (x', t) ∈ rectangle R' ×ˢ (Q : Set (Fin (d (Fin.last n)) → ℝ))
      · rw [indicator_of_mem (hmem_iff.2 hxt), indicator_of_mem hxt, Endpoint.coe_appendLastEquiv]
      · rw [indicator_of_notMem (mt hmem_iff.1 hxt), indicator_of_notMem hxt]
    have hind_m : AEMeasurable
        ((rectangle R' ×ˢ (Q : Set (Fin (d (Fin.last n)) → ℝ))).indicator
          (fun p => ENNReal.ofReal |f (appendLastPoint p.1 p.2)|))
        (ν.prod (volume : Measure (Fin (d (Fin.last n)) → ℝ))) :=
      hf_prod.indicator ((Weighted.measurableSet_rectangle R').prod (Weighted.measurableSet_box Q))
    rw [lintegral_congr hind, lintegral_prod _ hind_m,
      ← lintegral_indicator (Weighted.measurableSet_rectangle R')]
    refine lintegral_congr fun x' => ?_
    by_cases hx' : x' ∈ rectangle R'
    · rw [indicator_of_mem hx', ← lintegral_indicator (Weighted.measurableSet_box Q)]
      refine lintegral_congr fun z => ?_
      by_cases hz : z ∈ (Q : Set (Fin (d (Fin.last n)) → ℝ))
      · have hmem : (x', z) ∈ rectangle R' ×ˢ (Q : Set (Fin (d (Fin.last n)) → ℝ)) := ⟨hx', hz⟩
        rw [indicator_of_mem hmem, indicator_of_mem hz]
      · have hnmem : (x', z) ∉ rectangle R' ×ˢ (Q : Set (Fin (d (Fin.last n)) → ℝ)) :=
          fun h => hz h.2
        rw [indicator_of_notMem hnmem, indicator_of_notMem hz]
    · rw [indicator_of_notMem hx']
      refine (lintegral_congr fun z => ?_).trans lintegral_zero
      have hnmem : (x', z) ∉ rectangle R' ×ˢ (Q : Set (Fin (d (Fin.last n)) → ℝ)) :=
        fun h => hx' h.1
      exact indicator_of_notMem hnmem _
  have hQvol : volume (Q : Set (Fin (d (Fin.last n)) → ℝ)) =
      ∏ j : Fin (d (Fin.last n)), ENNReal.ofReal (Q.upper j - Q.lower j) := by
    rw [Box.coe_eq_pi, Real.volume_pi_Ioc]
  have hQ0 : volume (Q : Set (Fin (d (Fin.last n)) → ℝ)) ≠ 0 := by
    rw [hQvol]
    exact Finset.prod_ne_zero_iff.2 fun j _ =>
      (ENNReal.ofReal_pos.2 (sub_pos.2 (Q.lower_lt_upper j))).ne'
  have hQt : volume (Q : Set (Fin (d (Fin.last n)) → ℝ)) ≠ ∞ := by
    rw [hQvol]
    exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
  have heq : Weighted.measureAverage (prodLastMeasure ν) (appendLastRect R' Q)
        (fun z => ENNReal.ofReal |f z|) =
      Weighted.measureAverage ν R' (fun x' =>
        (∫⁻ z in (Q : Set (Fin (d (Fin.last n)) → ℝ)),
          ENNReal.ofReal |f (appendLastPoint x' z)| ∂volume) /
          volume (Q : Set (Fin (d (Fin.last n)) → ℝ))) := by
    unfold Weighted.measureAverage
    set F : Point (fun i : Fin n => d i.castSucc) → ℝ≥0∞ :=
      fun x' => ∫⁻ z in (Q : Set (Fin (d (Fin.last n)) → ℝ)),
        ENNReal.ofReal |f (appendLastPoint x' z)| ∂volume
    calc (∫⁻ z in rectangle (appendLastRect R' Q), ENNReal.ofReal |f z| ∂(prodLastMeasure ν)) /
          prodLastMeasure ν (rectangle (appendLastRect R' Q))
        = (∫⁻ x' in rectangle R', F x' ∂ν) /
            (ν (rectangle R') * volume (Q : Set (Fin (d (Fin.last n)) → ℝ))) := by
          rw [hnum, hmeas_prod]
      _ = (∫⁻ x' in rectangle R', F x' ∂ν) *
            ((ν (rectangle R'))⁻¹ * (volume (Q : Set (Fin (d (Fin.last n)) → ℝ)))⁻¹) := by
          rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inr hQt) (Or.inr hQ0)]
      _ = ((∫⁻ x' in rectangle R', F x' ∂ν) *
            (volume (Q : Set (Fin (d (Fin.last n)) → ℝ)))⁻¹) * (ν (rectangle R'))⁻¹ := by
          rw [← mul_assoc, mul_right_comm]
      _ = (∫⁻ x' in rectangle R',
            F x' * (volume (Q : Set (Fin (d (Fin.last n)) → ℝ)))⁻¹ ∂ν) *
            (ν (rectangle R'))⁻¹ := by
          congr 1
          exact (lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hQ0)).symm
      _ = (∫⁻ x' in rectangle R', F x' / volume (Q : Set (Fin (d (Fin.last n)) → ℝ)) ∂ν) *
            (ν (rectangle R'))⁻¹ :=
          congrArg (· * (ν (rectangle R'))⁻¹)
            (lintegral_congr fun x' => (div_eq_mul_inv _ _).symm)
      _ = (∫⁻ x' in rectangle R', F x' / volume (Q : Set (Fin (d (Fin.last n)) → ℝ)) ∂ν) /
            ν (rectangle R') := (div_eq_mul_inv _ _).symm
  refine ⟨heq, heq.le.trans ?_⟩
  unfold Weighted.measureAverage cubeFamilyMaximal
  refine ENNReal.div_le_div_right (lintegral_mono fun x' => ?_) _
  exact le_iSup₂_of_le Q hQ (le_iSup_of_le hy le_rfl)

/-- Pointwise domination by iterated maximal operators:
`M_{E' × H, ν ⊗ dy} f(x', y) ≤ M_{E', ν}(M_H f(·, y))(x')`. -/
public theorem measureMaximal_productFamily_le {n : ℕ} {d : Fin (n + 1) → ℕ}
    (ν : Measure (Point (fun i : Fin n => d i.castSucc))) [IsLocallyFiniteMeasure ν]
    (E' : Set (Rectangle (fun i : Fin n => d i.castSucc)))
    (H : Set (Box (Fin (d (Fin.last n)))))
    {f : Point d → ℝ} (hf : AEMeasurable f (prodLastMeasure ν))
    (x' : Point (fun i : Fin n => d i.castSucc)) (y : Fin (d (Fin.last n)) → ℝ) :
    Weighted.measureMaximal (prodLastMeasure ν) (productFamily E' H) f (appendLastPoint x' y) ≤
      measureMaximalENNReal ν E'
        (fun z' => cubeFamilyMaximal H (fun z => f (appendLastPoint z' z)) y) x' := by
  refine iSup₂_le fun R hR => iSup_le fun hx => ?_
  have hReq : R = appendLastRect (initialProjection R) (R (Fin.last n)) := by
    funext i
    induction i using Fin.lastCases with
    | last => simp [appendLastRect]
    | cast i => simp [appendLastRect, initialProjection]
  obtain ⟨hx', hy⟩ := Endpoint.mem_rectangle_appendLastPoint.1 hx
  have hle := (iterated_measureAverage_le ν H (initialProjection R) hR.2
    ((Box.mem_coe _).2 hy) hf).2
  rw [← hReq] at hle
  exact hle.trans (le_iSup₂_of_le (initialProjection R) hR.1 (le_iSup_of_le hx' le_rfl))

/-- Action on tensor products:
`M_{E' × H, ν ⊗ dy}(g ⊗ h)(x', y) = M_{E', ν} g(x') · M_H h(y)`. -/
public theorem measureMaximal_productFamily_tensor {n : ℕ} {d : Fin (n + 1) → ℕ}
    (ν : Measure (Point (fun i : Fin n => d i.castSucc))) [IsLocallyFiniteMeasure ν]
    (E' : Set (Rectangle (fun i : Fin n => d i.castSucc)))
    (H : Set (Box (Fin (d (Fin.last n)))))
    {g : Point (fun i : Fin n => d i.castSucc) → ℝ} (hg : AEMeasurable g ν)
    {h : (Fin (d (Fin.last n)) → ℝ) → ℝ} (hh : AEMeasurable h volume)
    (x' : Point (fun i : Fin n => d i.castSucc)) (y : Fin (d (Fin.last n)) → ℝ) :
    Weighted.measureMaximal (prodLastMeasure ν) (productFamily E' H)
        (fun z => g (initialPoint z) * h (lastPoint z)) (appendLastPoint x' y) =
      Weighted.measureMaximal ν E' g x' * cubeFamilyMaximal H h y := by
  have hinit_inv : ∀ (a : Point (fun i : Fin n => d i.castSucc))
      (b : Fin (d (Fin.last n)) → ℝ), initialPoint (appendLastPoint a b) = a := by
    intro a b
    funext j
    unfold initialPoint appendLastPoint
    have h1 : Fin.cast (Fin.sum_univ_castSucc d)
        (Fin.cast (Fin.sum_univ_castSucc d).symm (Fin.castAdd (d (Fin.last n)) j)) =
        Fin.castAdd (d (Fin.last n)) j := Fin.ext rfl
    rw [h1, Fin.addCases_left]
  have hlast_inv : ∀ (a : Point (fun i : Fin n => d i.castSucc))
      (b : Fin (d (Fin.last n)) → ℝ), lastPoint (appendLastPoint a b) = b := by
    intro a b
    funext j
    unfold lastPoint appendLastPoint
    have h1 : Fin.cast (Fin.sum_univ_castSucc d)
        (Fin.cast (Fin.sum_univ_castSucc d).symm
          (Fin.natAdd (∑ i : Fin n, d i.castSucc) j)) =
        Fin.natAdd (∑ i : Fin n, d i.castSucc) j := Fin.ext rfl
    rw [h1, Fin.addCases_right]
  have happ_inv : ∀ z : Point d, appendLastPoint (initialPoint z) (lastPoint z) = z := by
    intro z
    funext k
    unfold appendLastPoint initialPoint lastPoint
    generalize hk : Fin.cast (Fin.sum_univ_castSucc d) k = j
    have hk' : k = Fin.cast (Fin.sum_univ_castSucc d).symm j := by
      rw [← hk]
      exact Fin.ext rfl
    rw [hk']
    induction j using Fin.addCases with
    | left j => simp
    | right j => simp
  have hsymm : ∀ z : Point d,
      Endpoint.appendLastEquiv.symm z = (initialPoint z, lastPoint z) := by
    intro z
    rw [MeasurableEquiv.symm_apply_eq, Endpoint.coe_appendLastEquiv]
    exact (happ_inv z).symm
  have hmap : prodLastMeasure ν =
      (ν.prod (volume : Measure (Fin (d (Fin.last n)) → ℝ))).map Endpoint.appendLastEquiv := by
    rw [prodLastMeasure, ← Endpoint.coe_appendLastEquiv]
  have hmp_symm : MeasurePreserving (Endpoint.appendLastEquiv (d := d)).symm
      (prodLastMeasure ν) (ν.prod (volume : Measure (Fin (d (Fin.last n)) → ℝ))) := by
    refine ⟨Endpoint.appendLastEquiv.symm.measurable, ?_⟩
    rw [hmap, Measure.map_map Endpoint.appendLastEquiv.symm.measurable
      Endpoint.appendLastEquiv.measurable]
    simp
  have hgh_meas : AEMeasurable (fun z : Point d => g (initialPoint z) * h (lastPoint z))
      (prodLastMeasure ν) := by
    have hprod : AEMeasurable
        (fun p : Point (fun i : Fin n => d i.castSucc) × (Fin (d (Fin.last n)) → ℝ) =>
          g p.1 * h p.2) (ν.prod volume) :=
      (hg.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
        (hh.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    have hcomp := hprod.comp_quasiMeasurePreserving hmp_symm.quasiMeasurePreserving
    simpa only [Function.comp_def, hsymm] using hcomp
  have havg_fac : ∀ (R' : Rectangle (fun i : Fin n => d i.castSucc))
      (Q : Box (Fin (d (Fin.last n)))),
      Weighted.measureAverage (prodLastMeasure ν) (appendLastRect R' Q)
          (fun z => ENNReal.ofReal |g (initialPoint z) * h (lastPoint z)|) =
        Weighted.measureAverage ν R' (fun a => ENNReal.ofReal |g a|) *
          ((∫⁻ b in (Q : Set (Fin (d (Fin.last n)) → ℝ)), ENNReal.ofReal |h b| ∂volume) /
            volume (Q : Set (Fin (d (Fin.last n)) → ℝ))) := by
    intro R' Q
    have heq := (iterated_measureAverage_le ν {Q} R' (mem_singleton Q)
      ((Box.mem_coe Q).2 Q.upper_mem) hgh_meas).1
    rw [heq]
    unfold Weighted.measureAverage
    set c : ℝ≥0∞ := (∫⁻ b in (Q : Set (Fin (d (Fin.last n)) → ℝ)),
      ENNReal.ofReal |h b| ∂volume) / volume (Q : Set (Fin (d (Fin.last n)) → ℝ))
    have hinner : ∀ a : Point (fun i : Fin n => d i.castSucc),
        (∫⁻ b in (Q : Set (Fin (d (Fin.last n)) → ℝ)),
            ENNReal.ofReal |g (initialPoint (appendLastPoint a b)) *
              h (lastPoint (appendLastPoint a b))| ∂volume) /
          volume (Q : Set (Fin (d (Fin.last n)) → ℝ)) =
        ENNReal.ofReal |g a| * c := by
      intro a
      simp_rw [hinit_inv, hlast_inv, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_div_assoc]
    simp_rw [hinner]
    have hga : AEMeasurable (fun a => ENNReal.ofReal |g a|) (ν.restrict (rectangle R')) :=
      (continuous_abs.measurable.comp_aemeasurable hg.restrict).ennreal_ofReal
    rw [lintegral_mul_const'' c hga, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun R hR => iSup_le fun hx => ?_
    have hReq : R = appendLastRect (initialProjection R) (R (Fin.last n)) := by
      funext i
      induction i using Fin.lastCases with
      | last => simp [appendLastRect]
      | cast i => simp [appendLastRect, initialProjection]
    obtain ⟨hx', hy⟩ := Endpoint.mem_rectangle_appendLastPoint.1 hx
    rw [hReq, havg_fac]
    exact mul_le_mul' (le_iSup₂_of_le (initialProjection R) hR.1 (le_iSup_of_le hx' le_rfl))
      (le_iSup₂_of_le (R (Fin.last n)) hR.2 (le_iSup_of_le ((Box.mem_coe _).2 hy) le_rfl))
  · unfold Weighted.measureMaximal cubeFamilyMaximal
    rw [ENNReal.iSup_mul]
    refine iSup_le fun R' => ?_
    rw [ENNReal.iSup_mul]
    refine iSup_le fun hR' => ?_
    rw [ENNReal.iSup_mul]
    refine iSup_le fun hx' => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun Q => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hQ => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hy => ?_
    have hinit_app : initialProjection (appendLastRect R' Q) = R' :=
      funext fun i => by simp [initialProjection, appendLastRect]
    have hmem : appendLastRect R' Q ∈ productFamily E' H := by
      refine ⟨?_, ?_⟩
      · rw [hinit_app]; exact hR'
      · simpa [appendLastRect] using hQ
    have hpt : appendLastPoint x' y ∈ rectangle (appendLastRect R' Q) := by
      rw [Endpoint.mem_rectangle_appendLastPoint, hinit_app]
      refine ⟨hx', ?_⟩
      simpa [appendLastRect] using (Box.mem_coe Q).1 hy
    rw [← havg_fac R' Q]
    exact le_iSup₂_of_le (appendLastRect R' Q) hmem (le_iSup_of_le hpt le_rfl)

/-- Characterization of `Weighted.MaximalBound` in terms of `maximalOpNorm`: for a locally
finite measure `μ`, a countable family `G`, `1 < p` and any `B : ℝ`,
`MaximalBound μ G p B` holds if and only if `‖M_{G,μ}‖_{p → p} ≤ ENNReal.ofReal B`. -/
public theorem maximalBound_iff_maximalOpNorm_le {m : ℕ} {d : Fin m → ℕ}
    (μ : Measure (Point d)) [IsLocallyFiniteMeasure μ]
    {G : Set (Rectangle d)} (hG : G.Countable) {p B : ℝ} (hp : 1 < p) :
    Weighted.MaximalBound μ G p B ↔ maximalOpNorm μ G p ≤ ENNReal.ofReal B := by
  have hp0 : 0 < p := by linarith
  have hpne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  constructor
  · intro h
    refine iSup₂_le fun f hf => ?_
    have hle := h f hf
    rcases eq_or_ne (eLpNorm f (ENNReal.ofReal p) μ) 0 with hf0 | hf0
    · rw [hf0, mul_zero, nonpos_iff_eq_zero] at hle
      rw [hle, ENNReal.zero_div]
      exact zero_le
    · rcases eq_or_ne (eLpNorm f (ENNReal.ofReal p) μ) ⊤ with hft | hft
      · rw [hft, ENNReal.div_top]
        exact zero_le
      · calc eLpNorm (Weighted.measureMaximal μ G f) (ENNReal.ofReal p) μ /
              eLpNorm f (ENNReal.ofReal p) μ
            ≤ (ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal p) μ) /
                eLpNorm f (ENNReal.ofReal p) μ := ENNReal.div_le_div_right hle _
          _ = ENNReal.ofReal B * (eLpNorm f (ENNReal.ofReal p) μ /
                eLpNorm f (ENNReal.ofReal p) μ) := mul_div_assoc _ _ _
          _ = ENNReal.ofReal B := by rw [ENNReal.div_self hf0 hft, mul_one]
  · intro h f hf
    rcases eq_or_ne (eLpNorm f (ENNReal.ofReal p) μ) 0 with hf0 | hf0
    · have hfae : f =ᵐ[μ] 0 := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top
            hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le] at hf0
        simp only [Real.eNorm_eq_ofReal_abs] at hf0
        have hint0 : ∫⁻ y, ENNReal.ofReal |f y| ^ p ∂μ = 0 := by
          by_contra hne
          rcases eq_or_ne (∫⁻ y, ENNReal.ofReal |f y| ^ p ∂μ) ⊤ with htop | hfin
          · rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.2 hp0)] at hf0
            simp at hf0
          · exact (ENNReal.rpow_pos (pos_iff_ne_zero.2 hne) hfin).ne' hf0
        change ∀ᵐ y ∂μ, f y = 0
        rw [ae_iff]
        have hsub : {y | ¬ f y = 0} ⊆
            ⋃ k : ℕ, {y | ENNReal.ofReal ((1 / ((k : ℝ) + 1)) ^ p) ≤ ENNReal.ofReal |f y| ^ p} := by
          intro y hy
          rw [mem_iUnion]
          have habs : 0 < |f y| := abs_pos.2 hy
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt habs
          refine ⟨k, ?_⟩
          rw [mem_ofPred_eq, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le]
          exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hk.le) hp0.le
        refine measure_mono_null hsub (measure_iUnion_null fun k => ?_)
        have hmul : ENNReal.ofReal ((1 / ((k : ℝ) + 1)) ^ p) *
            μ {y | ENNReal.ofReal ((1 / ((k : ℝ) + 1)) ^ p) ≤ ENNReal.ofReal |f y| ^ p} ≤ 0 :=
          (mul_meas_ge_le_lintegral₀
            ((continuous_abs.measurable.comp_aemeasurable hf).ennreal_ofReal.pow_const p) _).trans
            hint0.le
        rw [nonpos_iff_eq_zero, mul_eq_zero] at hmul
        exact hmul.resolve_left (ENNReal.ofReal_pos.2 (by positivity)).ne'
      have hM0 : Weighted.measureMaximal μ G f = 0 := by
        funext x
        refine le_antisymm (iSup₂_le fun R _ => iSup_le fun _ => ?_) bot_le
        unfold Weighted.measureAverage
        have hint : ∫⁻ y in rectangle R, ENNReal.ofReal |f y| ∂μ = 0 := by
          refine (lintegral_congr_ae (ae_restrict_of_ae (hfae.mono fun y hy => ?_))).trans
            lintegral_zero
          simp [hy]
        rw [hint, ENNReal.zero_div]
        exact zero_le
      rw [hM0, eLpNorm_zero]
      exact zero_le
    · rcases eq_or_ne (eLpNorm f (ENNReal.ofReal p) μ) ⊤ with hftop | hftop
      · rcases eq_or_ne (ENNReal.ofReal B) 0 with hB0 | hB0
        · have hnull : ∀ R ∈ G, μ (rectangle R) = 0 := by
            intro R hR
            by_contra hR0
            have hK : IsCompact (univ.pi fun k =>
                Icc (Endpoint.Specification.lowerCoord R k) (Endpoint.Specification.upperCoord R k)) :=
              isCompact_univ_pi fun _ => isCompact_Icc
            have hRsub : rectangle R ⊆ univ.pi fun k =>
                Icc (Endpoint.Specification.lowerCoord R k) (Endpoint.Specification.upperCoord R k) := by
              rw [Endpoint.Specification.rectangle_eq_pi]
              exact pi_mono fun _ _ => Ioc_subset_Icc_self
            have hRtop : μ (rectangle R) ≠ ⊤ :=
              ((measure_mono hRsub).trans_lt hK.measure_lt_top).ne
            let g : Point d → ℝ := (rectangle R).indicator fun _ => 1
            have hg : AEMeasurable g μ :=
              (measurable_const.indicator (Weighted.measurableSet_rectangle R)).aemeasurable
            have hgnorm : eLpNorm g (ENNReal.ofReal p) μ = μ (rectangle R) ^ (1 / p) := by
              rw [eLpNorm_indicator_const (Weighted.measurableSet_rectangle R).nullMeasurableSet
                hpne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le]
              simp
            have hMg : ∀ x ∈ rectangle R, (1 : ℝ≥0∞) ≤ Weighted.measureMaximal μ G g x := by
              intro x hx
              have havg : Weighted.measureAverage μ R (fun y => ENNReal.ofReal |g y|) = 1 := by
                unfold Weighted.measureAverage
                rw [setLIntegral_congr_fun (Weighted.measurableSet_rectangle R)
                    (g := fun _ => (1 : ℝ≥0∞)) (fun y hy => by simp [g, hy]),
                  setLIntegral_const, one_mul, ENNReal.div_self hR0 hRtop]
              rw [← havg]
              exact Weighted.measureAverage_le_measureMaximal hR hx g
            have hMnorm : μ (rectangle R) ^ (1 / p) ≤
                eLpNorm (Weighted.measureMaximal μ G g) (ENNReal.ofReal p) μ := by
              rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top
                (Weighted.measurable_measureMaximal μ hG g).aestronglyMeasurable,
                ENNReal.toReal_ofReal hp0.le]
              simp only [eNorm_eq_self]
              refine ENNReal.rpow_le_rpow ?_ (by positivity)
              calc μ (rectangle R) = ∫⁻ _ in rectangle R, (1 : ℝ≥0∞) ∂μ :=
                    (setLIntegral_one _).symm
                _ ≤ ∫⁻ x in rectangle R, Weighted.measureMaximal μ G g x ^ p ∂μ := by
                    refine setLIntegral_mono' (Weighted.measurableSet_rectangle R) fun x hx => ?_
                    calc (1 : ℝ≥0∞) = (1 : ℝ≥0∞) ^ p := (ENNReal.one_rpow p).symm
                      _ ≤ Weighted.measureMaximal μ G g x ^ p :=
                          ENNReal.rpow_le_rpow (hMg x hx) hp0.le
                _ ≤ ∫⁻ x, Weighted.measureMaximal μ G g x ^ p ∂μ := setLIntegral_le_lintegral _ _
            have hpos : μ (rectangle R) ^ (1 / p) ≠ 0 :=
              (ENNReal.rpow_pos (pos_iff_ne_zero.2 hR0) hRtop).ne'
            have hfin : μ (rectangle R) ^ (1 / p) ≠ ⊤ :=
              ENNReal.rpow_ne_top_of_nonneg (by positivity) hRtop
            have h1 : (1 : ℝ≥0∞) ≤ maximalOpNorm μ G p := by
              calc (1 : ℝ≥0∞) = μ (rectangle R) ^ (1 / p) / μ (rectangle R) ^ (1 / p) :=
                    (ENNReal.div_self hpos hfin).symm
                _ ≤ eLpNorm (Weighted.measureMaximal μ G g) (ENNReal.ofReal p) μ /
                      eLpNorm g (ENNReal.ofReal p) μ := by
                    rw [hgnorm]
                    exact ENNReal.div_le_div_right hMnorm _
                _ ≤ maximalOpNorm μ G p := le_iSup₂_of_le g hg le_rfl
            have hcontra : (1 : ℝ≥0∞) ≤ 0 := h1.trans (h.trans_eq hB0)
            exact one_ne_zero (le_antisymm hcontra zero_le)
          have hM0 : Weighted.measureMaximal μ G f = 0 := by
            funext x
            refine le_antisymm (iSup₂_le fun R hR => iSup_le fun _ => ?_) bot_le
            unfold Weighted.measureAverage
            rw [Measure.restrict_eq_zero.2 (hnull R hR), lintegral_zero_measure, ENNReal.zero_div]
            exact zero_le
          rw [hM0, eLpNorm_zero]
          exact zero_le
        · rw [hftop, ENNReal.mul_top hB0]
          exact le_top
      · have hdiv : eLpNorm (Weighted.measureMaximal μ G f) (ENNReal.ofReal p) μ /
            eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal B := by
          refine le_trans ?_ h
          exact le_iSup₂_of_le f hf le_rfl
        calc eLpNorm (Weighted.measureMaximal μ G f) (ENNReal.ofReal p) μ
            = eLpNorm (Weighted.measureMaximal μ G f) (ENNReal.ofReal p) μ /
                eLpNorm f (ENNReal.ofReal p) μ * eLpNorm f (ENNReal.ofReal p) μ :=
              (ENNReal.div_mul_cancel hf0 hftop).symm
          _ ≤ ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal p) μ := mul_le_mul' hdiv le_rfl

/-- **Tensor-product operator norm identity** (proof of the estimates after adjoining an independent side): for a locally
finite Borel measure `ν` in the first `m - 1` coordinates, countable families `E'` and `H`, and
`1 < p`, `‖M_{E' × H, ν ⊗ dy}‖_{p → p} = ‖M_{E', ν}‖_{p → p} · ‖M_H‖_{p → p}`. -/
public theorem maximalOpNorm_productFamily {n : ℕ} {d : Fin (n + 1) → ℕ}
    (ν : Measure (Point (fun i : Fin n => d i.castSucc))) [IsLocallyFiniteMeasure ν]
    {E' : Set (Rectangle (fun i : Fin n => d i.castSucc))} (hE' : E'.Countable)
    {H : Set (Box (Fin (d (Fin.last n))))} (hH : H.Countable)
    {p : ℝ} (hp : 1 < p) :
    maximalOpNorm (prodLastMeasure ν) (productFamily E' H) p =
      maximalOpNorm ν E' p * cubeFamilyOpNorm H p := by
  have hp0 : 0 < p := by linarith
  have hpne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hmap : prodLastMeasure ν =
      (ν.prod (volume : Measure (Fin (d (Fin.last n)) → ℝ))).map Endpoint.appendLastEquiv := by
    rw [prodLastMeasure, ← Endpoint.coe_appendLastEquiv]
  have hprod_count : (productFamily E' H).Countable := by
    have hinj : Function.Injective (fun R : Rectangle d => (initialProjection R, R (Fin.last n))) := by
      intro R₁ R₂ h12
      funext i
      induction i using Fin.lastCases with
      | last => exact congrArg Prod.snd h12
      | cast i => exact congrFun (congrArg Prod.fst h12) i
    exact (hE'.prod hH).preimage hinj
  have hmeas_cube : ∀ h : (Fin (d (Fin.last n)) → ℝ) → ℝ, Measurable (cubeFamilyMaximal H h) := by
    intro h
    unfold cubeFamilyMaximal
    refine Measurable.biSup H hH fun Q _ => ?_
    have hind : (fun y : Fin (d (Fin.last n)) → ℝ =>
        ⨆ (_ : y ∈ (Q : Set (Fin (d (Fin.last n)) → ℝ))),
          (∫⁻ z in (Q : Set (Fin (d (Fin.last n)) → ℝ)), ENNReal.ofReal |h z| ∂volume) /
            volume (Q : Set (Fin (d (Fin.last n)) → ℝ))) =
        (Q : Set (Fin (d (Fin.last n)) → ℝ)).indicator fun _ =>
          (∫⁻ z in (Q : Set (Fin (d (Fin.last n)) → ℝ)), ENNReal.ofReal |h z| ∂volume) /
            volume (Q : Set (Fin (d (Fin.last n)) → ℝ)) := by
      funext y
      by_cases hy : y ∈ (Q : Set (Fin (d (Fin.last n)) → ℝ)) <;> simp [hy]
    rw [hind]
    exact measurable_const.indicator (Weighted.measurableSet_box Q)
  have hzero_ae : ∀ {X : Type} [MeasurableSpace X] {μ : Measure X} {u : X → ℝ},
      AEMeasurable u μ → eLpNorm u (ENNReal.ofReal p) μ = 0 → u =ᵐ[μ] 0 := by
    intro X _ μ u hu hu0
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top hu.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le] at hu0
    simp only [Real.eNorm_eq_ofReal_abs] at hu0
    have hint0 : ∫⁻ y, ENNReal.ofReal |u y| ^ p ∂μ = 0 := by
      by_contra hne
      rcases eq_or_ne (∫⁻ y, ENNReal.ofReal |u y| ^ p ∂μ) ⊤ with htop | hfin
      · rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.2 hp0)] at hu0
        simp at hu0
      · exact (ENNReal.rpow_pos (pos_iff_ne_zero.2 hne) hfin).ne' hu0
    change ∀ᵐ y ∂μ, u y = 0
    rw [ae_iff]
    have hsub : {y | ¬ u y = 0} ⊆
        ⋃ k : ℕ, {y | ENNReal.ofReal ((1 / ((k : ℝ) + 1)) ^ p) ≤ ENNReal.ofReal |u y| ^ p} := by
      intro y hy
      rw [mem_iUnion]
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (abs_pos.2 hy)
      refine ⟨k, ?_⟩
      rw [mem_ofPred_eq, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hk.le) hp0.le
    refine measure_mono_null hsub (measure_iUnion_null fun k => ?_)
    have hmul : ENNReal.ofReal ((1 / ((k : ℝ) + 1)) ^ p) *
        μ {y | ENNReal.ofReal ((1 / ((k : ℝ) + 1)) ^ p) ≤ ENNReal.ofReal |u y| ^ p} ≤ 0 :=
      (mul_meas_ge_le_lintegral₀
        ((continuous_abs.measurable.comp_aemeasurable hu).ennreal_ofReal.pow_const p) _).trans
        hint0.le
    rw [nonpos_iff_eq_zero, mul_eq_zero] at hmul
    exact hmul.resolve_left (ENNReal.ofReal_pos.2 (by positivity)).ne'
  refine le_antisymm ?_ ?_
  · -- Upper bound: iterated maximal domination and Tonelli's theorem.
    generalize hB₁_def : maximalOpNorm ν E' p = B₁
    generalize hB₂_def : cubeFamilyOpNorm H p = B₂
    rcases eq_or_ne B₂ 0 with hB₂0 | hB₂0
    · -- `B₂ = 0` forces `H = ∅`.
      have hHempty : H = ∅ := by
        ext Q
        simp only [mem_empty_iff_false, iff_false]
        intro hQ
        have hQvol : volume (Q : Set (Fin (d (Fin.last n)) → ℝ)) =
            ∏ j : Fin (d (Fin.last n)), ENNReal.ofReal (Q.upper j - Q.lower j) := by
          rw [Box.coe_eq_pi, Real.volume_pi_Ioc]
        have hQ0 : volume (Q : Set (Fin (d (Fin.last n)) → ℝ)) ≠ 0 := by
          rw [hQvol]
          exact Finset.prod_ne_zero_iff.2 fun j _ =>
            (ENNReal.ofReal_pos.2 (sub_pos.2 (Q.lower_lt_upper j))).ne'
        have hQt : volume (Q : Set (Fin (d (Fin.last n)) → ℝ)) ≠ ⊤ := by
          rw [hQvol]
          exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
        set Qs : Set (Fin (d (Fin.last n)) → ℝ) := (Q : Set (Fin (d (Fin.last n)) → ℝ))
        let h : (Fin (d (Fin.last n)) → ℝ) → ℝ := Qs.indicator fun _ => 1
        have hh : AEMeasurable h volume :=
          (measurable_const.indicator (Weighted.measurableSet_box Q)).aemeasurable
        have hhnorm : eLpNorm h (ENNReal.ofReal p) volume = volume Qs ^ (1 / p) := by
          rw [eLpNorm_indicator_const (Weighted.measurableSet_box Q).nullMeasurableSet hpne
            ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le]
          simp [Qs]
        have hMh : ∀ y ∈ Qs, (1 : ℝ≥0∞) ≤ cubeFamilyMaximal H h y := by
          intro y hy
          have havg : (∫⁻ z in Qs, ENNReal.ofReal |h z| ∂volume) / volume Qs = 1 := by
            rw [setLIntegral_congr_fun (Weighted.measurableSet_box Q)
                (g := fun _ => (1 : ℝ≥0∞)) (fun z hz => by simp [h, Qs, hz]),
              setLIntegral_const, one_mul, ENNReal.div_self hQ0 hQt]
          rw [← havg]
          exact le_iSup₂_of_le Q hQ (le_iSup_of_le hy le_rfl)
        have hMnorm : volume Qs ^ (1 / p) ≤
            eLpNorm (cubeFamilyMaximal H h) (ENNReal.ofReal p) volume := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top
            (hmeas_cube h).aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
          simp only [eNorm_eq_self]
          refine ENNReal.rpow_le_rpow ?_ (by positivity)
          calc volume Qs = ∫⁻ _ in Qs, (1 : ℝ≥0∞) := (setLIntegral_one _).symm
            _ ≤ ∫⁻ y in Qs, cubeFamilyMaximal H h y ^ p := by
                refine setLIntegral_mono' (Weighted.measurableSet_box Q) fun y hy => ?_
                calc (1 : ℝ≥0∞) = (1 : ℝ≥0∞) ^ p := (ENNReal.one_rpow p).symm
                  _ ≤ cubeFamilyMaximal H h y ^ p := ENNReal.rpow_le_rpow (hMh y hy) hp0.le
            _ ≤ _ := setLIntegral_le_lintegral _ _
        have hpos : volume Qs ^ (1 / p) ≠ 0 :=
          (ENNReal.rpow_pos (pos_iff_ne_zero.2 hQ0) hQt).ne'
        have hfin : volume Qs ^ (1 / p) ≠ ⊤ :=
          ENNReal.rpow_ne_top_of_nonneg (by positivity) hQt
        have h1 : (1 : ℝ≥0∞) ≤ B₂ := by
          calc (1 : ℝ≥0∞) = volume Qs ^ (1 / p) / volume Qs ^ (1 / p) :=
                (ENNReal.div_self hpos hfin).symm
            _ ≤ eLpNorm (cubeFamilyMaximal H h) (ENNReal.ofReal p) volume /
                  eLpNorm h (ENNReal.ofReal p) volume := by
                rw [hhnorm]
                exact ENNReal.div_le_div_right hMnorm _
            _ ≤ B₂ := by
                rw [← hB₂_def]
                exact le_iSup₂_of_le h hh le_rfl
        rw [hB₂0] at h1
        exact one_ne_zero (le_antisymm h1 zero_le)
      refine iSup₂_le fun f _ => ?_
      have hM0 : Weighted.measureMaximal (prodLastMeasure ν) (productFamily E' H) f = 0 := by
        funext x
        refine le_antisymm (iSup₂_le fun R hR => ?_) bot_le
        have : R (Fin.last n) ∈ (∅ : Set _) := hHempty ▸ hR.2
        exact this.elim
      rw [hM0, eLpNorm_zero, ENNReal.zero_div]
      exact zero_le
    rcases eq_or_ne B₁ 0 with hB₁0 | hB₁0
    · -- `B₁ = 0` forces `ν(R') = 0` for all `R' ∈ E'`, hence `(ν ⊗ dy)(R) = 0` for all `R ∈ E' × H`.
      have hB1 : Weighted.MaximalBound ν E' p 0 :=
        (maximalBound_iff_maximalOpNorm_le ν hE' hp).2
          (by rw [ENNReal.ofReal_zero, hB₁_def, hB₁0])
      have hnull : ∀ R' ∈ E', ν (rectangle R') = 0 := by
        intro R' hR'
        by_contra hR'0
        let g : Point (fun i : Fin n => d i.castSucc) → ℝ := (rectangle R').indicator fun _ => 1
        have hg : AEMeasurable g ν :=
          (measurable_const.indicator (Weighted.measurableSet_rectangle R')).aemeasurable
        have hK : IsCompact (univ.pi fun k =>
            Icc (Endpoint.Specification.lowerCoord R' k) (Endpoint.Specification.upperCoord R' k)) :=
          isCompact_univ_pi fun _ => isCompact_Icc
        have hR'sub : rectangle R' ⊆ univ.pi fun k =>
            Icc (Endpoint.Specification.lowerCoord R' k) (Endpoint.Specification.upperCoord R' k) := by
          rw [Endpoint.Specification.rectangle_eq_pi]
          exact pi_mono fun _ _ => Ioc_subset_Icc_self
        have hR'top : ν (rectangle R') ≠ ⊤ :=
          ((measure_mono hR'sub).trans_lt hK.measure_lt_top).ne
        have hbound := hB1 g hg
        rw [ENNReal.ofReal_zero, zero_mul, nonpos_iff_eq_zero] at hbound
        have hMg : ∀ x ∈ rectangle R', (1 : ℝ≥0∞) ≤ Weighted.measureMaximal ν E' g x := by
          intro x hx
          have havg : Weighted.measureAverage ν R' (fun y => ENNReal.ofReal |g y|) = 1 := by
            unfold Weighted.measureAverage
            rw [setLIntegral_congr_fun (Weighted.measurableSet_rectangle R')
                (g := fun _ => (1 : ℝ≥0∞)) (fun y hy => by simp [g, hy]),
              setLIntegral_const, one_mul, ENNReal.div_self hR'0 hR'top]
          rw [← havg]
          exact Weighted.measureAverage_le_measureMaximal hR' hx g
        have hge : ν (rectangle R') ^ (1 / p) ≤
            eLpNorm (Weighted.measureMaximal ν E' g) (ENNReal.ofReal p) ν := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top
              (Weighted.measurable_measureMaximal ν hE' g).aestronglyMeasurable,
            ENNReal.toReal_ofReal hp0.le]
          simp only [eNorm_eq_self]
          refine ENNReal.rpow_le_rpow ?_ (by positivity)
          calc ν (rectangle R') = ∫⁻ _ in rectangle R', (1 : ℝ≥0∞) ∂ν := (setLIntegral_one _).symm
            _ ≤ ∫⁻ x in rectangle R', Weighted.measureMaximal ν E' g x ^ p ∂ν :=
                setLIntegral_mono' (Weighted.measurableSet_rectangle R') fun x hx => by
                  simpa only [ENNReal.one_rpow] using ENNReal.rpow_le_rpow (hMg x hx) hp0.le
            _ ≤ ∫⁻ x, Weighted.measureMaximal ν E' g x ^ p ∂ν := setLIntegral_le_lintegral _ _
        rw [hbound, nonpos_iff_eq_zero] at hge
        exact (ENNReal.rpow_pos (pos_iff_ne_zero.2 hR'0) hR'top).ne' hge
      refine iSup₂_le fun f _ => ?_
      have hM0 : Weighted.measureMaximal (prodLastMeasure ν) (productFamily E' H) f = 0 := by
        funext x
        refine le_antisymm (iSup₂_le fun R hR => iSup_le fun _ => ?_) bot_le
        unfold Weighted.measureAverage
        have hpre : Endpoint.appendLastEquiv ⁻¹' rectangle R =
            rectangle (initialProjection R) ×ˢ (R (Fin.last n) : Set _) := by
          ext ⟨x', t⟩
          simp only [mem_preimage, Endpoint.coe_appendLastEquiv,
            Endpoint.mem_rectangle_appendLastPoint, mem_prod, Box.mem_coe]
        have hRm0 : prodLastMeasure ν (rectangle R) = 0 := by
          rw [hmap, MeasurableEquiv.map_apply, hpre, Measure.prod_prod, hnull _ hR.1, zero_mul]
        rw [Measure.restrict_eq_zero.2 hRm0, lintegral_zero_measure, ENNReal.zero_div]
        exact zero_le
      rw [hM0, eLpNorm_zero, ENNReal.zero_div]
      exact zero_le
    rcases eq_or_ne B₁ ⊤ with hB₁t | hB₁t
    · rw [hB₁t, ENNReal.top_mul hB₂0]
      exact le_top
    rcases eq_or_ne B₂ ⊤ with hB₂t | hB₂t
    · rw [hB₂t, ENNReal.mul_top hB₁0]
      exact le_top
    -- Finite case: `B₁ < ⊤` and `B₂ < ⊤`.
    have hB₁bound : Weighted.MaximalBound ν E' p B₁.toReal :=
      (maximalBound_iff_maximalOpNorm_le ν hE' hp).2
        (by rw [ENNReal.ofReal_toReal hB₁t, hB₁_def])
    have hB₁_int : ∀ g : Point (fun i : Fin n => d i.castSucc) → ℝ, AEMeasurable g ν →
        ∫⁻ x', Weighted.measureMaximal ν E' g x' ^ p ∂ν ≤
          B₁ ^ p * ∫⁻ x', ENNReal.ofReal |g x'| ^ p ∂ν := by
      intro g hg
      have h := hB₁bound g hg
      rw [ENNReal.ofReal_toReal hB₁t,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top
          (Weighted.measurable_measureMaximal ν hE' g).aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
        ENNReal.toReal_ofReal hp0.le] at h
      simp only [eNorm_eq_self, Real.eNorm_eq_ofReal_abs] at h
      have hpow := ENNReal.rpow_le_rpow h hp0.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
        ENNReal.rpow_one] at hpow
      exact hpow
    have hB₂_int : ∀ h : (Fin (d (Fin.last n)) → ℝ) → ℝ, AEMeasurable h volume →
        ∫⁻ y, cubeFamilyMaximal H h y ^ p ∂volume ≤
          B₂ ^ p * ∫⁻ y, ENNReal.ofReal |h y| ^ p ∂volume := by
      intro h hh
      rcases eq_or_ne (eLpNorm h (ENNReal.ofReal p) volume) 0 with hh0 | hh0
      · have hhae : h =ᵐ[volume] 0 := hzero_ae hh hh0
        have hM0 : cubeFamilyMaximal H h = 0 := by
          funext y
          refine le_antisymm (iSup₂_le fun Q _ => iSup_le fun _ => ?_) bot_le
          have hint : ∫⁻ z in (Q : Set _), ENNReal.ofReal |h z| ∂volume = 0 := by
            refine (lintegral_congr_ae (ae_restrict_of_ae (hhae.mono fun z hz => ?_))).trans
              lintegral_zero
            simp [hz]
          rw [hint, ENNReal.zero_div]
          exact zero_le
        rw [hM0]
        simp [ENNReal.zero_rpow_of_pos hp0]
      · rcases eq_or_ne (eLpNorm h (ENNReal.ofReal p) volume) ⊤ with hht | hht
        · have hintt : ∫⁻ y, ENNReal.ofReal |h y| ^ p ∂volume = ⊤ := by
            by_contra hne
            have hne_top : eLpNorm h (ENNReal.ofReal p) volume ≠ ⊤ := by
              rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top
                hh.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
              simp only [Real.eNorm_eq_ofReal_abs]
              exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hne
            exact hne_top hht
          rw [hintt, ENNReal.mul_top (ENNReal.rpow_pos (pos_iff_ne_zero.2 hB₂0) hB₂t).ne']
          exact le_top
        · have hdiv : eLpNorm (cubeFamilyMaximal H h) (ENNReal.ofReal p) volume /
              eLpNorm h (ENNReal.ofReal p) volume ≤ B₂ := by
            rw [← hB₂_def]
            exact le_iSup₂_of_le h hh le_rfl
          have hnorm : eLpNorm (cubeFamilyMaximal H h) (ENNReal.ofReal p) volume ≤
              B₂ * eLpNorm h (ENNReal.ofReal p) volume := by
            calc eLpNorm (cubeFamilyMaximal H h) (ENNReal.ofReal p) volume
                = eLpNorm (cubeFamilyMaximal H h) (ENNReal.ofReal p) volume /
                    eLpNorm h (ENNReal.ofReal p) volume * eLpNorm h (ENNReal.ofReal p) volume :=
                  (ENNReal.div_mul_cancel hh0 hht).symm
              _ ≤ B₂ * eLpNorm h (ENNReal.ofReal p) volume := mul_le_mul' hdiv le_rfl
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top
              (hmeas_cube h).aestronglyMeasurable,
            eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top
              hh.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le] at hnorm
          simp only [eNorm_eq_self, Real.eNorm_eq_ofReal_abs] at hnorm
          have hpow := ENNReal.rpow_le_rpow hnorm hp0.le
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
            ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
            ENNReal.rpow_one] at hpow
          exact hpow
    refine iSup₂_le fun f hf => ?_
    rcases eq_or_ne (eLpNorm f (ENNReal.ofReal p) (prodLastMeasure ν)) 0 with hf0 | hf0
    · have hfae : f =ᵐ[prodLastMeasure ν] 0 := hzero_ae hf hf0
      have hM0 : Weighted.measureMaximal (prodLastMeasure ν) (productFamily E' H) f = 0 := by
        funext x
        refine le_antisymm (iSup₂_le fun R _ => iSup_le fun _ => ?_) bot_le
        unfold Weighted.measureAverage
        have hint : ∫⁻ y in rectangle R, ENNReal.ofReal |f y| ∂(prodLastMeasure ν) = 0 := by
          refine (lintegral_congr_ae (ae_restrict_of_ae (hfae.mono fun y hy => ?_))).trans
            lintegral_zero
          simp [hy]
        rw [hint, ENNReal.zero_div]
        exact zero_le
      rw [hM0, eLpNorm_zero, ENNReal.zero_div]
      exact zero_le
    rcases eq_or_ne (eLpNorm f (ENNReal.ofReal p) (prodLastMeasure ν)) ⊤ with hft | hft
    · rw [hft, ENNReal.div_top]
      exact zero_le
    -- Replace `f` by a measurable representative `f₀`.
    obtain ⟨f₀, hf₀_def⟩ : ∃ f₀ : Point d → ℝ, f₀ = hf.mk f := ⟨_, rfl⟩
    have hf₀ : Measurable f₀ := hf₀_def ▸ hf.measurable_mk
    have hfeq : f =ᵐ[prodLastMeasure ν] f₀ := hf₀_def ▸ hf.ae_eq_mk
    have hMeq : Weighted.measureMaximal (prodLastMeasure ν) (productFamily E' H) f =
        Weighted.measureMaximal (prodLastMeasure ν) (productFamily E' H) f₀ := by
      funext x
      unfold Weighted.measureMaximal Weighted.measureAverage
      refine iSup_congr fun R => iSup_congr fun _ => iSup_congr fun _ => ?_
      congr 1
      exact lintegral_congr_ae (ae_restrict_of_ae (hfeq.mono fun y hy => by dsimp only; rw [hy]))
    rw [hMeq, eLpNorm_congr_ae hfeq]
    have hf₀_fin : ∫⁻ z, ENNReal.ofReal |f₀ z| ^ p ∂(prodLastMeasure ν) ≠ ⊤ := by
      intro htop
      apply hft
      rw [eLpNorm_congr_ae hfeq, eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top
        hf₀.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
      simp only [Real.eNorm_eq_ofReal_abs]
      rw [htop, ENNReal.top_rpow_of_pos (by positivity)]
    obtain ⟨G, hG_def⟩ : ∃ G : Point (fun i : Fin n => d i.castSucc) →
        (Fin (d (Fin.last n)) → ℝ) → ℝ≥0∞,
        G = fun x' y => cubeFamilyMaximal H (fun z => f₀ (appendLastPoint x' z)) y := ⟨_, rfl⟩
    have hG_meas : Measurable (fun q : Point (fun i : Fin n => d i.castSucc) ×
        (Fin (d (Fin.last n)) → ℝ) => G q.1 q.2) := by
      rw [hG_def]
      unfold cubeFamilyMaximal
      refine Measurable.biSup H hH fun Q _ => ?_
      have havg : Measurable fun q : Point (fun i : Fin n => d i.castSucc) ×
          (Fin (d (Fin.last n)) → ℝ) =>
          (∫⁻ z in (Q : Set (Fin (d (Fin.last n)) → ℝ)),
            ENNReal.ofReal |f₀ (appendLastPoint q.1 z)| ∂volume) /
            volume (Q : Set (Fin (d (Fin.last n)) → ℝ)) := by
        have hjoint : Measurable fun p : Point (fun i : Fin n => d i.castSucc) ×
            (Fin (d (Fin.last n)) → ℝ) => ENNReal.ofReal |f₀ (appendLastPoint p.1 p.2)| :=
          (continuous_abs.measurable.comp (hf₀.comp Endpoint.measurable_appendLastPoint)).ennreal_ofReal
        exact (hjoint.lintegral_prod_right'.comp measurable_fst).div_const _
      have hind : (fun q : Point (fun i : Fin n => d i.castSucc) × (Fin (d (Fin.last n)) → ℝ) =>
          ⨆ (_ : q.2 ∈ (Q : Set (Fin (d (Fin.last n)) → ℝ))),
            (∫⁻ z in (Q : Set (Fin (d (Fin.last n)) → ℝ)),
              ENNReal.ofReal |f₀ (appendLastPoint q.1 z)| ∂volume) /
              volume (Q : Set (Fin (d (Fin.last n)) → ℝ))) =
          {q : Point (fun i : Fin n => d i.castSucc) × (Fin (d (Fin.last n)) → ℝ) |
            q.2 ∈ (Q : Set (Fin (d (Fin.last n)) → ℝ))}.indicator fun q =>
            (∫⁻ z in (Q : Set (Fin (d (Fin.last n)) → ℝ)),
              ENNReal.ofReal |f₀ (appendLastPoint q.1 z)| ∂volume) /
              volume (Q : Set (Fin (d (Fin.last n)) → ℝ)) := by
        funext q
        by_cases hq : q.2 ∈ (Q : Set (Fin (d (Fin.last n)) → ℝ))
        · rw [iSup_pos hq, indicator_of_mem (show q ∈ {q : _ | q.2 ∈ (Q : Set _)} from hq)]
        · rw [iSup_neg hq, indicator_of_notMem (show q ∉ {q : _ | q.2 ∈ (Q : Set _)} from hq)]
          rfl
      rw [hind]
      exact havg.indicator (measurable_snd (Weighted.measurableSet_box Q))
    have hf₀_prod : ∫⁻ z, ENNReal.ofReal |f₀ z| ^ p ∂(prodLastMeasure ν) =
        ∫⁻ x', ∫⁻ y, ENNReal.ofReal |f₀ (appendLastPoint x' y)| ^ p ∂volume ∂ν := by
      rw [hmap, lintegral_map_equiv]
      have hjm : Measurable fun q : Point (fun i : Fin n => d i.castSucc) ×
          (Fin (d (Fin.last n)) → ℝ) =>
          ENNReal.ofReal |f₀ (Endpoint.appendLastEquiv q)| ^ p :=
        ((continuous_abs.measurable.comp (hf₀.comp Endpoint.appendLastEquiv.measurable)).ennreal_ofReal).pow_const p
      rw [lintegral_prod _ hjm.aemeasurable]
      simp only [Endpoint.coe_appendLastEquiv]
    have hG_int : ∫⁻ y, ∫⁻ x', G x' y ^ p ∂ν ∂volume ≤
        B₂ ^ p * ∫⁻ z, ENNReal.ofReal |f₀ z| ^ p ∂(prodLastMeasure ν) := by
      rw [← lintegral_lintegral_swap (hG_meas.pow_const p).aemeasurable, hf₀_prod,
        ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le hB₂t)]
      refine lintegral_mono fun x' => ?_
      rw [hG_def]
      exact hB₂_int (fun z => f₀ (appendLastPoint x' z))
        (hf₀.comp (Endpoint.measurable_appendLastPoint.comp
          (measurable_const.prodMk measurable_id))).aemeasurable
    have hG_fin_ae : ∀ᵐ y ∂(volume : Measure (Fin (d (Fin.last n)) → ℝ)),
        ∫⁻ x', G x' y ^ p ∂ν ≠ ⊤ := by
      have htot : ∫⁻ y, ∫⁻ x', G x' y ^ p ∂ν ∂volume ≠ ⊤ :=
        ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le hB₂t)
          hf₀_fin) hG_int
      have hmeas_y : Measurable fun y => ∫⁻ x', G x' y ^ p ∂ν :=
        (hG_meas.pow_const p).lintegral_prod_left'
      filter_upwards [ae_lt_top hmeas_y htot] with y hy
      exact hy.ne
    have hslice_bound : ∀ᵐ y ∂(volume : Measure (Fin (d (Fin.last n)) → ℝ)),
        ∫⁻ x', Weighted.measureMaximal (prodLastMeasure ν) (productFamily E' H) f₀
            (appendLastPoint x' y) ^ p ∂ν ≤
          B₁ ^ p * ∫⁻ x', G x' y ^ p ∂ν := by
      filter_upwards [hG_fin_ae] with y hyfin
      have hGy_meas : Measurable fun x' => G x' y :=
        hG_meas.comp (measurable_id.prodMk measurable_const)
      have hGy_lt : ∀ᵐ x' ∂ν, G x' y ≠ ⊤ := by
        filter_upwards [ae_lt_top (hGy_meas.pow_const p) hyfin] with x' hx' htop
        rw [htop, ENNReal.top_rpow_of_pos hp0] at hx'
        exact lt_irrefl _ hx'
      let g : Point (fun i : Fin n => d i.castSucc) → ℝ := fun x' => (G x' y).toReal
      have hgm : Measurable g := hGy_meas.ennreal_toReal
      have hgeq : ∀ᵐ x' ∂ν, ENNReal.ofReal |g x'| = G x' y := by
        filter_upwards [hGy_lt] with x' hx'
        rw [abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx']
      have hMeq_y : ∀ x', measureMaximalENNReal ν E' (fun z' => G z' y) x' =
          Weighted.measureMaximal ν E' g x' := by
        intro x'
        unfold measureMaximalENNReal Weighted.measureMaximal Weighted.measureAverage
        refine iSup_congr fun R' => iSup_congr fun _ => iSup_congr fun _ => ?_
        congr 1
        exact (lintegral_congr_ae (ae_restrict_of_ae hgeq)).symm
      calc ∫⁻ x', Weighted.measureMaximal (prodLastMeasure ν) (productFamily E' H) f₀
              (appendLastPoint x' y) ^ p ∂ν
          ≤ ∫⁻ x', measureMaximalENNReal ν E' (fun z' => G z' y) x' ^ p ∂ν :=
            lintegral_mono fun x' => ENNReal.rpow_le_rpow
              (by rw [hG_def]; exact measureMaximal_productFamily_le ν E' H hf₀.aemeasurable x' y)
              hp0.le
        _ = ∫⁻ x', Weighted.measureMaximal ν E' g x' ^ p ∂ν :=
            lintegral_congr fun x' => by rw [hMeq_y]
        _ ≤ B₁ ^ p * ∫⁻ x', ENNReal.ofReal |g x'| ^ p ∂ν := hB₁_int g hgm.aemeasurable
        _ = B₁ ^ p * ∫⁻ x', G x' y ^ p ∂ν := by
            congr 1
            exact lintegral_congr_ae (hgeq.mono fun x' hx' => by dsimp only; rw [hx'])
    have hM_int : ∫⁻ z, Weighted.measureMaximal (prodLastMeasure ν) (productFamily E' H) f₀ z ^ p
          ∂(prodLastMeasure ν) ≤
        (B₁ * B₂) ^ p * ∫⁻ z, ENNReal.ofReal |f₀ z| ^ p ∂(prodLastMeasure ν) := by
      have hMm : Measurable (Weighted.measureMaximal (prodLastMeasure ν) (productFamily E' H) f₀) :=
        Weighted.measurable_measureMaximal _ hprod_count f₀
      have hMm_comp : AEMeasurable
          (fun a : Point (fun i : Fin n => d i.castSucc) × (Fin (d (Fin.last n)) → ℝ) =>
            Weighted.measureMaximal (prodLastMeasure ν) (productFamily E' H) f₀
              (Endpoint.appendLastEquiv a) ^ p)
          (ν.prod (volume : Measure (Fin (d (Fin.last n)) → ℝ))) :=
        ((hMm.pow_const p).comp Endpoint.appendLastEquiv.measurable).aemeasurable
      rw [hmap, lintegral_map_equiv, ← hmap, lintegral_prod_symm _ hMm_comp]
      simp only [Endpoint.coe_appendLastEquiv]
      calc ∫⁻ y, ∫⁻ x', Weighted.measureMaximal (prodLastMeasure ν) (productFamily E' H) f₀
              (appendLastPoint x' y) ^ p ∂ν ∂volume
          ≤ ∫⁻ y, B₁ ^ p * ∫⁻ x', G x' y ^ p ∂ν ∂volume := lintegral_mono_ae hslice_bound
        _ = B₁ ^ p * ∫⁻ y, ∫⁻ x', G x' y ^ p ∂ν ∂volume :=
            lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le hB₁t)
        _ ≤ B₁ ^ p * (B₂ ^ p * ∫⁻ z, ENNReal.ofReal |f₀ z| ^ p ∂(prodLastMeasure ν)) :=
            mul_le_mul' le_rfl hG_int
        _ = (B₁ * B₂) ^ p * ∫⁻ z, ENNReal.ofReal |f₀ z| ^ p ∂(prodLastMeasure ν) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, mul_assoc]
    have hMnorm : eLpNorm (Weighted.measureMaximal (prodLastMeasure ν) (productFamily E' H) f₀)
          (ENNReal.ofReal p) (prodLastMeasure ν) ≤
        (B₁ * B₂) * eLpNorm f₀ (ENNReal.ofReal p) (prodLastMeasure ν) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top
          (Weighted.measurable_measureMaximal _ hprod_count f₀).aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top
          hf₀.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
      simp only [eNorm_eq_self, Real.eNorm_eq_ofReal_abs]
      calc (∫⁻ z, Weighted.measureMaximal (prodLastMeasure ν) (productFamily E' H) f₀ z ^ p
              ∂(prodLastMeasure ν)) ^ (1 / p)
          ≤ ((B₁ * B₂) ^ p * ∫⁻ z, ENNReal.ofReal |f₀ z| ^ p ∂(prodLastMeasure ν)) ^ (1 / p) :=
            ENNReal.rpow_le_rpow hM_int (by positivity)
        _ = (B₁ * B₂) * (∫⁻ z, ENNReal.ofReal |f₀ z| ^ p ∂(prodLastMeasure ν)) ^ (1 / p) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
              mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    have hf₀_ne0 : eLpNorm f₀ (ENNReal.ofReal p) (prodLastMeasure ν) ≠ 0 := by
      rwa [← eLpNorm_congr_ae hfeq]
    have hf₀_net : eLpNorm f₀ (ENNReal.ofReal p) (prodLastMeasure ν) ≠ ⊤ := by
      rwa [← eLpNorm_congr_ae hfeq]
    calc eLpNorm (Weighted.measureMaximal (prodLastMeasure ν) (productFamily E' H) f₀)
            (ENNReal.ofReal p) (prodLastMeasure ν) /
          eLpNorm f₀ (ENNReal.ofReal p) (prodLastMeasure ν)
        ≤ (B₁ * B₂ * eLpNorm f₀ (ENNReal.ofReal p) (prodLastMeasure ν)) /
            eLpNorm f₀ (ENNReal.ofReal p) (prodLastMeasure ν) :=
          ENNReal.div_le_div_right hMnorm _
      _ = (B₁ * B₂) * (eLpNorm f₀ (ENNReal.ofReal p) (prodLastMeasure ν) /
            eLpNorm f₀ (ENNReal.ofReal p) (prodLastMeasure ν)) := mul_div_assoc _ _ _
      _ = B₁ * B₂ := by rw [ENNReal.div_self hf₀_ne0 hf₀_net, mul_one]
  · -- Lower bound: test on tensor products `g(x') h(y)`.
    have hinit_inv : ∀ (a : Point (fun i : Fin n => d i.castSucc))
        (b : Fin (d (Fin.last n)) → ℝ), initialPoint (appendLastPoint a b) = a := by
      intro a b
      funext j
      unfold initialPoint appendLastPoint
      have h1 : Fin.cast (Fin.sum_univ_castSucc d)
          (Fin.cast (Fin.sum_univ_castSucc d).symm (Fin.castAdd (d (Fin.last n)) j)) =
          Fin.castAdd (d (Fin.last n)) j := Fin.ext rfl
      rw [h1, Fin.addCases_left]
    have hlast_inv : ∀ (a : Point (fun i : Fin n => d i.castSucc))
        (b : Fin (d (Fin.last n)) → ℝ), lastPoint (appendLastPoint a b) = b := by
      intro a b
      funext j
      unfold lastPoint appendLastPoint
      have h1 : Fin.cast (Fin.sum_univ_castSucc d)
          (Fin.cast (Fin.sum_univ_castSucc d).symm
            (Fin.natAdd (∑ i : Fin n, d i.castSucc) j)) =
          Fin.natAdd (∑ i : Fin n, d i.castSucc) j := Fin.ext rfl
      rw [h1, Fin.addCases_right]
    have happ_inv : ∀ z : Point d, appendLastPoint (initialPoint z) (lastPoint z) = z := by
      intro z
      funext k
      unfold appendLastPoint initialPoint lastPoint
      generalize hk : Fin.cast (Fin.sum_univ_castSucc d) k = j
      have hk' : k = Fin.cast (Fin.sum_univ_castSucc d).symm j := by
        rw [← hk]
        exact Fin.ext rfl
      rw [hk']
      induction j using Fin.addCases with
      | left j => simp
      | right j => simp
    have hsymm : ∀ z : Point d,
        Endpoint.appendLastEquiv.symm z = (initialPoint z, lastPoint z) := by
      intro z
      rw [MeasurableEquiv.symm_apply_eq, Endpoint.coe_appendLastEquiv]
      exact (happ_inv z).symm
    have hmp_symm : MeasurePreserving (Endpoint.appendLastEquiv (d := d)).symm
        (prodLastMeasure ν) (ν.prod (volume : Measure (Fin (d (Fin.last n)) → ℝ))) := by
      refine ⟨Endpoint.appendLastEquiv.symm.measurable, ?_⟩
      rw [hmap, Measure.map_map Endpoint.appendLastEquiv.symm.measurable
        Endpoint.appendLastEquiv.measurable]
      simp
    unfold maximalOpNorm cubeFamilyOpNorm
    rw [ENNReal.iSup_mul]
    refine iSup_le fun g => ?_
    rw [ENNReal.iSup_mul]
    refine iSup_le fun hg => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun h => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hh => ?_
    rcases eq_or_ne (eLpNorm g (ENNReal.ofReal p) ν) 0 with hg0 | hg0
    · have hgae : g =ᵐ[ν] 0 := hzero_ae hg hg0
      have hM0 : Weighted.measureMaximal ν E' g = 0 := by
        funext x'
        refine le_antisymm (iSup₂_le fun R' _ => iSup_le fun _ => ?_) bot_le
        unfold Weighted.measureAverage
        have hint : ∫⁻ a in rectangle R', ENNReal.ofReal |g a| ∂ν = 0 := by
          refine (lintegral_congr_ae (ae_restrict_of_ae (hgae.mono fun a ha => ?_))).trans
            lintegral_zero
          simp [ha]
        rw [hint, ENNReal.zero_div]
        exact zero_le
      rw [hM0, eLpNorm_zero, ENNReal.zero_div, zero_mul]
      exact zero_le
    rcases eq_or_ne (eLpNorm g (ENNReal.ofReal p) ν) ⊤ with hgt | hgt
    · rw [hgt, ENNReal.div_top, zero_mul]
      exact zero_le
    rcases eq_or_ne (eLpNorm h (ENNReal.ofReal p) volume) 0 with hh0 | hh0
    · have hhae : h =ᵐ[volume] 0 := hzero_ae hh hh0
      have hM0 : cubeFamilyMaximal H h = 0 := by
        funext y
        refine le_antisymm (iSup₂_le fun Q _ => iSup_le fun _ => ?_) bot_le
        have hint : ∫⁻ b in (Q : Set _), ENNReal.ofReal |h b| ∂volume = 0 := by
          refine (lintegral_congr_ae (ae_restrict_of_ae (hhae.mono fun b hb => ?_))).trans
            lintegral_zero
          simp [hb]
        rw [hint, ENNReal.zero_div]
        exact zero_le
      rw [hM0, eLpNorm_zero, ENNReal.zero_div, mul_zero]
      exact zero_le
    rcases eq_or_ne (eLpNorm h (ENNReal.ofReal p) volume) ⊤ with hht | hht
    · rw [hht, ENNReal.div_top, mul_zero]
      exact zero_le
    let f : Point d → ℝ := fun z => g (initialPoint z) * h (lastPoint z)
    have hf : AEMeasurable f (prodLastMeasure ν) := by
      have hprod : AEMeasurable
          (fun p : Point (fun i : Fin n => d i.castSucc) × (Fin (d (Fin.last n)) → ℝ) =>
            g p.1 * h p.2) (ν.prod volume) :=
        (hg.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
          (hh.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
      simpa only [Function.comp_def, hsymm] using
        hprod.comp_quasiMeasurePreserving hmp_symm.quasiMeasurePreserving
    have hfnorm : eLpNorm f (ENNReal.ofReal p) (prodLastMeasure ν) =
        eLpNorm g (ENNReal.ofReal p) ν * eLpNorm h (ENNReal.ofReal p) volume := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top hh.aestronglyMeasurable,
        ENNReal.toReal_ofReal hp0.le, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
      congr 1
      simp only [Real.eNorm_eq_ofReal_abs]
      rw [hmap, lintegral_map_equiv]
      have hpt : (fun q : Point (fun i : Fin n => d i.castSucc) × (Fin (d (Fin.last n)) → ℝ) =>
          ENNReal.ofReal |f (Endpoint.appendLastEquiv q)| ^ p) =
          fun q => ENNReal.ofReal |g q.1| ^ p * ENNReal.ofReal |h q.2| ^ p := by
        funext ⟨x', y⟩
        simp only [f, Endpoint.coe_appendLastEquiv, hinit_inv, hlast_inv, abs_mul,
          ENNReal.ofReal_mul (abs_nonneg _), ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
      have hgp : AEMeasurable (fun x => ENNReal.ofReal |g x| ^ p) ν :=
        (continuous_abs.measurable.comp_aemeasurable hg).ennreal_ofReal.pow_const p
      have hhp : AEMeasurable (fun y => ENNReal.ofReal |h y| ^ p) volume :=
        (continuous_abs.measurable.comp_aemeasurable hh).ennreal_ofReal.pow_const p
      rw [hpt, lintegral_prod_mul hgp hhp]
    have hMnorm : eLpNorm (Weighted.measureMaximal (prodLastMeasure ν) (productFamily E' H) f)
          (ENNReal.ofReal p) (prodLastMeasure ν) =
        eLpNorm (Weighted.measureMaximal ν E' g) (ENNReal.ofReal p) ν *
          eLpNorm (cubeFamilyMaximal H h) (ENNReal.ofReal p) volume := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top
          (Weighted.measurable_measureMaximal _ hprod_count f).aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top
          (Weighted.measurable_measureMaximal ν hE' g).aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top
          (hmeas_cube h).aestronglyMeasurable,
        ENNReal.toReal_ofReal hp0.le, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
      congr 1
      simp only [eNorm_eq_self]
      rw [hmap, lintegral_map_equiv, ← hmap]
      have hpt : (fun q : Point (fun i : Fin n => d i.castSucc) × (Fin (d (Fin.last n)) → ℝ) =>
          Weighted.measureMaximal (prodLastMeasure ν) (productFamily E' H) f
            (Endpoint.appendLastEquiv q) ^ p) =
          fun q => Weighted.measureMaximal ν E' g q.1 ^ p * cubeFamilyMaximal H h q.2 ^ p := by
        funext ⟨x', y⟩
        rw [Endpoint.coe_appendLastEquiv]
        dsimp only
        rw [measureMaximal_productFamily_tensor ν E' H hg hh x' y,
          ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
      have hMgp : AEMeasurable (fun x => Weighted.measureMaximal ν E' g x ^ p) ν :=
        ((Weighted.measurable_measureMaximal ν hE' g).pow_const p).aemeasurable
      have hMhp : AEMeasurable (fun y => cubeFamilyMaximal H h y ^ p) volume :=
        ((hmeas_cube h).pow_const p).aemeasurable
      rw [hpt, lintegral_prod_mul hMgp hMhp]
    have hdiv_eq : eLpNorm (Weighted.measureMaximal ν E' g) (ENNReal.ofReal p) ν /
          eLpNorm g (ENNReal.ofReal p) ν *
        (eLpNorm (cubeFamilyMaximal H h) (ENNReal.ofReal p) volume /
          eLpNorm h (ENNReal.ofReal p) volume) =
        eLpNorm (Weighted.measureMaximal (prodLastMeasure ν) (productFamily E' H) f)
          (ENNReal.ofReal p) (prodLastMeasure ν) /
          eLpNorm f (ENNReal.ofReal p) (prodLastMeasure ν) := by
      rw [hMnorm, hfnorm, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
        ENNReal.mul_inv (Or.inl hg0) (Or.inl hgt), mul_mul_mul_comm]
    rw [hdiv_eq]
    exact le_iSup₂_of_le f hf le_rfl

/-! ## Single-cube lift and weighted slice maximal bound -/

/-- Averaging on a single box `Q` has `Lᵖ` operator norm one for every `1 < p`. -/
public theorem cubeFamilyOpNorm_singleton {k : ℕ} (Q : Box (Fin k)) {p : ℝ} (hp : 1 < p) :
    cubeFamilyOpNorm {Q} p = 1 := by
  have hp0 : 0 < p := by linarith
  have hpne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hQvol : volume (Q : Set (Fin k → ℝ)) =
      ∏ j : Fin k, ENNReal.ofReal (Q.upper j - Q.lower j) := by
    rw [Box.coe_eq_pi, Real.volume_pi_Ioc]
  have hQ0 : volume (Q : Set (Fin k → ℝ)) ≠ 0 := by
    rw [hQvol]
    exact Finset.prod_ne_zero_iff.2 fun j _ =>
      (ENNReal.ofReal_pos.2 (sub_pos.2 (Q.lower_lt_upper j))).ne'
  have hQt : volume (Q : Set (Fin k → ℝ)) ≠ ⊤ := by
    rw [hQvol]
    exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
  have hQm : MeasurableSet (Q : Set (Fin k → ℝ)) := Weighted.measurableSet_box Q
  have hM_eq : ∀ h : (Fin k → ℝ) → ℝ, cubeFamilyMaximal {Q} h =
      (Q : Set (Fin k → ℝ)).indicator fun _ =>
        (∫⁻ z in (Q : Set (Fin k → ℝ)), ENNReal.ofReal |h z| ∂volume) /
          volume (Q : Set (Fin k → ℝ)) := by
    intro h
    funext y
    unfold cubeFamilyMaximal
    by_cases hy : y ∈ (Q : Set (Fin k → ℝ))
    · rw [indicator_of_mem hy]
      refine le_antisymm (iSup₂_le fun Q' hQ' => iSup_le fun _ => ?_)
        (le_iSup₂_of_le Q (mem_singleton Q) (le_iSup_of_le hy le_rfl))
      rw [mem_singleton_iff.1 hQ']
    · rw [indicator_of_notMem hy]
      refine le_antisymm (iSup₂_le fun Q' hQ' => iSup_le fun hy' => ?_) bot_le
      rw [mem_singleton_iff.1 hQ'] at hy'
      exact absurd hy' hy
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun h hh => ?_
    have hnorm_le : eLpNorm (cubeFamilyMaximal {Q} h) (ENNReal.ofReal p) volume ≤
        eLpNorm h (ENNReal.ofReal p) volume := by
      rw [hM_eq]
      have havg_pow : ((∫⁻ z in (Q : Set (Fin k → ℝ)), ENNReal.ofReal |h z| ∂volume) /
            volume (Q : Set (Fin k → ℝ))) ^ p ≤
          (∫⁻ z in (Q : Set (Fin k → ℝ)), ENNReal.ofReal (|h z| ^ p) ∂volume) /
            volume (Q : Set (Fin k → ℝ)) := by
        have hH := FixedFamily.setLIntegral_ofReal_abs_div_le (S := (Q : Set (Fin k → ℝ))) hh hp.le
        have hpow := ENNReal.rpow_le_rpow hH hp0.le
        rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow
      have hMmeas : Measurable ((Q : Set (Fin k → ℝ)).indicator fun _ =>
          (∫⁻ z in (Q : Set (Fin k → ℝ)), ENNReal.ofReal |h z| ∂volume) /
            volume (Q : Set (Fin k → ℝ))) := measurable_const.indicator hQm
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top hMmeas.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top hh.aestronglyMeasurable,
        ENNReal.toReal_ofReal hp0.le]
      simp only [eNorm_eq_self, Real.eNorm_eq_ofReal_abs]
      refine ENNReal.rpow_le_rpow ?_ (by positivity)
      have hind_pow : ∀ y, ((Q : Set (Fin k → ℝ)).indicator (fun _ =>
            (∫⁻ z in (Q : Set (Fin k → ℝ)), ENNReal.ofReal |h z| ∂volume) /
              volume (Q : Set (Fin k → ℝ))) y) ^ p =
          (Q : Set (Fin k → ℝ)).indicator (fun _ =>
            ((∫⁻ z in (Q : Set (Fin k → ℝ)), ENNReal.ofReal |h z| ∂volume) /
              volume (Q : Set (Fin k → ℝ))) ^ p) y := by
        intro y
        by_cases hy : y ∈ (Q : Set (Fin k → ℝ))
        · simp [hy]
        · simp [hy, ENNReal.zero_rpow_of_pos hp0]
      simp_rw [hind_pow]
      rw [lintegral_indicator_const hQm]
      calc ((∫⁻ z in (Q : Set (Fin k → ℝ)), ENNReal.ofReal |h z| ∂volume) /
              volume (Q : Set (Fin k → ℝ))) ^ p * volume (Q : Set (Fin k → ℝ))
          ≤ (∫⁻ z in (Q : Set (Fin k → ℝ)), ENNReal.ofReal (|h z| ^ p) ∂volume) /
              volume (Q : Set (Fin k → ℝ)) * volume (Q : Set (Fin k → ℝ)) :=
            mul_le_mul' havg_pow le_rfl
        _ = ∫⁻ z in (Q : Set (Fin k → ℝ)), ENNReal.ofReal (|h z| ^ p) ∂volume :=
            ENNReal.div_mul_cancel hQ0 hQt
        _ = ∫⁻ z in (Q : Set (Fin k → ℝ)), ENNReal.ofReal |h z| ^ p ∂volume :=
            lintegral_congr fun z => (ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le).symm
        _ ≤ ∫⁻ z, ENNReal.ofReal |h z| ^ p ∂volume := setLIntegral_le_lintegral _ _
    rcases eq_or_ne (eLpNorm h (ENNReal.ofReal p) volume) 0 with hh0 | hh0
    · rw [hh0, nonpos_iff_eq_zero] at hnorm_le
      rw [hnorm_le, ENNReal.zero_div]
      exact zero_le
    · rcases eq_or_ne (eLpNorm h (ENNReal.ofReal p) volume) ⊤ with hht | hht
      · rw [hht, ENNReal.div_top]
        exact zero_le
      · calc eLpNorm (cubeFamilyMaximal {Q} h) (ENNReal.ofReal p) volume /
              eLpNorm h (ENNReal.ofReal p) volume
            ≤ eLpNorm h (ENNReal.ofReal p) volume / eLpNorm h (ENNReal.ofReal p) volume :=
              ENNReal.div_le_div_right hnorm_le _
          _ = 1 := ENNReal.div_self hh0 hht
  · let h : (Fin k → ℝ) → ℝ := (Q : Set (Fin k → ℝ)).indicator fun _ => 1
    have hh : AEMeasurable h volume := (measurable_const.indicator hQm).aemeasurable
    have havg : (∫⁻ z in (Q : Set (Fin k → ℝ)), ENNReal.ofReal |h z| ∂volume) /
        volume (Q : Set (Fin k → ℝ)) = 1 := by
      rw [setLIntegral_congr_fun hQm (g := fun _ => (1 : ℝ≥0∞)) (fun z hz => by simp [h, hz]),
        setLIntegral_const, one_mul, ENNReal.div_self hQ0 hQt]
    have hMh : cubeFamilyMaximal {Q} h = (Q : Set (Fin k → ℝ)).indicator fun _ => (1 : ℝ≥0∞) := by
      rw [hM_eq, havg]
    have hnorm_h : eLpNorm h (ENNReal.ofReal p) volume = volume (Q : Set (Fin k → ℝ)) ^ (1 / p) := by
      rw [eLpNorm_indicator_const hQm.nullMeasurableSet hpne ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hp0.le]
      simp
    have hnorm_M : eLpNorm (cubeFamilyMaximal {Q} h) (ENNReal.ofReal p) volume =
        volume (Q : Set (Fin k → ℝ)) ^ (1 / p) := by
      rw [hMh, eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top
          (measurable_const.indicator hQm).aestronglyMeasurable,
        ENNReal.toReal_ofReal hp0.le]
      simp only [eNorm_eq_self]
      have h1 : ∀ y, ((Q : Set (Fin k → ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) y) ^ p =
          (Q : Set (Fin k → ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) y := fun y => by
        by_cases hy : y ∈ (Q : Set (Fin k → ℝ))
        · simp [hy, ENNReal.one_rpow]
        · simp [hy, ENNReal.zero_rpow_of_pos hp0]
      simp_rw [h1]
      rw [lintegral_indicator_const hQm, one_mul]
    have hpos : volume (Q : Set (Fin k → ℝ)) ^ (1 / p) ≠ 0 :=
      (ENNReal.rpow_pos (pos_iff_ne_zero.2 hQ0) hQt).ne'
    have hfin : volume (Q : Set (Fin k → ℝ)) ^ (1 / p) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) hQt
    calc (1 : ℝ≥0∞) = volume (Q : Set (Fin k → ℝ)) ^ (1 / p) /
            volume (Q : Set (Fin k → ℝ)) ^ (1 / p) := (ENNReal.div_self hpos hfin).symm
      _ = eLpNorm (cubeFamilyMaximal {Q} h) (ENNReal.ofReal p) volume /
            eLpNorm h (ENNReal.ofReal p) volume := by rw [hnorm_M, hnorm_h]
      _ ≤ cubeFamilyOpNorm {Q} p := le_iSup₂_of_le h hh le_rfl

/-- The product of a weighted measure `v dx'` with Lebesgue measure in the last coordinate is
the weighted measure of the constant extension `(x', t) ↦ v(x')`. -/
public theorem prodLastMeasure_weightedMeasure {n : ℕ} {d : Fin (n + 1) → ℕ}
    {v : Point (fun i : Fin n => d i.castSucc) → ℝ} (hv : AEMeasurable v volume) :
    prodLastMeasure (Weighted.weightedMeasure v) =
      Weighted.weightedMeasure (extendLastConst v) := by
  have hinit_inv : ∀ (a : Point (fun i : Fin n => d i.castSucc))
      (b : Fin (d (Fin.last n)) → ℝ), initialPoint (appendLastPoint a b) = a := by
    intro a b
    funext j
    unfold initialPoint appendLastPoint
    have h1 : Fin.cast (Fin.sum_univ_castSucc d)
        (Fin.cast (Fin.sum_univ_castSucc d).symm (Fin.castAdd (d (Fin.last n)) j)) =
        Fin.castAdd (d (Fin.last n)) j := Fin.ext rfl
    rw [h1, Fin.addCases_left]
  have hlast_inv : ∀ (a : Point (fun i : Fin n => d i.castSucc))
      (b : Fin (d (Fin.last n)) → ℝ), lastPoint (appendLastPoint a b) = b := by
    intro a b
    funext j
    unfold lastPoint appendLastPoint
    have h1 : Fin.cast (Fin.sum_univ_castSucc d)
        (Fin.cast (Fin.sum_univ_castSucc d).symm
          (Fin.natAdd (∑ i : Fin n, d i.castSucc) j)) =
        Fin.natAdd (∑ i : Fin n, d i.castSucc) j := Fin.ext rfl
    rw [h1, Fin.addCases_right]
  have happ_inv : ∀ z : Point d, appendLastPoint (initialPoint z) (lastPoint z) = z := by
    intro z
    funext k
    unfold appendLastPoint initialPoint lastPoint
    generalize hk : Fin.cast (Fin.sum_univ_castSucc d) k = j
    have hk' : k = Fin.cast (Fin.sum_univ_castSucc d).symm j := by
      rw [← hk]
      exact Fin.ext rfl
    rw [hk']
    induction j using Fin.addCases with
    | left j => simp
    | right j => simp
  have hsymm : ∀ z : Point d,
      Endpoint.appendLastEquiv.symm z = (initialPoint z, lastPoint z) := by
    intro z
    rw [MeasurableEquiv.symm_apply_eq, Endpoint.coe_appendLastEquiv]
    exact (happ_inv z).symm
  have hmp_app : MeasurePreserving (Endpoint.appendLastEquiv (d := d))
      (volume.prod (volume : Measure (Fin (d (Fin.last n)) → ℝ))) volume := by
    simpa only [Endpoint.coe_appendLastEquiv] using
      (Endpoint.measurePreserving_appendLastPoint (d := d))
  have hqmp_init : QuasiMeasurePreserving (initialPoint (d := d)) volume volume := by
    have hcomp : (initialPoint (d := d)) = Prod.fst ∘ Endpoint.appendLastEquiv.symm := by
      funext z
      simp [hsymm]
    rw [hcomp]
    exact Measure.quasiMeasurePreserving_fst.comp
      (MeasurePreserving.symm Endpoint.appendLastEquiv hmp_app).quasiMeasurePreserving
  set v' := hv.mk v with hv'_def
  have hv' : Measurable v' := hv.measurable_mk
  have hveq : v =ᵐ[volume] v' := hv.ae_eq_mk
  have hw_eq : Weighted.weightedMeasure v = Weighted.weightedMeasure v' :=
    withDensity_congr_ae (hveq.fun_comp ENNReal.ofReal)
  have hext_eq : Weighted.weightedMeasure (extendLastConst v) =
      Weighted.weightedMeasure (extendLastConst v') := by
    refine withDensity_congr_ae ?_
    filter_upwards [hqmp_init.ae (p := fun x => v x = v' x) hveq] with x hx
    exact congrArg ENNReal.ofReal hx
  rw [hw_eq, hext_eq]
  ext S hS
  have hmap : prodLastMeasure (Weighted.weightedMeasure v') =
      ((Weighted.weightedMeasure v').prod
        (volume : Measure (Fin (d (Fin.last n)) → ℝ))).map Endpoint.appendLastEquiv := by
    rw [prodLastMeasure, ← Endpoint.coe_appendLastEquiv]
  rw [hmap, MeasurableEquiv.map_apply, Measure.prod_apply (Endpoint.appendLastEquiv.measurable hS)]
  have hpre_meas : MeasurableSet (Endpoint.appendLastEquiv ⁻¹' S) :=
    Endpoint.appendLastEquiv.measurable hS
  have hind_eq : ∀ x', volume (Prod.mk x' ⁻¹' (Endpoint.appendLastEquiv ⁻¹' S)) =
      ∫⁻ y, (Endpoint.appendLastEquiv ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)) (x', y) ∂volume := by
    intro x'
    have hsec : MeasurableSet (Prod.mk x' ⁻¹' (Endpoint.appendLastEquiv ⁻¹' S)) :=
      hpre_meas.preimage (measurable_const.prodMk measurable_id)
    rw [← lintegral_indicator_one hsec]
    refine lintegral_congr fun y => ?_
    by_cases hy : (x', y) ∈ Endpoint.appendLastEquiv ⁻¹' S <;> simp [hy]
  simp_rw [hind_eq]
  have hmeas_inner : Measurable fun x' : Point (fun i : Fin n => d i.castSucc) =>
      ∫⁻ y, (Endpoint.appendLastEquiv ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)) (x', y) ∂volume :=
    (measurable_const.indicator hpre_meas).lintegral_prod_right'
  rw [Weighted.weightedMeasure, lintegral_withDensity_eq_lintegral_mul _ hv'.ennreal_ofReal hmeas_inner]
  simp only [Pi.mul_apply]
  have hpull : ∀ x', ENNReal.ofReal (v' x') *
        ∫⁻ y, (Endpoint.appendLastEquiv ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)) (x', y) ∂volume =
      ∫⁻ y, ENNReal.ofReal (v' x') *
        (Endpoint.appendLastEquiv ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)) (x', y) ∂volume :=
    fun x' => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  simp_rw [hpull]
  have hjoint : Measurable fun p : Point (fun i : Fin n => d i.castSucc) ×
      (Fin (d (Fin.last n)) → ℝ) =>
      ENNReal.ofReal (v' p.1) *
        (Endpoint.appendLastEquiv ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)) p :=
    (hv'.ennreal_ofReal.comp measurable_fst).mul (measurable_const.indicator hpre_meas)
  rw [← lintegral_prod _ hjoint.aemeasurable]
  have htrans : ∫⁻ p, ENNReal.ofReal (v' p.1) *
        (Endpoint.appendLastEquiv ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)) p
        ∂(volume.prod (volume : Measure (Fin (d (Fin.last n)) → ℝ))) =
      ∫⁻ z, ENNReal.ofReal (v' (initialPoint z)) * S.indicator (fun _ => (1 : ℝ≥0∞)) z ∂volume := by
    rw [← hmp_app.lintegral_comp_emb Endpoint.appendLastEquiv.measurableEmbedding
      (fun z => ENNReal.ofReal (v' (initialPoint z)) * S.indicator (fun _ => (1 : ℝ≥0∞)) z)]
    refine lintegral_congr fun ⟨x', y⟩ => ?_
    simp only [Endpoint.coe_appendLastEquiv, hinit_inv]
    by_cases hxy : appendLastPoint x' y ∈ S
    · rw [indicator_of_mem hxy,
        indicator_of_mem (show (x', y) ∈ (fun p : Point (fun i : Fin n => d i.castSucc) ×
          (Fin (d (Fin.last n)) → ℝ) => appendLastPoint p.1 p.2) ⁻¹' S from hxy)]
    · rw [indicator_of_notMem hxy,
        indicator_of_notMem (show (x', y) ∉ (fun p : Point (fun i : Fin n => d i.castSucc) ×
          (Fin (d (Fin.last n)) → ℝ) => appendLastPoint p.1 p.2) ⁻¹' S from hxy)]
  rw [htrans, Weighted.weightedMeasure, withDensity_apply _ hS, ← lintegral_indicator hS]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ S <;> simp [extendLastConst, hz]

/-- Extending a weight constantly in the last variable preserves its rectangular `A_s`
characteristic: `[v ⊗ 1]_{A_s} = [v]_{A_s}`. -/
public theorem rectangularCharacteristic_extendLastConst {n : ℕ} {d : Fin (n + 1) → ℕ}
    {s : ℝ} (hs : 1 < s) {v : Point (fun i : Fin n => d i.castSucc) → ℝ}
    (hv : Weighted.IsWeight v) :
    Weighted.rectangularCharacteristic s (extendLastConst v) =
      Weighted.rectangularCharacteristic s v := by
  let _ := hs
  have hvol_prod : prodLastMeasure (d := d) volume = volume := by
    rw [prodLastMeasure]
    exact (Endpoint.measurePreserving_appendLastPoint (d := d)).map_eq
  have hinit_inv : ∀ (a : Point (fun i : Fin n => d i.castSucc))
      (b : Fin (d (Fin.last n)) → ℝ), initialPoint (appendLastPoint a b) = a := by
    intro a b
    funext j
    unfold initialPoint appendLastPoint
    have h1 : Fin.cast (Fin.sum_univ_castSucc d)
        (Fin.cast (Fin.sum_univ_castSucc d).symm (Fin.castAdd (d (Fin.last n)) j)) =
        Fin.castAdd (d (Fin.last n)) j := Fin.ext rfl
    rw [h1, Fin.addCases_left]
  have happ_inv : ∀ z : Point d, appendLastPoint (initialPoint z) (lastPoint z) = z := by
    intro z
    funext k
    unfold appendLastPoint initialPoint lastPoint
    generalize hk : Fin.cast (Fin.sum_univ_castSucc d) k = j
    have hk' : k = Fin.cast (Fin.sum_univ_castSucc d).symm j := by
      rw [← hk]
      exact Fin.ext rfl
    rw [hk']
    induction j using Fin.addCases with
    | left j => simp
    | right j => simp
  have hsymm : ∀ z : Point d,
      Endpoint.appendLastEquiv.symm z = (initialPoint z, lastPoint z) := by
    intro z
    rw [MeasurableEquiv.symm_apply_eq, Endpoint.coe_appendLastEquiv]
    exact (happ_inv z).symm
  have hmp_app : MeasurePreserving (Endpoint.appendLastEquiv (d := d))
      (volume.prod (volume : Measure (Fin (d (Fin.last n)) → ℝ))) volume := by
    simpa only [Endpoint.coe_appendLastEquiv] using
      (Endpoint.measurePreserving_appendLastPoint (d := d))
  have hqmp_init : QuasiMeasurePreserving (initialPoint (d := d)) volume volume := by
    have hcomp : (initialPoint (d := d)) = Prod.fst ∘ Endpoint.appendLastEquiv.symm := by
      funext z; simp [hsymm]
    rw [hcomp]
    exact Measure.quasiMeasurePreserving_fst.comp
      (MeasurePreserving.symm Endpoint.appendLastEquiv hmp_app).quasiMeasurePreserving
  have havg_ext : ∀ (u : Point (fun i : Fin n => d i.castSucc) → ℝ),
      AEMeasurable u volume → (∀ x', 0 ≤ u x') → ∀ R : Rectangle d,
      Weighted.measureAverage volume R (fun z => ENNReal.ofReal (extendLastConst u z)) =
        Weighted.measureAverage volume (initialProjection R) (fun x' => ENNReal.ofReal (u x')) := by
    intro u hu hu0 R
    have hReq : R = appendLastRect (initialProjection R) (R (Fin.last n)) := by
      funext i
      induction i using Fin.lastCases with
      | last => simp [appendLastRect]
      | cast i => simp [appendLastRect, initialProjection]
    have hQvol : volume (R (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)) =
        ∏ j : Fin (d (Fin.last n)),
          ENNReal.ofReal ((R (Fin.last n)).upper j - (R (Fin.last n)).lower j) := by
      rw [Box.coe_eq_pi, Real.volume_pi_Ioc]
    have hQ0 : volume (R (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)) ≠ 0 := by
      rw [hQvol]
      exact Finset.prod_ne_zero_iff.2 fun j _ =>
        (ENNReal.ofReal_pos.2 (sub_pos.2 ((R (Fin.last n)).lower_lt_upper j))).ne'
    have hQt : volume (R (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)) ≠ ⊤ := by
      rw [hQvol]
      exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
    have hu_ext : AEMeasurable (extendLastConst u) (prodLastMeasure volume) := by
      rw [hvol_prod]
      exact hu.comp_quasiMeasurePreserving hqmp_init
    have h1 := (iterated_measureAverage_le (d := d) volume {R (Fin.last n)}
      (initialProjection R) (mem_singleton _) ((Box.mem_coe _).2 (R (Fin.last n)).upper_mem)
      hu_ext).1
    rw [hvol_prod, ← hReq] at h1
    have habs_l : (fun z => ENNReal.ofReal (extendLastConst u z)) =
        fun z => ENNReal.ofReal |extendLastConst u z| := by
      funext z
      rw [extendLastConst, abs_of_nonneg (hu0 _)]
    rw [habs_l, h1]
    congr 1
    funext x'
    have hconst : ∀ z, ENNReal.ofReal |extendLastConst u (appendLastPoint x' z)| =
        ENNReal.ofReal (u x') := by
      intro z
      rw [extendLastConst, hinit_inv, abs_of_nonneg (hu0 x')]
    simp_rw [hconst]
    rw [setLIntegral_const, mul_div_assoc, ENNReal.div_self hQ0 hQt, mul_one]
  have hvm : AEMeasurable v volume := hv.2.aestronglyMeasurable.aemeasurable
  have hv_dual_m : AEMeasurable (fun x' => v x' ^ (-(s - 1)⁻¹)) volume :=
    hvm.pow_const _
  have hterm_eq : ∀ R : Rectangle d,
      Weighted.measureAverage volume R (fun x => ENNReal.ofReal (extendLastConst v x)) *
          Weighted.measureAverage volume R
            (fun x => ENNReal.ofReal (extendLastConst v x ^ (-(s - 1)⁻¹))) ^ (s - 1) =
        Weighted.measureAverage volume (initialProjection R) (fun x' => ENNReal.ofReal (v x')) *
          Weighted.measureAverage volume (initialProjection R)
            (fun x' => ENNReal.ofReal (v x' ^ (-(s - 1)⁻¹))) ^ (s - 1) := by
    intro R
    rw [havg_ext v hvm (fun x' => (hv.1 x').le) R]
    congr 2
    exact havg_ext (fun x' => v x' ^ (-(s - 1)⁻¹)) hv_dual_m
      (fun x' => Real.rpow_nonneg (hv.1 x').le _) R
  unfold Weighted.rectangularCharacteristic
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun R hR => ?_
    rw [hterm_eq R]
    have hR' : initialProjection R ∈ Weighted.cubeRectangles (fun i : Fin n => d i.castSucc) :=
      fun i j j' => hR i.castSucc j j'
    exact le_iSup₂_of_le (initialProjection R) hR' le_rfl
  · refine iSup₂_le fun R' hR' => ?_
    let Q₀ : Box (Fin (d (Fin.last n))) := ⟨fun _ => 0, fun _ => 1, fun _ => zero_lt_one⟩
    have hcube : appendLastRect R' Q₀ ∈ Weighted.cubeRectangles d := by
      intro i j j'
      induction i using Fin.lastCases with
      | last => simp [appendLastRect, Q₀]
      | cast i =>
        simp only [appendLastRect, Fin.lastCases_castSucc]
        exact hR' i j j'
    have hproj : initialProjection (appendLastRect R' Q₀) = R' := by
      funext i
      simp [initialProjection, appendLastRect]
    have hterm := hterm_eq (appendLastRect R' Q₀)
    rw [hproj] at hterm
    rw [← hterm]
    exact le_iSup₂_of_le (appendLastRect R' Q₀) hcube le_rfl

/-- **Weighted slice maximal bound** (proof of the estimates after adjoining an independent side): lifting `E'` to
`E' × {Q}` and extending a slice weight `v` constantly in the last variable,
the change of measure and the tensor norm identity transfer the Lebesgue bound
`‖M_{E'}‖_{p → p} ≤ B (p')^β` (`1 < p ≤ 2`, `β ≥ 0`) to
`‖M_{E', v dx'}‖_{p → p} ≤ C (p')^β` for all `1 < p < ∞`, with `C > 0` depending only on
`n, d, s, A, B, β`. -/
public theorem weightedSliceMaximal_of_lebesgueStrong {n : ℕ} (hn : 1 ≤ n)
    (d : Fin (n + 1) → ℕ) (hd : ∀ i, 0 < d i)
    (s A B β : ℝ) (hs : 1 < s) (hβ : 0 ≤ β) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D' : ∀ i : Fin n, CubeGrid (d i.castSucc))
        (E' : Set (Rectangle (fun i : Fin n => d i.castSucc))),
        E' ⊆ gridRectangles D' →
        FixedFamily.StrongEstimate volume rectangle E' β B →
        ∀ (v : Point (fun i : Fin n => d i.castSucc) → ℝ),
          Weighted.IsWeight v →
          Weighted.rectangularCharacteristic s v ≤ ENNReal.ofReal A →
          ∀ p : ℝ, 1 < p →
            Weighted.MaximalBound (Weighted.weightedMeasure v) E' p
              (C * (p / (p - 1)) ^ β) := by
  obtain ⟨C₀, hC₀⟩ := Maximal.weightedTransfer (n + 1) (by omega) d hd s hs A (max B 0) β hβ
  refine ⟨max C₀ 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro D' E' hE' hstrong v hv hAv p hp
  let D_last : CubeGrid (d (Fin.last n)) := Endpoint.shiftedGrid (fun _ => 0)
  obtain ⟨Q, hQ⟩ := D_last.covers 0 0
  let D : ∀ i, CubeGrid (d i) := Fin.lastCases (motive := fun i => CubeGrid (d i)) D_last D'
  have hprod_sub : productFamily E' {Q} ⊆ gridRectangles D := by
    intro R hR i
    induction i using Fin.lastCases with
    | last =>
      refine ⟨0, ?_⟩
      simpa [D, mem_singleton_iff.1 hR.2] using hQ.1
    | cast i =>
      simpa [D, initialProjection] using hE' hR.1 i
  have hE'_count : E'.Countable := (Weighted.gridRectangles_countable D').mono hE'
  have hprod_count : (productFamily E' {Q}).Countable :=
    (Weighted.gridRectangles_countable D).mono hprod_sub
  have hvol_prod : prodLastMeasure (d := d) volume = volume := by
    rw [prodLastMeasure]
    exact (Endpoint.measurePreserving_appendLastPoint (d := d)).map_eq
  have hstrong_prod : ∀ r : ℝ, 1 < r → r ≤ 2 →
      Weighted.MaximalBound volume (productFamily E' {Q}) r (max B 0 * (r / (r - 1)) ^ β) := by
    intro r hr1 hr2
    rw [maximalBound_iff_maximalOpNorm_le volume hprod_count hr1, ← hvol_prod,
      maximalOpNorm_productFamily volume hE'_count (countable_singleton Q) hr1,
      cubeFamilyOpNorm_singleton Q hr1, mul_one]
    have h1 : Weighted.MaximalBound volume E' r (B * (r / (r - 1)) ^ β) := hstrong r hr1 hr2
    have h2 : maximalOpNorm volume E' r ≤ ENNReal.ofReal (B * (r / (r - 1)) ^ β) :=
      (maximalBound_iff_maximalOpNorm_le volume hE'_count hr1).1 h1
    refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left B 0)
      (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) β)
  have hcont_init : Continuous (initialPoint (d := d)) :=
    continuous_pi fun j => continuous_apply _
  have hcont_last : Continuous (lastPoint (d := d)) :=
    continuous_pi fun j => continuous_apply _
  have happ_inv : ∀ z : Point d, appendLastPoint (initialPoint z) (lastPoint z) = z := by
    intro z
    funext k
    unfold appendLastPoint initialPoint lastPoint
    generalize hk : Fin.cast (Fin.sum_univ_castSucc d) k = j
    have hk' : k = Fin.cast (Fin.sum_univ_castSucc d).symm j := by
      rw [← hk]
      exact Fin.ext rfl
    rw [hk']
    induction j using Fin.addCases with
    | left j => simp
    | right j => simp
  have hinit_inv : ∀ (a : Point (fun i : Fin n => d i.castSucc))
      (b : Fin (d (Fin.last n)) → ℝ), initialPoint (appendLastPoint a b) = a := by
    intro a b
    funext j
    unfold initialPoint appendLastPoint
    have h1 : Fin.cast (Fin.sum_univ_castSucc d)
        (Fin.cast (Fin.sum_univ_castSucc d).symm (Fin.castAdd (d (Fin.last n)) j)) =
        Fin.castAdd (d (Fin.last n)) j := Fin.ext rfl
    rw [h1, Fin.addCases_left]
  have hw_ext : Weighted.IsWeight (extendLastConst v) := by
    refine ⟨fun x => hv.1 (initialPoint x), ?_⟩
    rw [locallyIntegrable_iff]
    intro K hK
    have hK₁ : IsCompact (initialPoint '' K) := hK.image hcont_init
    have hK₂ : IsCompact (lastPoint '' K) := hK.image hcont_last
    have hv₁ : Integrable v (volume.restrict (initialPoint '' K)) := hv.2.integrableOn_isCompact hK₁
    have hprod_int : IntegrableOn
        (fun p : Point (fun i : Fin n => d i.castSucc) × (Fin (d (Fin.last n)) → ℝ) =>
          extendLastConst v (appendLastPoint p.1 p.2))
        ((initialPoint '' K) ×ˢ (lastPoint '' K)) (volume.prod volume) := by
      have heq_f : (fun p : Point (fun i : Fin n => d i.castSucc) ×
          (Fin (d (Fin.last n)) → ℝ) => extendLastConst v (appendLastPoint p.1 p.2)) =
          fun p => v p.1 := funext fun ⟨a, b⟩ => by simp [extendLastConst, hinit_inv]
      rw [heq_f, IntegrableOn, ← Measure.prod_restrict]
      have hfst : QuasiMeasurePreserving
          (Prod.fst : Point (fun i : Fin n => d i.castSucc) ×
            (Fin (d (Fin.last n)) → ℝ) → Point (fun i : Fin n => d i.castSucc))
          ((volume.restrict (initialPoint '' K)).prod (volume.restrict (lastPoint '' K)))
          (volume.restrict (initialPoint '' K)) := Measure.quasiMeasurePreserving_fst
      have haesm : AEStronglyMeasurable
          (fun p : Point (fun i : Fin n => d i.castSucc) × (Fin (d (Fin.last n)) → ℝ) => v p.1)
          ((volume.restrict (initialPoint '' K)).prod (volume.restrict (lastPoint '' K))) :=
        (hv₁.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving hfst).aestronglyMeasurable
      refine ⟨haesm, ?_⟩
      rw [HasFiniteIntegral]
      have hnorm_m : AEMeasurable
          (fun p : Point (fun i : Fin n => d i.castSucc) × (Fin (d (Fin.last n)) → ℝ) => ‖v p.1‖ₑ)
          ((volume.restrict (initialPoint '' K)).prod (volume.restrict (lastPoint '' K))) := by
        simp_rw [Real.eNorm_eq_ofReal_abs]
        exact (continuous_abs.measurable.comp_aemeasurable haesm.aemeasurable).ennreal_ofReal
      rw [lintegral_prod _ hnorm_m]
      simp_rw [lintegral_const, Measure.restrict_apply_univ]
      rw [lintegral_mul_const' _ _ hK₂.measure_lt_top.ne]
      exact ENNReal.mul_lt_top hv₁.2 hK₂.measure_lt_top
    have himg_int : IntegrableOn (extendLastConst v)
        ((fun p : Point (fun i : Fin n => d i.castSucc) × (Fin (d (Fin.last n)) → ℝ) =>
            appendLastPoint p.1 p.2) '' ((initialPoint '' K) ×ˢ (lastPoint '' K))) volume :=
      (Endpoint.measurePreserving_appendLastPoint.integrableOn_image
        Endpoint.measurableEmbedding_appendLastPoint).2 hprod_int
    refine himg_int.mono_set fun z hz => ?_
    exact ⟨(initialPoint z, lastPoint z), ⟨⟨z, hz, rfl⟩, ⟨z, hz, rfl⟩⟩, happ_inv z⟩
  have hA_ext : Weighted.rectangularCharacteristic s (extendLastConst v) ≤ ENNReal.ofReal A := by
    rw [rectangularCharacteristic_extendLastConst hs hv]
    exact hAv
  have htrans := hC₀ D (productFamily E' {Q}) hprod_sub hstrong_prod (extendLastConst v)
    hw_ext hA_ext p hp
  have : IsLocallyFiniteMeasure (Weighted.weightedMeasure v) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨U, hU, hint⟩ := hv.2 x
    obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.1 hU
    refine ⟨V, hVopen.mem_nhds hxV, ?_⟩
    rw [Weighted.weightedMeasure, withDensity_apply _ hVopen.measurableSet]
    exact (hint.mono_set hVU).lintegral_lt_top
  have : IsLocallyFiniteMeasure (Weighted.weightedMeasure (extendLastConst v)) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨U, hU, hint⟩ := hw_ext.2 x
    obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.1 hU
    refine ⟨V, hVopen.mem_nhds hxV, ?_⟩
    rw [Weighted.weightedMeasure, withDensity_apply _ hVopen.measurableSet]
    exact (hint.mono_set hVU).lintegral_lt_top
  have hnorm_ext : maximalOpNorm (Weighted.weightedMeasure (extendLastConst v))
      (productFamily E' {Q}) p ≤ ENNReal.ofReal (C₀ * (p / (p - 1)) ^ β) :=
    (maximalBound_iff_maximalOpNorm_le _ hprod_count hp).1 htrans
  rw [← prodLastMeasure_weightedMeasure hv.2.aestronglyMeasurable.aemeasurable,
    maximalOpNorm_productFamily (Weighted.weightedMeasure v) hE'_count (countable_singleton Q) hp,
    cubeFamilyOpNorm_singleton Q hp, mul_one] at hnorm_ext
  rw [maximalBound_iff_maximalOpNorm_le (Weighted.weightedMeasure v) hE'_count hp]
  refine hnorm_ext.trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_right (le_max_left C₀ 1)
    (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) β)

/-! ## Slice moments and the exponent-zero limit -/

/-- Duality moment bound for a finite `η`-sparse family `G ⊆ E`, valid for all `1 < q < ∞`
and all `β ≥ 0` (including `β = 0`):
`‖η h_G‖_{L^q(μ)} ≤ C q^β μ(sh G)^{1/q}` whenever `‖M_{E,μ}‖_{p → p} ≤ C (p')^β` for all
`1 < p < ∞`. -/
public theorem sparseMoment_of_strongBound_all_p {m : ℕ} {d : Fin m → ℕ}
    (μ : Measure (Point d)) [IsLocallyFiniteMeasure μ]
    {E : Set (Rectangle d)} (hE : E.Countable)
    {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 ≤ β)
    (hmax : ∀ p : ℝ, 1 < p → Weighted.MaximalBound μ E p (C * (p / (p - 1)) ^ β))
    {G : Set (Rectangle d)} (hGE : G ⊆ E) (hG : G.Finite)
    {eta : ℝ} (heta : 0 < eta) (hsp : Weighted.MeasureSparse μ eta G)
    {q : ℝ} (hq : 1 < q) :
    eLpNorm (fun x => ENNReal.ofReal eta * overlap G x) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (C * q ^ β) * μ (shadow G) ^ (1 / q) := by
  let _ := hβ
  have hq0 : 0 < q := by linarith
  have hqne : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq0).ne'
  rcases eq_or_ne (μ (shadow G)) 0 with hS0 | hS0
  · have h0 : overlap G =ᵐ[μ] 0 :=
      ae_iff.2 (measure_mono_null (Weighted.setOf_overlap_ne_zero_subset G) hS0)
    have h0' : (fun x => ENNReal.ofReal eta * overlap G x) =ᵐ[μ] 0 :=
      h0.mono fun x hx => by simp [hx]
    rw [eLpNorm_congr_ae h0', eLpNorm_zero]
    exact zero_le
  have hSfin : μ (shadow G) ≠ ⊤ := by
    obtain ⟨s, rfl⟩ := hG.exists_finset_coe
    refine ne_top_of_le_ne_top ?_ (Endpoint.measure_shadow_finset_le μ s)
    refine ENNReal.sum_ne_top.2 fun R _ => ?_
    have hK : IsCompact (univ.pi fun k =>
        Icc (Endpoint.Specification.lowerCoord R k) (Endpoint.Specification.upperCoord R k)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hRsub : rectangle R ⊆ univ.pi fun k =>
        Icc (Endpoint.Specification.lowerCoord R k) (Endpoint.Specification.upperCoord R k) := by
      rw [Endpoint.Specification.rectangle_eq_pi]
      exact pi_mono fun _ _ => Ioc_subset_Icc_self
    exact ((measure_mono hRsub).trans_lt hK.measure_lt_top).ne
  rcases hC.eq_or_lt with rfl | hCpos
  · -- `C = 0` forces `μ(R) = 0` for all `R ∈ E`, contradicting `μ(shadow G) ≠ 0`.
    exfalso
    have h2 := hmax 2 one_lt_two
    rw [zero_mul] at h2
    have hnull : ∀ R ∈ E, μ (rectangle R) = 0 := by
      intro R hR
      by_contra hR0
      have hK : IsCompact (univ.pi fun k =>
          Icc (Endpoint.Specification.lowerCoord R k) (Endpoint.Specification.upperCoord R k)) :=
        isCompact_univ_pi fun _ => isCompact_Icc
      have hRsub : rectangle R ⊆ univ.pi fun k =>
          Icc (Endpoint.Specification.lowerCoord R k) (Endpoint.Specification.upperCoord R k) := by
        rw [Endpoint.Specification.rectangle_eq_pi]
        exact pi_mono fun _ _ => Ioc_subset_Icc_self
      have hRtop : μ (rectangle R) ≠ ⊤ :=
        ((measure_mono hRsub).trans_lt hK.measure_lt_top).ne
      let g : Point d → ℝ := (rectangle R).indicator fun _ => 1
      have hg : AEMeasurable g μ :=
        (measurable_const.indicator (Weighted.measurableSet_rectangle R)).aemeasurable
      have hb := h2 g hg
      rw [ENNReal.ofReal_zero, zero_mul, nonpos_iff_eq_zero] at hb
      have hMg : ∀ x ∈ rectangle R, (1 : ℝ≥0∞) ≤ Weighted.measureMaximal μ E g x := by
        intro x hx
        have havg : Weighted.measureAverage μ R (fun y => ENNReal.ofReal |g y|) = 1 := by
          unfold Weighted.measureAverage
          rw [setLIntegral_congr_fun (Weighted.measurableSet_rectangle R)
              (g := fun _ => (1 : ℝ≥0∞)) (fun y hy => by simp [g, hy]),
            setLIntegral_const, one_mul, ENNReal.div_self hR0 hRtop]
        rw [← havg]
        exact Weighted.measureAverage_le_measureMaximal hR hx g
      have hge : μ (rectangle R) ^ (1 / (2 : ℝ)) ≤
          eLpNorm (Weighted.measureMaximal μ E g) (ENNReal.ofReal 2) μ := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 two_pos).ne'
            ENNReal.ofReal_ne_top
            (Weighted.measurable_measureMaximal μ hE g).aestronglyMeasurable,
          ENNReal.toReal_ofReal zero_le_two]
        simp only [eNorm_eq_self]
        refine ENNReal.rpow_le_rpow ?_ (by positivity)
        calc μ (rectangle R) = ∫⁻ _ in rectangle R, (1 : ℝ≥0∞) ∂μ := (setLIntegral_one _).symm
          _ ≤ ∫⁻ x in rectangle R, Weighted.measureMaximal μ E g x ^ (2 : ℝ) ∂μ :=
              setLIntegral_mono' (Weighted.measurableSet_rectangle R) fun x hx => by
                simpa only [ENNReal.one_rpow] using ENNReal.rpow_le_rpow (hMg x hx) zero_le_two
          _ ≤ ∫⁻ x, Weighted.measureMaximal μ E g x ^ (2 : ℝ) ∂μ := setLIntegral_le_lintegral _ _
      rw [hb, nonpos_iff_eq_zero] at hge
      exact (ENNReal.rpow_pos (pos_iff_ne_zero.2 hR0) hRtop).ne' hge
    obtain ⟨s, rfl⟩ := hG.exists_finset_coe
    apply hS0
    refine le_antisymm ((Endpoint.measure_shadow_finset_le μ s).trans (le_of_eq ?_)) zero_le
    exact Finset.sum_eq_zero fun R hR => hnull R (hGE (Finset.mem_coe.2 hR))
  · have hmaxG : ∀ p : ℝ, 1 < p → Weighted.MaximalBound μ G p (C * (p / (p - 1)) ^ β) := by
      intro p hp f hf
      have hp0 : 0 < p := by linarith
      have hmono : eLpNorm (Weighted.measureMaximal μ G f) (ENNReal.ofReal p) μ ≤
          eLpNorm (Weighted.measureMaximal μ E f) (ENNReal.ofReal p) μ := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
            ENNReal.ofReal_ne_top
            (Weighted.measurable_measureMaximal μ hG.countable f).aestronglyMeasurable,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
            ENNReal.ofReal_ne_top
            (Weighted.measurable_measureMaximal μ hE f).aestronglyMeasurable,
          ENNReal.toReal_ofReal hp0.le]
        simp only [eNorm_eq_self]
        exact ENNReal.rpow_le_rpow (lintegral_mono fun x =>
          ENNReal.rpow_le_rpow (Weighted.measureMaximal_mono hGE f x) hp0.le) (by positivity)
      exact hmono.trans (hmax p hp f hf)
    have hmom := Weighted.eLpNorm_overlap_le_of_one_lt hG.countable hCpos heta hsp hmaxG
      hS0 hSfin hq
    have hmul : eLpNorm (fun x => ENNReal.ofReal eta * overlap G x) (ENNReal.ofReal q) μ =
        ENNReal.ofReal eta * eLpNorm (overlap G) (ENNReal.ofReal q) μ := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqne ENNReal.ofReal_ne_top
          ((Weighted.measurable_overlap hG.countable).const_mul _).aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hqne ENNReal.ofReal_ne_top
          (Weighted.measurable_overlap hG.countable).aestronglyMeasurable,
        ENNReal.toReal_ofReal hq0.le]
      simp only [eNorm_eq_self]
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
    have heta_cancel : ENNReal.ofReal eta * ENNReal.ofReal eta⁻¹ = 1 := by
      rw [← ENNReal.ofReal_mul heta.le, mul_inv_cancel₀ heta.ne', ENNReal.ofReal_one]
    calc eLpNorm (fun x => ENNReal.ofReal eta * overlap G x) (ENNReal.ofReal q) μ
        = ENNReal.ofReal eta * eLpNorm (overlap G) (ENNReal.ofReal q) μ := hmul
      _ ≤ ENNReal.ofReal eta * (ENNReal.ofReal eta⁻¹ * μ (shadow G) ^ (1 / q) *
            ENNReal.ofReal (C * q ^ β)) := mul_le_mul' le_rfl hmom
      _ = (ENNReal.ofReal eta * ENNReal.ofReal eta⁻¹) *
            (ENNReal.ofReal (C * q ^ β) * μ (shadow G) ^ (1 / q)) := by ring
      _ = ENNReal.ofReal (C * q ^ β) * μ (shadow G) ^ (1 / q) := by rw [heta_cancel, one_mul]

/-- **Integrated overlap moments on an incomparable selection** (proof of
the estimates after adjoining an independent side): for a finite incomparable `G ⊆ E' × 𝒟^m` whose slices `G_t` are
`1/2`-sparse, integrating the slice moments against `dt` via the slice overlap identity gives
`∫ h_G^q dμ ≤ (C q^β)^q μ(sh G)` for all `1 ≤ q < ∞`, including `β = 0` and `q = 1`. -/
public theorem lintegral_overlap_rpow_le_of_sliced {n : ℕ} (hn : 1 ≤ n)
    (d : Fin (n + 1) → ℕ) (hd : ∀ i, 0 < d i)
    (s A B β : ℝ) (hs : 1 < s) (hβ : 0 ≤ β) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : ∀ i, CubeGrid (d i))
        (E' : Set (Rectangle (fun i : Fin n => d i.castSucc))),
        E' ⊆ gridRectangles (fun i : Fin n => D i.castSucc) →
        FixedFamily.StrongEstimate volume rectangle E' β B →
        ∀ (w : Point d → ℝ),
          Weighted.IsWeight w →
          Slicing.SliceCoordinateWeight (Fin.last n) s A w →
          ∀ G ⊆ productFamily E' (allGridCubes (D (Fin.last n))),
            G.Finite → Incomparable G →
            (∀ t, Sparse (1 / 2) (sliceFamily G t)) →
            ∀ q : ℝ, 1 ≤ q →
              ∫⁻ x, overlap G x ^ q ∂(Weighted.weightedMeasure w) ≤
                ENNReal.ofReal ((C * q ^ β) ^ q) *
                  Weighted.weightedMeasure w (shadow G) := by
  by_cases hA : 0 < A
  swap
  · refine ⟨1, one_pos, fun D E' _ _ w hw hslice => ?_⟩
    exact absurd (Endpoint.pos_of_sliceApBound hs hw.1 hw.2
      (Slicing.sliceApBound_of_sliceCoordinateWeight_last hslice)) hA
  obtain ⟨C₀, hC₀pos, hC₀⟩ := weightedSliceMaximal_of_lebesgueStrong hn d hd s A B β hs hβ
  set η : ℝ := (2 : ℝ) ^ (-s) * A⁻¹ with hη_def
  have hη : 0 < η := mul_pos (Real.rpow_pos_of_pos two_pos _) (inv_pos.2 hA)
  set C : ℝ := Weighted.overlapMomentConst C₀ * η⁻¹ with hC_def
  have hC : 0 < C := mul_pos (Weighted.overlapMomentConst_pos C₀) (inv_pos.2 hη)
  refine ⟨C, hC, ?_⟩
  intro D E' hE' hstrong w hw hslice G hGprod hGfin hGinc hGsp q hq
  have hq0 : 0 < q := by linarith
  have hqne : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq0).ne'
  have hGD : G ⊆ gridRectangles D := by
    intro R hR i
    induction i using Fin.lastCases with
    | last => exact (hGprod hR).2
    | cast i => exact hE' (hGprod hR).1 i
  have hGt_sub : ∀ t, sliceFamily G t ⊆ E' := by
    rintro t _ ⟨R, ⟨hR, -⟩, rfl⟩
    exact (hGprod hR).1
  have hslice_ov : ∀ t x', overlap G (appendLastPoint x' t) = overlap (sliceFamily G t) x' :=
    fun t x' => Endpoint.overlap_appendLastPoint_of_injOn
      (Slicing.injOn_initialProjection hGD hGinc t) x'
  have hlow_all := Slicing.lowerDensity_of_rectangularDensity Maximal.rectangularDensity
    (fun i : Fin n => d i.castSucc) (fun i => hd i.castSucc) s A hs
  have hwm := hw.2.aestronglyMeasurable
  rw [Weighted.weightedMeasure,
    Endpoint.lintegral_withDensity_slice hwm _
      ((Weighted.measurable_overlap hGfin.countable).pow_const q).aemeasurable,
    Endpoint.measure_withDensity_slice hwm (Weighted.measurableSet_shadow hGfin.countable),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [Slicing.sliceApBound_of_sliceCoordinateWeight_last hslice,
    Endpoint.ae_locallyIntegrable_slice hw.2] with t hAp hloc
  rw [Endpoint.shadow_slice]
  let v : Point (fun i : Fin n => d i.castSucc) → ℝ := fun x' => w (appendLastPoint x' t)
  have hv : Weighted.IsWeight v := ⟨fun x' => hw.1 _, hloc⟩
  have hAv : Weighted.rectangularCharacteristic s v ≤ ENNReal.ofReal A :=
    Endpoint.apBound_iff_characteristic.1 hAp
  have hGt_fin : (sliceFamily G t).Finite := Endpoint.sliceFamily_finite hGfin t
  have hGtD : sliceFamily G t ⊆ gridRectangles fun i : Fin n => D i.castSucc :=
    Endpoint.sliceFamily_subset_gridRectangles hGD t
  have hsp_ep : Endpoint.Specification.MeasureSparse (Weighted.weightedMeasure v) η
      (sliceFamily G t) :=
    Endpoint.measureSparse_of_sparse (by linarith) hloc (hlow_all v hv.1 hv.2 hAp) hGtD (hGsp t)
  have hsp_w : Weighted.MeasureSparse (Weighted.weightedMeasure v) η (sliceFamily G t) := by
    obtain ⟨Fset, hFset, hdisj⟩ := hsp_ep
    exact ⟨Fset, fun R hR => ⟨(hFset R hR).1.mono_ac (withDensity_absolutelyContinuous volume _),
      (hFset R hR).2⟩, hdisj⟩
  have hmax_t : ∀ r : ℝ, 1 < r →
      Weighted.MaximalBound (Weighted.weightedMeasure v) (sliceFamily G t) r
        (C₀ * (r / (r - 1)) ^ β) := by
    intro r hr f hf
    have hr0 : 0 < r := by linarith
    have hrne : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr0).ne'
    have hE'_count : E'.Countable := (Weighted.gridRectangles_countable _).mono hE'
    have hmono : eLpNorm (Weighted.measureMaximal (Weighted.weightedMeasure v) (sliceFamily G t) f)
          (ENNReal.ofReal r) (Weighted.weightedMeasure v) ≤
        eLpNorm (Weighted.measureMaximal (Weighted.weightedMeasure v) E' f)
          (ENNReal.ofReal r) (Weighted.weightedMeasure v) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hrne ENNReal.ofReal_ne_top
          (Weighted.measurable_measureMaximal _ hGt_fin.countable f).aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hrne ENNReal.ofReal_ne_top
          (Weighted.measurable_measureMaximal _ hE'_count f).aestronglyMeasurable,
        ENNReal.toReal_ofReal hr0.le]
      simp only [eNorm_eq_self]
      exact ENNReal.rpow_le_rpow (lintegral_mono fun x' =>
        ENNReal.rpow_le_rpow (Weighted.measureMaximal_mono (hGt_sub t) f x') hr0.le) (by positivity)
    exact hmono.trans (hC₀ (fun i => D i.castSucc) E' hE' hstrong v hv hAv r hr f hf)
  have hmom := Weighted.eLpNorm_overlap_le_of_maximalBound hGt_fin.countable hC₀pos hη hsp_w
    hmax_t hq
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqne ENNReal.ofReal_ne_top
      (Weighted.measurable_overlap hGt_fin.countable).aestronglyMeasurable,
    ENNReal.toReal_ofReal hq0.le] at hmom
  simp only [eNorm_eq_self] at hmom
  have hpow := ENNReal.rpow_le_rpow hmom hq0.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne',
    ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hq0.le β)) hq0.le] at hpow
  refine le_trans (le_of_eq (lintegral_congr fun x' => ?_)) hpow
  rw [hslice_ov t x']

/-- The `β = 0` limit `q → ∞`: if `∫ H^q dν ≤ C^q ν(S)` for all `q ≥ 1` with `ν(S) < ∞` and
`C ≥ 0`, then `H ≤ C` holds `ν`-almost everywhere. -/
public theorem ae_le_of_lintegral_rpow_le_const {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {S : Set X} (hS : ν S ≠ ⊤) {H : X → ℝ≥0∞} (hH : Measurable H)
    {C : ℝ} (hC : 0 ≤ C)
    (hmom : ∀ q : ℝ, 1 ≤ q → ∫⁻ x, H x ^ q ∂ν ≤ ENNReal.ofReal (C ^ q) * ν S) :
    ∀ᵐ x ∂ν, H x ≤ ENNReal.ofReal C := by
  have hzero : ∀ t : ℝ, C < t → ν {x | ENNReal.ofReal t < H x} = 0 := by
    intro t hCt
    have ht : 0 < t := lt_of_le_of_lt hC hCt
    have hle_k : ∀ k : ℕ,
        ν {x | ENNReal.ofReal t < H x} ≤ ENNReal.ofReal ((C / t) ^ (k + 1)) * ν S := by
      intro k
      set q : ℝ := ((k + 1 : ℕ) : ℝ) with hq_def
      have hq1 : 1 ≤ q := by
        rw [hq_def]
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
      have hq0 : 0 < q := by linarith
      have htq0 : ENNReal.ofReal t ^ q ≠ 0 :=
        (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 ht) ENNReal.ofReal_ne_top).ne'
      have htqt : ENNReal.ofReal t ^ q ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top
      have hcheb : ENNReal.ofReal t ^ q * ν {x | ENNReal.ofReal t < H x} ≤
          ENNReal.ofReal (C ^ q) * ν S :=
        calc ENNReal.ofReal t ^ q * ν {x | ENNReal.ofReal t < H x}
            ≤ ENNReal.ofReal t ^ q * ν {x | ENNReal.ofReal t ^ q ≤ H x ^ q} :=
              mul_le_mul' le_rfl (measure_mono fun x hx =>
                ENNReal.rpow_le_rpow (le_of_lt hx) hq0.le)
          _ ≤ ∫⁻ x, H x ^ q ∂ν := mul_meas_ge_le_lintegral₀ (hH.pow_const q).aemeasurable _
          _ ≤ ENNReal.ofReal (C ^ q) * ν S := hmom q hq1
      have hdiv_eq : ENNReal.ofReal (C ^ q) / ENNReal.ofReal t ^ q =
          ENNReal.ofReal ((C / t) ^ (k + 1)) := by
        rw [hq_def, Real.rpow_natCast, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow ht.le,
          ← ENNReal.ofReal_div_of_pos (pow_pos ht _), ← div_pow]
      have h1 : ν {x | ENNReal.ofReal t < H x} ≤
          (ENNReal.ofReal (C ^ q) * ν S) / ENNReal.ofReal t ^ q :=
        (ENNReal.le_div_iff_mul_le (Or.inl htq0) (Or.inl htqt)).2 (by rw [mul_comm]; exact hcheb)
      refine h1.trans (le_of_eq ?_)
      rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv, hdiv_eq]
    have hlt1 : C / t < 1 := (div_lt_one ht).2 hCt
    have htend_real : Filter.Tendsto (fun k : ℕ => (C / t) ^ (k + 1) * (ν S).toReal)
        Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun k : ℕ => (C / t) ^ (k + 1)) Filter.atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hC ht.le) hlt1).comp
          (Filter.tendsto_add_atTop_nat 1)
      simpa only [zero_mul] using h0.mul_const (ν S).toReal
    have ha_fin : ν {x | ENNReal.ofReal t < H x} ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS) (hle_k 0)
    have hle_real : ∀ k : ℕ, (ν {x | ENNReal.ofReal t < H x}).toReal ≤
        (C / t) ^ (k + 1) * (ν S).toReal := by
      intro k
      have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS) (hle_k k)
      rwa [ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg (div_nonneg hC ht.le) _)] at h1
    have hto0 : (ν {x | ENNReal.ofReal t < H x}).toReal = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend_real hle_real)
        ENNReal.toReal_nonneg
    exact ((ENNReal.toReal_eq_zero_iff _).1 hto0).resolve_right ha_fin
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_)
    (measure_iUnion_null fun k : ℕ => hzero (C + 1 / ((k : ℝ) + 1))
      (lt_add_of_pos_right C (by positivity)))
  have hlt : ENNReal.ofReal C < H x := not_le.1 hx
  rw [mem_iUnion]
  rcases eq_or_ne (H x) ⊤ with htop | hfin
  · refine ⟨0, ?_⟩
    rw [mem_ofPred_eq, htop]
    exact ENNReal.ofReal_lt_top
  · have hCto : C < (H x).toReal := (ENNReal.ofReal_lt_iff_lt_toReal hC hfin).1 hlt
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hCto)
    refine ⟨k, ?_⟩
    rw [mem_ofPred_eq, ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hfin]
    linarith

/-! ## Forward direction of the estimates after adjoining an independent side -/

/-- **Adjoining an independent dyadic factor, forward direction** (the estimates after adjoining an independent side),
for fixed block dimensions `d : Fin (n + 1) → ℕ` (`m = n + 1 ≥ 2`) and all `β ≥ 0` (including
`β = 0`). If `‖M_{E'}‖_{Lᵖ → Lᵖ} ≤ B (p')^β` for `1 < p ≤ 2` (Lebesgue measure), then for
every `dμ = ϱ dx` satisfying the uniform rectangular weight condition on complementary slices in the last coordinate,
`M_{E' × 𝒟^m, μ}` satisfies the `L log^β L` weak-type endpoint estimate with a constant
depending only on `n, d, s, A, B, β`. -/
public theorem independentFactor_endpoint_of_dims {n : ℕ} (hn : 1 ≤ n)
    (d : Fin (n + 1) → ℕ) (hd : ∀ i, 0 < d i)
    (s A B β : ℝ) (hs : 1 < s) (hβ : 0 ≤ β) :
    ∃ C : ℝ,
      ∀ (D : ∀ i, CubeGrid (d i))
        (E' : Set (Rectangle (fun i : Fin n => d i.castSucc))),
        E' ⊆ gridRectangles (fun i : Fin n => D i.castSucc) →
        FixedFamily.StrongEstimate volume rectangle E' β B →
        ∀ (w : Point d → ℝ),
          Weighted.IsWeight w →
          Slicing.SliceCoordinateWeight (Fin.last n) s A w →
          FixedFamily.EndpointEstimate (Weighted.weightedMeasure w) rectangle
            (productFamily E' (allGridCubes (D (Fin.last n)))) β C := by
  obtain ⟨C_sel, hC_sel⟩ := Slicing.exists_strongMaximalBound_of_weightedFullGridMaximal
    Maximal.weightedFullGridMaximal (fun i : Fin n => d i.castSucc) (fun i => hd i.castSucc)
    s A hs
  set K_sel : ℝ := 2 ^ s * max C_sel 0 with hK_sel_def
  have hK_sel0 : 0 ≤ K_sel := mul_nonneg (Real.rpow_nonneg zero_le_two _) (le_max_right _ _)
  obtain ⟨C_mom, hC_mom_pos, hC_mom⟩ :=
    lintegral_overlap_rpow_le_of_sliced hn d hd s A B β hs hβ
  -- Helper for comparison of the shadows of the original and selected families: `μ(sh F) ≤ K_sel μ(sh G)`.
  have hsel_shadow : ∀ (D : ∀ i, CubeGrid (d i)) (w : Point d → ℝ),
      Weighted.IsWeight w → Slicing.SliceCoordinateWeight (Fin.last n) s A w →
      ∀ (F G : Set (Rectangle d)), F.Finite → G.Finite →
      (∀ t, shadow (sliceFamily F t) ⊆
        {x' | (2 : ℝ≥0∞)⁻¹ ≤ maximal (gridRectangles fun i : Fin n => D i.castSucc)
          ((shadow (sliceFamily G t)).indicator fun _ => (1 : ℝ)) x'}) →
      Weighted.weightedMeasure w (shadow F) ≤
        ENNReal.ofReal K_sel * Weighted.weightedMeasure w (shadow G) := by
    intro D w hw hslice F G hF hG hhalo
    have hwm := hw.2.aestronglyMeasurable
    rw [Weighted.weightedMeasure,
      Endpoint.measure_withDensity_slice hwm (Weighted.measurableSet_shadow hF.countable),
      Endpoint.measure_withDensity_slice hwm (Weighted.measurableSet_shadow hG.countable),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [Slicing.sliceApBound_of_sliceCoordinateWeight_last hslice,
      Endpoint.ae_locallyIntegrable_slice hw.2] with t hAp hloc
    rw [Endpoint.shadow_slice, Endpoint.shadow_slice]
    have hst := hC_sel (fun x' => w (appendLastPoint x' t)) (fun _ => hw.1 _) hloc hAp
    have hmeas := Endpoint.measure_le_of_halo (by linarith) hst (fun i => D i.castSucc)
      (Weighted.measurableSet_shadow (Endpoint.sliceFamily_finite hF t).countable)
      (Weighted.measurableSet_shadow (Endpoint.sliceFamily_finite hG t).countable) (hhalo t)
    refine hmeas.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    exact mul_le_mul_of_nonneg_left (le_max_left C_sel 0) (Real.rpow_nonneg zero_le_two _)
  -- Split into `β = 0` (uniform overlap bound via `q → ∞`) and `β > 0` (the moments and exponential integrability + the logarithmic Young function).
  rcases hβ.eq_or_lt with rfl | hβpos
  · refine ⟨K_sel * C_mom, ?_⟩
    intro D E' hE' hstrong w hw hslice f hf lam hlam
    set μ := Weighted.weightedMeasure w with hμ_def
    set P := productFamily E' (allGridCubes (D (Fin.last n))) with hP_def
    have hPD : P ⊆ gridRectangles D := by
      intro R hR i
      induction i using Fin.lastCases with
      | last => exact hR.2
      | cast i => exact hE' hR.1 i
    have hP_count : P.Countable := (Endpoint.gridRectangles_countable D).mono hPD
    set g : Point d → ℝ := fun x => |f x| / lam with hg_def
    have hg0 : ∀ x, 0 ≤ g x := fun x => div_nonneg (abs_nonneg _) hlam.le
    have hgm : AEMeasurable g μ :=
      (continuous_abs.measurable.comp_aemeasurable hf.aestronglyMeasurable.aemeasurable).div_const
        lam
    refine Endpoint.measure_levelSet_le_of_finite μ rectangle hP_count f lam _ ?_
    intro F hF hFsub
    rw [← Endpoint.shadow_eq_biUnion]
    have hFP : F ⊆ P := fun R hR => (hFsub hR).1
    have htest : ∀ R ∈ F, μ (rectangle R) ≤ ∫⁻ y in rectangle R, ENNReal.ofReal (g y) ∂μ := by
      intro R hR
      have h1 := Endpoint.one_lt_div_of_lt_div hlam (hFsub hR).2
      rw [← Endpoint.lintegral_ofReal_abs_div μ _ f hlam] at h1
      obtain ⟨-, h3⟩ := Endpoint.ne_top_and_le_of_one_lt_div h1
      refine h3.trans_eq (lintegral_congr fun y => ?_)
      rw [hg_def, abs_div, abs_of_pos hlam]
    obtain ⟨G, hGF, hGinc, -, hGsp, hGhalo, -⟩ :=
      Maximal.selection n hn d hd D F (hFP.trans hPD) hF
    have hGfin : G.Finite := hF.subset hGF
    have hGsel : μ (shadow F) ≤ ENNReal.ofReal K_sel * μ (shadow G) :=
      hsel_shadow D w hw hslice F G hF hGfin fun t => by
        simpa only [one_div] using hGhalo t
    have hGsh_fin : μ (shadow G) ≠ ⊤ := by
      obtain ⟨s, rfl⟩ := hGfin.exists_finset_coe
      exact ne_top_of_le_ne_top
        (ENNReal.sum_ne_top.2 fun R _ => Weighted.weightedMeasure_rectangle_ne_top hw.2 R)
        (Endpoint.measure_shadow_finset_le μ s)
    have hmomG : ∀ q : ℝ, 1 ≤ q → ∫⁻ x, overlap G x ^ q ∂μ ≤
        ENNReal.ofReal (C_mom ^ q) * μ (shadow G) := by
      intro q hq
      have h := hC_mom D E' hE' hstrong w hw hslice G (hGF.trans hFP) hGfin hGinc hGsp q hq
      simpa only [Real.rpow_zero, mul_one] using h
    have hov_ae : ∀ᵐ x ∂μ, overlap G x ≤ ENNReal.ofReal C_mom :=
      ae_le_of_lintegral_rpow_le_const hGsh_fin (Weighted.measurable_overlap hGfin.countable)
        hC_mom_pos.le hmomG
    have hpair : μ (shadow G) ≤ ∫⁻ x in shadow G, ENNReal.ofReal (g x) * overlap G x ∂μ :=
      Endpoint.measure_shadow_le_setLIntegral_mul_overlap μ hGfin hgm fun R hR => htest R (hGF hR)
    have hG_bound : μ (shadow G) ≤
        ENNReal.ofReal C_mom *
          ∫⁻ x, ENNReal.ofReal (FixedFamily.logPowerOrlicz 0 (|f x| / lam)) ∂μ := by
      have hlog0 : ∀ x, FixedFamily.logPowerOrlicz 0 (|f x| / lam) = g x := fun x => by
        simp [FixedFamily.logPowerOrlicz, g]
      simp_rw [hlog0]
      calc μ (shadow G) ≤ ∫⁻ x in shadow G, ENNReal.ofReal (g x) * overlap G x ∂μ := hpair
        _ ≤ ∫⁻ x in shadow G, ENNReal.ofReal (g x) * ENNReal.ofReal C_mom ∂μ :=
            lintegral_mono_ae (ae_restrict_of_ae (hov_ae.mono fun x hx => mul_le_mul' le_rfl hx))
        _ = ENNReal.ofReal C_mom * ∫⁻ x in shadow G, ENNReal.ofReal (g x) ∂μ := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact lintegral_congr fun x => mul_comm _ _
        _ ≤ ENNReal.ofReal C_mom * ∫⁻ x, ENNReal.ofReal (g x) ∂μ :=
            mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)
    calc μ (shadow F) ≤ ENNReal.ofReal K_sel * μ (shadow G) := hGsel
      _ ≤ ENNReal.ofReal K_sel * (ENNReal.ofReal C_mom *
            ∫⁻ x, ENNReal.ofReal (FixedFamily.logPowerOrlicz 0 (|f x| / lam)) ∂μ) :=
          mul_le_mul' le_rfl hG_bound
      _ = ENNReal.ofReal (K_sel * C_mom) *
            ∫⁻ x, ENNReal.ofReal (FixedFamily.logPowerOrlicz 0 (|f x| / lam)) ∂μ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hK_sel0]
  · -- Case `β > 0`: the moments and exponential integrability and the logarithmic Young function with absorption.
    set c_exp : ℝ := 1 / 2 * (Real.exp 1 * C_mom) ^ (-1 / β) with hc_exp_def
    have hc_exp : 0 < c_exp := by
      have : 0 < Real.exp 1 * C_mom := mul_pos (Real.exp_pos 1) hC_mom_pos
      positivity
    set C_exp : ℝ := Real.exp 1 + 1 with hC_exp_def
    have hC_exp : 0 < C_exp := by positivity
    obtain ⟨Cε, hCε0, hY⟩ := FixedFamily.young_log_exp β c_exp (1 / (2 * C_exp))
      hβpos hc_exp (by positivity)
    refine ⟨K_sel * (2 * Cε), ?_⟩
    intro D E' hE' hstrong w hw hslice f hf lam hlam
    set μ := Weighted.weightedMeasure w with hμ_def
    set P := productFamily E' (allGridCubes (D (Fin.last n))) with hP_def
    have hPD : P ⊆ gridRectangles D := by
      intro R hR i
      induction i using Fin.lastCases with
      | last => exact hR.2
      | cast i => exact hE' hR.1 i
    have hP_count : P.Countable := (Endpoint.gridRectangles_countable D).mono hPD
    set g : Point d → ℝ := fun x => |f x| / lam with hg_def
    have hg0 : ∀ x, 0 ≤ g x := fun x => div_nonneg (abs_nonneg _) hlam.le
    have hgm : AEMeasurable g μ :=
      (continuous_abs.measurable.comp_aemeasurable hf.aestronglyMeasurable.aemeasurable).div_const
        lam
    refine Endpoint.measure_levelSet_le_of_finite μ rectangle hP_count f lam _ ?_
    intro F hF hFsub
    rw [← Endpoint.shadow_eq_biUnion]
    have hFP : F ⊆ P := fun R hR => (hFsub hR).1
    have htest : ∀ R ∈ F, μ (rectangle R) ≤ ∫⁻ y in rectangle R, ENNReal.ofReal (g y) ∂μ := by
      intro R hR
      have h1 := Endpoint.one_lt_div_of_lt_div hlam (hFsub hR).2
      rw [← Endpoint.lintegral_ofReal_abs_div μ _ f hlam] at h1
      obtain ⟨-, h3⟩ := Endpoint.ne_top_and_le_of_one_lt_div h1
      refine h3.trans_eq (lintegral_congr fun y => ?_)
      rw [hg_def, abs_div, abs_of_pos hlam]
    obtain ⟨G, hGF, hGinc, -, hGsp, hGhalo, -⟩ :=
      Maximal.selection n hn d hd D F (hFP.trans hPD) hF
    have hGfin : G.Finite := hF.subset hGF
    have hGsel : μ (shadow F) ≤ ENNReal.ofReal K_sel * μ (shadow G) :=
      hsel_shadow D w hw hslice F G hF hGfin fun t => by
        simpa only [one_div] using hGhalo t
    have hGsh_fin : μ (shadow G) ≠ ⊤ := by
      obtain ⟨s, rfl⟩ := hGfin.exists_finset_coe
      exact ne_top_of_le_ne_top
        (ENNReal.sum_ne_top.2 fun R _ => Weighted.weightedMeasure_rectangle_ne_top hw.2 R)
        (Endpoint.measure_shadow_finset_le μ s)
    have huniv : (μ.restrict (shadow G)) univ = μ (shadow G) := Measure.restrict_apply_univ _
    have : IsFiniteMeasure (μ.restrict (shadow G)) := ⟨by rw [huniv]; exact hGsh_fin.lt_top⟩
    have hexp : ∫⁻ x in shadow G, exp (ENNReal.ofReal c_exp * overlap G x ^ (1 / β)) ∂μ ≤
        ENNReal.ofReal C_exp * μ (shadow G) := by
      have h := FixedFamily.lintegral_exp_le_of_eLpNorm_le_sharp (ν := μ.restrict (shadow G))
        (Weighted.measurable_overlap hGfin.countable) hβpos hC_mom_pos fun q hq => by
          have hq0 : 0 < q := by linarith
          have hqne : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq0).ne'
          rw [huniv]
          refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqne ENNReal.ofReal_ne_top
              (Weighted.measurable_overlap hGfin.countable).aestronglyMeasurable,
            ENNReal.toReal_ofReal hq0.le]
          simp only [eNorm_eq_self]
          have hm := hC_mom D E' hE' hstrong w hw hslice G (hGF.trans hFP) hGfin hGinc hGsp q
            (by linarith)
          have hroot := ENNReal.rpow_le_rpow hm (by positivity : (0 : ℝ) ≤ 1 / q)
          rwa [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.ofReal_rpow_of_nonneg
              (Real.rpow_nonneg (mul_nonneg hC_mom_pos.le (Real.rpow_nonneg hq0.le β)) q)
              (by positivity),
            ← Real.rpow_mul (mul_nonneg hC_mom_pos.le (Real.rpow_nonneg hq0.le β)),
            mul_one_div_cancel hq0.ne', Real.rpow_one] at hroot
      rwa [huniv] at h
    have hpair : μ (shadow G) ≤ ∫⁻ x in shadow G, ENNReal.ofReal (g x) * overlap G x ∂μ :=
      Endpoint.measure_shadow_le_setLIntegral_mul_overlap μ hGfin hgm fun R hR => htest R (hGF hR)
    have hov_fin : ∀ x, overlap G x ≠ ⊤ := by
      obtain ⟨s, rfl⟩ := hGfin.exists_finset_coe
      exact fun x => Endpoint.overlap_finset_ne_top s x
    set ε : ℝ := 1 / (2 * C_exp) with hε_def
    have hpt : ∀ x, ENNReal.ofReal (g x) * overlap G x ≤
        ENNReal.ofReal Cε * ENNReal.ofReal (FixedFamily.logPowerOrlicz β (g x)) +
          ENNReal.ofReal ε * exp (ENNReal.ofReal c_exp * overlap G x ^ (1 / β)) := by
      intro x
      set u := g x
      set v := (overlap G x).toReal
      have hu : 0 ≤ u := hg0 x
      have hv : 0 ≤ v := ENNReal.toReal_nonneg
      have hhv : overlap G x = ENNReal.ofReal v := (ENNReal.ofReal_toReal (hov_fin x)).symm
      have hexpv : exp (ENNReal.ofReal c_exp * overlap G x ^ (1 / β)) =
          ENNReal.ofReal (Real.exp (c_exp * v ^ (1 / β))) := by
        rw [hhv, ENNReal.ofReal_rpow_of_nonneg hv (by positivity), ← ENNReal.ofReal_mul hc_exp.le]
        exact FixedFamily.exp_ofReal (by positivity)
      rw [hexpv, hhv, ← ENNReal.ofReal_mul hu, ← ENNReal.ofReal_mul hCε0,
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (mul_nonneg hCε0 (FixedFamily.logPowerOrlicz_nonneg hu)) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hY u v hu hv)
    have hΦm : AEMeasurable (fun x => ENNReal.ofReal (FixedFamily.logPowerOrlicz β (g x))) μ :=
      ((FixedFamily.measurable_logPowerOrlicz β).comp_aemeasurable hgm).ennreal_ofReal
    have hεC : ENNReal.ofReal ε * (ENNReal.ofReal C_exp * μ (shadow G)) = μ (shadow G) / 2 := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hε_def,
        show 1 / (2 * C_exp) * C_exp = 2⁻¹ by field_simp, ENNReal.ofReal_inv_of_pos two_pos,
        ENNReal.ofReal_ofNat, div_eq_mul_inv, mul_comm]
    have hstep : μ (shadow G) ≤
        ENNReal.ofReal Cε *
            ∫⁻ x, ENNReal.ofReal (FixedFamily.logPowerOrlicz β (|f x| / lam)) ∂μ +
          μ (shadow G) / 2 := by
      calc μ (shadow G)
          ≤ ∫⁻ x in shadow G, ENNReal.ofReal (g x) * overlap G x ∂μ := hpair
        _ ≤ ∫⁻ x in shadow G, (ENNReal.ofReal Cε *
              ENNReal.ofReal (FixedFamily.logPowerOrlicz β (g x)) +
              ENNReal.ofReal ε * exp (ENNReal.ofReal c_exp * overlap G x ^ (1 / β))) ∂μ :=
            lintegral_mono hpt
        _ = ENNReal.ofReal Cε *
              ∫⁻ x in shadow G, ENNReal.ofReal (FixedFamily.logPowerOrlicz β (g x)) ∂μ +
            ENNReal.ofReal ε *
              ∫⁻ x in shadow G, exp (ENNReal.ofReal c_exp * overlap G x ^ (1 / β)) ∂μ := by
            rw [lintegral_add_left' (hΦm.restrict.const_mul _),
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ENNReal.ofReal Cε *
              ∫⁻ x, ENNReal.ofReal (FixedFamily.logPowerOrlicz β (g x)) ∂μ +
            ENNReal.ofReal ε * (ENNReal.ofReal C_exp * μ (shadow G)) :=
            add_le_add (mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _))
              (mul_le_mul' le_rfl hexp)
        _ = _ := by rw [hεC]
    have hG_half : μ (shadow G) / 2 ≤
        ENNReal.ofReal Cε *
          ∫⁻ x, ENNReal.ofReal (FixedFamily.logPowerOrlicz β (|f x| / lam)) ∂μ := by
      have hne : μ (shadow G) / 2 ≠ ⊤ := ENNReal.div_ne_top hGsh_fin two_ne_zero
      refine (ENNReal.add_le_add_iff_right hne).mp ?_
      rwa [ENNReal.add_halves]
    have hG_bound : μ (shadow G) ≤
        ENNReal.ofReal (2 * Cε) *
          ∫⁻ x, ENNReal.ofReal (FixedFamily.logPowerOrlicz β (|f x| / lam)) ∂μ := by
      calc μ (shadow G) = 2 * (μ (shadow G) / 2) :=
            (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
        _ ≤ 2 * (ENNReal.ofReal Cε *
              ∫⁻ x, ENNReal.ofReal (FixedFamily.logPowerOrlicz β (|f x| / lam)) ∂μ) :=
            mul_le_mul' le_rfl hG_half
        _ = ENNReal.ofReal (2 * Cε) *
              ∫⁻ x, ENNReal.ofReal (FixedFamily.logPowerOrlicz β (|f x| / lam)) ∂μ := by
            rw [← mul_assoc, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    calc μ (shadow F) ≤ ENNReal.ofReal K_sel * μ (shadow G) := hGsel
      _ ≤ ENNReal.ofReal K_sel * (ENNReal.ofReal (2 * Cε) *
            ∫⁻ x, ENNReal.ofReal (FixedFamily.logPowerOrlicz β (|f x| / lam)) ∂μ) :=
          mul_le_mul' le_rfl hG_bound
      _ = ENNReal.ofReal (K_sel * (2 * Cε)) *
            ∫⁻ x, ENNReal.ofReal (FixedFamily.logPowerOrlicz β (|f x| / lam)) ∂μ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hK_sel0]

/-- **Adjoining an independent dyadic factor, forward direction** (the estimates after adjoining an independent side),
uniform over all block dimension tuples `d` of a given total dimension `totalDim`, for all
`m = n + 1 ≥ 2` and `β ≥ 0` (including `β = 0`). -/
public theorem independentFactor_endpoint {n : ℕ} (hn : 1 ≤ n) (totalDim : ℕ)
    (s A B β : ℝ) (hs : 1 < s) (hβ : 0 ≤ β) :
    ∃ C : ℝ,
      ∀ (d : Fin (n + 1) → ℕ), (∀ i, 0 < d i) → ∑ i, d i = totalDim →
        ∀ (D : ∀ i, CubeGrid (d i))
          (E' : Set (Rectangle (fun i : Fin n => d i.castSucc))),
          E' ⊆ gridRectangles (fun i : Fin n => D i.castSucc) →
          FixedFamily.StrongEstimate volume rectangle E' β B →
          ∀ (w : Point d → ℝ),
            Weighted.IsWeight w →
            Slicing.SliceCoordinateWeight (Fin.last n) s A w →
            FixedFamily.EndpointEstimate (Weighted.weightedMeasure w) rectangle
              (productFamily E' (allGridCubes (D (Fin.last n)))) β C := by
  exact Slicing.exists_uniform_of_dims totalDim _
    (fun d C C' hCC' h D E' hE' hst w hw hsl f hf lam hlam =>
      (h D E' hE' hst w hw hsl f hf lam hlam).trans
        (mul_le_mul' (ENNReal.ofReal_le_ofReal hCC') le_rfl))
    (fun d hd => independentFactor_endpoint_of_dims hn d hd s A B β hs hβ)

end Zygmund.DyadicFamilies.HalfOpen.Factors.TensorUpper
