module

public import Zygmund.Weights.StrongMaximal
public import Zygmund.Weights.SliceSelection
public import Mathlib.MeasureTheory.Covering.DensityTheorem

/-!
# The strong maximal function, one coordinate block at a time

For `R = R' × I` in a product grid, Fubini gives
`⟨|f|⟩_R = ⟨s ↦ ⟨|f(·,s)|⟩_{R'}⟩_I`. Taking the supremum over the
rectangles gives
`M_𝒟 f(y,t) ≤ M_{D_{n+1}}[s ↦ M_{𝒟'}(f(·,s))(y)](t)`, where
`D_{n+1}` is the last grid and `𝒟'` is the product of the preceding
grids. For strong maximal operators with respect to measures, see
R. Fefferman, *Strong differentiation with respect to measures* (1981).

The rectangular characteristic bound passes to complementary slices
by Lebesgue differentiation. Iterating the one-block weighted estimate
on the slices gives the strong bound with constant `K^m`, where
`K = A^{s'} C_{s'} C_s` and `C_q = 2^q q/(q-1)`. The final
`L^s(w dx)` estimate uses a measurable positive representative of `w`.
-/

open MeasureTheory
open scoped ENNReal

public section

namespace Zygmund.Weighted

open Zygmund.RectangleGeometry

variable {n : ℕ} {d : Fin (n + 1) → ℕ}

/-- **Fubini over the last block for rectangle integrals.** For measurable `F ≥ 0`,
`∫_R F = ∫_{R^{n+1}} ∫_{R'} F(x, s) dx ds`. -/
theorem setLIntegral_rectangle_eq_lintegral_lintegral (R : Rectangle d)
    {F : Point d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z in rectangle R, F z =
      ∫⁻ s in (R (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)),
        ∫⁻ x in rectangle (initialProjection R), F (appendLastPoint x s) := by
  rw [← measurePreserving_appendLastEquiv.setLIntegral_comp_preimage_emb
      appendLastEquiv.measurableEmbedding F (rectangle R),
    appendLastEquiv_preimage_rectangle, ← Measure.prod_restrict,
    lintegral_prod_symm (fun z => F (appendLastEquiv z))
      (hF.comp appendLastEquiv.measurable).aemeasurable]
  simp only [appendLastEquiv_apply]

/-- **Domination by the last-block maximal function.**
`M_𝒟 f(y, t) ≤ M_{D_{n+1}}[s ↦ M_{𝒟'}(f(·, s))(y)](t)`. For `R = R' × I ∋ (y, t)`, each slice
average satisfies `⟨|f(·, s)|⟩_{R'} ≤ M_{𝒟'}(f(·, s))(y)`, and `⟨|f|⟩_R` is the average over
`I ∋ t` of the slice averages. -/
theorem maximal_appendLastPoint_le (D : ∀ i, CubeGrid (d i)) {f : Point d → ℝ}
    (hf : Measurable f) (y : Point (fun i : Fin n => d i.castSucc))
    (t : Fin (d (Fin.last n)) → ℝ) :
    maximal (gridRectangles D) f (appendLastPoint y t) ≤
      cubeMaximal volume (D (Fin.last n)) (fun s =>
        maximal (gridRectangles fun i : Fin n => D i.castSucc)
          (fun x => f (appendLastPoint x s)) y) t := by
  refine iSup₂_le fun R hR => iSup_le fun hyt => ?_
  rw [appendLastPoint_mem_rectangle_iff] at hyt
  obtain ⟨hy, ht⟩ := hyt
  obtain ⟨k, hk⟩ := hR (Fin.last n)
  have hR' : initialProjection R ∈ gridRectangles fun i : Fin n => D i.castSucc :=
    fun i => hR i.castSucc
  have hF : Measurable fun z => ENNReal.ofReal |f z| :=
    (continuous_abs.measurable.comp hf).ennreal_ofReal
  have h0 := volume_rectangle_ne_zero (initialProjection R)
  have ht0 := volume_rectangle_ne_top (initialProjection R)
  -- each slice integral is at most the slice maximal function at `y` times `|R'|`
  have hslice : ∀ s, ∫⁻ x in rectangle (initialProjection R),
      ENNReal.ofReal |f (appendLastPoint x s)| ≤
        maximal (gridRectangles fun i : Fin n => D i.castSucc)
          (fun x => f (appendLastPoint x s)) y * volume (rectangle (initialProjection R)) :=
    fun s => (ENNReal.div_le_iff h0 ht0).1
      (average_le_maximal hR' hy (fun x => f (appendLastPoint x s)))
  refine le_trans ?_ (cubeAverage_le_cubeMaximal hk ht _)
  rw [setLIntegral_rectangle_eq_lintegral_lintegral R hF, volume_rectangle_eq_mul]
  unfold cubeAverage
  calc (∫⁻ s in (R (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)),
          ∫⁻ x in rectangle (initialProjection R), ENNReal.ofReal |f (appendLastPoint x s)|) /
        (volume (rectangle (initialProjection R)) *
          volume (R (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)))
      ≤ (∫⁻ s in (R (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)),
          maximal (gridRectangles fun i : Fin n => D i.castSucc)
            (fun x => f (appendLastPoint x s)) y * volume (rectangle (initialProjection R))) /
        (volume (rectangle (initialProjection R)) *
          volume (R (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ))) :=
        ENNReal.div_le_div_right (lintegral_mono hslice) _
    _ = _ := by
        rw [lintegral_mul_const' _ _ ht0, mul_comm _ (volume (rectangle (initialProjection R))),
          ENNReal.mul_div_mul_left _ _ h0 ht0]

/-! ## The weighted estimate, one block at a time -/

/-- The weighted strong maximal inequality `∫ (M_𝒟 g)^s W ≤ C ∫ |g|^s W` for all measurable
`g`, for the grid rectangles `𝒟` of the grids `D` and a weight `W` with values in `[0, ∞]`. -/
@[expose] def GridMaximalBound {m : ℕ} {e : Fin m → ℕ} (D : ∀ i, CubeGrid (e i)) (s : ℝ) (C : ℝ≥0∞)
    (W : Point e → ℝ≥0∞) : Prop :=
  ∀ g : Point e → ℝ, Measurable g →
    ∫⁻ x, W x * maximal (gridRectangles D) g x ^ s ≤ C * ∫⁻ x, W x * ENNReal.ofReal |g x| ^ s

/-- Fubini over the last block on the whole space: `∫ F = ∫_x ∫_t F(x, t) dt dx`. -/
theorem lintegral_eq_lintegral_lintegral_appendLastPoint {F : Point d → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ z, F z = ∫⁻ x, ∫⁻ t, F (appendLastPoint x t) := by
  rw [← measurePreserving_appendLastEquiv.lintegral_comp_emb
      appendLastEquiv.measurableEmbedding F,
    lintegral_prod (fun z => F (appendLastEquiv z))
      (hF.comp appendLastEquiv.measurable).aemeasurable]
  simp only [appendLastEquiv_apply]

/-- Fubini over the last block on the whole space: `∫ F = ∫_t ∫_x F(x, t) dx dt`. -/
theorem lintegral_eq_lintegral_lintegral_appendLastPoint' {F : Point d → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ z, F z = ∫⁻ t, ∫⁻ x, F (appendLastPoint x t) := by
  rw [← measurePreserving_appendLastEquiv.lintegral_comp_emb
      appendLastEquiv.measurableEmbedding F,
    lintegral_prod_symm (fun z => F (appendLastEquiv z))
      (hF.comp appendLastEquiv.measurable).aemeasurable]
  simp only [appendLastEquiv_apply]

/-- The slice maximal function `(x, t) ↦ M_{𝒟'}(f(·, t))(x)` is jointly measurable: it is a
countable supremum of products of a rectangle indicator in `x` and a measurable slice average
in `t`. -/
theorem measurable_maximal_appendLastPoint (D : ∀ i : Fin n, CubeGrid (d i.castSucc))
    {f : Point d → ℝ} (hf : Measurable f) :
    Measurable fun q : Point (fun i : Fin n => d i.castSucc) × (Fin (d (Fin.last n)) → ℝ) =>
      maximal (gridRectangles D) (fun x => f (appendLastPoint x q.2)) q.1 := by
  unfold maximal
  refine Measurable.biSup _ (gridRectangles_countable D) fun R _ => ?_
  have havg : Measurable fun q : Point (fun i : Fin n => d i.castSucc) ×
      (Fin (d (Fin.last n)) → ℝ) =>
      (∫⁻ y in rectangle R, ENNReal.ofReal |f (appendLastPoint y q.2)|) /
        volume (rectangle R) := by
    have hjoint : Measurable fun p : Point (fun i : Fin n => d i.castSucc) ×
        (Fin (d (Fin.last n)) → ℝ) => ENNReal.ofReal |f (appendLastPoint p.1 p.2)| :=
      (continuous_abs.measurable.comp (hf.comp measurable_appendLastPoint)).ennreal_ofReal
    exact (hjoint.lintegral_prod_left'.comp measurable_snd).div_const _
  have hind : (fun q : Point (fun i : Fin n => d i.castSucc) × (Fin (d (Fin.last n)) → ℝ) =>
      ⨆ (_ : q.1 ∈ rectangle R),
        (∫⁻ y in rectangle R, ENNReal.ofReal |f (appendLastPoint y q.2)|) /
          volume (rectangle R)) =
      {q | q.1 ∈ rectangle R}.indicator fun q =>
        (∫⁻ y in rectangle R, ENNReal.ofReal |f (appendLastPoint y q.2)|) /
          volume (rectangle R) := by
    funext q
    by_cases hq : q.1 ∈ rectangle R <;> simp [hq]
  rw [hind]
  exact havg.indicator (measurable_fst (measurableSet_rectangle R))

/-- The one-parameter weighted bound in the last block, for a fixed `x`:
`∫ W(x, t) (M_{D_{n+1}}[t' ↦ M_{𝒟'}(f(·, t'))(x)](t))^s dt
  ≤ A^{s'} C_{s'} C_s ∫ W(x, t) (M_{𝒟'}(f(·, t))(x))^s dt`
when `[W(x, ·)]_{A_s, D_{n+1}} ≤ A < ∞`. -/
theorem lintegral_cubeMaximal_slice_le (D : ∀ i, CubeGrid (d i)) {W : Point d → ℝ≥0∞}
    (hW : Measurable W) (hW0 : ∀ z, W z ≠ 0) (hWt : ∀ z, W z ≠ ⊤) {s : ℝ} (hs : 1 < s)
    {A : ℝ≥0∞} (hAt : A ≠ ⊤) {f : Point d → ℝ} (hf : Measurable f)
    (x : Point (fun i : Fin n => d i.castSucc))
    (hx : cubeCharacteristic (D (Fin.last n)) s (fun t => W (appendLastPoint x t)) ≤ A) :
    ∫⁻ t, W (appendLastPoint x t) * cubeMaximal volume (D (Fin.last n)) (fun t' =>
        maximal (gridRectangles fun i : Fin n => D i.castSucc)
          (fun y => f (appendLastPoint y t')) x) t ^ s ≤
      A ^ (s / (s - 1)) *
        ENNReal.ofReal (2 ^ (s / (s - 1)) * (s / (s - 1)) / (s / (s - 1) - 1)) *
        ENNReal.ofReal (2 ^ s * s / (s - 1)) * ∫⁻ t, W (appendLastPoint x t) *
          maximal (gridRectangles fun i : Fin n => D i.castSucc)
            (fun y => f (appendLastPoint y t)) x ^ s := by
  have hpair : Measurable fun t : Fin (d (Fin.last n)) → ℝ =>
      ((x, t) : Point (fun i : Fin n => d i.castSucc) × (Fin (d (Fin.last n)) → ℝ)) :=
    measurable_const.prodMk measurable_id
  have hV' := hW.comp (measurable_appendLastPoint.comp hpair)
  have hV : Measurable fun t => W (appendLastPoint x t) := hV'
  have hHx' := (measurable_maximal_appendLastPoint (fun i : Fin n => D i.castSucc) hf).comp hpair
  have hHx : Measurable fun t => maximal (gridRectangles fun i : Fin n => D i.castSucc)
      (fun y => f (appendLastPoint y t)) x := hHx'
  have h := lintegral_cubeMaximal_rpow_le_of_cubeCharacteristic (D (Fin.last n)) hV
    (fun t => hW0 (appendLastPoint x t)) (fun t => hWt (appendLastPoint x t)) hs hx hAt hHx
  have e1 := lintegral_withDensity_eq_lintegral_mul volume hV
    ((measurable_cubeMaximal volume (D (Fin.last n)) (fun t' =>
      maximal (gridRectangles fun i : Fin n => D i.castSucc)
        (fun y => f (appendLastPoint y t')) x)).pow_const s)
  have e2 := lintegral_withDensity_eq_lintegral_mul volume hV (hHx.pow_const s)
  calc ∫⁻ t, W (appendLastPoint x t) * cubeMaximal volume (D (Fin.last n)) (fun t' =>
          maximal (gridRectangles fun i : Fin n => D i.castSucc)
            (fun y => f (appendLastPoint y t')) x) t ^ s
      = ∫⁻ t, cubeMaximal volume (D (Fin.last n)) (fun t' =>
          maximal (gridRectangles fun i : Fin n => D i.castSucc)
            (fun y => f (appendLastPoint y t')) x) t ^ s
          ∂(volume.withDensity fun t => W (appendLastPoint x t)) := e1.symm
    _ ≤ _ := h
    _ = _ := congrArg (fun c => A ^ (s / (s - 1)) *
        ENNReal.ofReal (2 ^ (s / (s - 1)) * (s / (s - 1)) / (s / (s - 1) - 1)) *
        ENNReal.ofReal (2 ^ s * s / (s - 1)) * c) e2

/-- **Induction step for the weighted strong maximal inequality.** Let `0 < W < ∞` be
measurable. Suppose that for almost every `x` the last-block slice `t ↦ W(x, t)` satisfies
`[W(x, ·)]_{A_s, D_{n+1}} ≤ A < ∞`, and that for almost every `t` the first-blocks slice
`W(·, t)` satisfies the strong maximal inequality over `𝒟'` with constant `C'`. Then `W`
satisfies it over `𝒟` with constant `A^{s'} C_{s'} C_s C'`, where `C_q = 2^q q/(q-1)`.
Proof: dominate `M_𝒟 f` by `M_{D_{n+1}}[t ↦ M_{𝒟'}(f(·, t))(x)]`
(`maximal_appendLastPoint_le`), apply the one-parameter weighted bound
(`lintegral_cubeMaximal_rpow_le_of_cubeCharacteristic`) in `t` for almost every `x`, exchange
the order of integration and apply the hypothesis on the slices `W(·, t)`. -/
theorem gridMaximalBound_of_slices (D : ∀ i, CubeGrid (d i)) {W : Point d → ℝ≥0∞}
    (hW : Measurable W) (hW0 : ∀ z, W z ≠ 0) (hWt : ∀ z, W z ≠ ⊤) {s : ℝ} (hs : 1 < s)
    {A C' : ℝ≥0∞} (hAt : A ≠ ⊤)
    (hlast : ∀ᵐ x, cubeCharacteristic (D (Fin.last n)) s (fun t => W (appendLastPoint x t)) ≤ A)
    (hinit : ∀ᵐ t, GridMaximalBound (fun i : Fin n => D i.castSucc) s C'
      (fun x => W (appendLastPoint x t))) :
    GridMaximalBound D s
      (A ^ (s / (s - 1)) *
        ENNReal.ofReal (2 ^ (s / (s - 1)) * (s / (s - 1)) / (s / (s - 1) - 1)) *
        ENNReal.ofReal (2 ^ s * s / (s - 1)) * C') W := by
  intro f hf
  have hs0 : 0 ≤ s := by linarith
  have hM : Measurable (maximal (gridRectangles D) f) :=
    measurable_maximal (gridRectangles_countable D) f
  have hH := measurable_maximal_appendLastPoint (fun i : Fin n => D i.castSucc) hf
  have happ : ∀ x, Measurable fun t : Fin (d (Fin.last n)) → ℝ => appendLastPoint x t :=
    fun x => measurable_appendLastPoint.comp (measurable_const.prodMk measurable_id)
  have happ' : ∀ t, Measurable fun x : Point (fun i : Fin n => d i.castSucc) =>
      appendLastPoint x t :=
    fun t => measurable_appendLastPoint.comp (measurable_id.prodMk measurable_const)
  have hWj : Measurable fun q : Point (fun i : Fin n => d i.castSucc) ×
      (Fin (d (Fin.last n)) → ℝ) => W (appendLastPoint q.1 q.2) :=
    hW.comp measurable_appendLastPoint
  have hjoint : Measurable fun q : Point (fun i : Fin n => d i.castSucc) ×
      (Fin (d (Fin.last n)) → ℝ) => W (appendLastPoint q.1 q.2) *
        maximal (gridRectangles fun i : Fin n => D i.castSucc)
          (fun x => f (appendLastPoint x q.2)) q.1 ^ s :=
    hWj.mul (hH.pow_const s)
  have hfabs : Measurable fun z => W z * ENNReal.ofReal |f z| ^ s :=
    hW.mul (((continuous_abs.measurable.comp hf).ennreal_ofReal).pow_const s)
  calc ∫⁻ z, W z * maximal (gridRectangles D) f z ^ s
      = ∫⁻ x, ∫⁻ t, W (appendLastPoint x t) *
          maximal (gridRectangles D) f (appendLastPoint x t) ^ s :=
        lintegral_eq_lintegral_lintegral_appendLastPoint (hW.mul (hM.pow_const s))
    _ ≤ ∫⁻ x, ∫⁻ t, W (appendLastPoint x t) *
          cubeMaximal volume (D (Fin.last n)) (fun t' =>
            maximal (gridRectangles fun i : Fin n => D i.castSucc)
              (fun y => f (appendLastPoint y t')) x) t ^ s :=
        lintegral_mono fun x => lintegral_mono fun t => mul_le_mul' le_rfl
          (ENNReal.rpow_le_rpow (maximal_appendLastPoint_le D hf x t) hs0)
    _ ≤ ∫⁻ x, A ^ (s / (s - 1)) *
          ENNReal.ofReal (2 ^ (s / (s - 1)) * (s / (s - 1)) / (s / (s - 1) - 1)) *
          ENNReal.ofReal (2 ^ s * s / (s - 1)) * ∫⁻ t, W (appendLastPoint x t) *
            maximal (gridRectangles fun i : Fin n => D i.castSucc)
              (fun y => f (appendLastPoint y t)) x ^ s := by
        refine lintegral_mono_ae ?_
        filter_upwards [hlast] with x hx
        exact lintegral_cubeMaximal_slice_le D hW hW0 hWt hs hAt hf x hx
    _ = A ^ (s / (s - 1)) *
          ENNReal.ofReal (2 ^ (s / (s - 1)) * (s / (s - 1)) / (s / (s - 1) - 1)) *
          ENNReal.ofReal (2 ^ s * s / (s - 1)) * ∫⁻ t, ∫⁻ x, W (appendLastPoint x t) *
            maximal (gridRectangles fun i : Fin n => D i.castSucc)
              (fun y => f (appendLastPoint y t)) x ^ s := by
        have h1 : Measurable fun x => ∫⁻ t, W (appendLastPoint x t) *
            maximal (gridRectangles fun i : Fin n => D i.castSucc)
              (fun y => f (appendLastPoint y t)) x ^ s := hjoint.lintegral_prod_right'
        have h2 : AEMeasurable (Function.uncurry fun x t => W (appendLastPoint x t) *
            maximal (gridRectangles fun i : Fin n => D i.castSucc)
              (fun y => f (appendLastPoint y t)) x ^ s) (volume.prod volume) :=
          hjoint.aemeasurable
        rw [lintegral_const_mul _ h1, lintegral_lintegral_swap h2]
    _ ≤ A ^ (s / (s - 1)) *
          ENNReal.ofReal (2 ^ (s / (s - 1)) * (s / (s - 1)) / (s / (s - 1) - 1)) *
          ENNReal.ofReal (2 ^ s * s / (s - 1)) * ∫⁻ t, C' * ∫⁻ x, W (appendLastPoint x t) *
            ENNReal.ofReal |f (appendLastPoint x t)| ^ s := by
        refine mul_le_mul' le_rfl (lintegral_mono_ae ?_)
        filter_upwards [hinit] with t ht
        exact ht (fun x => f (appendLastPoint x t)) (hf.comp (happ' t))
    _ = A ^ (s / (s - 1)) *
          ENNReal.ofReal (2 ^ (s / (s - 1)) * (s / (s - 1)) / (s / (s - 1) - 1)) *
          ENNReal.ofReal (2 ^ s * s / (s - 1)) * C' * ∫⁻ z, W z * ENNReal.ofReal |f z| ^ s := by
        have hmeas : Measurable fun q : Point (fun i : Fin n => d i.castSucc) ×
            (Fin (d (Fin.last n)) → ℝ) => W (appendLastPoint q.1 q.2) *
              ENNReal.ofReal |f (appendLastPoint q.1 q.2)| ^ s :=
          hfabs.comp measurable_appendLastPoint
        have h3 : Measurable fun t => ∫⁻ x, W (appendLastPoint x t) *
            ENNReal.ofReal |f (appendLastPoint x t)| ^ s := hmeas.lintegral_prod_left'
        rw [lintegral_const_mul _ h3,
          ← lintegral_eq_lintegral_lintegral_appendLastPoint' hfabs]
        ring

/-! ## Induction over the number of blocks -/

/-- The characteristic of `W` over the grid rectangles `𝒟`:
`[W]_{A_s, 𝒟} = sup_{R ∈ 𝒟} ⟨W⟩_R ⟨W^{-1/(s-1)}⟩_R^{s-1}`, with Lebesgue averages. -/
@[expose] noncomputable def gridCharacteristic {m : ℕ} {e : Fin m → ℕ} (D : ∀ i, CubeGrid (e i)) (s : ℝ)
    (W : Point e → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ R ∈ gridRectangles D, measureAverage volume R W *
    measureAverage volume R (fun x => W x ^ (-(s - 1)⁻¹)) ^ (s - 1)

/-- The statement that the slices of a weight inherit the characteristic bound: if
`[W]_{A_s, 𝒟} ≤ A`, then `[W(x, ·)]_{A_s, D_{n+1}} ≤ A` for almost every `x` and
`[W(·, t)]_{A_s, 𝒟'} ≤ A` for almost every `t`. This follows from Lebesgue's differentiation
theorem along cubes shrinking to `x` (respectively to `t`); it is used below as an explicit
hypothesis. -/
@[expose] def SliceCharacteristicInheritance (s : ℝ) : Prop :=
  ∀ (n : ℕ) (d : Fin (n + 1) → ℕ) (D : ∀ i, CubeGrid (d i)) (W : Point d → ℝ≥0∞),
    Measurable W → (∀ z, W z ≠ 0) → (∀ z, W z ≠ ⊤) → ∀ A : ℝ≥0∞,
    gridCharacteristic D s W ≤ A →
      (∀ᵐ x, cubeCharacteristic (D (Fin.last n)) s (fun t => W (appendLastPoint x t)) ≤ A) ∧
      (∀ᵐ t, gridCharacteristic (fun i : Fin n => D i.castSucc) s
        (fun x => W (appendLastPoint x t)) ≤ A)

/-- With no coordinate blocks the space is a single point and `M_𝒟 g = |g|`; the inequality
holds with constant `1`. -/
theorem gridMaximalBound_zero {e : Fin 0 → ℕ} (D : ∀ i, CubeGrid (e i)) (s : ℝ) (hs : 0 ≤ s)
    (W : Point e → ℝ≥0∞) : GridMaximalBound D s 1 W := by
  intro g _
  have h0 : ∑ i : Fin 0, e i = 0 := Finset.sum_of_isEmpty _
  have : IsEmpty (Fin (∑ i : Fin 0, e i)) := by rw [h0]; infer_instance
  have hpt : ∀ x y : Point e, y = x := fun x y => funext fun k => (IsEmpty.false k).elim
  have hle : ∀ x, maximal (gridRectangles D) g x ≤ ENNReal.ofReal |g x| := by
    intro x
    refine iSup₂_le fun R _ => iSup_le fun _ => ENNReal.div_le_of_le_mul (le_of_eq ?_)
    calc ∫⁻ y in rectangle R, ENNReal.ofReal |g y|
        = ∫⁻ _ in rectangle R, ENNReal.ofReal |g x| :=
          lintegral_congr fun y => by rw [hpt x y]
      _ = ENNReal.ofReal |g x| * volume (rectangle R) := setLIntegral_const _ _
  rw [one_mul]
  exact lintegral_mono fun x => mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hle x) hs)

/-- **Weighted strong maximal inequality from inherited slice bounds.** Assume
`SliceCharacteristicInheritance s`. If `0 < W < ∞` is measurable and
`[W]_{A_s, 𝒟} ≤ A < ∞` for the grid rectangles of `m` grids, then
`∫ (M_𝒟 g)^s W ≤ K^m ∫ |g|^s W` with `K = A^{s'} C_{s'} C_s`, `s' = s/(s-1)` and
`C_q = 2^q q/(q-1)`. Induction on `m`, splitting off the last block
(`gridMaximalBound_of_slices`). -/
theorem gridMaximalBound_of_gridCharacteristic {s : ℝ} (hs : 1 < s)
    (hslice : SliceCharacteristicInheritance s) {A : ℝ≥0∞} (hAt : A ≠ ⊤) :
    ∀ (m : ℕ) (e : Fin m → ℕ) (D : ∀ i, CubeGrid (e i)) (W : Point e → ℝ≥0∞),
      Measurable W → (∀ z, W z ≠ 0) → (∀ z, W z ≠ ⊤) → gridCharacteristic D s W ≤ A →
      GridMaximalBound D s ((A ^ (s / (s - 1)) *
        ENNReal.ofReal (2 ^ (s / (s - 1)) * (s / (s - 1)) / (s / (s - 1) - 1)) *
        ENNReal.ofReal (2 ^ s * s / (s - 1))) ^ m) W := by
  intro m
  induction m with
  | zero =>
    intro e D W _ _ _ _
    rw [pow_zero]
    exact gridMaximalBound_zero D s (by linarith) W
  | succ n ih =>
    intro e D W hW hW0 hWt hA
    obtain ⟨hlast, hinit⟩ := hslice n e D W hW hW0 hWt A hA
    have hinit' : ∀ᵐ t, GridMaximalBound (fun i : Fin n => D i.castSucc) s
        ((A ^ (s / (s - 1)) *
          ENNReal.ofReal (2 ^ (s / (s - 1)) * (s / (s - 1)) / (s / (s - 1) - 1)) *
          ENNReal.ofReal (2 ^ s * s / (s - 1))) ^ n)
        (fun x => W (appendLastPoint x t)) := by
      filter_upwards [hinit] with t ht
      have hpair : Measurable fun x : Point (fun i : Fin n => e i.castSucc) =>
          ((x, t) : Point (fun i : Fin n => e i.castSucc) × (Fin (e (Fin.last n)) → ℝ)) :=
        measurable_id.prodMk measurable_const
      have hWt' := hW.comp (measurable_appendLastPoint.comp hpair)
      exact ih (fun i : Fin n => e i.castSucc) (fun i : Fin n => D i.castSucc) _ hWt'
        (fun x => hW0 _) (fun x => hWt _) ht
    rw [pow_succ']
    exact gridMaximalBound_of_slices D hW hW0 hWt hs hAt hlast hinit'

/-! ## Differentiation along dyadic cubes -/

/-- A cube of side `r > 0` is, up to a null set, the closed ball of radius `r/2` (in the
maximum norm) about its center. -/
theorem box_ae_eq_closedBall {k : ℕ} (Q : BoxIntegral.Box (Fin k)) {r : ℝ} (hr0 : 0 < r)
    (hr : ∀ i, Q.upper i - Q.lower i = r) :
    (Q : Set (Fin k → ℝ)) =ᵐ[volume] Metric.closedBall (fun i => Q.lower i + r / 2) (r / 2) := by
  rw [closedBall_pi _ (by positivity), BoxIntegral.Box.coe_eq_pi]
  have hset : (Set.univ.pi fun i => Metric.closedBall (Q.lower i + r / 2) (r / 2)) =
      Set.Icc Q.lower Q.upper := by
    ext x
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Real.closedBall_eq_Icc, Set.mem_Icc,
      Pi.le_def]
    constructor
    · intro h
      exact ⟨fun i => by have := hr i; have := (h i).1; linarith,
        fun i => by have := hr i; have := (h i).2; linarith⟩
    · rintro ⟨h1, h2⟩ i
      exact ⟨by have := hr i; have := h1 i; linarith, by have := hr i; have := h2 i; linarith⟩
  rw [hset, volume_pi]
  exact Measure.univ_pi_Ioc_ae_eq_Icc

/-- **Differentiation along dyadic cubes.** Let `u ≥ 0` be measurable with finite integral
over each cube of `D` of side `1`. For almost every `t`, the averages of `u` over cubes
`Q_j ∋ t` of `D` of side `2^{-j}` converge to `u(t)`. This is Lebesgue's differentiation
theorem for closed balls of the maximum norm (`IsUnifLocDoublingMeasure.ae_tendsto_average`),
applied to `u 1_{Q₀}` for each cube `Q₀` of side `1`: a cube agrees with a closed ball of the
maximum norm up to a null set. -/
theorem ae_tendsto_cubeAverage {k : ℕ} (D : CubeGrid k) {u : (Fin k → ℝ) → ℝ≥0∞}
    (hu : Measurable u) (hfin : ∀ Q ∈ D.cubes 0, ∫⁻ y in (Q : Set (Fin k → ℝ)), u y ≠ ⊤) :
    ∀ᵐ t, ∀ Q : ℕ → BoxIntegral.Box (Fin k), (∀ j : ℕ, Q j ∈ D.cubes (-(j : ℤ))) →
      (∀ j, t ∈ (Q j : Set (Fin k → ℝ))) →
      Filter.Tendsto (fun j => cubeAverage volume (Q j) u) Filter.atTop (nhds (u t)) := by
  have hδ : Filter.Tendsto (fun j : ℕ => (2 : ℝ) ^ (-(j : ℤ)) / 2) Filter.atTop
      (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.Eventually.of_forall fun j => ?_⟩
    · have h1 : Filter.Tendsto (fun j : ℕ => ((2 : ℝ) ^ j)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
      have h2 := h1.div_const 2
      rw [zero_div] at h2
      refine h2.congr fun j => ?_
      simp [zpow_neg, zpow_natCast]
    · show 0 < (2 : ℝ) ^ (-(j : ℤ)) / 2
      positivity
  have hloc : ∀ Q₀ : D.cubes 0, ∀ᵐ t, t ∈ (Q₀.1 : Set (Fin k → ℝ)) →
      ∀ Q : ℕ → BoxIntegral.Box (Fin k), (∀ j : ℕ, Q j ∈ D.cubes (-(j : ℤ))) →
      (∀ j, t ∈ (Q j : Set (Fin k → ℝ))) →
      Filter.Tendsto (fun j => cubeAverage volume (Q j) u) Filter.atTop (nhds (u t)) := by
    rintro ⟨Q₀, hQ₀⟩
    have hQm := measurableSet_box Q₀
    have hon : IntegrableOn (fun y => (u y).toReal) (Q₀ : Set (Fin k → ℝ)) :=
      integrable_toReal_of_lintegral_ne_top hu.aemeasurable (hfin Q₀ hQ₀)
    have hint : Integrable ((Q₀ : Set (Fin k → ℝ)).indicator fun y => (u y).toReal) :=
      (integrable_indicator_iff hQm).2 hon
    have hfinite : ∀ᵐ t ∂(volume.restrict (Q₀ : Set (Fin k → ℝ))), u t < ⊤ :=
      ae_lt_top' hu.aemeasurable (hfin Q₀ hQ₀)
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume hint.locallyIntegrable 1,
      (ae_restrict_iff' hQm).1 hfinite] with t ht htfin htQ₀ Q hQ htQ
    have hut := htfin htQ₀
    have hside : ∀ j i, (Q j).upper i - (Q j).lower i = (2 : ℝ) ^ (-(j : ℤ)) :=
      fun j i => D.side_length _ _ (hQ j) i
    have hmem : ∀ j, t ∈ Metric.closedBall (fun i => (Q j).lower i + (2 : ℝ) ^ (-(j : ℤ)) / 2)
        (1 * ((2 : ℝ) ^ (-(j : ℤ)) / 2)) := by
      intro j
      rw [one_mul, Metric.mem_closedBall, dist_pi_le_iff (by positivity)]
      intro i
      have h1 := htQ j
      rw [BoxIntegral.Box.mem_coe, BoxIntegral.Box.mem_def] at h1
      have h2 := h1 i
      have h3 := hside j i
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [h2.1, h2.2]
    have key := ht (fun j i => (Q j).lower i + (2 : ℝ) ^ (-(j : ℤ)) / 2)
      (fun j => (2 : ℝ) ^ (-(j : ℤ)) / 2) hδ (Filter.Eventually.of_forall hmem)
    have hconv := (ENNReal.continuous_ofReal.tendsto _).comp key
    simp only [Set.indicator_of_mem htQ₀, ENNReal.ofReal_toReal hut.ne] at hconv
    refine hconv.congr fun j => ?_
    dsimp only [Function.comp_apply]
    have hsub : (Q j : Set (Fin k → ℝ)) ⊆ Q₀ :=
      CubeGrid.subset_of_le D (hQ j) hQ₀ (by omega) ⟨t, htQ j, htQ₀⟩
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(j : ℤ)) := by positivity
    rw [← setAverage_congr (box_ae_eq_closedBall (Q j) hpos (hside j)),
      setAverage_congr_fun (g := fun y => (u y).toReal) (measurableSet_box _)
        (Filter.Eventually.of_forall fun y hy => Set.indicator_of_mem (hsub hy) _),
      setAverage_eq, smul_eq_mul,
      integral_toReal hu.aemeasurable (ae_restrict_of_ae_restrict_of_subset hsub hfinite)]
    unfold cubeAverage
    have hne : (volume (Q j : Set (Fin k → ℝ)))⁻¹ *
        ∫⁻ y in (Q j : Set (Fin k → ℝ)), u y ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (volume_box_ne_zero _))
        (ne_top_of_le_ne_top (hfin Q₀ hQ₀) (lintegral_mono_set hsub))
    rw [measureReal_def, ← ENNReal.toReal_inv, ← ENNReal.toReal_mul, ENNReal.ofReal_toReal hne,
      div_eq_mul_inv, mul_comm]
  have hcount : Countable (D.cubes 0) := (CubeGrid.countable_cubes D 0).to_subtype
  filter_upwards [ae_all_iff.2 hloc] with t ht Q hQ htQ
  obtain ⟨Q₀, hQ₀, htQ₀⟩ := D.covers 0 t
  exact ht ⟨Q₀, hQ₀⟩ htQ₀ Q hQ htQ

/-- Up to a null set, the box `∏ᵢ (aᵢ, aᵢ + r]` is the closed ball of radius `r/2` (maximum
norm) about its center. -/
theorem pi_Ioc_ae_eq_closedBall {N : ℕ} (a : Fin N → ℝ) {r : ℝ} (hr0 : 0 < r) :
    (Set.univ.pi fun i => Set.Ioc (a i) (a i + r)) =ᵐ[volume]
      Metric.closedBall (fun i => a i + r / 2) (r / 2) := by
  rw [closedBall_pi _ (by positivity)]
  have hset : (Set.univ.pi fun i => Metric.closedBall (a i + r / 2) (r / 2)) =
      Set.Icc a (fun i => a i + r) := by
    ext x
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Real.closedBall_eq_Icc, Set.mem_Icc,
      Pi.le_def]
    constructor
    · intro h
      exact ⟨fun i => by have := (h i).1; linarith, fun i => by have := (h i).2; linarith⟩
    · rintro ⟨h1, h2⟩ i
      exact ⟨by have := h1 i; linarith, by have := h2 i; linarith⟩
  rw [hset, volume_pi]
  exact Measure.univ_pi_Ioc_ae_eq_Icc

/-- **Differentiation along boxes of side `2^{-j}`.** Let `u ≥ 0` be measurable with finite
integral over a measurable set `S`. For almost every `t ∈ S`, the averages of `u` over boxes
`∏ᵢ (aᵢ, aᵢ + 2^{-j}] ⊆ S` containing `t` converge to `u(t)`. (Lebesgue's differentiation
theorem for closed balls of the maximum norm, applied to `u 1_S`.) -/
theorem ae_tendsto_setLIntegral_div_pi_Ioc {N : ℕ} {u : (Fin N → ℝ) → ℝ≥0∞}
    (hu : Measurable u) {S : Set (Fin N → ℝ)} (hS : MeasurableSet S)
    (hfin : ∫⁻ y in S, u y ≠ ⊤) :
    ∀ᵐ t, t ∈ S → ∀ a : ℕ → Fin N → ℝ,
      (∀ j : ℕ, (Set.univ.pi fun i => Set.Ioc (a j i) (a j i + (2 : ℝ) ^ (-(j : ℤ)))) ⊆ S) →
      (∀ j : ℕ, t ∈ Set.univ.pi fun i => Set.Ioc (a j i) (a j i + (2 : ℝ) ^ (-(j : ℤ)))) →
      Filter.Tendsto (fun j : ℕ =>
        (∫⁻ y in Set.univ.pi (fun i => Set.Ioc (a j i) (a j i + (2 : ℝ) ^ (-(j : ℤ)))), u y) /
          volume (Set.univ.pi fun i => Set.Ioc (a j i) (a j i + (2 : ℝ) ^ (-(j : ℤ)))))
        Filter.atTop (nhds (u t)) := by
  have hδ : Filter.Tendsto (fun j : ℕ => (2 : ℝ) ^ (-(j : ℤ)) / 2) Filter.atTop
      (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.Eventually.of_forall fun j => ?_⟩
    · have h1 : Filter.Tendsto (fun j : ℕ => ((2 : ℝ) ^ j)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
      have h2 := h1.div_const 2
      rw [zero_div] at h2
      refine h2.congr fun j => ?_
      simp [zpow_neg, zpow_natCast]
    · show 0 < (2 : ℝ) ^ (-(j : ℤ)) / 2
      positivity
  have hon : IntegrableOn (fun y => (u y).toReal) S :=
    integrable_toReal_of_lintegral_ne_top hu.aemeasurable hfin
  have hint : Integrable (S.indicator fun y => (u y).toReal) := (integrable_indicator_iff hS).2 hon
  have hfinite : ∀ᵐ t ∂(volume.restrict S), u t < ⊤ := ae_lt_top' hu.aemeasurable hfin
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume hint.locallyIntegrable 1,
    (ae_restrict_iff' hS).1 hfinite] with t ht htfin htS a hsub htB
  have hut := htfin htS
  have hmem : ∀ j : ℕ, t ∈ Metric.closedBall (fun i => a j i + (2 : ℝ) ^ (-(j : ℤ)) / 2)
      (1 * ((2 : ℝ) ^ (-(j : ℤ)) / 2)) := by
    intro j
    rw [one_mul, Metric.mem_closedBall, dist_pi_le_iff (by positivity)]
    intro i
    have h2 := htB j i (Set.mem_univ i)
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [h2.1, h2.2]
  have key := ht (fun j i => a j i + (2 : ℝ) ^ (-(j : ℤ)) / 2)
    (fun j => (2 : ℝ) ^ (-(j : ℤ)) / 2) hδ (Filter.Eventually.of_forall hmem)
  have hconv := (ENNReal.continuous_ofReal.tendsto _).comp key
  simp only [Set.indicator_of_mem htS, ENNReal.ofReal_toReal hut.ne] at hconv
  refine hconv.congr fun j => ?_
  dsimp only [Function.comp_apply]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(j : ℤ)) := by positivity
  have hvol0 : volume (Set.univ.pi fun i => Set.Ioc (a j i) (a j i + (2 : ℝ) ^ (-(j : ℤ)))) ≠ 0 := by
    rw [Real.volume_pi_Ioc]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    linarith
  rw [← setAverage_congr (pi_Ioc_ae_eq_closedBall (a j) hpos),
    setAverage_congr_fun (g := fun y => (u y).toReal) (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)
      (Filter.Eventually.of_forall fun y hy => Set.indicator_of_mem (hsub j hy) _),
    setAverage_eq, smul_eq_mul,
    integral_toReal hu.aemeasurable (ae_restrict_of_ae_restrict_of_subset (hsub j) hfinite)]
  have hne : (volume (Set.univ.pi fun i => Set.Ioc (a j i) (a j i + (2 : ℝ) ^ (-(j : ℤ)))))⁻¹ *
      ∫⁻ y in Set.univ.pi (fun i => Set.Ioc (a j i) (a j i + (2 : ℝ) ^ (-(j : ℤ)))), u y ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hvol0)
      (ne_top_of_le_ne_top hfin (lintegral_mono_set (hsub j)))
  rw [measureReal_def, ← ENNReal.toReal_inv, ← ENNReal.toReal_mul, ENNReal.ofReal_toReal hne,
    div_eq_mul_inv, mul_comm]

/-- A function with finite integral over each cube of `D` of side `1` is finite almost
everywhere. -/
theorem ae_lt_top_of_cubes {k : ℕ} (D : CubeGrid k) {u : (Fin k → ℝ) → ℝ≥0∞}
    (hu : Measurable u) (hfin : ∀ Q ∈ D.cubes 0, ∫⁻ y in (Q : Set (Fin k → ℝ)), u y ≠ ⊤) :
    ∀ᵐ t, u t < ⊤ := by
  have hloc : ∀ Q₀ : D.cubes 0, ∀ᵐ t, t ∈ (Q₀.1 : Set (Fin k → ℝ)) → u t < ⊤ := fun Q₀ =>
    (ae_restrict_iff' (measurableSet_box Q₀.1)).1 (ae_lt_top' hu.aemeasurable (hfin Q₀.1 Q₀.2))
  have hcount : Countable (D.cubes 0) := (CubeGrid.countable_cubes D 0).to_subtype
  filter_upwards [ae_all_iff.2 hloc] with t ht
  obtain ⟨Q₀, hQ₀, htQ₀⟩ := D.covers 0 t
  exact ht ⟨Q₀, hQ₀⟩ htQ₀

/-! ## Slices in the last block inherit the characteristic bound -/

/-- `Fin.snoc R' I` is the rectangle `R' × I`; its projection to the first blocks is `R'`. -/
theorem initialProjection_snoc (R' : Rectangle (fun i : Fin n => d i.castSucc))
    (I : BoxIntegral.Box (Fin (d (Fin.last n)))) :
    initialProjection (Fin.snoc (α := fun i => BoxIntegral.Box (Fin (d i))) R' I) = R' := by
  funext i
  simp [initialProjection]

theorem snoc_mem_gridRectangles (D : ∀ i, CubeGrid (d i))
    {R' : Rectangle (fun i : Fin n => d i.castSucc)}
    (hR' : R' ∈ gridRectangles fun i : Fin n => D i.castSucc)
    {I : BoxIntegral.Box (Fin (d (Fin.last n)))} {k : ℤ} (hI : I ∈ (D (Fin.last n)).cubes k) :
    Fin.snoc (α := fun i => BoxIntegral.Box (Fin (d i))) R' I ∈ gridRectangles D := by
  intro i
  induction i using Fin.lastCases with
  | last => exact ⟨k, by simpa using hI⟩
  | cast i =>
    obtain ⟨k', hk'⟩ := hR' i
    exact ⟨k', by simpa using hk'⟩

/-- The average over `R' × I` is the average over `I` of the slice integrals over `R'`,
divided by `|R'|`. -/
theorem measureAverage_snoc (R' : Rectangle (fun i : Fin n => d i.castSucc))
    (I : BoxIntegral.Box (Fin (d (Fin.last n)))) {F : Point d → ℝ≥0∞} (hF : Measurable F) :
    measureAverage volume (Fin.snoc (α := fun i => BoxIntegral.Box (Fin (d i))) R' I) F =
      cubeAverage volume I (fun t => ∫⁻ x in rectangle R', F (appendLastPoint x t)) /
        volume (rectangle R') := by
  unfold measureAverage cubeAverage
  rw [setLIntegral_rectangle_eq_lintegral_lintegral _ hF, volume_rectangle_eq_mul,
    initialProjection_snoc, Fin.snoc_last]
  have h0 := volume_rectangle_ne_zero R'
  have ht := volume_rectangle_ne_top R'
  simp only [div_eq_mul_inv]
  rw [ENNReal.mul_inv (Or.inl h0) (Or.inl ht)]
  ring

/-- **The slices `W(·, t)` inherit the characteristic bound.** If `0 < W < ∞` is measurable
and `[W]_{A_s, 𝒟} ≤ A`, then `[W(·, t)]_{A_s, 𝒟'} ≤ A` for almost every `t`. For a fixed
`R' ∈ 𝒟'`, the averages of `W` and `W^{-1/(s-1)}` over `R' × I` are the averages over the
cubes `I` of the slice integrals over `R'`; let `I` shrink to `t` along the last grid
(`ae_tendsto_cubeAverage`). -/
theorem ae_gridCharacteristic_slice_le (D : ∀ i, CubeGrid (d i)) {W : Point d → ℝ≥0∞}
    (hW : Measurable W) (hW0 : ∀ z, W z ≠ 0) (hWt : ∀ z, W z ≠ ⊤) {s : ℝ} (hs : 1 < s)
    {A : ℝ≥0∞} (hA : gridCharacteristic D s W ≤ A) :
    ∀ᵐ t, gridCharacteristic (fun i : Fin n => D i.castSucc) s
      (fun x => W (appendLastPoint x t)) ≤ A := by
  rcases eq_or_ne A ⊤ with rfl | hAt
  · exact Filter.Eventually.of_forall fun _ => le_top
  have hs1 : 0 < s - 1 := by linarith
  have hcount : Countable (gridRectangles fun i : Fin n => D i.castSucc) :=
    (gridRectangles_countable _).to_subtype
  suffices h : ∀ R' : gridRectangles (fun i : Fin n => D i.castSucc), ∀ᵐ t,
      measureAverage volume R'.1 (fun x => W (appendLastPoint x t)) *
        measureAverage volume R'.1 (fun x => W (appendLastPoint x t) ^ (-(s - 1)⁻¹)) ^ (s - 1)
        ≤ A by
    filter_upwards [ae_all_iff.2 h] with t ht
    exact iSup₂_le fun R' hR' => ht ⟨R', hR'⟩
  rintro ⟨R', hR'⟩
  have hσ : Measurable fun z => W z ^ (-(s - 1)⁻¹) := hW.pow_const _
  have hσ0 : ∀ z, W z ^ (-(s - 1)⁻¹) ≠ 0 := fun z => by
    simp [ENNReal.rpow_eq_zero_iff, hW0 z, hWt z]
  have hR0 := volume_rectangle_ne_zero R'
  have hRt := volume_rectangle_ne_top R'
  -- the slice integrals over `R'`
  have hmeas : ∀ {G : Point d → ℝ≥0∞}, Measurable G →
      Measurable fun t => ∫⁻ x in rectangle R', G (appendLastPoint x t) := fun hG =>
    (hG.comp measurable_appendLastPoint).lintegral_prod_left'
  -- each average over a grid rectangle of a positive function is positive and, by the
  -- characteristic bound, finite
  have hpos : ∀ {G : Point d → ℝ≥0∞}, Measurable G → (∀ z, G z ≠ 0) → ∀ R : Rectangle d,
      measureAverage volume R G ≠ 0 := by
    intro G hG hG0 R
    refine (ENNReal.div_pos_iff.2 ⟨((setLIntegral_pos_iff hG).2 ?_).ne', volume_rectangle_ne_top R⟩).ne'
    rw [Set.inter_eq_right.2 (fun z _ => hG0 z)]
    exact pos_iff_ne_zero.2 (volume_rectangle_ne_zero R)
  have hbound : ∀ (I : BoxIntegral.Box (Fin (d (Fin.last n)))) (k : ℤ),
      I ∈ (D (Fin.last n)).cubes k →
      measureAverage volume (Fin.snoc (α := fun i => BoxIntegral.Box (Fin (d i))) R' I) W *
        measureAverage volume (Fin.snoc (α := fun i => BoxIntegral.Box (Fin (d i))) R' I)
          (fun z => W z ^ (-(s - 1)⁻¹)) ^ (s - 1) ≤ A := fun I k hI =>
    le_trans (le_iSup₂_of_le _ (snoc_mem_gridRectangles D hR' hI) le_rfl) hA
  have hσfin : ∀ (I : BoxIntegral.Box (Fin (d (Fin.last n)))) (k : ℤ),
      I ∈ (D (Fin.last n)).cubes k →
      measureAverage volume (Fin.snoc (α := fun i => BoxIntegral.Box (Fin (d i))) R' I)
        (fun z => W z ^ (-(s - 1)⁻¹)) ≠ ⊤ := by
    intro I k hI htop
    have h := hbound I k hI
    rw [htop, ENNReal.top_rpow_of_pos hs1, ENNReal.mul_top (hpos hW hW0 _)] at h
    exact hAt (top_le_iff.1 h)
  have hWfin : ∀ (I : BoxIntegral.Box (Fin (d (Fin.last n)))) (k : ℤ),
      I ∈ (D (Fin.last n)).cubes k →
      measureAverage volume (Fin.snoc (α := fun i => BoxIntegral.Box (Fin (d i))) R' I) W ≠ ⊤ := by
    intro I k hI htop
    have h := hbound I k hI
    rw [htop, ENNReal.top_mul (ENNReal.rpow_pos (pos_iff_ne_zero.2 (hpos hσ hσ0 _))
      (hσfin I k hI)).ne'] at h
    exact hAt (top_le_iff.1 h)
  -- finiteness of the slice integrals over cubes of side `1`
  have hint : ∀ {G : Point d → ℝ≥0∞}, Measurable G →
      (∀ (I : BoxIntegral.Box (Fin (d (Fin.last n)))) (k : ℤ),
        I ∈ (D (Fin.last n)).cubes k →
        measureAverage volume (Fin.snoc (α := fun i => BoxIntegral.Box (Fin (d i))) R' I) G ≠ ⊤) →
      ∀ Q ∈ (D (Fin.last n)).cubes 0,
        ∫⁻ t in (Q : Set (Fin (d (Fin.last n)) → ℝ)),
          ∫⁻ x in rectangle R', G (appendLastPoint x t) ≠ ⊤ := by
    intro G hG hfinG Q hQ htop
    have h := hfinG Q 0 hQ
    rw [measureAverage_snoc R' Q hG] at h
    unfold cubeAverage at h
    rw [htop, ENNReal.top_div_of_ne_top (volume_box_ne_top Q),
      ENNReal.top_div_of_ne_top hRt] at h
    exact h rfl
  have hdu := ae_tendsto_cubeAverage (D (Fin.last n)) (hmeas hW) (hint hW hWfin)
  have hdv := ae_tendsto_cubeAverage (D (Fin.last n)) (hmeas hσ) (hint hσ hσfin)
  have hfu := ae_lt_top_of_cubes (D (Fin.last n)) (hmeas hW) (hint hW hWfin)
  have hfv := ae_lt_top_of_cubes (D (Fin.last n)) (hmeas hσ) (hint hσ hσfin)
  filter_upwards [hdu, hdv, hfu, hfv] with t hut hvt hufin hvfin
  -- cubes of side `2^{-j}` containing `t`
  choose I hI htI using fun j : ℕ => (D (Fin.last n)).covers (-(j : ℤ)) t
  have hu := hut I hI htI
  have hv := hvt I hI htI
  have hlim := ENNReal.Tendsto.mul (ENNReal.Tendsto.div_const hu (Or.inr hR0))
    (Or.inr (ENNReal.rpow_ne_top_of_nonneg hs1.le (ENNReal.div_ne_top hvfin.ne hR0)))
    ((ENNReal.continuous_rpow_const.tendsto _).comp (ENNReal.Tendsto.div_const hv (Or.inr hR0)))
    (Or.inr (ENNReal.div_ne_top hufin.ne hR0))
  refine le_of_tendsto' hlim fun j => ?_
  have h := hbound (I j) _ (hI j)
  rw [measureAverage_snoc R' (I j) hW, measureAverage_snoc R' (I j) hσ] at h
  exact h

/-! ## Slices in the first blocks inherit the characteristic bound -/

/-- **Fubini over the last block for rectangle integrals, in the other order.**
`∫_R F = ∫_{R'} ∫_{R^{n+1}} F(x, s) ds dx`. -/
theorem setLIntegral_rectangle_eq_lintegral_lintegral' (R : Rectangle d)
    {F : Point d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z in rectangle R, F z =
      ∫⁻ x in rectangle (initialProjection R),
        ∫⁻ s in (R (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)), F (appendLastPoint x s) := by
  rw [← measurePreserving_appendLastEquiv.setLIntegral_comp_preimage_emb
      appendLastEquiv.measurableEmbedding F (rectangle R),
    appendLastEquiv_preimage_rectangle, ← Measure.prod_restrict,
    lintegral_prod (fun z => F (appendLastEquiv z))
      (hF.comp appendLastEquiv.measurable).aemeasurable]
  simp only [appendLastEquiv_apply]

/-- The average over `R' × I` is the average over `R'` of the slice integrals over `I`,
divided by `|I|`. -/
theorem measureAverage_snoc' (R' : Rectangle (fun i : Fin n => d i.castSucc))
    (I : BoxIntegral.Box (Fin (d (Fin.last n)))) {F : Point d → ℝ≥0∞} (hF : Measurable F) :
    measureAverage volume (Fin.snoc (α := fun i => BoxIntegral.Box (Fin (d i))) R' I) F =
      measureAverage volume R'
          (fun x => ∫⁻ t in (I : Set (Fin (d (Fin.last n)) → ℝ)), F (appendLastPoint x t)) /
        volume (I : Set (Fin (d (Fin.last n)) → ℝ)) := by
  unfold measureAverage
  rw [setLIntegral_rectangle_eq_lintegral_lintegral' _ hF, volume_rectangle_eq_mul,
    initialProjection_snoc, Fin.snoc_last]
  have h0 := volume_rectangle_ne_zero R'
  have ht := volume_rectangle_ne_top R'
  simp only [div_eq_mul_inv]
  rw [ENNReal.mul_inv (Or.inl h0) (Or.inl ht)]
  ring

/-- A rectangle all of whose sides have length `r` is the box `∏ₖ (aₖ, aₖ + r]` of its lower
corner `a`. -/
theorem rectangle_eq_pi_Ioc {m : ℕ} {e : Fin m → ℕ} (R : Rectangle e) {r : ℝ}
    (hr : ∀ i l, (R i).upper l - (R i).lower l = r) :
    rectangle R = Set.univ.pi fun k =>
      Set.Ioc ((R (finSigmaFinEquiv.symm k).1).lower (finSigmaFinEquiv.symm k).2)
        ((R (finSigmaFinEquiv.symm k).1).lower (finSigmaFinEquiv.symm k).2 + r) := by
  rw [rectangle_eq_pi]
  congr 1
  funext k
  have := hr (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2
  exact congrArg _ (by linarith)

/-- **The slices `W(x, ·)` inherit the characteristic bound.** If `0 < W < ∞` is measurable
and `[W]_{A_s, 𝒟} ≤ A`, then `[W(x, ·)]_{A_s, D_{n+1}} ≤ A` for almost every `x`. For a fixed
cube `I`, the averages over `R' × I` are averages over `R'` of slice integrals over `I`; let
`R'` shrink to `x` through rectangles of `𝒟'` with all sides `2^{-j}`
(`ae_tendsto_setLIntegral_div_pi_Ioc`). -/
theorem ae_cubeCharacteristic_slice_le (D : ∀ i, CubeGrid (d i)) {W : Point d → ℝ≥0∞}
    (hW : Measurable W) (hW0 : ∀ z, W z ≠ 0) (hWt : ∀ z, W z ≠ ⊤) {s : ℝ} (hs : 1 < s)
    {A : ℝ≥0∞} (hA : gridCharacteristic D s W ≤ A) :
    ∀ᵐ x, cubeCharacteristic (D (Fin.last n)) s (fun t => W (appendLastPoint x t)) ≤ A := by
  rcases eq_or_ne A ⊤ with rfl | hAt
  · exact Filter.Eventually.of_forall fun _ => le_top
  have hs1 : 0 < s - 1 := by linarith
  suffices h : ∀ (k : ℤ) (I : (D (Fin.last n)).cubes k), ∀ᵐ x,
      cubeAverage volume I.1 (fun t => W (appendLastPoint x t)) *
        cubeAverage volume I.1 (dualWeight s (fun t => W (appendLastPoint x t))) ^ (s - 1) ≤ A by
    have hc : ∀ k : ℤ, Countable ((D (Fin.last n)).cubes k) := fun k =>
      (CubeGrid.countable_cubes _ k).to_subtype
    have h' : ∀ k : ℤ, ∀ᵐ x, ∀ I : (D (Fin.last n)).cubes k,
        cubeAverage volume I.1 (fun t => W (appendLastPoint x t)) *
          cubeAverage volume I.1 (dualWeight s (fun t => W (appendLastPoint x t))) ^ (s - 1) ≤ A :=
      fun k => ae_all_iff.2 (h k)
    filter_upwards [ae_all_iff.2 h'] with x hx
    exact iSup_le fun k => iSup₂_le fun I hI => hx k ⟨I, hI⟩
  rintro k ⟨I, hI⟩
  have hσ : Measurable fun z => W z ^ (-(s - 1)⁻¹) := hW.pow_const _
  have hσ0 : ∀ z, W z ^ (-(s - 1)⁻¹) ≠ 0 := fun z => by
    simp [ENNReal.rpow_eq_zero_iff, hW0 z, hWt z]
  have hI0 := volume_box_ne_zero I
  have hIt := volume_box_ne_top I
  have hpos : ∀ {G : Point d → ℝ≥0∞}, Measurable G → (∀ z, G z ≠ 0) → ∀ R : Rectangle d,
      measureAverage volume R G ≠ 0 := by
    intro G hG hG0 R
    refine (ENNReal.div_pos_iff.2 ⟨((setLIntegral_pos_iff hG).2 ?_).ne',
      volume_rectangle_ne_top R⟩).ne'
    rw [Set.inter_eq_right.2 (fun z _ => hG0 z)]
    exact pos_iff_ne_zero.2 (volume_rectangle_ne_zero R)
  have hbound : ∀ R' ∈ gridRectangles fun i : Fin n => D i.castSucc,
      measureAverage volume (Fin.snoc (α := fun i => BoxIntegral.Box (Fin (d i))) R' I) W *
        measureAverage volume (Fin.snoc (α := fun i => BoxIntegral.Box (Fin (d i))) R' I)
          (fun z => W z ^ (-(s - 1)⁻¹)) ^ (s - 1) ≤ A := fun R' hR' =>
    le_trans (le_iSup₂_of_le _ (snoc_mem_gridRectangles D hR' hI) le_rfl) hA
  have hσfin : ∀ R' ∈ gridRectangles fun i : Fin n => D i.castSucc,
      measureAverage volume (Fin.snoc (α := fun i => BoxIntegral.Box (Fin (d i))) R' I)
        (fun z => W z ^ (-(s - 1)⁻¹)) ≠ ⊤ := by
    intro R' hR' htop
    have h := hbound R' hR'
    rw [htop, ENNReal.top_rpow_of_pos hs1, ENNReal.mul_top (hpos hW hW0 _)] at h
    exact hAt (top_le_iff.1 h)
  have hWfin : ∀ R' ∈ gridRectangles fun i : Fin n => D i.castSucc,
      measureAverage volume (Fin.snoc (α := fun i => BoxIntegral.Box (Fin (d i))) R' I) W ≠ ⊤ := by
    intro R' hR' htop
    have h := hbound R' hR'
    rw [htop, ENNReal.top_mul (ENNReal.rpow_pos (pos_iff_ne_zero.2 (hpos hσ hσ0 _))
      (hσfin R' hR')).ne'] at h
    exact hAt (top_le_iff.1 h)
  have hmeas : ∀ {G : Point d → ℝ≥0∞}, Measurable G →
      Measurable fun x => ∫⁻ t in (I : Set (Fin (d (Fin.last n)) → ℝ)), G (appendLastPoint x t) :=
    fun hG => (hG.comp measurable_appendLastPoint).lintegral_prod_right'
  have hint : ∀ {G : Point d → ℝ≥0∞}, Measurable G →
      (∀ R' ∈ gridRectangles fun i : Fin n => D i.castSucc,
        measureAverage volume (Fin.snoc (α := fun i => BoxIntegral.Box (Fin (d i))) R' I) G ≠ ⊤) →
      ∀ R' ∈ gridRectangles fun i : Fin n => D i.castSucc,
        ∫⁻ x in rectangle R', ∫⁻ t in (I : Set (Fin (d (Fin.last n)) → ℝ)),
          G (appendLastPoint x t) ≠ ⊤ := by
    intro G hG hfinG R' hR' htop
    have h := hfinG R' hR'
    rw [measureAverage_snoc' R' I hG] at h
    unfold measureAverage at h
    rw [htop, ENNReal.top_div_of_ne_top (volume_rectangle_ne_top R'),
      ENNReal.top_div_of_ne_top hIt] at h
    exact h rfl
  -- the rectangles of `𝒟'` with all sides `1`
  have hFam_sub : {R' : Rectangle (fun i : Fin n => d i.castSucc) |
      ∀ i, R' i ∈ (D i.castSucc).cubes 0} ⊆ gridRectangles fun i : Fin n => D i.castSucc :=
    fun R' h i => ⟨0, h i⟩
  have hFamc : Countable {R' : Rectangle (fun i : Fin n => d i.castSucc) |
      ∀ i, R' i ∈ (D i.castSucc).cubes 0} :=
    ((gridRectangles_countable _).mono hFam_sub).to_subtype
  have hdiff : ∀ {G : Point d → ℝ≥0∞}, Measurable G →
      (∀ R' ∈ gridRectangles fun i : Fin n => D i.castSucc,
        measureAverage volume (Fin.snoc (α := fun i => BoxIntegral.Box (Fin (d i))) R' I) G ≠ ⊤) →
      ∀ᵐ x, ∀ R₀ : {R' : Rectangle (fun i : Fin n => d i.castSucc) |
        ∀ i, R' i ∈ (D i.castSucc).cubes 0}, x ∈ rectangle R₀.1 → ∀ a : ℕ → _ → ℝ,
        (∀ j : ℕ, (Set.univ.pi fun i => Set.Ioc (a j i) (a j i + (2 : ℝ) ^ (-(j : ℤ)))) ⊆
          rectangle R₀.1) →
        (∀ j : ℕ, x ∈ Set.univ.pi fun i => Set.Ioc (a j i) (a j i + (2 : ℝ) ^ (-(j : ℤ)))) →
        Filter.Tendsto (fun j : ℕ =>
          (∫⁻ y in Set.univ.pi (fun i => Set.Ioc (a j i) (a j i + (2 : ℝ) ^ (-(j : ℤ)))),
            ∫⁻ t in (I : Set (Fin (d (Fin.last n)) → ℝ)), G (appendLastPoint y t)) /
          volume (Set.univ.pi fun i => Set.Ioc (a j i) (a j i + (2 : ℝ) ^ (-(j : ℤ)))))
          Filter.atTop
          (nhds (∫⁻ t in (I : Set (Fin (d (Fin.last n)) → ℝ)), G (appendLastPoint x t))) :=
    fun hG hfinG => ae_all_iff.2 fun R₀ => ae_tendsto_setLIntegral_div_pi_Ioc (hmeas hG)
      (measurableSet_rectangle _) (hint hG hfinG R₀.1 (hFam_sub R₀.2))
  have hfinite : ∀ {G : Point d → ℝ≥0∞}, Measurable G →
      (∀ R' ∈ gridRectangles fun i : Fin n => D i.castSucc,
        measureAverage volume (Fin.snoc (α := fun i => BoxIntegral.Box (Fin (d i))) R' I) G ≠ ⊤) →
      ∀ᵐ x, ∫⁻ t in (I : Set (Fin (d (Fin.last n)) → ℝ)), G (appendLastPoint x t) < ⊤ := by
    intro G hG hfinG
    have hloc : ∀ R₀ : {R' : Rectangle (fun i : Fin n => d i.castSucc) |
        ∀ i, R' i ∈ (D i.castSucc).cubes 0}, ∀ᵐ x, x ∈ rectangle R₀.1 →
        ∫⁻ t in (I : Set (Fin (d (Fin.last n)) → ℝ)), G (appendLastPoint x t) < ⊤ := fun R₀ =>
      (ae_restrict_iff' (measurableSet_rectangle _)).1
        (ae_lt_top' (hmeas hG).aemeasurable (hint hG hfinG R₀.1 (hFam_sub R₀.2)))
    filter_upwards [ae_all_iff.2 hloc] with x hx
    choose R0 hR0 hxR0 using fun i : Fin n =>
      (D i.castSucc).covers 0 (fun l => x (finSigmaFinEquiv ⟨i, l⟩))
    exact hx ⟨R0, hR0⟩ (mem_rectangle_iff.2 fun i => hxR0 i)
  filter_upwards [hdiff hW hWfin, hdiff hσ hσfin, hfinite hW hWfin, hfinite hσ hσfin]
    with x hu hv hufin hvfin
  -- rectangles of `𝒟'` with all sides `2^{-j}` containing `x`
  choose Rj hRj hxRj using fun (j : ℕ) (i : Fin n) =>
    (D i.castSucc).covers (-(j : ℤ)) (fun l => x (finSigmaFinEquiv ⟨i, l⟩))
  have hRgrid : ∀ j, Rj j ∈ gridRectangles fun i : Fin n => D i.castSucc :=
    fun j i => ⟨_, hRj j i⟩
  have hxR : ∀ j, x ∈ rectangle (Rj j) := fun j => mem_rectangle_iff.2 fun i => hxRj j i
  have hR0 : ∀ i, Rj 0 i ∈ (D i.castSucc).cubes 0 := fun i => by simpa using hRj 0 i
  have hpi : ∀ j, rectangle (Rj j) = Set.univ.pi fun k =>
      Set.Ioc ((Rj j (finSigmaFinEquiv.symm k).1).lower (finSigmaFinEquiv.symm k).2)
        ((Rj j (finSigmaFinEquiv.symm k).1).lower (finSigmaFinEquiv.symm k).2 +
          (2 : ℝ) ^ (-(j : ℤ))) :=
    fun j => rectangle_eq_pi_Ioc (Rj j) fun i l => (D i.castSucc).side_length _ _ (hRj j i) l
  have hsubR : ∀ j, rectangle (Rj j) ⊆ rectangle (Rj 0) := fun j =>
    rectangle_subset_rectangle_iff.2 fun i =>
      CubeGrid.subset_of_le (D i.castSucc) (hRj j i) (hRj 0 i) (by omega) ⟨_, hxRj j i, hxRj 0 i⟩
  have hconv : ∀ {G : Point d → ℝ≥0∞},
      (∀ R₀ : {R' : Rectangle (fun i : Fin n => d i.castSucc) |
        ∀ i, R' i ∈ (D i.castSucc).cubes 0}, x ∈ rectangle R₀.1 → ∀ a : ℕ → _ → ℝ,
        (∀ j : ℕ, (Set.univ.pi fun i => Set.Ioc (a j i) (a j i + (2 : ℝ) ^ (-(j : ℤ)))) ⊆
          rectangle R₀.1) →
        (∀ j : ℕ, x ∈ Set.univ.pi fun i => Set.Ioc (a j i) (a j i + (2 : ℝ) ^ (-(j : ℤ)))) →
        Filter.Tendsto (fun j : ℕ =>
          (∫⁻ y in Set.univ.pi (fun i => Set.Ioc (a j i) (a j i + (2 : ℝ) ^ (-(j : ℤ)))),
            ∫⁻ t in (I : Set (Fin (d (Fin.last n)) → ℝ)), G (appendLastPoint y t)) /
          volume (Set.univ.pi fun i => Set.Ioc (a j i) (a j i + (2 : ℝ) ^ (-(j : ℤ)))))
          Filter.atTop
          (nhds (∫⁻ t in (I : Set (Fin (d (Fin.last n)) → ℝ)), G (appendLastPoint x t)))) →
      Filter.Tendsto (fun j : ℕ => measureAverage volume (Rj j)
          (fun y => ∫⁻ t in (I : Set (Fin (d (Fin.last n)) → ℝ)), G (appendLastPoint y t)))
        Filter.atTop
        (nhds (∫⁻ t in (I : Set (Fin (d (Fin.last n)) → ℝ)), G (appendLastPoint x t))) := by
    intro G hG
    refine (hG ⟨Rj 0, hR0⟩ (hxR 0)
      (fun j k => (Rj j (finSigmaFinEquiv.symm k).1).lower (finSigmaFinEquiv.symm k).2)
      (fun j => ?_) (fun j => ?_)).congr fun j => ?_
    · rw [← hpi j]; exact hsubR j
    · rw [← hpi j]; exact hxR j
    · unfold measureAverage
      rw [hpi j]
  have hu' := hconv (G := W) hu
  have hv' := hconv (G := fun z => W z ^ (-(s - 1)⁻¹)) hv
  have hlim := ENNReal.Tendsto.mul (ENNReal.Tendsto.div_const hu' (Or.inr hI0))
    (Or.inr (ENNReal.rpow_ne_top_of_nonneg hs1.le (ENNReal.div_ne_top hvfin.ne hI0)))
    ((ENNReal.continuous_rpow_const.tendsto _).comp (ENNReal.Tendsto.div_const hv' (Or.inr hI0)))
    (Or.inr (ENNReal.div_ne_top hufin.ne hI0))
  refine le_of_tendsto' hlim fun j => ?_
  have h := hbound (Rj j) (hRgrid j)
  rw [measureAverage_snoc' (Rj j) I hW, measureAverage_snoc' (Rj j) I hσ] at h
  exact h

/-- **Slices inherit the characteristic bound** (Lebesgue differentiation in each direction). -/
theorem sliceCharacteristicInheritance {s : ℝ} (hs : 1 < s) : SliceCharacteristicInheritance s :=
  fun _ _ D _ hW hW0 hWt _ hA =>
    ⟨ae_cubeCharacteristic_slice_le D hW hW0 hWt hs hA,
      ae_gridCharacteristic_slice_le D hW hW0 hWt hs hA⟩

/-! ## The weighted full-grid maximal estimate -/

/-- A weight has a measurable, everywhere positive, almost everywhere equal representative:
the positive representative of a measurable modification. -/
theorem IsWeight.exists_measurable_pos_ae_eq {m : ℕ} {e : Fin m → ℕ} {w : Point e → ℝ}
    (hw : IsWeight w) :
    ∃ w' : Point e → ℝ, Measurable w' ∧ (∀ x, 0 < w' x) ∧ w' =ᵐ[volume] w := by
  have hae := hw.2.aestronglyMeasurable.aemeasurable
  refine ⟨positiveRepresentative (hae.mk w), ?_, positiveRepresentative_pos _, ?_⟩
  · unfold positiveRepresentative
    exact Measurable.ite (measurableSet_lt measurable_const hae.measurable_mk)
      hae.measurable_mk measurable_const
  · filter_upwards [hae.ae_eq_mk] with x hx
    simp [positiveRepresentative, ← hx, hw.1 x]

/-- The characteristic over the grid rectangles is at most the rectangular characteristic
over all products of cubes. -/
theorem gridCharacteristic_le_rectangularCharacteristic {m : ℕ} {e : Fin m → ℕ}
    {w : Point e → ℝ} (hw : ∀ x, 0 < w x) (D : ∀ i, CubeGrid (e i)) (s : ℝ) :
    gridCharacteristic D s (fun x => ENNReal.ofReal (w x)) ≤ rectangularCharacteristic s w := by
  refine iSup₂_le fun R hR => ?_
  have hR' := gridRectangles_subset_cubeRectangles D hR
  have hpow : (fun x => ENNReal.ofReal (w x) ^ (-(s - 1)⁻¹)) =
      fun x => ENNReal.ofReal (w x ^ (-(s - 1)⁻¹)) :=
    funext fun x => ENNReal.ofReal_rpow_of_pos (hw x)
  calc measureAverage volume R (fun x => ENNReal.ofReal (w x)) *
        measureAverage volume R (fun x => ENNReal.ofReal (w x) ^ (-(s - 1)⁻¹)) ^ (s - 1)
      = measureAverage volume R (fun x => ENNReal.ofReal (w x)) *
        measureAverage volume R (fun x => ENNReal.ofReal (w x ^ (-(s - 1)⁻¹))) ^ (s - 1) := by
        rw [hpow]
    _ ≤ rectangularCharacteristic s w := le_iSup₂_of_le R hR' le_rfl

/-- **The weighted full-grid maximal estimate from inherited slice bounds.** If the slices of
weights inherit characteristic bounds (`SliceCharacteristicInheritance s` for every `s > 1`),
then `WeightedFullGridBoundAtWeightExponent d` holds, with the constant
`C = (K^m)^{1/s}`, `K = A^{s'} C_{s'} C_s`, `C_q = 2^q q/(q-1)`. The weight is replaced by a
measurable positive representative and `g` by a measurable representative; the
`L^s(w dx)` norms are then the `s`-th roots of the integrals in
`gridMaximalBound_of_gridCharacteristic`. -/
theorem weightedFullGridBoundAtWeightExponent_of_sliceCharacteristicInheritance {m : ℕ}
    {e : Fin m → ℕ} (hslice : ∀ s : ℝ, 1 < s → SliceCharacteristicInheritance s) :
    WeightedFullGridBoundAtWeightExponent e := by
  intro _ s hs A
  have hs0 : 0 < s := by linarith
  set K : ℝ≥0∞ := (ENNReal.ofReal A ^ (s / (s - 1)) *
    ENNReal.ofReal (2 ^ (s / (s - 1)) * (s / (s - 1)) / (s / (s - 1) - 1)) *
    ENNReal.ofReal (2 ^ s * s / (s - 1))) ^ m with hK
  have hKt : K ≠ ⊤ := by
    refine ENNReal.pow_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top)
    exact ENNReal.rpow_ne_top_of_nonneg (div_nonneg hs0.le (by linarith)) ENNReal.ofReal_ne_top
  have hKs : K ^ (1 / s) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hKt
  refine ⟨(K ^ (1 / s)).toReal, fun w hw hA D g hg => ?_⟩
  obtain ⟨w', hw'm, hw'0, hw'e⟩ := hw.exists_measurable_pos_ae_eq
  rw [← weightedMeasure_congr_ae hw'e]
  rw [← rectangularCharacteristic_congr_ae s hw'e] at hA
  have hac : weightedMeasure w' ≪ volume := withDensity_absolutelyContinuous _ _
  rw [maximal_congr_ae _ hg.ae_eq_mk, eLpNorm_congr_ae (hac.ae_le hg.ae_eq_mk)]
  have hgm : Measurable (hg.mk g) := hg.measurable_mk
  have hW : Measurable fun x => ENNReal.ofReal (w' x) := hw'm.ennreal_ofReal
  have hbound := gridMaximalBound_of_gridCharacteristic hs (hslice s hs) ENNReal.ofReal_ne_top
    m e D _ hW (fun x => (ENNReal.ofReal_pos.2 (hw'0 x)).ne') (fun _ => ENNReal.ofReal_ne_top)
    ((gridCharacteristic_le_rectangularCharacteristic hw'0 D s).trans hA) (hg.mk g) hgm
  have hM : Measurable (maximal (gridRectangles D) (hg.mk g)) :=
    measurable_maximal (gridRectangles_countable D) _
  have hgabs : Measurable fun x => ENNReal.ofReal |hg.mk g x| :=
    (continuous_abs.measurable.comp hgm).ennreal_ofReal
  have hsne : ENNReal.ofReal s ≠ 0 := by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hs0
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hsne ENNReal.ofReal_ne_top hM.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hsne ENNReal.ofReal_ne_top hgm.aestronglyMeasurable,
    ENNReal.toReal_ofReal hs0.le]
  simp only [eNorm_eq_self, Real.eNorm_eq_ofReal_abs]
  unfold weightedMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ hW (hM.pow_const s),
    lintegral_withDensity_eq_lintegral_mul _ hW (hgabs.pow_const s),
    ENNReal.ofReal_toReal hKs]
  calc (∫⁻ x, ((fun x => ENNReal.ofReal (w' x)) *
          fun x => maximal (gridRectangles D) (hg.mk g) x ^ s) x) ^ (1 / s)
      ≤ (K * ∫⁻ x, ((fun x => ENNReal.ofReal (w' x)) *
          fun x => ENNReal.ofReal |hg.mk g x| ^ s) x) ^ (1 / s) :=
        ENNReal.rpow_le_rpow hbound (by positivity)
    _ = K ^ (1 / s) * (∫⁻ x, ((fun x => ENNReal.ofReal (w' x)) *
          fun x => ENNReal.ofReal |hg.mk g x| ^ s) x) ^ (1 / s) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)

/-- **Weighted strong maximal estimate.** For every rectangular `A_s` weight `w`, the
Lebesgue-average maximal function over all grid rectangles `𝒟` is bounded on `L^s(w dx)`,
with a constant depending only on `m`, `s` and an upper bound for `[w]_{A_s}`: this is
`WeightedFullGridBoundAtWeightExponent`. The proof iterates the one-parameter weighted bound
(Lerner's argument with the dyadic Doob inequality) over the coordinate blocks, using that
the slices of `w` inherit the characteristic bound. -/
theorem weightedFullGridBoundAtWeightExponent {m : ℕ} (e : Fin m → ℕ) :
    WeightedFullGridBoundAtWeightExponent e :=
  weightedFullGridBoundAtWeightExponent_of_sliceCharacteristicInheritance fun _ hs =>
    sliceCharacteristicInheritance hs

end Zygmund.Weighted
