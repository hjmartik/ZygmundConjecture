module

public import Zygmund.FixedFamily.Implications.LowerWitnesses
public import Zygmund.Counting.Exclusions.Distinct

/-!
# Lower bounds for the maximal bounds under coordinate exclusions

The lower bounds in the proof of the maximal bounds under coordinate exclusions, for Lebesgue measure
and half-open rectangles: the strong lower bounds by fixed factors, and the endpoint lower bound
from the volume-one rectangles of the volume-one rectangle example in `k_*` factors with the others fixed.
The first part of the file collects the generic facts used for them.

Write `ℝ^d = ℝ^{d'} × ℝ^{d''}`, where `d'` lists the dimensions of the first `k` factors and
`d''` those of the remaining `n` (`firstDims d`, `lastDims d`). For a family `E'` of rectangles
in the first `k` factors and a fixed rectangle `Q''` in the last `n`, consider the rectangles
`R' × Q''` with `R' ∈ E'`; in Lean this family is `(fun R' => joinRect d R' Q'') '' E'`.

* **Endpoint estimates pass to the first factors.** An endpoint estimate for the rectangles
  `R' × Q''` gives the same estimate, with the same power and constant, for `E'`. For locally
  integrable `f` the test function is `f ⊗ 1_{Q''}`: its average over `R' × Q''` is the average
  of `|f|` over `R'`, so `{M_{E'} f > λ} × Q''` lies in the corresponding level set for the
  rectangles `R' × Q''`, and the Orlicz integral of `f ⊗ 1_{Q''}` is that of `f` times `|Q''|`.
* **Grids.** If `E'` consists of rectangles of a product of half-open grids and the factors of
  `Q''` are cubes of half-open grids, then the rectangles `R' × Q''` belong to the product of
  all these grids. Consequently a class containing these families for all incomparable `E'`
  has no uniform endpoint power that the incomparable families in `k` parameters lack.
* **Comparison of members.** Members with equal first factors are equal; no two members are
  strictly nested in one of the last `n` coordinates; and when `E'` is incomparable, two
  distinct intersecting members are strictly nested in each direction in some of the first `k`
  coordinates.
* **A single rectangle.** For the family `{R}`, the maximal function of `1_R` is at least `1`
  on `R`, so every `Lᵖ` bound for it has constant at least `1`. A class containing a single
  grid rectangle therefore has no uniform strong power `β < 0`.

The lower bounds themselves:

* **Strong lower bounds.** If two rectangles have the same factors in all coordinates `i ≥ j`,
  their strict containments lie among the first `j` coordinates, so `a(I, J) + a(J, I) ≤ j`.
  Fixing the cubes in the last `m - j` factors and taking all rectangles of the standard grid
  in the first `j` factors gives a family in the class restricted on all intersecting pairs
  when `j = k`, and in the class restricted on intersecting incomparable pairs when `j = k_*`;
  intersecting incomparable pairs have both counts positive. The maximal operator of this
  family has norm `≳ (p')^j`, so there is no uniform strong power below `j`. For `j = 0` the
  family is a single rectangle.
* **Endpoint lower bounds.** Let `E'` be an incomparable family of grid rectangles in the first
  `k_*` factors and fix a grid rectangle `Q''` in the others. Distinct intersecting members of
  `{R' × Q'' : R' ∈ E'}` have both counts positive and total at most `k_*`, so this family lies
  in both classes, and a uniform endpoint power of either class is one for the incomparable
  families in `k_*` parameters. With scalar factors the volume-one rectangles of
  the volume-one rectangle example then force `α ≥ k_* - 1`. For arbitrary block dimensions the same
  transfer reduces the endpoint lower bound to the incomparable families in arbitrary block
  dimensions, `IncomparableEndpointLowerBlocks`.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.HalfOpen.Classification

open Zygmund.RectangleGeometry Zygmund.DyadicFamilies.FixedFamily
  Zygmund.Endpoint.Specification Zygmund.DyadicFamilies.EstimateImplications
open Zygmund.DyadicFamilies.Continuous (firstDims lastDims splitPoint joinRect
  splitPoint_fst splitPoint_snd joinRect_castAdd joinRect_natAdd volume_splitPoint_preimage
  measurePreserving_splitPoint)

/-! ## The splitting `ℝ^d = ℝ^{d'} × ℝ^{d''}` -/

section Split

variable {k n : ℕ} {d : Fin (k + n) → ℕ}

/-- The splitting `x ↦ (x', y)` is continuous: each coordinate of `x'` and of `y` is a
coordinate of `x`. -/
theorem continuous_splitPoint (d : Fin (k + n) → ℕ) : Continuous (splitPoint d) := by
  have h1 : Continuous fun x : Point d => (splitPoint d x).1 := by
    refine continuous_pi fun q => ?_
    obtain ⟨⟨i, j⟩, rfl⟩ := (finSigmaFinEquiv (n := firstDims d)).surjective q
    simp only [splitPoint_fst]
    exact continuous_apply _
  have h2 : Continuous fun x : Point d => (splitPoint d x).2 := by
    refine continuous_pi fun q => ?_
    obtain ⟨⟨i, j⟩, rfl⟩ := (finSigmaFinEquiv (n := lastDims d)).surjective q
    simp only [splitPoint_snd]
    exact continuous_apply _
  exact h1.prodMk h2

/-- The tensor product `(f ⊗ g)(x', y) = f(x') g(y)` of locally integrable functions is locally
integrable. A compact set `K` lies in `K' × K''`, where `K'` and `K''` are the (compact)
projections of its image under the splitting, and `f ⊗ g` is integrable on `K' × K''`. -/
theorem locallyIntegrable_splitPoint_mul {f : Point (firstDims d) → ℝ}
    {g : Point (lastDims d) → ℝ} (hf : LocallyIntegrable f volume)
    (hg : LocallyIntegrable g volume) :
    LocallyIntegrable (fun x => f (splitPoint d x).1 * g (splitPoint d x).2) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  have hP : IsCompact (splitPoint d '' K) := hK.image (continuous_splitPoint d)
  have hK1 : IsCompact (Prod.fst '' (splitPoint d '' K)) := hP.image continuous_fst
  have hK2 : IsCompact (Prod.snd '' (splitPoint d '' K)) := hP.image continuous_snd
  have hsub : K ⊆ splitPoint d ⁻¹'
      ((Prod.fst '' (splitPoint d '' K)) ×ˢ (Prod.snd '' (splitPoint d '' K))) :=
    fun x hx => ⟨⟨_, ⟨x, hx, rfl⟩, rfl⟩, ⟨_, ⟨x, hx, rfl⟩, rfl⟩⟩
  refine IntegrableOn.mono_set ?_ hsub
  refine ((measurePreserving_splitPoint d).integrableOn_comp_preimage
    (splitPoint d).measurableEmbedding
    (f := fun w : Point (firstDims d) × Point (lastDims d) => f w.1 * g w.2)).2 ?_
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact (hf.integrableOn_isCompact hK1).mul_prod (hg.integrableOn_isCompact hK2)

/-- Tonelli's theorem over `A' × A''`: `∫_{A' × A''} G(x') H(y) = (∫_{A'} G)(∫_{A''} H)`. -/
theorem setLIntegral_splitPoint_mul {A' : Set (Point (firstDims d))}
    {A'' : Set (Point (lastDims d))} {G : Point (firstDims d) → ℝ≥0∞}
    {H : Point (lastDims d) → ℝ≥0∞} (hG : AEMeasurable G (volume.restrict A'))
    (hH : AEMeasurable H (volume.restrict A'')) :
    ∫⁻ x in splitPoint d ⁻¹' (A' ×ˢ A''), G (splitPoint d x).1 * H (splitPoint d x).2 =
      (∫⁻ y in A', G y) * ∫⁻ z in A'', H z := by
  rw [(measurePreserving_splitPoint d).setLIntegral_comp_preimage_emb
      (splitPoint d).measurableEmbedding
      (fun w : Point (firstDims d) × Point (lastDims d) => G w.1 * H w.2),
    Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact lintegral_prod_mul hG hH

/-- The average of `|g ⊗ 1_B|` over `A' × A''`, for `A'' ⊆ B` with `0 < |A''| < ∞`, is the
average of `|g|` over `A'`. -/
theorem average_splitPoint_mul_indicator {A' : Set (Point (firstDims d))}
    {A'' B : Set (Point (lastDims d))} (h0 : volume A'' ≠ 0) (htop : volume A'' ≠ ⊤)
    (hB : MeasurableSet B) (hAB : A'' ⊆ B) {g : Point (firstDims d) → ℝ}
    (hg : AEMeasurable g volume) :
    (∫⁻ x in splitPoint d ⁻¹' (A' ×ˢ A''), ENNReal.ofReal
        |g (splitPoint d x).1 * B.indicator (fun _ => (1 : ℝ)) (splitPoint d x).2|) /
        volume (splitPoint d ⁻¹' (A' ×ˢ A'')) =
      (∫⁻ y in A', ENNReal.ofReal |g y|) / volume A' := by
  have hpt : ∀ x, ENNReal.ofReal
      |g (splitPoint d x).1 * B.indicator (fun _ => (1 : ℝ)) (splitPoint d x).2| =
      ENNReal.ofReal |g (splitPoint d x).1| *
        B.indicator (fun _ => (1 : ℝ≥0∞)) (splitPoint d x).2 := by
    intro x
    by_cases hx : (splitPoint d x).2 ∈ B <;> simp [hx]
  simp_rw [hpt]
  have hG : AEMeasurable (fun y => ENNReal.ofReal |g y|) (volume.restrict A') :=
    (continuous_abs.measurable.comp_aemeasurable hg).ennreal_ofReal.restrict
  rw [setLIntegral_splitPoint_mul hG (measurable_const.indicator hB).aemeasurable,
    lintegral_indicator_const hB, one_mul, Measure.restrict_apply hB, Set.inter_eq_right.2 hAB,
    volume_splitPoint_preimage, ENNReal.mul_div_mul_right _ _ h0 htop]

end Split

/-! ## Endpoint estimates pass to the first factors -/

/-- The Orlicz function `Φ(u) = u [log(e + u)]^α` is measurable. -/
theorem measurable_logPowerOrlicz (α : ℝ) : Measurable (logPowerOrlicz α) := by
  show Measurable fun u : ℝ => u * Real.log (Real.exp 1 + u) ^ α
  exact measurable_id.mul
    ((Real.measurable_log.comp (measurable_const.add measurable_id)).pow_const α)

section Slab

variable {k n : ℕ} {d : Fin (k + n) → ℕ}

/-- The Orlicz integral of `f ⊗ 1_B` is that of `f` times `|B|`. Since `Φ(0) = 0`, the function
`Φ(|f ⊗ 1_B|/λ)` is the tensor product `Φ(|f|/λ) ⊗ 1_B`, and Tonelli's theorem applies. -/
theorem lintegral_logPowerOrlicz_splitPoint_mul_indicator {f : Point (firstDims d) → ℝ}
    (hf : AEMeasurable f volume) {B : Set (Point (lastDims d))} (hB : MeasurableSet B)
    (α lam : ℝ) :
    ∫⁻ x, ENNReal.ofReal (logPowerOrlicz α
        (|f (splitPoint d x).1 * B.indicator (fun _ => (1 : ℝ)) (splitPoint d x).2| / lam)) =
      (∫⁻ x', ENNReal.ofReal (logPowerOrlicz α (|f x'| / lam))) * volume B := by
  have hpt : ∀ x, ENNReal.ofReal (logPowerOrlicz α
      (|f (splitPoint d x).1 * B.indicator (fun _ => (1 : ℝ)) (splitPoint d x).2| / lam)) =
      ENNReal.ofReal (logPowerOrlicz α (|f (splitPoint d x).1| / lam)) *
        B.indicator (fun _ => (1 : ℝ≥0∞)) (splitPoint d x).2 := by
    intro x
    by_cases hx : (splitPoint d x).2 ∈ B <;> simp [hx, logPowerOrlicz]
  have hG : AEMeasurable (fun x' => ENNReal.ofReal (logPowerOrlicz α (|f x'| / lam)))
      (volume.restrict Set.univ) :=
    (((measurable_logPowerOrlicz α).comp
      (continuous_abs.measurable.div_const lam)).comp_aemeasurable hf).ennreal_ofReal.restrict
  have h := setLIntegral_splitPoint_mul (d := d) (A' := Set.univ) (A'' := Set.univ)
    (H := B.indicator fun _ => (1 : ℝ≥0∞)) hG
    (measurable_const.indicator hB).aemeasurable.restrict
  rw [Set.univ_prod_univ, Set.preimage_univ] at h
  simp only [Measure.restrict_univ] at h
  rw [lintegral_indicator_const hB, one_mul] at h
  simp_rw [hpt]
  exact h

/-- The level set of `M_{E'} f`, times `Q''`, lies in the level set of the maximal function of
`f ⊗ 1_{Q''}` over the rectangles `R' × Q''`, `R' ∈ E'`: the average of `|f ⊗ 1_{Q''}|` over
`R' × Q''` is the average of `|f|` over `R'`. -/
theorem levelSet_prod_subset_joinRect {E' : Set (Rectangle (firstDims d))}
    {Q'' : Rectangle (lastDims d)} {f : Point (firstDims d) → ℝ} (hf : AEMeasurable f volume)
    (lam : ℝ) :
    splitPoint d ⁻¹'
        ({x' | ENNReal.ofReal lam < setAverageMaximal volume rectangleIco E' f x'} ×ˢ
          rectangleIco Q'') ⊆
      {x | ENNReal.ofReal lam < setAverageMaximal volume rectangleIco
        ((fun R' => joinRect d R' Q'') '' E')
        (fun x => f (splitPoint d x).1 *
          (rectangleIco Q'').indicator (fun _ => (1 : ℝ)) (splitPoint d x).2) x} := by
  have hB := measurableSet_rectangleIco Q''
  have hB0 : volume (rectangleIco Q'') ≠ 0 := by
    rw [Endpoint.measure_rectangleIco Measure.AbsolutelyContinuous.rfl]
    exact Weighted.volume_rectangle_ne_zero Q''
  have hBtop : volume (rectangleIco Q'') ≠ ⊤ := by
    rw [Endpoint.measure_rectangleIco Measure.AbsolutelyContinuous.rfl]
    exact Weighted.volume_rectangle_ne_top Q''
  rintro x ⟨hx1, hx2⟩
  simp only [Set.mem_ofPred_eq, setAverageMaximal] at hx1 ⊢
  obtain ⟨R', hR'⟩ := lt_iSup_iff.1 hx1
  obtain ⟨hR'E, hR'2⟩ := lt_iSup_iff.1 hR'
  obtain ⟨hxR', hlt⟩ := lt_iSup_iff.1 hR'2
  refine hlt.trans_le (le_iSup₂_of_le (joinRect d R' Q'') ⟨R', hR'E, rfl⟩
    (le_iSup_of_le ?_ (le_of_eq ?_)))
  · rw [rectangleIco_joinRect]
    exact ⟨hxR', hx2⟩
  · rw [rectangleIco_joinRect]
    exact (average_splitPoint_mul_indicator hB0 hBtop hB Set.Subset.rfl hf).symm

/-- **Endpoint estimates pass to the first factors.** An endpoint estimate with power `α` and
constant `K` for the rectangles `R' × Q''`, `R' ∈ E'`, gives the same estimate for `E'`. For
locally integrable `f` and `λ > 0`, test `f ⊗ 1_{Q''}`:
`|{M_{E'} f > λ}| |Q''| ≤ |{M (f ⊗ 1_{Q''}) > λ}| ≤ K |Q''| ∫ Φ(|f|/λ)`, and `0 < |Q''| < ∞`. -/
theorem endpointEstimate_of_joinRect_image {E' : Set (Rectangle (firstDims d))}
    {Q'' : Rectangle (lastDims d)} {α K : ℝ}
    (hK : EndpointEstimate volume rectangleIco ((fun R' => joinRect d R' Q'') '' E') α K) :
    EndpointEstimate volume rectangleIco E' α K := by
  intro f hf lam hlam
  have hB := measurableSet_rectangleIco Q''
  have hB0 : volume (rectangleIco Q'') ≠ 0 := by
    rw [Endpoint.measure_rectangleIco Measure.AbsolutelyContinuous.rfl]
    exact Weighted.volume_rectangle_ne_zero Q''
  have hBtop : volume (rectangleIco Q'') ≠ ⊤ := by
    rw [Endpoint.measure_rectangleIco Measure.AbsolutelyContinuous.rfl]
    exact Weighted.volume_rectangle_ne_top Q''
  have hfm : AEMeasurable f volume := hf.aestronglyMeasurable.aemeasurable
  have hF : LocallyIntegrable (fun x => f (splitPoint d x).1 *
      (rectangleIco Q'').indicator (fun _ => (1 : ℝ)) (splitPoint d x).2) volume :=
    locallyIntegrable_splitPoint_mul hf ((locallyIntegrable_const 1).indicator hB)
  have h := (measure_mono (levelSet_prod_subset_joinRect (E' := E') (Q'' := Q'') hfm lam)).trans
    (hK _ hF lam hlam)
  rw [volume_splitPoint_preimage, lintegral_logPowerOrlicz_splitPoint_mul_indicator hfm hB,
    ← mul_assoc,
    mul_comm _ (volume (rectangleIco Q'')), mul_comm _ (volume (rectangleIco Q''))] at h
  exact (ENNReal.mul_le_mul_iff_right hB0 hBtop).1 h

/-! ## Grids -/

/-- The product of the half-open grids `G'` in the first `k` factors and `G''` in the last
`n` factors. -/
def joinGrid (G' : ∀ i, HalfOpenGrid (firstDims d i)) (G'' : ∀ j, HalfOpenGrid (lastDims d j)) :
    ∀ i, HalfOpenGrid (d i) :=
  fun i => Fin.addCases (motive := fun i => HalfOpenGrid (d i)) G' G'' i

/-- If `E'` consists of rectangles of the grids `G'` and the factors of `Q''` are cubes of the
grids `G''`, the rectangles `R' × Q''`, `R' ∈ E'`, are rectangles of the joined grids. -/
theorem joinRect_image_subset_halfOpenGridRectangles {G' : ∀ i, HalfOpenGrid (firstDims d i)}
    {G'' : ∀ j, HalfOpenGrid (lastDims d j)} {E' : Set (Rectangle (firstDims d))}
    (hE' : E' ⊆ halfOpenGridRectangles G') {Q'' : Rectangle (lastDims d)}
    (hQ : Q'' ∈ halfOpenGridRectangles G'') :
    (fun R' => joinRect d R' Q'') '' E' ⊆ halfOpenGridRectangles (joinGrid G' G'') := by
  rintro _ ⟨R', hR', rfl⟩ i
  induction i using Fin.addCases with
  | left i => simpa only [joinGrid, Fin.addCases_left, joinRect_castAdd] using hE' hR' i
  | right j => simpa only [joinGrid, Fin.addCases_right, joinRect_natAdd] using hQ j

/-- **Uniform endpoint estimates pass to the first factors.** Let `Q''` be a rectangle of a
product `G''` of half-open grids in the last `n` factors. Suppose that, for every product `G'`
of half-open grids in the first `k` factors and every family `E'` of its rectangles in the
class `C'`, the class `C` contains the rectangles `R' × Q''`, `R' ∈ E'`. Then every uniform
endpoint power of `C` is a uniform endpoint power of `C'`, with the same constant. -/
theorem uniformEndpoint_of_joinRect_image {C : FamilyClass d} {C' : FamilyClass (firstDims d)}
    {G'' : ∀ j, HalfOpenGrid (lastDims d j)} {Q'' : Rectangle (lastDims d)}
    (hQ : Q'' ∈ halfOpenGridRectangles G'')
    (hC : ∀ G' : ∀ i, HalfOpenGrid (firstDims d i), ∀ E' ⊆ halfOpenGridRectangles G', C' E' →
      C ((fun R' => joinRect d R' Q'') '' E'))
    {α : ℝ} (h : UniformEndpoint C α) : UniformEndpoint C' α := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, fun G' E' hE' hCE' => endpointEstimate_of_joinRect_image
    (hK (joinGrid G' G'') _ (joinRect_image_subset_halfOpenGridRectangles hE' hQ)
      (hC G' E' hE' hCE'))⟩

/-- **Incomparable families in the first factors.** If the class `C` contains the rectangles
`R' × Q''`, `R' ∈ E'`, for every incomparable family `E'` of rectangles of a product of
half-open grids in the first `k` factors, with `Q''` a fixed rectangle of half-open grids in the
last `n` factors, then every uniform endpoint power of `C` is one of the incomparable families
in `k` parameters. -/
theorem uniformEndpoint_incomparable_of_joinRect_image {C : FamilyClass d}
    {G'' : ∀ j, HalfOpenGrid (lastDims d j)} {Q'' : Rectangle (lastDims d)}
    (hQ : Q'' ∈ halfOpenGridRectangles G'')
    (hC : ∀ G' : ∀ i, HalfOpenGrid (firstDims d i), ∀ E' ⊆ halfOpenGridRectangles G',
      Incomparable E' → C ((fun R' => joinRect d R' Q'') '' E'))
    {α : ℝ} (h : UniformEndpoint C α) : UniformEndpoint (incomparableClass (firstDims d)) α :=
  uniformEndpoint_of_joinRect_image hQ hC h

/-! ## Comparison of the members -/

/-- Rectangles `R' × Q''` with the same last factors and equal first factors are equal. -/
theorem joinRect_injective_left (Q'' : Rectangle (lastDims d)) :
    Function.Injective fun R' : Rectangle (firstDims d) => joinRect d R' Q'' := by
  intro R' S' h
  funext i
  simpa only [joinRect_castAdd] using congrFun h (Fin.castAdd n i)

/-- Two members of `{R' × Q'' : R' ∈ E'}` with the same factors in the first `k` coordinates
are equal. -/
theorem eq_of_mem_joinRect_image {E' : Set (Rectangle (firstDims d))}
    {Q'' : Rectangle (lastDims d)} {I J : Rectangle d}
    (hI : I ∈ (fun R' => joinRect d R' Q'') '' E') (hJ : J ∈ (fun R' => joinRect d R' Q'') '' E')
    (h : ∀ i : Fin k, I (Fin.castAdd n i) = J (Fin.castAdd n i)) : I = J := by
  obtain ⟨R', -, rfl⟩ := hI
  obtain ⟨S', -, rfl⟩ := hJ
  refine congrArg (fun R' => joinRect d R' Q'') (funext fun i => ?_)
  simpa only [joinRect_castAdd] using h i

/-- No two members of `{R' × Q'' : R' ∈ E'}` are strictly nested in one of the last `n`
coordinates, where both factors are the factor of `Q''`. -/
theorem not_factorSSubset_natAdd_of_mem_joinRect_image {E' : Set (Rectangle (firstDims d))}
    {Q'' : Rectangle (lastDims d)} {I J : Rectangle d}
    (hI : I ∈ (fun R' => joinRect d R' Q'') '' E') (hJ : J ∈ (fun R' => joinRect d R' Q'') '' E')
    (j : Fin n) : ¬ FactorSSubset I J (Fin.natAdd k j) := by
  obtain ⟨R', -, rfl⟩ := hI
  obtain ⟨S', -, rfl⟩ := hJ
  exact not_factorSSubset_of_eq (by simp only [joinRect_natAdd])

end Slab

/-- Distinct intersecting members `R, S` of an incomparable family of rectangles of a product of
half-open grids satisfy `Rⁱ ⊊ Sⁱ` in some coordinate `i`. In each coordinate the two cubes
intersect, so they are nested. If `Sⁱ ⊆ Rⁱ` held in every coordinate, then `S ⊆ R`, and
incomparability would give `S = R`. -/
theorem exists_factorSSubset_of_incomparable {m : ℕ} {d : Fin m → ℕ}
    {G : ∀ i, HalfOpenGrid (d i)} {E : Set (Rectangle d)} (hE : E ⊆ halfOpenGridRectangles G)
    (hinc : Incomparable E) {R S : Rectangle d} (hR : R ∈ E) (hS : S ∈ E) (hRS : R ≠ S)
    (hint : RectanglesIntersect R S) : ∃ i, FactorSSubset R S i := by
  by_contra hcon
  have hcon' : ∀ i, ¬ FactorSSubset R S i := fun i h => hcon ⟨i, h⟩
  obtain ⟨x, hxR, hxS⟩ := hint
  have hsub : ∀ i, cubeIco (S i) ⊆ cubeIco (R i) := by
    intro i
    obtain ⟨kR, hkR⟩ := hE hR i
    obtain ⟨kS, hkS⟩ := hE hS i
    rcases (G i).nested kR kS (R i) (S i) hkR hkS with hdis | hle | hle
    · exact absurd hdis (Set.not_disjoint_iff.2
        ⟨fun j => x (finSigmaFinEquiv ⟨i, j⟩), fun j => hxR i j, fun j => hxS i j⟩)
    · by_contra hn
      exact hcon' i (ssubset_of_subset_not_subset hle hn)
    · exact hle
  exact hRS (incomparable_iff_rectangleIco.1 hinc S hS R hR
    (rectangleIco_subset_iff.2 fun i => cubeIco_subset_iff.1 (hsub i))).symm

section Slab

variable {k n : ℕ} {d : Fin (k + n) → ℕ}

/-- Let `E'` be an incomparable family of rectangles of a product of half-open grids in the
first `k` factors. Two distinct intersecting members `I = R' × Q''` and `J = S' × Q''` are
strictly nested in each direction: `Iⁱ ⊊ Jⁱ` and `Jⁱ' ⊊ Iⁱ'` for some coordinates `i, i'`
among the first `k`. -/
theorem exists_factorSSubset_of_mem_joinRect_image {G' : ∀ i, HalfOpenGrid (firstDims d i)}
    {E' : Set (Rectangle (firstDims d))} (hE' : E' ⊆ halfOpenGridRectangles G')
    (hinc : Incomparable E') {Q'' : Rectangle (lastDims d)} {I J : Rectangle d}
    (hI : I ∈ (fun R' => joinRect d R' Q'') '' E') (hJ : J ∈ (fun R' => joinRect d R' Q'') '' E')
    (hIJ : I ≠ J) (hint : RectanglesIntersect I J) :
    (∃ i : Fin k, FactorSSubset I J (Fin.castAdd n i)) ∧
      ∃ i : Fin k, FactorSSubset J I (Fin.castAdd n i) := by
  obtain ⟨R', hR', rfl⟩ := hI
  obtain ⟨S', hS', rfl⟩ := hJ
  have hne : R' ≠ S' := fun h => hIJ (by rw [h])
  have hint' : RectanglesIntersect R' S' := by
    obtain ⟨x, hxI, hxJ⟩ := hint
    rw [rectangleIco_joinRect] at hxI hxJ
    exact ⟨(splitPoint d x).1, hxI.1, hxJ.1⟩
  obtain ⟨i, hi⟩ := exists_factorSSubset_of_incomparable hE' hinc hR' hS' hne hint'
  obtain ⟨i', hi'⟩ := exists_factorSSubset_of_incomparable hE' hinc hS' hR' hne.symm
    (by obtain ⟨x, h1, h2⟩ := hint'; exact ⟨x, h2, h1⟩)
  refine ⟨⟨i, ?_⟩, ⟨i', ?_⟩⟩
  · simpa only [FactorSSubset, joinRect_castAdd] using hi
  · simpa only [FactorSSubset, joinRect_castAdd] using hi'

end Slab

/-- Every product of half-open grids has a rectangle: choose a cube of each grid at scale `0`. -/
theorem exists_mem_halfOpenGridRectangles {m : ℕ} {d : Fin m → ℕ} (G : ∀ i, HalfOpenGrid (d i)) :
    ∃ Q, Q ∈ halfOpenGridRectangles G := by
  have h : ∀ i, ∃ Q : BoxIntegral.Box (Fin (d i)), Q ∈ (G i).cubes 0 := fun i => by
    obtain ⟨Q, hQ, -⟩ := (G i).covers 0 0
    exact ⟨Q, hQ⟩
  choose Q hQ using h
  exact ⟨Q, fun i => ⟨0, hQ i⟩⟩

/-! ## A single rectangle -/

section Single

variable {m : ℕ} {d : Fin m → ℕ}

/-- **A single rectangle.** If `‖M_{{R}} f‖_p ≤ B ‖f‖_p` for every measurable `f`, then
`B ≥ 1`. The maximal function of `1_R` is at least `1` on `R`, so
`‖1_R‖_p ≤ ‖M_{{R}} 1_R‖_p ≤ B ‖1_R‖_p`, with `0 < ‖1_R‖_p = |R|^{1/p} < ∞`. -/
theorem one_le_of_strongBound_singleton {R : Rectangle d} {p B : ℝ} (hp : 0 < p)
    (h : StrongBound volume rectangleIco {R} p B) : 1 ≤ B := by
  have hS := measurableSet_rectangleIco R
  have hS0 : volume (rectangleIco R) ≠ 0 := by
    rw [Endpoint.measure_rectangleIco Measure.AbsolutelyContinuous.rfl]
    exact Weighted.volume_rectangle_ne_zero R
  have hStop : volume (rectangleIco R) ≠ ⊤ := by
    rw [Endpoint.measure_rectangleIco Measure.AbsolutelyContinuous.rfl]
    exact Weighted.volume_rectangle_ne_top R
  -- `1_R ≤ M_{{R}} 1_R` pointwise.
  have hpt : ∀ x, ‖(rectangleIco R).indicator (fun _ => (1 : ℝ)) x‖ₑ ≤
      ‖setAverageMaximal volume rectangleIco {R}
        ((rectangleIco R).indicator fun _ => (1 : ℝ)) x‖ₑ := by
    intro x
    by_cases hx : x ∈ rectangleIco R
    · have h1 : (1 : ℝ≥0∞) ≤ setAverageMaximal volume rectangleIco {R}
          ((rectangleIco R).indicator fun _ => (1 : ℝ)) x := by
        unfold setAverageMaximal
        refine le_iSup₂_of_le R (Set.mem_singleton R) (le_iSup_of_le hx (le_of_eq ?_))
        rw [setLIntegral_abs_indicator_one _ hS, Set.inter_self, ENNReal.div_self hS0 hStop]
      simpa [hx] using h1
    · simp [hx]
  have hle := (eLpNorm_mono_eNorm (measurable_const.indicator hS).aestronglyMeasurable hpt).trans
    (h _ (measurable_const.indicator hS).aemeasurable)
  have hp0 : ENNReal.ofReal p ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact hp
  have he : ‖(1 : ℝ)‖ₑ = 1 := by simp
  rw [eLpNorm_indicator_const hS.nullMeasurableSet hp0 ENNReal.ofReal_ne_top, he, one_mul] at hle
  have ha0 : volume (rectangleIco R) ^ (1 / (ENNReal.ofReal p).toReal) ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.2 hS0) hStop).ne'
  have hatop : volume (rectangleIco R) ^ (1 / (ENNReal.ofReal p).toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hStop
  have h2 : volume (rectangleIco R) ^ (1 / (ENNReal.ofReal p).toReal) * 1 ≤
      volume (rectangleIco R) ^ (1 / (ENNReal.ofReal p).toReal) * ENNReal.ofReal B := by
    rw [mul_one, mul_comm]
    exact hle
  have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((ENNReal.mul_le_mul_iff_right ha0 hatop).1 h2)
  rw [ENNReal.toReal_one, ENNReal.toReal_ofReal'] at h3
  rcases le_max_iff.1 h3 with h4 | h4
  · exact h4
  · linarith

/-- **No negative strong power.** A class containing a single rectangle of a product of
half-open grids has no uniform strong power `β < 0`: a strong estimate with constant `K` would
give `1 ≤ K (p')^β` for all `1 < p ≤ 2`, while `(p')^β → 0` as `p → 1`. -/
theorem not_uniformStrong_neg_of_singleton {C : FamilyClass d} {G : ∀ i, HalfOpenGrid (d i)}
    {R : Rectangle d} (hR : R ∈ halfOpenGridRectangles G) (hC : C {R}) :
    ∀ β < (0 : ℝ), ¬ UniformStrong C β := by
  rintro β hβ ⟨K, hK⟩
  have hest := hK G {R} (Set.singleton_subset_iff.2 hR) hC
  refine not_forall_mul_rpow_le (K := K) one_pos hβ fun p hp1 hp2 => ?_
  rw [Real.rpow_zero, one_mul]
  exact one_le_of_strongBound_singleton (by linarith) (hest p hp1 hp2)

end Single

/-! ## Fixed factors bound the numbers of strict containments -/

section Counts

open scoped Classical

variable {m : ℕ} {d : Fin m → ℕ} {Λ : Set (ℕ × ℕ)}

/-- `a(I, I) = 0`. -/
theorem strictCount_self (I : Rectangle d) : strictCount I I = 0 :=
  strictCount_eq_zero_iff.2 fun _ => lt_irrefl _

/-- If `I` and `J` have the same factors in all coordinates `i ≥ j`, then
`a(I, J) + a(J, I) ≤ j`: strict containments occur only among the first `j` coordinates, and no
coordinate carries both. -/
theorem strictCount_add_strictCount_le_of_eq {I J : Rectangle d} {j : ℕ}
    (h : ∀ i : Fin m, j ≤ (i : ℕ) → I i = J i) :
    strictCount I J + strictCount J I ≤ j := by
  have hdisj : Disjoint (Finset.univ.filter fun i => FactorSSubset I J i)
      (Finset.univ.filter fun i => FactorSSubset J I i) := by
    rw [Finset.disjoint_filter]
    intro i _ hIJ hJI
    rw [factorSSubset_iff] at hIJ hJI
    exact lt_asymm hIJ hJI
  have hsub : (Finset.univ.filter fun i => FactorSSubset I J i).disjUnion
      (Finset.univ.filter fun i => FactorSSubset J I i) hdisj ⊆
      Finset.univ.filter fun i : Fin m => (i : ℕ) < j := by
    intro i hi
    rw [Finset.mem_disjUnion, Finset.mem_filter, Finset.mem_filter] at hi
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hij
    rcases hi with ⟨-, hi⟩ | ⟨-, hi⟩
    · exact not_factorSSubset_of_eq (h i (not_lt.1 hij)) hi
    · exact not_factorSSubset_of_eq (h i (not_lt.1 hij)).symm hi
  have hcard : (Finset.univ.filter fun i : Fin m => (i : ℕ) < j).card ≤ j := by
    have himg : (Finset.univ.filter fun i : Fin m => (i : ℕ) < j).image
        (fun i : Fin m => (i : ℕ)) ⊆ Finset.range j := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_range.2 (Finset.mem_filter.1 hi).2
    have h' := Finset.card_le_card himg
    rwa [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at h'
  have h' := Finset.card_le_card hsub
  rw [Finset.card_disjUnion] at h'
  unfold strictCount
  omega

/-- A family whose members agree in all coordinates `i ≥ k` is restricted by `Λ` on all
intersecting pairs: each pair has `a(I, J) + a(J, I) ≤ k`, and every such pair of counts lies
in `Λ` by the definition of `k`. -/
theorem intersectingClass_of_agree (hΛ : IsPairRestriction m Λ) {E : Set (Rectangle d)}
    (hE : ∀ I ∈ E, ∀ J ∈ E, ∀ i : Fin m, allPairsMax m Λ ≤ (i : ℕ) → I i = J i) :
    intersectingClass d Λ E :=
  fun I hI J hJ _ =>
    mem_of_add_le_allPairsMax hΛ (strictCount_add_strictCount_le_of_eq (hE I hI J hJ))

/-- A family of rectangles of one product of dyadic grids whose members agree in all
coordinates `i ≥ k_*` is restricted by `Λ` on intersecting incomparable pairs: such a pair has
`a(I, J), a(J, I) ≥ 1` (`incomparableIffCountsPos`) and `a(I, J) + a(J, I) ≤ k_*`, and every
such pair of counts lies in `Λ` by the definition of `k_*`. -/
theorem incomparablePairsClass_of_agree {D : ∀ i, CubeGrid (d i)} {E : Set (Rectangle d)}
    (hED : E ⊆ gridRectangles D)
    (hE : ∀ I ∈ E, ∀ J ∈ E, ∀ i : Fin m, incomparablePairsMax m Λ ≤ (i : ℕ) → I i = J i) :
    incomparablePairsClass d Λ E := by
  intro I hI J hJ hint hinc
  obtain ⟨ha, hb⟩ := (incomparableIffCountsPos d D I J (hED hI) (hED hJ) hint).1 hinc
  exact mem_of_add_le_incomparablePairsMax ha hb
    (strictCount_add_strictCount_le_of_eq (hE I hI J hJ))

/-- Restriction on all intersecting pairs implies restriction on intersecting incomparable
pairs. -/
theorem restrictedOnIncomparable_of_restrictedOnIntersecting {E : Set (Rectangle d)}
    (h : RestrictedOnIntersecting Λ E) : RestrictedOnIncomparable Λ E :=
  fun I hI J hJ hint _ => h I hI J hJ hint

end Counts

/-! ## Strong lower bounds by fixed factors -/

section StrongLower

variable {m : ℕ} {d : Fin m → ℕ}

/-- The strong estimate for all `1 < p < ∞` contains the one for `1 < p ≤ 2`. -/
theorem uniformStrong_of_uniformStrongAll {C : FamilyClass d} {β : ℝ}
    (h : UniformStrongAll C β) : UniformStrong C β := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, fun G E hE hCE p hp1 _ => hK G E hE hCE p hp1⟩

/-- **No uniform strong power below `j` by fixed factors.**
Let `j ≤ m`, and suppose that the class contains every family of rectangles of a
product of dyadic grids whose members agree in all coordinates `i ≥ j`. Then it has no uniform
strong power `β < j`. For `j ≥ 1` fix the cubes `Q i`, `i ≥ j`, and take all rectangles of the
standard grid in the first `j` factors: the maximal operator has norm `≳ (p')^j`
(`Zygmund.DyadicFamilies.EstimateImplications.not_uniformStrong_of_fixedFactorFamily`). For `j = 0` the family is a single
rectangle (`not_uniformStrong_neg_of_singleton`). -/
theorem not_uniformStrong_of_agreeingFamilies {C : FamilyClass d} (hd : ∀ i, 0 < d i)
    {j : ℕ} (hjm : j ≤ m)
    (hC : ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)), E ⊆ gridRectangles D →
      (∀ I ∈ E, ∀ J ∈ E, ∀ i : Fin m, j ≤ (i : ℕ) → I i = J i) → C E) :
    ∀ β < (j : ℝ), ¬ UniformStrong C β := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · obtain ⟨R, hR⟩ := exists_mem_halfOpenGridRectangles fun i => standardHalfOpenGrid (d i)
    intro β hβ
    have hβ0 : β < 0 := by exact_mod_cast hβ
    refine not_uniformStrong_neg_of_singleton hR
      (hC (fun i => (standardHalfOpenGrid (d i)).toCubeGrid) {R}
        (Set.singleton_subset_iff.2 hR) ?_) β hβ0
    intro I hI J hJ i _
    rw [Set.mem_singleton_iff] at hI hJ
    rw [hI, hJ]
  · exact not_uniformStrong_of_fixedFactorFamily hd hj hjm fun Q =>
      hC _ _ (fun R hR => hR.1) fun I hI J hJ i hi => (hI.2 i hi).trans (hJ.2 i hi).symm

/-- **Strong lower bounds** (proof of the maximal bounds under coordinate exclusions). There is no
uniform strong power below `k` for the restriction on all intersecting pairs, and none below
`k_*` for the restriction on intersecting incomparable pairs. The fixed-factor families with
`j = k` and `j = k_*` lie in the respective classes (`intersectingClass_of_agree`,
`incomparablePairsClass_of_agree`). -/
theorem coordinateCountsStrongLower : CoordinateCountsStrongLower := by
  intro m d _ hd Λ hΛ
  refine ⟨fun β hβ h => ?_, fun β hβ h => ?_⟩
  · exact not_uniformStrong_of_agreeingFamilies hd (allPairsMax_le m Λ)
      (fun _ _ _ hE => intersectingClass_of_agree hΛ hE) β hβ
      (uniformStrong_of_uniformStrongAll h)
  · exact not_uniformStrong_of_agreeingFamilies hd (incomparablePairsMax_le m Λ)
      (fun _ _ hED hE => incomparablePairsClass_of_agree hED hE) β hβ
      (uniformStrong_of_uniformStrongAll h)

end StrongLower

/-! ## Endpoint lower bounds from incomparable families in `k_*` factors -/

section EndpointLower

open scoped Classical

variable {k n : ℕ} {d : Fin (k + n) → ℕ} {Λ : Set (ℕ × ℕ)}

/-- Let `E'` be an incomparable family of rectangles of a product of half-open grids in the
first `k` factors, and suppose every `(a, b)` with `a, b ≥ 1` and `a + b ≤ k` lies in `Λ`. Then
`{R' × Q'' : R' ∈ E'}` is restricted by `Λ` on all intersecting pairs: equal members have counts
`(0, 0)`, and distinct intersecting members have both counts positive
(`exists_factorSSubset_of_mem_joinRect_image`) and total at most `k`, since their factors in the
last `n` coordinates agree. -/
theorem restrictedOnIntersecting_joinRect_image (hΛ : IsPairRestriction (k + n) Λ)
    (hk : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a + b ≤ k → (a, b) ∈ Λ)
    {G' : ∀ i, HalfOpenGrid (firstDims d i)} {E' : Set (Rectangle (firstDims d))}
    (hE' : E' ⊆ halfOpenGridRectangles G') (hinc : Incomparable E')
    (Q'' : Rectangle (lastDims d)) :
    RestrictedOnIntersecting Λ ((fun R' => joinRect d R' Q'') '' E') := by
  intro I hI J hJ hint
  by_cases hIJ : I = J
  · subst hIJ
    rw [strictCount_self]
    exact hΛ.zero_mem
  obtain ⟨⟨i, hi⟩, ⟨i', hi'⟩⟩ :=
    exists_factorSSubset_of_mem_joinRect_image hE' hinc hI hJ hIJ hint
  have ha : 1 ≤ strictCount I J := one_le_strictCount_iff.2 ⟨_, factorSSubset_iff.1 hi⟩
  have hb : 1 ≤ strictCount J I := one_le_strictCount_iff.2 ⟨_, factorSSubset_iff.1 hi'⟩
  refine hk _ _ ha hb (strictCount_add_strictCount_le_of_eq fun c hc => ?_)
  obtain ⟨R', -, rfl⟩ := hI
  obtain ⟨S', -, rfl⟩ := hJ
  induction c using Fin.addCases with
  | left c =>
    have hc' := c.2
    simp only [Fin.val_castAdd] at hc
    omega
  | right c => simp only [joinRect_natAdd]

/-- A uniform endpoint power for the restriction on all intersecting pairs, in `k + n`
parameters with every `(a, b)`, `a, b ≥ 1`, `a + b ≤ k`, in `Λ`, is a uniform endpoint power for
the incomparable families in the first `k` factors. -/
theorem uniformEndpoint_incomparable_of_intersectingClass (hΛ : IsPairRestriction (k + n) Λ)
    (hk : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a + b ≤ k → (a, b) ∈ Λ) {α : ℝ}
    (h : UniformEndpoint (intersectingClass d Λ) α) :
    UniformEndpoint (incomparableClass (firstDims d)) α := by
  obtain ⟨Q'', hQ⟩ :=
    exists_mem_halfOpenGridRectangles fun j => standardHalfOpenGrid (lastDims d j)
  exact uniformEndpoint_incomparable_of_joinRect_image hQ
    (fun _ _ hE' hinc => restrictedOnIntersecting_joinRect_image hΛ hk hE' hinc Q'') h

/-- The same transfer for the restriction on intersecting incomparable pairs. -/
theorem uniformEndpoint_incomparable_of_incomparablePairsClass
    (hΛ : IsPairRestriction (k + n) Λ)
    (hk : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a + b ≤ k → (a, b) ∈ Λ) {α : ℝ}
    (h : UniformEndpoint (incomparablePairsClass d Λ) α) :
    UniformEndpoint (incomparableClass (firstDims d)) α := by
  obtain ⟨Q'', hQ⟩ :=
    exists_mem_halfOpenGridRectangles fun j => standardHalfOpenGrid (lastDims d j)
  exact uniformEndpoint_incomparable_of_joinRect_image hQ
    (fun _ _ hE' hinc => restrictedOnIncomparable_of_restrictedOnIntersecting
      (restrictedOnIntersecting_joinRect_image hΛ hk hE' hinc Q'')) h

end EndpointLower

/-- **Endpoint lower bounds from the incomparable families in arbitrary block
dimensions** (proof of the maximal bounds under coordinate exclusions). Given the endpoint lower bound
`IncomparableEndpointLowerBlocks` for incomparable families in arbitrary positive block
dimensions, neither class has a uniform endpoint power `0 ≤ α < k_* - 1`. Write
`m = k_* + n`; a uniform endpoint power of either class is one for the incomparable families
in the first `k_*` factors. For `k_* ≤ 1` there is no such `α`. -/
theorem coordinateCountsEndpointLower_of_endpointLowerBlocks
    (h : IncomparableEndpointLowerBlocks) : CoordinateCountsEndpointLower := by
  intro m d _ hd Λ hΛ α hα0 hα
  have hjm := incomparablePairsMax_le m Λ
  have hk : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a + b ≤ incomparablePairsMax m Λ → (a, b) ∈ Λ :=
    fun _ _ ha hb hab => mem_of_add_le_incomparablePairsMax ha hb hab
  revert hjm hk hα
  generalize incomparablePairsMax m Λ = j
  intro hα hjm hk
  obtain ⟨n, rfl⟩ : ∃ n, m = j + n := ⟨m - j, by omega⟩
  have hj2 : 2 ≤ j := by
    by_contra hj
    have hj1 : (j : ℝ) ≤ 1 := by exact_mod_cast (by omega : j ≤ 1)
    linarith
  have hd' : ∀ i, 0 < firstDims d i := fun i => hd _
  exact ⟨fun hU => h j (firstDims d) hj2 hd' α hα0 hα
      (uniformEndpoint_incomparable_of_intersectingClass hΛ hk hU),
    fun hU => h j (firstDims d) hj2 hd' α hα0 hα
      (uniformEndpoint_incomparable_of_incomparablePairsClass hΛ hk hU)⟩

/-- **Endpoint lower bounds, scalar factors** (proof of the maximal bounds under coordinate exclusions). With all block dimensions `1`, neither class has a uniform endpoint power
`0 ≤ α < k_* - 1`. Write `m = k_* + n`. A uniform endpoint power of either class is one for the
incomparable families in the first `k_*` factors, again with scalar factors, and the volume-one
rectangles of the volume-one rectangle example give `α ≥ k_* - 1` there
(`Zygmund.DyadicFamilies.EstimateImplications.incomparableEndpointLower`). For `k_* ≤ 1` there is no such `α`.
-/
theorem coordinateCountsEndpointLower_scalar :
    ∀ m : ℕ, 2 ≤ m → ∀ Λ : Set (ℕ × ℕ), IsPairRestriction m Λ →
      ∀ α : ℝ, 0 ≤ α → α < (incomparablePairsMax m Λ : ℝ) - 1 →
        ¬ UniformEndpoint (intersectingClass (fun _ : Fin m => (1 : ℕ)) Λ) α ∧
        ¬ UniformEndpoint (incomparablePairsClass (fun _ : Fin m => (1 : ℕ)) Λ) α := by
  intro m _ Λ hΛ α hα0 hα
  have hjm := incomparablePairsMax_le m Λ
  have hk : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a + b ≤ incomparablePairsMax m Λ → (a, b) ∈ Λ :=
    fun _ _ ha hb hab => mem_of_add_le_incomparablePairsMax ha hb hab
  revert hjm hk hα
  generalize incomparablePairsMax m Λ = j
  intro hα hjm hk
  obtain ⟨n, rfl⟩ : ∃ n, m = j + n := ⟨m - j, by omega⟩
  have hj2 : 2 ≤ j := by
    by_contra hj
    have hj1 : (j : ℝ) ≤ 1 := by exact_mod_cast (by omega : j ≤ 1)
    linarith
  exact ⟨fun hU => incomparableEndpointLower j hj2 α hα0 hα
      (uniformEndpoint_incomparable_of_intersectingClass hΛ hk hU),
    fun hU => incomparableEndpointLower j hj2 α hα0 hα
      (uniformEndpoint_incomparable_of_incomparablePairsClass hΛ hk hU)⟩

end Zygmund.DyadicFamilies.HalfOpen.Classification
