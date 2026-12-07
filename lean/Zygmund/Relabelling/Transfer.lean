module

public import Zygmund.Relabelling.Sparse
public import Zygmund.Relabelling.BestConstants

/-!
# Transfer of the estimates under generation relabelling

For a finite family `𝓕 ⊆ 𝒟_Γ`, choose exponents `c` at least the exponents of all members.
The grid rectangles with exponents `c` (`rootAt D c x`, the one containing `x`) partition the
space, and each member of `𝓕` lies in exactly one of them. On a root `Q`, the relabelling construction applied
to `𝓕_Q = {I ∈ 𝓕 : I ⊆ Q}` and a root `Q'` with exponents `κ(c)` gives `𝓕̃ ⊆ 𝒟_{κ(Γ)}` and
`π : Q' → Q` with `π_*(|Q'|⁻¹ dx|_{Q'}) = |Q|⁻¹ dx|_Q` and `M_{𝓕̃}(f ∘ π) = (M_{𝓕_Q} f) ∘ π`.
Thus `M_{𝓕_Q} f` on `Q` and `M_{𝓕̃}(|f| ∘ π)` on `Q'` have the same normalized distribution,
which transfers each estimate from `𝒟_{κ(Γ)}` to `𝓕_Q` with the same constant. Summing over
the roots gives the estimate for `𝓕`, and letting finite families increase to `𝒟_Γ` gives it
for `𝒟_Γ`.
-/

open BoxIntegral MeasureTheory
open scoped ENNReal Classical

@[expose] public section

noncomputable section

namespace Zygmund.DyadicFamilies.Relabelling

open Zygmund.RectangleGeometry Zygmund.Dyadic.Geometry Zygmund.Endpoint.Specification
open Zygmund.DyadicFamilies.Continuous

variable {m : ℕ} {d : Fin m → ℕ}

/-! ## Roots at fixed exponents -/

section Roots

variable (D : ∀ i, CubeGrid (d i))

/-- The grid rectangle with exponents `c` containing `x`. -/
def rootAt (c : Fin m → ℤ) (x : Point d) : Rectangle d :=
  fun i => cubeAt (D i) (c i) ((flattenCoordinates d).symm x i)

theorem rootAt_mem (c : Fin m → ℤ) (x : Point d) (i : Fin m) :
    rootAt D c x i ∈ (D i).cubes (c i) :=
  cubeAt_mem (D i) _ _

theorem mem_rootAt (c : Fin m → ℤ) (x : Point d) : x ∈ rectangle (rootAt D c x) :=
  (mem_rectangle_iff _ x).mpr fun i => mem_cubeAt (D i) _ _

/-- A grid rectangle with exponents `c` is the root of each of its points. -/
theorem rootAt_eq {c : Fin m → ℤ} {Q : Rectangle d} (hQ : ∀ i, Q i ∈ (D i).cubes (c i))
    {x : Point d} (hx : x ∈ rectangle Q) : rootAt D c x = Q :=
  funext fun i => cubeAt_eq (D i) (hQ i) ((mem_rectangle_iff Q x).mp hx i)

/-- A grid rectangle with exponents at most `c` lies in the root of each of its points. -/
theorem rectangle_subset_rootAt {c k : Fin m → ℤ} (hkc : ∀ i, k i ≤ c i) {R : Rectangle d}
    (hR : ∀ i, R i ∈ (D i).cubes (k i)) {x : Point d} (hx : x ∈ rectangle R) :
    rectangle R ⊆ rectangle (rootAt D c x) := by
  intro y hy
  refine (mem_rectangle_iff _ y).mpr fun i => ?_
  exact (D i).le_of_mem_of_mem (hR i) (rootAt_mem D c x i) (hkc i)
    ((mem_rectangle_iff R x).mp hx i) (mem_cubeAt (D i) _ _) ((mem_rectangle_iff R y).mp hy i)

/-- Distinct roots are disjoint. -/
theorem disjoint_rootAt {c : Fin m → ℤ} {x x' : Point d} (h : rootAt D c x ≠ rootAt D c x') :
    Disjoint (rectangle (rootAt D c x)) (rectangle (rootAt D c x')) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact disjoint_rectangle_of_factor i
    ((D i).pairwise_disjoint (c i) (rootAt_mem D c x i) (rootAt_mem D c x' i) hi)

end Roots

/-! ## Integrability on rectangles and localization of maximal functions -/

/-- A rectangle lies in the closed box with the same corners. -/
theorem rectangle_subset_Icc (R : Rectangle d) :
    rectangle R ⊆ Set.Icc
      (fun k => (R (finSigmaFinEquiv.symm k).1).lower (finSigmaFinEquiv.symm k).2)
      (fun k => (R (finSigmaFinEquiv.symm k).1).upper (finSigmaFinEquiv.symm k).2) := by
  intro y hy
  have h := fun k => hy (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2
  simp only [Sigma.eta, Equiv.apply_symm_apply] at h
  exact ⟨fun k => (h k).1.le, fun k => (h k).2⟩

/-- A locally integrable function is integrable on every rectangle. -/
theorem integrableOn_rectangle {f : Point d → ℝ} (hf : LocallyIntegrable f volume)
    (R : Rectangle d) : IntegrableOn f (rectangle R) volume :=
  (hf.integrableOn_isCompact isCompact_Icc).mono_set (rectangle_subset_Icc R)

/-- If every member of `G` lies in `A`, the maximal function over `G` only sees `f` on `A`. -/
theorem maximal_indicator {G : Set (Rectangle d)} {A : Set (Point d)}
    (hGA : ∀ R ∈ G, rectangle R ⊆ A) (f : Point d → ℝ) (x : Point d) :
    maximal G (A.indicator f) x = maximal G f x := by
  unfold maximal
  refine iSup_congr fun R => iSup_congr fun hR => iSup_congr fun _ => ?_
  congr 1
  refine setLIntegral_congr_fun (measurableSet_rectangle R) fun y hy => ?_
  rw [Set.indicator_of_mem (hGA R hR hy)]

/-- From normalized averages to integrals: `∫_{Q'} g ∘ π = |Q'| / |Q| · ∫_Q g`. -/
theorem lintegral_eq_of_div_eq {a b A B : ℝ≥0∞} (hA0 : A ≠ 0) (hAt : A ≠ ∞)
    (h : a / A = b / B) : a = A / B * b := by
  calc a = a / A * A := (ENNReal.div_mul_cancel hA0 hAt).symm
    _ = b / B * A := by rw [h]
    _ = A / B * b := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring

/-- The Orlicz integrand of the endpoint estimate is measurable. -/
theorem measurable_logOrlicz {f : Point d → ℝ} (hf : Measurable f) (α lam : ℝ) :
    Measurable fun x => ENNReal.ofReal (logOrliczReal α (|f x| / lam)) := by
  unfold logOrliczReal
  fun_prop

/-! ## The endpoint estimate on one root -/

/-- **The one-way relabelling estimate on one root, endpoint.** If `𝒟_{κ(Γ)}` satisfies the endpoint estimate
with power `α` and constant `C`, then so does every finite `𝓕_Q ⊆ 𝒟_Γ` of subrectangles of a
grid rectangle `Q`, on `Q`. -/
theorem endpoint_root (hd : ∀ i, 0 < d i) (D : ∀ i, CubeGrid (d i)) {Γ : Set (Fin m → ℤ)}
    {κ : Fin m → ℤ → ℤ} (hκ : ∀ i, StrictMono (κ i)) {α C : ℝ}
    (hT : EndpointBound volume rectangle
      (_root_.Zygmund.DyadicFamilies.scaleRectangles D (relabelTuple κ '' Γ)) α C)
    {c : Fin m → ℤ} {Q : Rectangle d} (hQ : ∀ i, Q i ∈ (D i).cubes (c i))
    {F : Set (Rectangle d)} (hF : F.Finite) (hFΓ : F ⊆ _root_.Zygmund.DyadicFamilies.scaleRectangles D Γ)
    (hFQ : ∀ I ∈ F, rectangle I ⊆ rectangle Q) {f : Point d → ℝ} (hfm : Measurable f)
    (hf : LocallyIntegrable f volume) {lam : ℝ} (hlam : 0 < lam) :
    volume (rectangle Q ∩ {x | ENNReal.ofReal lam < maximal F f x}) ≤
      ENNReal.ofReal C *
        ∫⁻ x in rectangle Q, ENNReal.ofReal (logOrliczReal α (|f x| / lam)) := by
  set Q' := rootAt D (relabelTuple κ c) 0 with hQ'def
  have hQ' : ∀ i, Q' i ∈ (D i).cubes (κ i (c i)) := rootAt_mem D (relabelTuple κ c) 0
  obtain ⟨F', π, _, hF'Γ, hF'Q', hπ, _, havg, hmax, _, _⟩ :=
    relabelling m d hd D Γ κ hκ Q Q' c hQ hQ' F hF hFΓ hFQ
  -- the averages identity as an identity of integrals
  have hA : ∀ g : Point d → ℝ≥0∞, Measurable g →
      ∫⁻ y in rectangle Q', g (π y) =
        volume (rectangle Q') / volume (rectangle Q) * ∫⁻ x in rectangle Q, g x :=
    fun g hg => lintegral_eq_of_div_eq (volume_rectangle_ne_zero Q')
      (volume_rectangle_ne_top Q') (havg g hg)
  set r := volume (rectangle Q') / volume (rectangle Q) with hr
  have hr0 : r ≠ 0 := ENNReal.div_ne_zero.mpr ⟨volume_rectangle_ne_zero Q',
    volume_rectangle_ne_top Q⟩
  have hrt : r ≠ ∞ := ENNReal.div_ne_top (volume_rectangle_ne_top Q')
    (volume_rectangle_ne_zero Q)
  -- the level set and its preimage
  set S := {x | ENNReal.ofReal lam < maximal F f x} with hSdef
  have hSm : MeasurableSet S :=
    measurableSet_lt measurable_const (measurable_setAverageMaximal hF.countable f)
  have hS : volume (rectangle Q' ∩ π ⁻¹' S) = r * volume (rectangle Q ∩ S) := by
    have h := hA (S.indicator 1) (measurable_one.indicator hSm)
    rw [lintegral_indicator_one hSm, Measure.restrict_apply hSm, Set.inter_comm S] at h
    rw [← h]
    have hfun : (fun y => S.indicator (1 : Point d → ℝ≥0∞) (π y)) =
        (π ⁻¹' S).indicator 1 := by
      funext y
      by_cases hy : π y ∈ S <;> simp [hy]
    rw [hfun, lintegral_indicator_one (hπ hSm), Measure.restrict_apply (hπ hSm),
      Set.inter_comm]
  -- the transported function, supported on `Q'`
  set fh := (rectangle Q').indicator (f ∘ π) with hfh
  have hfhm : Measurable fh := (hfm.comp hπ).indicator (measurableSet_rectangle Q')
  have hfint : ∫⁻ x, ENNReal.ofReal |fh x| =
      r * ∫⁻ x in rectangle Q, ENNReal.ofReal |f x| := by
    have h1 : (fun x => ENNReal.ofReal |fh x|) =
        (rectangle Q').indicator fun y => ENNReal.ofReal |f (π y)| := by
      funext x
      by_cases hx : x ∈ rectangle Q' <;> simp [hfh, hx]
    rw [h1, lintegral_indicator (measurableSet_rectangle Q')]
    exact hA (fun x => ENNReal.ofReal |f x|)
      (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hfm))
  have hfhli : LocallyIntegrable fh volume := by
    refine Integrable.locallyIntegrable ⟨hfhm.aestronglyMeasurable, ?_⟩
    have hQfin : ∫⁻ x in rectangle Q, ENNReal.ofReal |f x| < ∞ := by
      have := (integrableOn_rectangle hf Q).2
      simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs] using this
    show ∫⁻ x, ‖fh x‖ₑ < ∞
    simp only [Real.eNorm_eq_ofReal_abs]
    rw [hfint]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hrt) hQfin
  -- on `Q'`, the maximal function of `f ∘ π` over `𝓕̃` is bounded by that of `fh` over `𝒟_{κ(Γ)}`
  have hsub : rectangle Q' ∩ π ⁻¹' S ⊆
      {y | ENNReal.ofReal lam <
        setAverageMaximal volume rectangle
          (_root_.Zygmund.DyadicFamilies.scaleRectangles D (relabelTuple κ '' Γ)) fh y} := by
    rintro y ⟨hyQ', hyS⟩
    have h1 : maximal F f (π y) = maximal F' fh y := by
      rw [hfh, maximal_indicator hF'Q', hmax f hfm y hyQ']
    have h2 : maximal F' fh y ≤ setAverageMaximal volume rectangle
        (_root_.Zygmund.DyadicFamilies.scaleRectangles D (relabelTuple κ '' Γ)) fh y :=
      setAverageMaximal_mono volume rectangle hF'Γ fh y
    exact lt_of_lt_of_le (h1 ▸ hyS) h2
  -- the Orlicz integral transported back to `Q`
  have hΦ : ∫⁻ x, ENNReal.ofReal (logOrliczReal α (|fh x| / lam)) =
      r * ∫⁻ x in rectangle Q, ENNReal.ofReal (logOrliczReal α (|f x| / lam)) := by
    have h1 : (fun x => ENNReal.ofReal (logOrliczReal α (|fh x| / lam))) =
        (rectangle Q').indicator fun y => ENNReal.ofReal (logOrliczReal α (|f (π y)| / lam)) := by
      funext x
      by_cases hx : x ∈ rectangle Q' <;> simp [hfh, hx, logOrliczReal]
    rw [h1, lintegral_indicator (measurableSet_rectangle Q')]
    exact hA _ (measurable_logOrlicz hfm α lam)
  have hmain : r * volume (rectangle Q ∩ S) ≤
      r * (ENNReal.ofReal C *
        ∫⁻ x in rectangle Q, ENNReal.ofReal (logOrliczReal α (|f x| / lam))) := by
    rw [← hS]
    calc volume (rectangle Q' ∩ π ⁻¹' S)
        ≤ volume {y | ENNReal.ofReal lam < setAverageMaximal volume rectangle
            (_root_.Zygmund.DyadicFamilies.scaleRectangles D (relabelTuple κ '' Γ)) fh y} := measure_mono hsub
      _ ≤ ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (logOrliczReal α (|fh x| / lam)) :=
          hT fh hfhli lam hlam
      _ = r * (ENNReal.ofReal C *
            ∫⁻ x in rectangle Q, ENNReal.ofReal (logOrliczReal α (|f x| / lam))) := by
          rw [hΦ]; ring
  calc volume (rectangle Q ∩ S)
      = r⁻¹ * (r * volume (rectangle Q ∩ S)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hr0 hrt, one_mul]
    _ ≤ r⁻¹ * (r * (ENNReal.ofReal C *
          ∫⁻ x in rectangle Q, ENNReal.ofReal (logOrliczReal α (|f x| / lam)))) := by
        gcongr
    _ = ENNReal.ofReal C *
          ∫⁻ x in rectangle Q, ENNReal.ofReal (logOrliczReal α (|f x| / lam)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hr0 hrt, one_mul]

/-! ## The endpoint estimate for finite families and for `𝒟_Γ` -/

/-- A point of a rectangle: the upper corners of its factors. -/
def upperPoint (R : Rectangle d) : Point d := flattenCoordinates d fun i => (R i).upper

theorem upperPoint_mem (R : Rectangle d) : upperPoint R ∈ rectangle R := by
  rw [mem_rectangle_iff]
  intro i
  simp only [upperPoint, MeasurableEquiv.symm_apply_apply]
  exact (R i).upper_mem

/-- **The one-way relabelling estimate for a finite family, endpoint.** Sum the estimate of `endpoint_root` over
the roots containing the members of `𝓕`. -/
theorem endpoint_finite (hd : ∀ i, 0 < d i) (D : ∀ i, CubeGrid (d i)) {Γ : Set (Fin m → ℤ)}
    {κ : Fin m → ℤ → ℤ} (hκ : ∀ i, StrictMono (κ i)) {α C : ℝ}
    (hT : EndpointBound volume rectangle
      (_root_.Zygmund.DyadicFamilies.scaleRectangles D (relabelTuple κ '' Γ)) α C)
    {F : Set (Rectangle d)} (hF : F.Finite) (hFΓ : F ⊆ _root_.Zygmund.DyadicFamilies.scaleRectangles D Γ)
    {f : Point d → ℝ} (hfm : Measurable f) (hf : LocallyIntegrable f volume) {lam : ℝ}
    (hlam : 0 < lam) :
    volume {x | ENNReal.ofReal lam < maximal F f x} ≤
      ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (logOrliczReal α (|f x| / lam)) := by
  have hexp : ∀ I ∈ F, ∃ k : Fin m → ℤ, ∀ i, I i ∈ (D i).cubes (k i) := fun I hI => by
    obtain ⟨k, -, hk⟩ := hFΓ hI
    exact ⟨k, hk⟩
  choose! ex hex using hexp
  -- exponents at least those of every member
  set c : Fin m → ℤ := fun i => ∑ I ∈ hF.toFinset, |ex I i| with hcdef
  have hc : ∀ I ∈ F, ∀ i, ex I i ≤ c i := fun I hI i =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun I => |ex I i|)
      (fun _ _ => abs_nonneg _) (hF.mem_toFinset.mpr hI))
  set root : Rectangle d → Rectangle d := fun I => rootAt D c (upperPoint I) with hrootdef
  have hroot : ∀ I ∈ F, rectangle I ⊆ rectangle (root I) := fun I hI =>
    rectangle_subset_rootAt D (hc I hI) (hex I hI) (upperPoint_mem I)
  set Rs := hF.toFinset.image root with hRs
  -- the level set is covered by the level sets on the roots
  have hsub : {x | ENNReal.ofReal lam < maximal F f x} ⊆
      ⋃ Q ∈ Rs, (rectangle Q ∩
        {x | ENNReal.ofReal lam < maximal {I | I ∈ F ∧ rectangle I ⊆ rectangle Q} f x}) := by
    intro x hx
    simp only [Set.mem_ofPred_eq, maximal, lt_iSup_iff] at hx
    obtain ⟨I, hI, hxI, hlt⟩ := hx
    refine Set.mem_iUnion₂.mpr ⟨root I, Finset.mem_image_of_mem root (hF.mem_toFinset.mpr hI),
      hroot I hI hxI, ?_⟩
    show ENNReal.ofReal lam < maximal {J | J ∈ F ∧ rectangle J ⊆ rectangle (root I)} f x
    unfold maximal
    exact lt_of_lt_of_le hlt (le_iSup₂_of_le I ⟨hI, hroot I hI⟩ (le_iSup_of_le hxI le_rfl))
  have hdisj : (↑Rs : Set (Rectangle d)).PairwiseDisjoint rectangle := by
    intro Q hQ Q' hQ' hne
    obtain ⟨I, -, rfl⟩ := Finset.mem_image.mp hQ
    obtain ⟨I', -, rfl⟩ := Finset.mem_image.mp hQ'
    exact disjoint_rootAt D hne
  calc volume {x | ENNReal.ofReal lam < maximal F f x}
      ≤ volume (⋃ Q ∈ Rs, (rectangle Q ∩
          {x | ENNReal.ofReal lam < maximal {I | I ∈ F ∧ rectangle I ⊆ rectangle Q} f x})) :=
        measure_mono hsub
    _ ≤ ∑ Q ∈ Rs, volume (rectangle Q ∩
          {x | ENNReal.ofReal lam < maximal {I | I ∈ F ∧ rectangle I ⊆ rectangle Q} f x}) :=
        measure_biUnion_finset_le Rs _
    _ ≤ ∑ Q ∈ Rs, ENNReal.ofReal C *
          ∫⁻ x in rectangle Q, ENNReal.ofReal (logOrliczReal α (|f x| / lam)) := by
        refine Finset.sum_le_sum fun Q hQ => ?_
        obtain ⟨I, -, rfl⟩ := Finset.mem_image.mp hQ
        exact endpoint_root hd D hκ hT (fun i => rootAt_mem D c _ i)
          (Set.Finite.subset hF (t := {J | J ∈ F ∧ rectangle J ⊆ rectangle (root I)})
            fun J hJ => hJ.1)
          (fun J (hJ : J ∈ F ∧ rectangle J ⊆ rectangle (root I)) => hFΓ hJ.1)
          (fun J (hJ : J ∈ F ∧ rectangle J ⊆ rectangle (root I)) => hJ.2) hfm hf hlam
    _ = ENNReal.ofReal C * ∫⁻ x in ⋃ Q ∈ Rs, rectangle Q,
          ENNReal.ofReal (logOrliczReal α (|f x| / lam)) := by
        rw [← Finset.mul_sum, lintegral_biUnion_finset hdisj
          (fun Q _ => measurableSet_rectangle Q)]
    _ ≤ ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (logOrliczReal α (|f x| / lam)) := by
        gcongr
        exact Measure.restrict_le_self

/-- Level sets of the maximal function over a countable family are the increasing unions of
those over its finite subfamilies; a bound for all finite subfamilies passes to the family. -/
theorem level_set_le_of_finite {G : Set (Rectangle d)} (hG : G.Countable) (f : Point d → ℝ)
    (lam B : ℝ≥0∞)
    (h : ∀ F : Set (Rectangle d), F.Finite → F ⊆ G → volume {x | lam < maximal F f x} ≤ B) :
    volume {x | lam < setAverageMaximal volume rectangle G f x} ≤ B := by
  set T := {t : Set (Rectangle d) | t.Finite ∧ t ⊆ G}
  have : Countable T := (Set.countable_ofPred_finite_subset hG).to_subtype
  have hU : {x | lam < setAverageMaximal volume rectangle G f x} =
      ⋃ t : T, {x | lam < maximal t.1 f x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hx
      unfold setAverageMaximal at hx
      obtain ⟨R, hx⟩ := lt_iSup_iff.mp hx
      obtain ⟨hR, hx⟩ := lt_iSup_iff.mp hx
      refine ⟨⟨{R}, Set.finite_singleton R, Set.singleton_subset_iff.mpr hR⟩, ?_⟩
      unfold maximal
      exact lt_of_lt_of_le hx (le_iSup₂_of_le R (Set.mem_singleton R) le_rfl)
    · rintro ⟨t, ht⟩
      exact lt_of_lt_of_le ht (setAverageMaximal_mono volume rectangle t.2.2 f x)
  rw [hU, Directed.measure_iUnion]
  · exact iSup_le fun t => h t.1 t.2.1 t.2.2
  · intro t₁ t₂
    refine ⟨⟨t₁.1 ∪ t₂.1, t₁.2.1.union t₂.2.1, Set.union_subset t₁.2.2 t₂.2.2⟩, ?_, ?_⟩
    · intro x hx
      exact lt_of_lt_of_le hx (setAverageMaximal_mono volume rectangle Set.subset_union_left f x)
    · intro x hx
      exact lt_of_lt_of_le hx (setAverageMaximal_mono volume rectangle Set.subset_union_right f x)

/-- Averages, and hence maximal functions, do not see changes of `f` on null sets. -/
theorem setAverageMaximal_congr_ae {G : Set (Rectangle d)} {f g : Point d → ℝ}
    (hfg : f =ᵐ[volume] g) (x : Point d) :
    setAverageMaximal volume rectangle G f x = setAverageMaximal volume rectangle G g x := by
  unfold setAverageMaximal
  refine iSup_congr fun R => iSup_congr fun _ => iSup_congr fun _ => ?_
  congr 1
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hfg] with y hy
  rw [hy]

/-- **The one-way relabelling estimate, endpoint.** -/
theorem endpoint_transfer (hd : ∀ i, 0 < d i) (D : ∀ i, CubeGrid (d i)) {Γ : Set (Fin m → ℤ)}
    {κ : Fin m → ℤ → ℤ} (hκ : ∀ i, StrictMono (κ i)) {α C : ℝ}
    (hT : EndpointBound volume rectangle
      (_root_.Zygmund.DyadicFamilies.scaleRectangles D (relabelTuple κ '' Γ)) α C) :
    EndpointBound volume rectangle (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) α C := by
  intro f hf lam hlam
  -- a measurable representative
  set f₀ := hf.aestronglyMeasurable.aemeasurable.mk f with hf₀
  have hf₀m : Measurable f₀ := hf.aestronglyMeasurable.aemeasurable.measurable_mk
  have hff₀ : f =ᵐ[volume] f₀ := hf.aestronglyMeasurable.aemeasurable.ae_eq_mk
  have hf₀ : LocallyIntegrable f₀ volume := hf.congr hff₀
  have hlevel : {x | ENNReal.ofReal lam <
      setAverageMaximal volume rectangle (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) f x} =
      {x | ENNReal.ofReal lam <
        setAverageMaximal volume rectangle (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) f₀ x} := by
    ext x
    simp only [Set.mem_ofPred_eq, setAverageMaximal_congr_ae hff₀ x]
  have hint : ∫⁻ x, ENNReal.ofReal (logOrliczReal α (|f x| / lam)) =
      ∫⁻ x, ENNReal.ofReal (logOrliczReal α (|f₀ x| / lam)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hff₀] with x hx
    rw [hx]
  rw [hlevel, hint]
  exact level_set_le_of_finite (scaleRectangles_countable D Γ) f₀ _ _
    fun F hF hFG => endpoint_finite hd D hκ hT hF hFG hf₀m hf₀ hlam

/-! ## The `L^p` estimate -/

/-- The `L^p` bound in integral form: `∫ (M_G g)^p ≤ C^p ∫ |g|^p` for measurable `g`. -/
theorem lpBound_lintegral {G : Set (Rectangle d)} (hG : G.Countable) {p C : ℝ} (hp : 1 < p)
    (hT : LpMaximalBound G p C) {g : Point d → ℝ} (hg : Measurable g) :
    ∫⁻ x, setAverageMaximal volume rectangle G g x ^ p ≤
      ENNReal.ofReal C ^ p * ∫⁻ x, ENNReal.ofReal |g x| ^ p := by
  have hp0 : (0 : ℝ) < p := by linarith
  have h := hT g hg.aemeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp0)
      ENNReal.ofReal_ne_top (measurable_setAverageMaximal hG g).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp0)
      ENNReal.ofReal_ne_top hg.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le] at h
  simp only [eNorm_eq_self, Real.eNorm_eq_ofReal_abs] at h
  calc ∫⁻ x, setAverageMaximal volume rectangle G g x ^ p
      = ((∫⁻ x, setAverageMaximal volume rectangle G g x ^ p) ^ (1 / p)) ^ p := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    _ ≤ (ENNReal.ofReal C * (∫⁻ x, ENNReal.ofReal |g x| ^ p) ^ (1 / p)) ^ p :=
        ENNReal.rpow_le_rpow h hp0.le
    _ = ENNReal.ofReal C ^ p * ∫⁻ x, ENNReal.ofReal |g x| ^ p := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp0.ne', ENNReal.rpow_one]

/-- **The one-way relabelling estimate on one root, `L^p`.** -/
theorem lp_root (hd : ∀ i, 0 < d i) (D : ∀ i, CubeGrid (d i)) {Γ : Set (Fin m → ℤ)}
    {κ : Fin m → ℤ → ℤ} (hκ : ∀ i, StrictMono (κ i)) {p C : ℝ} (hp : 1 < p)
    (hT : LpMaximalBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D (relabelTuple κ '' Γ)) p C)
    {c : Fin m → ℤ} {Q : Rectangle d} (hQ : ∀ i, Q i ∈ (D i).cubes (c i))
    {F : Set (Rectangle d)} (hF : F.Finite) (hFΓ : F ⊆ _root_.Zygmund.DyadicFamilies.scaleRectangles D Γ)
    (hFQ : ∀ I ∈ F, rectangle I ⊆ rectangle Q) {f : Point d → ℝ} (hfm : Measurable f) :
    ∫⁻ x in rectangle Q, maximal F f x ^ p ≤
      ENNReal.ofReal C ^ p * ∫⁻ x in rectangle Q, ENNReal.ofReal |f x| ^ p := by
  have hp0 : (0 : ℝ) < p := by linarith
  set Q' := rootAt D (relabelTuple κ c) 0 with hQ'def
  have hQ' : ∀ i, Q' i ∈ (D i).cubes (κ i (c i)) := rootAt_mem D (relabelTuple κ c) 0
  obtain ⟨F', π, _, hF'Γ, hF'Q', hπ, _, havg, hmax, _, _⟩ :=
    relabelling m d hd D Γ κ hκ Q Q' c hQ hQ' F hF hFΓ hFQ
  have hA : ∀ g : Point d → ℝ≥0∞, Measurable g →
      ∫⁻ y in rectangle Q', g (π y) =
        volume (rectangle Q') / volume (rectangle Q) * ∫⁻ x in rectangle Q, g x :=
    fun g hg => lintegral_eq_of_div_eq (volume_rectangle_ne_zero Q')
      (volume_rectangle_ne_top Q') (havg g hg)
  set r := volume (rectangle Q') / volume (rectangle Q) with hr
  have hr0 : r ≠ 0 := ENNReal.div_ne_zero.mpr ⟨volume_rectangle_ne_zero Q',
    volume_rectangle_ne_top Q⟩
  have hrt : r ≠ ∞ := ENNReal.div_ne_top (volume_rectangle_ne_top Q')
    (volume_rectangle_ne_zero Q)
  set G' := _root_.Zygmund.DyadicFamilies.scaleRectangles D (relabelTuple κ '' Γ) with hG'
  set fh := (rectangle Q').indicator (f ∘ π) with hfh
  have hfhm : Measurable fh := (hfm.comp hπ).indicator (measurableSet_rectangle Q')
  have hMm : Measurable fun x => maximal F f x ^ p :=
    (measurable_setAverageMaximal hF.countable f).pow_const p
  have hM'm : Measurable fun y => setAverageMaximal volume rectangle G' fh y ^ p :=
    (measurable_setAverageMaximal (scaleRectangles_countable D _) fh).pow_const p
  have hfp : ∫⁻ x, ENNReal.ofReal |fh x| ^ p =
      r * ∫⁻ x in rectangle Q, ENNReal.ofReal |f x| ^ p := by
    have h1 : (fun x => ENNReal.ofReal |fh x| ^ p) =
        (rectangle Q').indicator fun y => ENNReal.ofReal |f (π y)| ^ p := by
      funext x
      by_cases hx : x ∈ rectangle Q' <;> simp [hfh, hx, ENNReal.zero_rpow_of_pos hp0]
    rw [h1, lintegral_indicator (measurableSet_rectangle Q')]
    exact hA (fun x => ENNReal.ofReal |f x| ^ p)
      ((ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hfm)).pow_const p)
  have hmain : r * ∫⁻ x in rectangle Q, maximal F f x ^ p ≤
      r * (ENNReal.ofReal C ^ p * ∫⁻ x in rectangle Q, ENNReal.ofReal |f x| ^ p) := by
    rw [← hA _ hMm]
    calc ∫⁻ y in rectangle Q', maximal F f (π y) ^ p
        ≤ ∫⁻ y in rectangle Q', setAverageMaximal volume rectangle G' fh y ^ p := by
          refine setLIntegral_mono hM'm fun y hy => ?_
          have h1 : maximal F f (π y) = maximal F' fh y := by
            rw [hfh, maximal_indicator hF'Q', hmax f hfm y hy]
          rw [h1]
          exact ENNReal.rpow_le_rpow (setAverageMaximal_mono volume rectangle hF'Γ fh y) hp0.le
      _ ≤ ∫⁻ y, setAverageMaximal volume rectangle G' fh y ^ p := setLIntegral_le_lintegral _ _
      _ ≤ ENNReal.ofReal C ^ p * ∫⁻ x, ENNReal.ofReal |fh x| ^ p :=
          lpBound_lintegral (scaleRectangles_countable D _) hp hT hfhm
      _ = r * (ENNReal.ofReal C ^ p * ∫⁻ x in rectangle Q, ENNReal.ofReal |f x| ^ p) := by
          rw [hfp]; ring
  calc ∫⁻ x in rectangle Q, maximal F f x ^ p
      = r⁻¹ * (r * ∫⁻ x in rectangle Q, maximal F f x ^ p) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hr0 hrt, one_mul]
    _ ≤ r⁻¹ * (r * (ENNReal.ofReal C ^ p * ∫⁻ x in rectangle Q, ENNReal.ofReal |f x| ^ p)) := by
        gcongr
    _ = ENNReal.ofReal C ^ p * ∫⁻ x in rectangle Q, ENNReal.ofReal |f x| ^ p := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hr0 hrt, one_mul]

/-- On a root `Q` with exponents `c`, the maximal function over a family of grid rectangles
with exponents at most `c` equals that over its members contained in `Q`. -/
theorem maximal_eq_on_root (D : ∀ i, CubeGrid (d i)) {c : Fin m → ℤ} {Q : Rectangle d}
    (hQ : ∀ i, Q i ∈ (D i).cubes (c i)) {F : Set (Rectangle d)}
    (hFc : ∀ R ∈ F, ∃ k : Fin m → ℤ, (∀ i, R i ∈ (D i).cubes (k i)) ∧ ∀ i, k i ≤ c i)
    (f : Point d → ℝ) {x : Point d} (hx : x ∈ rectangle Q) :
    maximal F f x = maximal {R | R ∈ F ∧ rectangle R ⊆ rectangle Q} f x := by
  apply le_antisymm
  · unfold maximal
    refine iSup₂_le fun R hR => iSup_le fun hxR => ?_
    obtain ⟨k, hk, hkc⟩ := hFc R hR
    have hsub := rectangle_subset_rootAt D hkc hk hxR
    rw [rootAt_eq D hQ hx] at hsub
    exact le_iSup₂_of_le R ⟨hR, hsub⟩ (le_iSup_of_le hxR le_rfl)
  · exact setAverageMaximal_mono volume rectangle
      (G := {R | R ∈ F ∧ rectangle R ⊆ rectangle Q}) (fun R hR => hR.1) f x

/-- **The one-way relabelling estimate for a finite family, `L^p`**, in integral form. -/
theorem lp_finite (hd : ∀ i, 0 < d i) (D : ∀ i, CubeGrid (d i)) {Γ : Set (Fin m → ℤ)}
    {κ : Fin m → ℤ → ℤ} (hκ : ∀ i, StrictMono (κ i)) {p C : ℝ} (hp : 1 < p)
    (hT : LpMaximalBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D (relabelTuple κ '' Γ)) p C)
    {F : Set (Rectangle d)} (hF : F.Finite) (hFΓ : F ⊆ _root_.Zygmund.DyadicFamilies.scaleRectangles D Γ)
    {f : Point d → ℝ} (hfm : Measurable f) :
    ∫⁻ x, maximal F f x ^ p ≤ ENNReal.ofReal C ^ p * ∫⁻ x, ENNReal.ofReal |f x| ^ p := by
  have hp0 : (0 : ℝ) < p := by linarith
  have hexp : ∀ I ∈ F, ∃ k : Fin m → ℤ, ∀ i, I i ∈ (D i).cubes (k i) := fun I hI => by
    obtain ⟨k, -, hk⟩ := hFΓ hI
    exact ⟨k, hk⟩
  choose! ex hex using hexp
  set c : Fin m → ℤ := fun i => ∑ I ∈ hF.toFinset, |ex I i| with hcdef
  have hc : ∀ I ∈ F, ∀ i, ex I i ≤ c i := fun I hI i =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun I => |ex I i|)
      (fun _ _ => abs_nonneg _) (hF.mem_toFinset.mpr hI))
  have hFc : ∀ R ∈ F, ∃ k : Fin m → ℤ, (∀ i, R i ∈ (D i).cubes (k i)) ∧ ∀ i, k i ≤ c i :=
    fun R hR => ⟨ex R, hex R hR, hc R hR⟩
  set root : Rectangle d → Rectangle d := fun I => rootAt D c (upperPoint I) with hrootdef
  have hroot : ∀ I ∈ F, rectangle I ⊆ rectangle (root I) := fun I hI =>
    rectangle_subset_rootAt D (hc I hI) (hex I hI) (upperPoint_mem I)
  set Rs := hF.toFinset.image root with hRs
  have hdisj : (↑Rs : Set (Rectangle d)).PairwiseDisjoint rectangle := by
    intro Q hQ Q' hQ' hne
    obtain ⟨I, -, rfl⟩ := Finset.mem_image.mp hQ
    obtain ⟨I', -, rfl⟩ := Finset.mem_image.mp hQ'
    exact disjoint_rootAt D hne
  -- the maximal function vanishes off the roots
  have hsupp : Function.support (fun x => maximal F f x ^ p) ⊆ ⋃ Q ∈ Rs, rectangle Q := by
    intro x hx
    by_contra hxn
    have h0 : maximal F f x = 0 := by
      unfold maximal
      refine le_antisymm (iSup₂_le fun I hI => iSup_le fun hxI => ?_) bot_le
      exact absurd (Set.mem_iUnion₂.mpr ⟨root I,
        Finset.mem_image_of_mem root (hF.mem_toFinset.mpr hI), hroot I hI hxI⟩) hxn
    exact hx (by simp only [h0, ENNReal.zero_rpow_of_pos hp0])
  calc ∫⁻ x, maximal F f x ^ p
      = ∫⁻ x in ⋃ Q ∈ Rs, rectangle Q, maximal F f x ^ p :=
        (setLIntegral_eq_of_support_subset hsupp).symm
    _ = ∑ Q ∈ Rs, ∫⁻ x in rectangle Q, maximal F f x ^ p :=
        lintegral_biUnion_finset hdisj (fun Q _ => measurableSet_rectangle Q) _
    _ = ∑ Q ∈ Rs, ∫⁻ x in rectangle Q,
          maximal {R | R ∈ F ∧ rectangle R ⊆ rectangle Q} f x ^ p := by
        refine Finset.sum_congr rfl fun Q hQ => ?_
        obtain ⟨I, -, rfl⟩ := Finset.mem_image.mp hQ
        refine setLIntegral_congr_fun (measurableSet_rectangle _) fun x hx => ?_
        rw [maximal_eq_on_root D (fun i => rootAt_mem D c _ i) hFc f hx]
    _ ≤ ∑ Q ∈ Rs, ENNReal.ofReal C ^ p * ∫⁻ x in rectangle Q, ENNReal.ofReal |f x| ^ p := by
        refine Finset.sum_le_sum fun Q hQ => ?_
        obtain ⟨I, -, rfl⟩ := Finset.mem_image.mp hQ
        exact lp_root hd D hκ hp hT (fun i => rootAt_mem D c _ i)
          (Set.Finite.subset hF (t := {J | J ∈ F ∧ rectangle J ⊆ rectangle (root I)})
            fun J hJ => hJ.1)
          (fun J (hJ : J ∈ F ∧ rectangle J ⊆ rectangle (root I)) => hFΓ hJ.1)
          (fun J (hJ : J ∈ F ∧ rectangle J ⊆ rectangle (root I)) => hJ.2) hfm
    _ = ENNReal.ofReal C ^ p * ∫⁻ x in ⋃ Q ∈ Rs, rectangle Q, ENNReal.ofReal |f x| ^ p := by
        rw [← Finset.mul_sum, lintegral_biUnion_finset hdisj
          (fun Q _ => measurableSet_rectangle Q)]
    _ ≤ ENNReal.ofReal C ^ p * ∫⁻ x, ENNReal.ofReal |f x| ^ p := by
        gcongr
        exact Measure.restrict_le_self

/-- **The one-way relabelling estimate, `L^p`.** -/
theorem lp_transfer (hd : ∀ i, 0 < d i) (D : ∀ i, CubeGrid (d i)) {Γ : Set (Fin m → ℤ)}
    {κ : Fin m → ℤ → ℤ} (hκ : ∀ i, StrictMono (κ i)) {p C : ℝ} (hp : 1 < p)
    (hT : LpMaximalBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D (relabelTuple κ '' Γ)) p C) :
    LpMaximalBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) p C := by
  have hp0 : (0 : ℝ) < p := by linarith
  set G := _root_.Zygmund.DyadicFamilies.scaleRectangles D Γ with hG
  have hGc : G.Countable := scaleRectangles_countable D Γ
  intro f hf
  set f₀ := hf.mk f with hf₀
  have hf₀m : Measurable f₀ := hf.measurable_mk
  have hff₀ : f =ᵐ[volume] f₀ := hf.ae_eq_mk
  have hM : setAverageMaximal volume rectangle G f = setAverageMaximal volume rectangle G f₀ :=
    funext fun x => setAverageMaximal_congr_ae hff₀ x
  rw [hM, eLpNorm_congr_ae hff₀]
  -- the integral bound for `𝒟_Γ`, by exhaustion with finite subfamilies
  set T := {t : Set (Rectangle d) | t.Finite ∧ t ⊆ G}
  have : Countable T := (Set.countable_ofPred_finite_subset hGc).to_subtype
  have hsup : ∀ x, setAverageMaximal volume rectangle G f₀ x ^ p =
      ⨆ t : T, maximal t.1 f₀ x ^ p := by
    intro x
    have hx : setAverageMaximal volume rectangle G f₀ x = ⨆ t : T, maximal t.1 f₀ x := by
      apply le_antisymm
      · unfold setAverageMaximal
        refine iSup₂_le fun R hR => iSup_le fun hxR => ?_
        refine le_iSup_of_le ⟨{R}, Set.finite_singleton R, Set.singleton_subset_iff.mpr hR⟩ ?_
        unfold maximal
        exact le_iSup₂_of_le R (Set.mem_singleton R) (le_iSup_of_le hxR le_rfl)
      · exact iSup_le fun t => setAverageMaximal_mono volume rectangle t.2.2 f₀ x
    rw [hx]
    exact (ENNReal.monotone_rpow_of_nonneg hp0.le).map_iSup_of_continuousAt
      (ENNReal.continuous_rpow_const.continuousAt) (ENNReal.zero_rpow_of_pos hp0)
  have hint : ∫⁻ x, setAverageMaximal volume rectangle G f₀ x ^ p ≤
      ENNReal.ofReal C ^ p * ∫⁻ x, ENNReal.ofReal |f₀ x| ^ p := by
    simp_rw [hsup]
    rw [lintegral_iSup_directed]
    · exact iSup_le fun t => lp_finite hd D hκ hp hT t.2.1 t.2.2 hf₀m
    · exact fun t => ((measurable_setAverageMaximal t.2.1.countable f₀).pow_const p).aemeasurable
    · intro t₁ t₂
      refine ⟨⟨t₁.1 ∪ t₂.1, t₁.2.1.union t₂.2.1, Set.union_subset t₁.2.2 t₂.2.2⟩, ?_, ?_⟩
      · exact fun x => ENNReal.rpow_le_rpow
          (setAverageMaximal_mono volume rectangle Set.subset_union_left f₀ x) hp0.le
      · exact fun x => ENNReal.rpow_le_rpow
          (setAverageMaximal_mono volume rectangle Set.subset_union_right f₀ x) hp0.le
  -- back to `L^p` norms
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp0)
      ENNReal.ofReal_ne_top (measurable_setAverageMaximal hGc f₀).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp0)
      ENNReal.ofReal_ne_top hf₀m.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  simp only [eNorm_eq_self, Real.eNorm_eq_ofReal_abs]
  calc (∫⁻ x, setAverageMaximal volume rectangle G f₀ x ^ p) ^ (1 / p)
      ≤ (ENNReal.ofReal C ^ p * ∫⁻ x, ENNReal.ofReal |f₀ x| ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hint (by positivity)
    _ = ENNReal.ofReal C * (∫⁻ x, ENNReal.ofReal |f₀ x| ^ p) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

/-! ## The sparse overlap estimate -/

/-- The overlap function of a finite family is measurable. -/
theorem measurable_overlap {H : Set (Rectangle d)} (hH : H.Finite) :
    Measurable (overlap H) := by
  have := hH.fintype
  unfold overlap
  simp_rw [tsum_fintype]
  exact Finset.measurable_sum _ fun R _ =>
    measurable_const.indicator (measurableSet_rectangle R.1)

/-- The overlap function of a finite family takes natural values. -/
theorem overlap_mem_range_natCast {H : Set (Rectangle d)} (hH : H.Finite) (x : Point d) :
    overlap H x ∈ Set.range (fun n : ℕ => (n : ℝ≥0∞)) := by
  have := hH.fintype
  refine ⟨∑ R : H, if x ∈ rectangle R.1 then 1 else 0, ?_⟩
  simp only [overlap, tsum_fintype, Nat.cast_sum]
  refine Finset.sum_congr rfl fun R _ => ?_
  by_cases hx : x ∈ rectangle R.1 <;> simp [hx]

/-- For a finite family and any `ω`, the function `ω ∘ h_H` is measurable, since `h_H` is
measurable with countably many values. -/
theorem measurable_comp_overlap {H : Set (Rectangle d)} (hH : H.Finite) (ω : ℝ≥0∞ → ℝ≥0∞) :
    Measurable fun x => ω (overlap H x) := by
  intro S _
  have hpre : (fun x => ω (overlap H x)) ⁻¹' S =
      overlap H ⁻¹' (ω ⁻¹' S ∩ Set.range (fun n : ℕ => (n : ℝ≥0∞))) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_inter_iff]
    exact ⟨fun h => ⟨h, overlap_mem_range_natCast hH x⟩, fun h => h.1⟩
  rw [hpre]
  exact measurable_overlap hH
    ((Set.countable_range _).mono Set.inter_subset_right).measurableSet

/-- A point lies in the shadow exactly when the overlap there is positive. -/
theorem mem_shadow_iff_overlap_ne_zero (G : Set (Rectangle d)) (x : Point d) :
    x ∈ shadow G ↔ overlap G x ≠ 0 := by
  constructor
  · intro hx h0
    obtain ⟨R, hxR⟩ := Set.mem_iUnion.mp hx
    have := (tsum_eq_zero_iff.mp h0) R
    simp [hxR] at this
  · intro h
    by_contra hn
    apply h
    refine tsum_eq_zero_iff.mpr fun R => ?_
    have hxR : x ∉ rectangle R.1 := fun hx => hn (Set.mem_iUnion.mpr ⟨R, hx⟩)
    simp [hxR]

theorem measurableSet_shadow {H : Set (Rectangle d)} (hH : H.Countable) :
    MeasurableSet (shadow H) := by
  have := hH.to_subtype
  exact MeasurableSet.iUnion fun R => measurableSet_rectangle R.1

/-- Sparseness passes to subfamilies. -/
theorem Sparse.mono' {eta : ℝ} {H H' : Set (Rectangle d)} (h : H' ⊆ H) (hs : Sparse eta H) :
    Sparse eta H' := by
  obtain ⟨E, hE, hdisj⟩ := hs
  exact ⟨E, fun R hR => hE R (h hR), hdisj.mono h⟩

/-- **The one-way relabelling estimate on one root, sparse overlap.** -/
theorem sparse_root (hd : ∀ i, 0 < d i) (D : ∀ i, CubeGrid (d i)) {Γ : Set (Fin m → ℤ)}
    {κ : Fin m → ℤ → ℤ} (hκ : ∀ i, StrictMono (κ i)) {eta : ℝ} {ω : ℝ≥0∞ → ℝ≥0∞} {C : ℝ}
    (hT : SparseOverlapBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D (relabelTuple κ '' Γ)) eta ω C)
    {c : Fin m → ℤ} {Q : Rectangle d} (hQ : ∀ i, Q i ∈ (D i).cubes (c i))
    {H : Set (Rectangle d)} (hH : H.Finite) (hHΓ : H ⊆ _root_.Zygmund.DyadicFamilies.scaleRectangles D Γ)
    (hHQ : ∀ I ∈ H, rectangle I ⊆ rectangle Q) (hsp : Sparse eta H) :
    ∫⁻ x in shadow H, ω (overlap H x) ≤ ENNReal.ofReal C * volume (shadow H) := by
  set Q' := rootAt D (relabelTuple κ c) 0 with hQ'def
  have hQ' : ∀ i, Q' i ∈ (D i).cubes (κ i (c i)) := rootAt_mem D (relabelTuple κ c) 0
  obtain ⟨H', π, hH'fin, hH'Γ, hH'Q', hπ, _, havg, _, hovl, hsp'⟩ :=
    relabelling m d hd D Γ κ hκ Q Q' c hQ hQ' H hH hHΓ hHQ
  have hA : ∀ g : Point d → ℝ≥0∞, Measurable g →
      ∫⁻ y in rectangle Q', g (π y) =
        volume (rectangle Q') / volume (rectangle Q) * ∫⁻ x in rectangle Q, g x :=
    fun g hg => lintegral_eq_of_div_eq (volume_rectangle_ne_zero Q')
      (volume_rectangle_ne_top Q') (havg g hg)
  set r := volume (rectangle Q') / volume (rectangle Q) with hr
  have hr0 : r ≠ 0 := ENNReal.div_ne_zero.mpr ⟨volume_rectangle_ne_zero Q',
    volume_rectangle_ne_top Q⟩
  have hrt : r ≠ ∞ := ENNReal.div_ne_top (volume_rectangle_ne_top Q')
    (volume_rectangle_ne_zero Q)
  have hshQ : shadow H ⊆ rectangle Q := Set.iUnion_subset fun R => hHQ R.1 R.2
  have hshQ' : shadow H' ⊆ rectangle Q' := Set.iUnion_subset fun R => hH'Q' R.1 R.2
  have hiff : ∀ y ∈ rectangle Q', y ∈ shadow H' ↔ π y ∈ shadow H := fun y hy => by
    rw [mem_shadow_iff_overlap_ne_zero, mem_shadow_iff_overlap_ne_zero, hovl y hy]
  -- transport of `∫_{sh} w(h)` for every `w`
  have htrans : ∀ w : ℝ≥0∞ → ℝ≥0∞,
      ∫⁻ y in shadow H', w (overlap H' y) = r * ∫⁻ x in shadow H, w (overlap H x) := by
    intro w
    have hu : Measurable ((shadow H).indicator fun x => w (overlap H x)) :=
      (measurable_comp_overlap hH w).indicator (measurableSet_shadow hH.countable)
    calc ∫⁻ y in shadow H', w (overlap H' y)
        = ∫⁻ y, (shadow H').indicator (fun y => w (overlap H' y)) y :=
          (lintegral_indicator (measurableSet_shadow hH'fin.countable) _).symm
      _ = ∫⁻ y in rectangle Q', (shadow H').indicator (fun y => w (overlap H' y)) y :=
          (setLIntegral_eq_of_support_subset
            ((Set.support_indicator_subset).trans hshQ')).symm
      _ = ∫⁻ y in rectangle Q', (shadow H).indicator (fun x => w (overlap H x)) (π y) := by
          refine setLIntegral_congr_fun (measurableSet_rectangle Q') fun y hy => ?_
          by_cases hs : π y ∈ shadow H
          · rw [Set.indicator_of_mem ((hiff y hy).mpr hs), Set.indicator_of_mem hs, hovl y hy]
          · rw [Set.indicator_of_notMem (mt (hiff y hy).mp hs), Set.indicator_of_notMem hs]
      _ = r * ∫⁻ x in rectangle Q, (shadow H).indicator (fun x => w (overlap H x)) x :=
          hA _ hu
      _ = r * ∫⁻ x, (shadow H).indicator (fun x => w (overlap H x)) x := by
          rw [setLIntegral_eq_of_support_subset
            ((Set.support_indicator_subset).trans hshQ)]
      _ = r * ∫⁻ x in shadow H, w (overlap H x) := by
          rw [lintegral_indicator (measurableSet_shadow hH.countable)]
  have hvol : volume (shadow H') = r * volume (shadow H) := by
    have h := htrans fun _ => 1
    simpa only [lintegral_const, Measure.restrict_apply_univ, mul_one, one_mul] using h
  have hb := hT H' hH'Γ hH'fin (hsp' eta hsp)
  rw [htrans ω, hvol] at hb
  calc ∫⁻ x in shadow H, ω (overlap H x)
      = r⁻¹ * (r * ∫⁻ x in shadow H, ω (overlap H x)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hr0 hrt, one_mul]
    _ ≤ r⁻¹ * (ENNReal.ofReal C * (r * volume (shadow H))) := by gcongr
    _ = ENNReal.ofReal C * volume (shadow H) := by
        rw [mul_left_comm, ← mul_assoc r⁻¹ r, ENNReal.inv_mul_cancel hr0 hrt, one_mul]

/-- On a root `Q` with exponents `c`, the overlap of a family of grid rectangles with
exponents at most `c` equals that of its members contained in `Q`. -/
theorem overlap_eq_on_root (D : ∀ i, CubeGrid (d i)) {c : Fin m → ℤ} {Q : Rectangle d}
    (hQ : ∀ i, Q i ∈ (D i).cubes (c i)) {H : Set (Rectangle d)}
    (hHc : ∀ R ∈ H, ∃ k : Fin m → ℤ, (∀ i, R i ∈ (D i).cubes (k i)) ∧ ∀ i, k i ≤ c i)
    {x : Point d} (hx : x ∈ rectangle Q) :
    overlap H x = overlap {R | R ∈ H ∧ rectangle R ⊆ rectangle Q} x := by
  rw [overlap, overlap, tsum_subtype H (fun R => (rectangle R).indicator (fun _ => (1 : ℝ≥0∞)) x),
    tsum_subtype {R | R ∈ H ∧ rectangle R ⊆ rectangle Q}
      (fun R => (rectangle R).indicator (fun _ => (1 : ℝ≥0∞)) x)]
  congr 1
  funext R
  by_cases hR : R ∈ H
  · by_cases hxR : x ∈ rectangle R
    · obtain ⟨k, hk, hkc⟩ := hHc R hR
      have hsub := rectangle_subset_rootAt D hkc hk hxR
      rw [rootAt_eq D hQ hx] at hsub
      have hRQ : R ∈ {R | R ∈ H ∧ rectangle R ⊆ rectangle Q} := ⟨hR, hsub⟩
      rw [Set.indicator_of_mem hR, Set.indicator_of_mem hRQ]
    · simp [Set.indicator, hxR]
  · have hRQ : R ∉ {R | R ∈ H ∧ rectangle R ⊆ rectangle Q} := fun h => hR h.1
    rw [Set.indicator_of_notMem hR, Set.indicator_of_notMem hRQ]

/-- **The one-way relabelling estimate for a finite family, sparse overlap.** -/
theorem sparse_finite (hd : ∀ i, 0 < d i) (D : ∀ i, CubeGrid (d i)) {Γ : Set (Fin m → ℤ)}
    {κ : Fin m → ℤ → ℤ} (hκ : ∀ i, StrictMono (κ i)) {eta : ℝ} {ω : ℝ≥0∞ → ℝ≥0∞} {C : ℝ}
    (hT : SparseOverlapBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D (relabelTuple κ '' Γ)) eta ω C)
    {H : Set (Rectangle d)} (hH : H.Finite) (hHΓ : H ⊆ _root_.Zygmund.DyadicFamilies.scaleRectangles D Γ)
    (hsp : Sparse eta H) :
    ∫⁻ x in shadow H, ω (overlap H x) ≤ ENNReal.ofReal C * volume (shadow H) := by
  have hexp : ∀ I ∈ H, ∃ k : Fin m → ℤ, ∀ i, I i ∈ (D i).cubes (k i) := fun I hI => by
    obtain ⟨k, -, hk⟩ := hHΓ hI
    exact ⟨k, hk⟩
  choose! ex hex using hexp
  set c : Fin m → ℤ := fun i => ∑ I ∈ hH.toFinset, |ex I i| with hcdef
  have hc : ∀ I ∈ H, ∀ i, ex I i ≤ c i := fun I hI i =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun I => |ex I i|)
      (fun _ _ => abs_nonneg _) (hH.mem_toFinset.mpr hI))
  have hHc : ∀ R ∈ H, ∃ k : Fin m → ℤ, (∀ i, R i ∈ (D i).cubes (k i)) ∧ ∀ i, k i ≤ c i :=
    fun R hR => ⟨ex R, hex R hR, hc R hR⟩
  set root : Rectangle d → Rectangle d := fun I => rootAt D c (upperPoint I) with hrootdef
  have hroot : ∀ I ∈ H, rectangle I ⊆ rectangle (root I) := fun I hI =>
    rectangle_subset_rootAt D (hc I hI) (hex I hI) (upperPoint_mem I)
  set Rs := hH.toFinset.image root with hRs
  have hRsQ : ∀ Q ∈ Rs, ∀ i, Q i ∈ (D i).cubes (c i) := by
    intro Q hQ i
    obtain ⟨I, -, rfl⟩ := Finset.mem_image.mp hQ
    exact rootAt_mem D c _ i
  set HQ : Rectangle d → Set (Rectangle d) := fun Q => {R | R ∈ H ∧ rectangle R ⊆ rectangle Q}
  have hshm : MeasurableSet (shadow H) := measurableSet_shadow hH.countable
  -- the pieces of the shadow on the roots
  have hpiece : ∀ Q ∈ Rs, shadow H ∩ rectangle Q = shadow (HQ Q) := by
    intro Q hQ
    ext x
    constructor
    · rintro ⟨hxH, hxQ⟩
      rw [mem_shadow_iff_overlap_ne_zero, overlap_eq_on_root D (hRsQ Q hQ) hHc hxQ,
        ← mem_shadow_iff_overlap_ne_zero] at hxH
      exact hxH
    · intro hx
      obtain ⟨R, hxR⟩ := Set.mem_iUnion.mp hx
      exact ⟨Set.mem_iUnion.mpr ⟨⟨R.1, R.2.1⟩, hxR⟩, R.2.2 hxR⟩
  have hcover : shadow H = ⋃ Q ∈ Rs, (shadow H ∩ rectangle Q) := by
    ext x
    constructor
    · intro hx
      obtain ⟨R, hxR⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion₂.mpr ⟨root R.1,
        Finset.mem_image_of_mem root (hH.mem_toFinset.mpr R.2), hx, hroot R.1 R.2 hxR⟩
    · intro hx
      obtain ⟨Q, -, hxQ⟩ := Set.mem_iUnion₂.mp hx
      exact hxQ.1
  have hdisj : (↑Rs : Set (Rectangle d)).PairwiseDisjoint fun Q => shadow H ∩ rectangle Q := by
    intro Q hQ Q' hQ' hne
    obtain ⟨I, -, rfl⟩ := Finset.mem_image.mp hQ
    obtain ⟨I', -, rfl⟩ := Finset.mem_image.mp hQ'
    exact (disjoint_rootAt D hne).mono Set.inter_subset_right Set.inter_subset_right
  have hpm : ∀ Q ∈ Rs, MeasurableSet (shadow H ∩ rectangle Q) := fun Q _ =>
    hshm.inter (measurableSet_rectangle Q)
  calc ∫⁻ x in shadow H, ω (overlap H x)
      = ∑ Q ∈ Rs, ∫⁻ x in shadow H ∩ rectangle Q, ω (overlap H x) := by
        conv_lhs => rw [hcover]
        exact lintegral_biUnion_finset hdisj hpm _
    _ = ∑ Q ∈ Rs, ∫⁻ x in shadow (HQ Q), ω (overlap (HQ Q) x) := by
        refine Finset.sum_congr rfl fun Q hQ => ?_
        rw [hpiece Q hQ]
        refine setLIntegral_congr_fun (measurableSet_shadow
          (Set.Finite.subset hH (t := HQ Q) fun R hR => hR.1).countable)
          fun x hx => ?_
        obtain ⟨R, hxR⟩ := Set.mem_iUnion.mp hx
        rw [overlap_eq_on_root D (hRsQ Q hQ) hHc (R.2.2 hxR)]
    _ ≤ ∑ Q ∈ Rs, ENNReal.ofReal C * volume (shadow (HQ Q)) := by
        refine Finset.sum_le_sum fun Q hQ => ?_
        obtain ⟨I, -, rfl⟩ := Finset.mem_image.mp hQ
        exact sparse_root hd D hκ hT (fun i => rootAt_mem D c _ i)
          (Set.Finite.subset hH (t := HQ (root I)) fun J hJ => hJ.1)
          (fun J (hJ : J ∈ H ∧ rectangle J ⊆ rectangle (root I)) => hHΓ hJ.1)
          (fun J (hJ : J ∈ H ∧ rectangle J ⊆ rectangle (root I)) => hJ.2)
          (Sparse.mono' (fun J (hJ : J ∈ H ∧ rectangle J ⊆ rectangle (root I)) => hJ.1) hsp)
    _ = ENNReal.ofReal C * volume (shadow H) := by
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_congr rfl fun Q hQ => congrArg volume (hpiece Q hQ).symm,
          ← measure_biUnion_finset hdisj hpm, ← hcover]

/-- **The one-way relabelling estimate, sparse overlap.** -/
theorem sparse_transfer (hd : ∀ i, 0 < d i) (D : ∀ i, CubeGrid (d i)) {Γ : Set (Fin m → ℤ)}
    {κ : Fin m → ℤ → ℤ} (hκ : ∀ i, StrictMono (κ i)) {eta : ℝ} {ω : ℝ≥0∞ → ℝ≥0∞} {C : ℝ}
    (hT : SparseOverlapBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D (relabelTuple κ '' Γ)) eta ω C) :
    SparseOverlapBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) eta ω C :=
  fun _H hHG hH hsp => sparse_finite hd D hκ hT hH hHG hsp

/-! ## One-way and two-sided relabelling estimates -/

/-- **The one-way relabelling estimate** (the transfer under generation relabelling). -/
theorem relabellingTransfer : RelabellingTransferStatement := fun _m _d hd D _Γ _κ hκ =>
  ⟨fun _α _C hT => endpoint_transfer hd D hκ hT,
    fun _p _C hp hT => lp_transfer hd D hκ hp hT,
    fun _eta _ω _C _ _ hT => sparse_transfer hd D hκ hT⟩

/-- **The two-sided relabelling estimate** (the two-sided generation relabelling estimate), first assertion. -/
theorem twoSidedRelabelling : TwoSidedRelabellingStatement :=
  twoSided_of_transfer relabellingTransfer

/-- **The two-sided relabelling estimate**, second assertion: rational positive diagonal changes of a subspace. -/
theorem diagonalRelabelling : DiagonalRelabellingStatement :=
  diagonal_of_twoSided twoSidedRelabelling

end Zygmund.DyadicFamilies.Relabelling
