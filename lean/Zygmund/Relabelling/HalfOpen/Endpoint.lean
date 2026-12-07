module

public import Zygmund.Relabelling.Lebesgue
public import Zygmund.Relabelling.Transfer
public import Zygmund.Relabelling.BestConstants
public import Zygmund.FixedFamily.HalfOpen.RectangleFamilies
public import Zygmund.Relabelling.HalfOpen.Finite
public import Zygmund.Relabelling.HalfOpen.Countable

/-!
# Endpoint transfer and best constants under relabelling (the transfer under generation relabelling, the two-sided generation relabelling estimate)

The logarithmic endpoint estimate transfers under generation relabelling.
We compare the best constants in both directions, including the rational positive
diagonal subspace specialization `Γ = V ∩ ℤ^m` and `Γ' = AV ∩ ℤ^m`:
- normalized level-set and Orlicz-integral equidistribution on paired roots
  `(Q, Q')`;
- one-root, finite-family, and full countable `𝒟_Γ` endpoint transfer with the
  exact same constant;
- two-sided equality of admissible constants and of the best constant
  `endpointBestConstant`;
- construction of the denominator-clearing relabellings for diagonal rational
  scaling of linear subspaces.
-/

open BoxIntegral MeasureTheory
open scoped ENNReal Classical

namespace Zygmund.DyadicFamilies.HalfOpen.Relabelling.Endpoint

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification
open Zygmund.DyadicFamilies.Continuous Zygmund.DyadicFamilies.Relabelling
open Zygmund.DyadicFamilies.HalfOpen.Relabelling.Finite
open Zygmund.DyadicFamilies.HalfOpen.Relabelling.Countable

noncomputable section

/-- The best constant in `[0, ∞]` for the logarithmic endpoint inequality
with logarithmic power `α` on `G`: the infimum of `ENNReal.ofReal C` over all
`C ≥ 0` satisfying `EndpointBound volume rectangle G α C` (and `∞` when no
finite constant is admissible). -/
@[expose] public def endpointBestConstant {m : ℕ} {d : Fin m → ℕ}
    (G : Set (Rectangle d)) (α : ℝ) : ℝ≥0∞ :=
  ⨅ (C : ℝ) (_ : 0 ≤ C) (_ : EndpointBound volume rectangle G α C), ENNReal.ofReal C

/-- Passing to a subfamily cannot increase the best endpoint constant. -/
public theorem endpointBestConstant_mono {m : ℕ} {d : Fin m → ℕ}
    {G G' : Set (Rectangle d)} (h : G ⊆ G') (α : ℝ) :
    endpointBestConstant G α ≤ endpointBestConstant G' α := by
  unfold endpointBestConstant
  refine le_iInf fun C => le_iInf fun hC => le_iInf fun hG' => ?_
  exact iInf_le_of_le C (iInf_le_of_le hC (iInf_le_of_le (EndpointBound.mono h hG') le_rfl))

/-- **Normalized distribution equality on a root** (the transfer under generation relabelling).
Under the average and pointwise maximal identities on `(Q, Q')`, for any
measurable `f : Point d → ℝ` and `lam : ℝ`, the normalized level-set measures of
`M_F f` on `Q` and `M_{F'}(f ∘ π)` on `Q'` agree:
`|Q ∩ {M_F f > λ}| / |Q| = |Q' ∩ {M_{F'}(f ∘ π) > λ}| / |Q'|`. -/
public theorem normalized_levelSet_eq {m : ℕ} {d : Fin m → ℕ}
    {Q Q' : Rectangle d} {F F' : Set (Rectangle d)} (hF : F.Finite)
    {π : Point d → Point d} (hπ : Measurable π)
    (havg : ∀ g : Point d → ℝ≥0∞, AEMeasurable g (volume.restrict (rectangle Q)) →
      (∫⁻ y in rectangle Q', g (π y)) / volume (rectangle Q') =
        (∫⁻ x in rectangle Q, g x) / volume (rectangle Q))
    (hmax : ∀ g : Point d → ℝ, AEMeasurable g (volume.restrict (rectangle Q)) →
      ∀ y ∈ rectangle Q', maximal F' (g ∘ π) y = maximal F g (π y))
    {f : Point d → ℝ} (hfm : Measurable f) (lam : ℝ) :
    volume (rectangle Q ∩ {x | ENNReal.ofReal lam < maximal F f x}) / volume (rectangle Q) =
      volume (rectangle Q' ∩ {y | ENNReal.ofReal lam < maximal F' (f ∘ π) y}) /
        volume (rectangle Q') := by
  set S : Set (Point d) := {x | ENNReal.ofReal lam < maximal F f x} with hSdef
  have hSm : MeasurableSet S :=
    measurableSet_lt measurable_const (measurable_setAverageMaximal hF.countable f)
  have hpre : rectangle Q' ∩ {y | ENNReal.ofReal lam < maximal F' (f ∘ π) y} =
      rectangle Q' ∩ π ⁻¹' S := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, S]
    refine and_congr_right fun hyQ' => ?_
    rw [hmax f hfm.aemeasurable y hyQ']
  have h := havg (S.indicator 1) (measurable_const.indicator hSm).aemeasurable
  have hpull : (fun y : Point d => S.indicator (1 : Point d → ℝ≥0∞) (π y)) =
      (π ⁻¹' S).indicator 1 := by
    funext y
    by_cases hy : π y ∈ S <;> simp [Set.indicator, hy]
  rw [hpull, lintegral_indicator_one (hπ hSm), Measure.restrict_apply (hπ hSm),
    Set.inter_comm (π ⁻¹' S), lintegral_indicator_one hSm, Measure.restrict_apply hSm,
    Set.inter_comm S] at h
  rw [hpre, h]

/-- **Normalized Orlicz integral equality on a root** (the transfer under generation relabelling).
Under the average identity on `(Q, Q')`, for measurable `f : Point d → ℝ`,
`α : ℝ`, and `lam : ℝ`, the normalized Orlicz integrals of `|f|` on `Q` and
`|f ∘ π|` on `Q'` agree. -/
public theorem normalized_orlicz_eq {m : ℕ} {d : Fin m → ℕ}
    {Q Q' : Rectangle d} {π : Point d → Point d}
    (havg : ∀ g : Point d → ℝ≥0∞, AEMeasurable g (volume.restrict (rectangle Q)) →
      (∫⁻ y in rectangle Q', g (π y)) / volume (rectangle Q') =
        (∫⁻ x in rectangle Q, g x) / volume (rectangle Q))
    {f : Point d → ℝ} (hfm : Measurable f) (α lam : ℝ) :
    (∫⁻ x in rectangle Q, ENNReal.ofReal (logOrliczReal α (|f x| / lam))) / volume (rectangle Q) =
      (∫⁻ y in rectangle Q', ENNReal.ofReal (logOrliczReal α (|(f ∘ π) y| / lam))) /
        volume (rectangle Q') := by
  exact (havg (fun x => ENNReal.ofReal (logOrliczReal α (|f x| / lam)))
    (measurable_logOrlicz hfm α lam).aemeasurable).symm

/-- **One-root endpoint transfer** (the transfer under generation relabelling). An endpoint
estimate with power `α` and constant `C` on `𝒟_{κ(Γ)}` transfers to any finite
`F ⊆ 𝒟_Γ` of subrectangles of a grid root `Q`, restricted to `Q`, with the same
constant `C`. -/
public theorem endpoint_root_transfer {m : ℕ} {d : Fin m → ℕ} (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i)) {Γ : Set (Fin m → ℤ)} {κ : Fin m → ℤ → ℤ}
    (hκ : ∀ i, StrictMono (κ i)) {α C : ℝ}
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
    measurableRelabelling m d hd D Γ κ hκ Q Q' c hQ hQ' F hF hFΓ hFQ
  set fh := (rectangle Q').indicator (f ∘ π) with hfh
  have hfhm : Measurable fh := (hfm.comp hπ).indicator (measurableSet_rectangle Q')
  have hfhli : LocallyIntegrable fh volume := by
    refine Integrable.locallyIntegrable ⟨hfhm.aestronglyMeasurable, ?_⟩
    have hQfin : ∫⁻ x in rectangle Q, ENNReal.ofReal |f x| < ∞ := by
      have := (integrableOn_rectangle hf Q).2
      simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs] using this
    have h1 : (fun x => ENNReal.ofReal |fh x|) =
        (rectangle Q').indicator fun y => ENNReal.ofReal |f (π y)| := by
      funext x
      by_cases hx : x ∈ rectangle Q' <;> simp [hfh, hx]
    show ∫⁻ x, ‖fh x‖ₑ < ∞
    simp only [Real.eNorm_eq_ofReal_abs]
    rw [h1, lintegral_indicator (measurableSet_rectangle Q'),
      lintegral_comp_eq_of_average_eq havg (g := fun x => ENNReal.ofReal |f x|)
        (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hfm)).aemeasurable]
    exact ENNReal.mul_lt_top
      (ENNReal.div_lt_top (volume_rectangle_ne_top Q') (volume_rectangle_ne_zero Q)) hQfin
  have hsub : rectangle Q' ∩ {y | ENNReal.ofReal lam < maximal F' (f ∘ π) y} ⊆
      {y | ENNReal.ofReal lam <
        setAverageMaximal volume rectangle
          (_root_.Zygmund.DyadicFamilies.scaleRectangles D (relabelTuple κ '' Γ)) fh y} := by
    rintro y ⟨hyQ', hyS⟩
    have h1 : maximal F' (f ∘ π) y = maximal F' fh y :=
      (maximal_indicator hF'Q' (f ∘ π) y).symm
    change ENNReal.ofReal lam < maximal F' (f ∘ π) y at hyS
    rw [h1] at hyS
    exact lt_of_lt_of_le hyS (setAverageMaximal_mono volume rectangle hF'Γ fh y)
  have hΦ : ∫⁻ x, ENNReal.ofReal (logOrliczReal α (|fh x| / lam)) =
      ∫⁻ y in rectangle Q', ENNReal.ofReal (logOrliczReal α (|(f ∘ π) y| / lam)) := by
    have h1 : (fun x => ENNReal.ofReal (logOrliczReal α (|fh x| / lam))) =
        (rectangle Q').indicator fun y => ENNReal.ofReal (logOrliczReal α (|(f ∘ π) y| / lam)) := by
      funext x
      by_cases hx : x ∈ rectangle Q' <;> simp [hfh, hx, logOrliczReal]
    rw [h1, lintegral_indicator (measurableSet_rectangle Q')]
  have hnorm :
      volume (rectangle Q ∩ {x | ENNReal.ofReal lam < maximal F f x}) / volume (rectangle Q) ≤
        ENNReal.ofReal C *
          ((∫⁻ x in rectangle Q, ENNReal.ofReal (logOrliczReal α (|f x| / lam))) /
            volume (rectangle Q)) := by
    rw [normalized_levelSet_eq hF hπ havg hmax hfm lam, normalized_orlicz_eq havg hfm α lam]
    calc volume (rectangle Q' ∩ {y | ENNReal.ofReal lam < maximal F' (f ∘ π) y}) /
            volume (rectangle Q')
        ≤ volume {y | ENNReal.ofReal lam < setAverageMaximal volume rectangle
            (_root_.Zygmund.DyadicFamilies.scaleRectangles D (relabelTuple κ '' Γ)) fh y} /
            volume (rectangle Q') := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul' (measure_mono hsub) le_rfl
      _ ≤ (ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (logOrliczReal α (|fh x| / lam))) /
            volume (rectangle Q') := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul' (hT fh hfhli lam hlam) le_rfl
      _ = ENNReal.ofReal C *
            ((∫⁻ y in rectangle Q', ENNReal.ofReal (logOrliczReal α (|(f ∘ π) y| / lam))) /
              volume (rectangle Q')) := by
          rw [hΦ, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
  calc volume (rectangle Q ∩ {x | ENNReal.ofReal lam < maximal F f x})
      = (volume (rectangle Q ∩ {x | ENNReal.ofReal lam < maximal F f x}) / volume (rectangle Q)) *
          volume (rectangle Q) :=
        (ENNReal.div_mul_cancel (volume_rectangle_ne_zero Q) (volume_rectangle_ne_top Q)).symm
    _ ≤ (ENNReal.ofReal C *
          ((∫⁻ x in rectangle Q, ENNReal.ofReal (logOrliczReal α (|f x| / lam))) /
            volume (rectangle Q))) * volume (rectangle Q) :=
        mul_le_mul' hnorm le_rfl
    _ = ENNReal.ofReal C *
          ∫⁻ x in rectangle Q, ENNReal.ofReal (logOrliczReal α (|f x| / lam)) := by
        rw [mul_assoc, ENNReal.div_mul_cancel (volume_rectangle_ne_zero Q)
          (volume_rectangle_ne_top Q)]

/-- **Finite-family endpoint transfer** (the transfer under generation relabelling). Partition
a finite family `F ⊆ 𝒟_Γ` among disjoint grid roots via `finite_root_partition`
and sum the one-root endpoint estimate over the roots. -/
public theorem endpoint_finite_transfer {m : ℕ} {d : Fin m → ℕ} (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i)) {Γ : Set (Fin m → ℤ)} {κ : Fin m → ℤ → ℤ}
    (hκ : ∀ i, StrictMono (κ i)) {α C : ℝ}
    (hT : EndpointBound volume rectangle
      (_root_.Zygmund.DyadicFamilies.scaleRectangles D (relabelTuple κ '' Γ)) α C)
    {F : Set (Rectangle d)} (hF : F.Finite) (hFΓ : F ⊆ _root_.Zygmund.DyadicFamilies.scaleRectangles D Γ)
    {f : Point d → ℝ} (hfm : Measurable f) (hf : LocallyIntegrable f volume)
    {lam : ℝ} (hlam : 0 < lam) :
    volume {x | ENNReal.ofReal lam < maximal F f x} ≤
      ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (logOrliczReal α (|f x| / lam)) := by
  obtain ⟨c, Rs, hRsQ, hdisj, hcover, hparts⟩ := finite_root_partition D hF hFΓ
  have hsub : {x | ENNReal.ofReal lam < maximal F f x} ⊆
      ⋃ Q ∈ Rs, (rectangle Q ∩
        {x | ENNReal.ofReal lam < maximal {I | I ∈ F ∧ rectangle I ⊆ rectangle Q} f x}) := by
    intro x hx
    simp only [Set.mem_ofPred_eq, maximal, lt_iSup_iff] at hx
    obtain ⟨I, hI, hxI, hlt⟩ := hx
    obtain ⟨Q, hQ, hIQ⟩ := hcover I hI
    refine Set.mem_iUnion₂.mpr ⟨Q, hQ, hIQ hxI, ?_⟩
    show ENNReal.ofReal lam < maximal {J | J ∈ F ∧ rectangle J ⊆ rectangle Q} f x
    unfold maximal
    exact lt_of_lt_of_le hlt (le_iSup₂_of_le I ⟨hI, hIQ⟩ (le_iSup_of_le hxI le_rfl))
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
        obtain ⟨_, hFQfin, hFQΓ, hFQQ, _, _, _⟩ := hparts Q hQ
        exact endpoint_root_transfer hd D hκ hT (hRsQ Q hQ) hFQfin hFQΓ hFQQ hfm hf hlam
    _ = ENNReal.ofReal C * ∫⁻ x in ⋃ Q ∈ Rs, rectangle Q,
          ENNReal.ofReal (logOrliczReal α (|f x| / lam)) := by
        rw [← Finset.mul_sum, lintegral_biUnion_finset hdisj
          (fun Q _ => measurableSet_rectangle Q)]
    _ ≤ ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (logOrliczReal α (|f x| / lam)) := by
        gcongr
        exact Measure.restrict_le_self

/-- **Endpoint transfer under generation relabelling.** A logarithmic endpoint
estimate with power `α` and constant `C` on `𝒟_{κ(Γ)}` holds
on `𝒟_Γ` with the same constant. -/
public theorem endpoint_transfer {m : ℕ} {d : Fin m → ℕ} (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i)) {Γ : Set (Fin m → ℤ)} {κ : Fin m → ℤ → ℤ}
    (hκ : ∀ i, StrictMono (κ i)) {α C : ℝ}
    (hT : EndpointBound volume rectangle
      (_root_.Zygmund.DyadicFamilies.scaleRectangles D (relabelTuple κ '' Γ)) α C) :
    EndpointBound volume rectangle (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) α C := by
  exact endpoint_countable_of_finite (scaleRectangles_countable D Γ) fun F hFG hF f hfm hf lam hlam =>
    endpoint_finite_transfer hd D hκ hT hF hFG hfm hf hlam

/-- **One direction of the two-sided generation relabelling estimate (endpoint clause)**. If
`κ(Γ) ⊆ Γ'`, every admissible endpoint constant for `𝒟_{Γ'}` is admissible for
`𝒟_Γ`, and `endpointBestConstant 𝒟_Γ α ≤ endpointBestConstant 𝒟_{Γ'} α`. -/
public theorem endpoint_transfer_of_subset {m : ℕ} {d : Fin m → ℕ} (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i)) {Γ Γ' : Set (Fin m → ℤ)} {κ : Fin m → ℤ → ℤ}
    (hκ : ∀ i, StrictMono (κ i)) (hsub : relabelTuple κ '' Γ ⊆ Γ') (α : ℝ) :
    (∀ C : ℝ, EndpointBound volume rectangle (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ') α C →
      EndpointBound volume rectangle (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) α C) ∧
    endpointBestConstant (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) α ≤
      endpointBestConstant (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ') α := by
  have h1 : ∀ C : ℝ, EndpointBound volume rectangle (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ') α C →
      EndpointBound volume rectangle (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) α C := fun C hb =>
    endpoint_transfer hd D hκ (EndpointBound.mono (scaleRectangles_mono D hsub) hb)
  refine ⟨h1, ?_⟩
  unfold endpointBestConstant
  refine le_iInf fun C => le_iInf fun hC => le_iInf fun hb => ?_
  exact iInf_le_of_le C (iInf_le_of_le hC (iInf_le_of_le (h1 C hb) le_rfl))

/-- **The two-sided generation relabelling estimate (endpoint clause, both directions)**.
If `κ(Γ) ⊆ Γ'` and `κ'(Γ') ⊆ Γ` for coordinatewise strictly increasing maps
`κ, κ'`, then `𝒟_Γ` and `𝒟_{Γ'}` have the same endpoint constants and the
exact same best endpoint constant for every `α : ℝ`. -/
public theorem endpoint_twoSided_constants {m : ℕ} {d : Fin m → ℕ} (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i)) {Γ Γ' : Set (Fin m → ℤ)} {κ κ' : Fin m → ℤ → ℤ}
    (hκ : ∀ i, StrictMono (κ i)) (hκ' : ∀ i, StrictMono (κ' i))
    (hsub : relabelTuple κ '' Γ ⊆ Γ') (hsub' : relabelTuple κ' '' Γ' ⊆ Γ) :
    (∀ α C : ℝ,
      EndpointBound volume rectangle (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) α C ↔
        EndpointBound volume rectangle (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ') α C) ∧
    (∀ α : ℝ,
      endpointBestConstant (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) α =
        endpointBestConstant (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ') α) := by
  refine ⟨fun α C =>
      ⟨(endpoint_transfer_of_subset hd D hκ' hsub' α).1 C,
        (endpoint_transfer_of_subset hd D hκ hsub α).1 C⟩,
    fun α => le_antisymm
      (endpoint_transfer_of_subset hd D hκ hsub α).2
      (endpoint_transfer_of_subset hd D hκ' hsub' α).2⟩

/-- **Clearing denominators for diagonal rational scaling** (the two-sided generation relabelling estimate).
For a linear subspace `V ⊆ ℝ^m` and a diagonal matrix with positive rational
entries `A i > 0`, choosing positive integers `h, j` clearing the denominators
of `A` and `A⁻¹` gives strictly increasing coordinate relabellings `κ, κ'`
satisfying `κ(V ∩ ℤ^m) ⊆ AV ∩ ℤ^m` and `κ'(AV ∩ ℤ^m) ⊆ V ∩ ℤ^m`. -/
public theorem exists_diagonal_relabellings {m : ℕ}
    (V : Submodule ℝ (Fin m → ℝ)) (A : Fin m → ℚ) (hA : ∀ i, 0 < A i) :
    ∃ κ κ' : Fin m → ℤ → ℤ,
      (∀ i, StrictMono (κ i)) ∧ (∀ i, StrictMono (κ' i)) ∧
      relabelTuple κ '' {k : Fin m → ℤ | (fun i => (k i : ℝ)) ∈ V} ⊆
        {k : Fin m → ℤ | ∃ v ∈ V, ∀ i, (k i : ℝ) = (A i : ℝ) * v i} ∧
      relabelTuple κ' '' {k : Fin m → ℤ | ∃ v ∈ V, ∀ i, (k i : ℝ) = (A i : ℝ) * v i} ⊆
        {k : Fin m → ℤ | (fun i => (k i : ℝ)) ∈ V} := by
  set N : Fin m → ℤ := fun i => (A i).num * ∏ j ∈ Finset.univ.erase i, ((A j).den : ℤ)
    with hNdef
  set N' : Fin m → ℤ := fun i => ((A i).den : ℤ) * ∏ j ∈ Finset.univ.erase i, (A j).num
    with hN'def
  have hnum : ∀ j, 0 < (A j).num := fun j => Rat.num_pos.2 (hA j)
  have hN : ∀ i, 0 < N i := fun i =>
    mul_pos (hnum i) (Finset.prod_pos fun j _ => by exact_mod_cast (A j).den_pos)
  have hN' : ∀ i, 0 < N' i := fun i =>
    mul_pos (by exact_mod_cast (A i).den_pos) (Finset.prod_pos fun j _ => hnum j)
  have hNr : ∀ i, (N i : ℝ) = (A i : ℝ) * ∏ j, ((A j).den : ℝ) := by
    intro i
    have := congrArg (fun q : ℚ => (q : ℝ)) (num_mul_prod_den A i)
    push_cast at this
    simpa [hNdef] using this
  have hN'r : ∀ i, (N' i : ℝ) = (A i : ℝ)⁻¹ * ∏ j, ((A j).num : ℝ) := by
    intro i
    have := congrArg (fun q : ℚ => (q : ℝ)) (den_mul_prod_num A hA i)
    push_cast at this
    simpa [hN'def] using this
  refine ⟨fun i a => N i * a, fun i a => N' i * a,
    fun i => strictMono_mul_left_of_pos (hN i),
    fun i => strictMono_mul_left_of_pos (hN' i), ?_, ?_⟩
  · rintro _ ⟨k, hk, rfl⟩
    refine ⟨(∏ j, ((A j).den : ℝ)) • (fun i => (k i : ℝ)), V.smul_mem _ hk, fun i => ?_⟩
    simp only [relabelTuple, Int.cast_mul, hNr, Pi.smul_apply, smul_eq_mul]
    ring
  · rintro _ ⟨k, ⟨v, hv, hkv⟩, rfl⟩
    have hAr : ∀ i, (A i : ℝ) ≠ 0 := fun i => by exact_mod_cast (hA i).ne'
    have heq : (fun i => ((relabelTuple (fun i a => N' i * a) k i : ℤ) : ℝ)) =
        (∏ j, ((A j).num : ℝ)) • v := by
      funext i
      simp only [relabelTuple, Int.cast_mul, hN'r, hkv i, Pi.smul_apply, smul_eq_mul]
      field_simp [hAr i]
    show (fun i => ((relabelTuple (fun i a => N' i * a) k i : ℤ) : ℝ)) ∈ V
    rw [heq]
    exact V.smul_mem _ hv

/-- **The two-sided generation relabelling estimate (rational diagonal subspace, endpoint clause)**.
For a linear subspace `V ⊆ ℝ^m` and a diagonal matrix with positive rational
entries `A i > 0`, the families `𝒟_{V ∩ ℤ^m}` and `𝒟_{AV ∩ ℤ^m}` have the same
endpoint constants and the exact same best endpoint constant. -/
public theorem endpoint_diagonal_subspace {m : ℕ} {d : Fin m → ℕ} (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i)) (V : Submodule ℝ (Fin m → ℝ)) (A : Fin m → ℚ)
    (hA : ∀ i, 0 < A i) :
    let Γ : Set (Fin m → ℤ) := {k : Fin m → ℤ | (fun i => (k i : ℝ)) ∈ V}
    let Γ' : Set (Fin m → ℤ) := {k : Fin m → ℤ | ∃ v ∈ V, ∀ i, (k i : ℝ) = (A i : ℝ) * v i}
    (∀ α C : ℝ,
      EndpointBound volume rectangle (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) α C ↔
        EndpointBound volume rectangle (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ') α C) ∧
    (∀ α : ℝ,
      endpointBestConstant (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) α =
        endpointBestConstant (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ') α) := by
  obtain ⟨κ, κ', hκ, hκ', hsub, hsub'⟩ := exists_diagonal_relabellings V A hA
  exact endpoint_twoSided_constants hd D hκ hκ' hsub hsub'

end

end Zygmund.DyadicFamilies.HalfOpen.Relabelling.Endpoint
