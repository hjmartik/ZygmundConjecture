module

public import Zygmund.Relabelling.Lebesgue
public import Zygmund.Relabelling.Transfer
public import Zygmund.Relabelling.BestConstants
public import Zygmund.FixedFamily.HalfOpen.RectangleFamilies
public import Zygmund.Relabelling.HalfOpen.Finite
public import Zygmund.Relabelling.HalfOpen.Countable
public import Zygmund.Relabelling.HalfOpen.Endpoint
public import Zygmund.Relabelling.HalfOpen.Strong

/-!
# Countable sparse overlap transfer, unified relabelling corollaries, and the sparse-overlap sharpness argument comparison (the transfer under generation relabelling, the two-sided generation relabelling estimate, sharpness of sparse overlap under weak incomparability)

Generation relabelling transfers the full all-subfamily
sparse overlap clause of the transfer under generation relabelling and both
directions of the two-sided generation relabelling estimate (including the rational
positive diagonal subspace specialization), transfers all three estimates
(endpoint, `L^p`, and full countable sparse overlap), and records the
reused-estimate comparison with the sparse-overlap sharpness argument (sharpness of sparse overlap under weak incomparability) and
the sparse exponential overlap bound (`HalfSparseExponential`):

- `sparseBestConstant` in `[0, ∞]`, its subfamily monotonicity, and its
  identification with the infimum over strictly positive constants `0 < C`;
- normalized overlap-integral and shadow-measure identities on paired roots
  `(Q, Q')` (including the `ω ≡ 1` specialization for shadow measures);
- one-root, root-partition finite, and full all-subfamily countable sparse
  overlap transfer for arbitrary `ω : ℝ≥0∞ → ℝ≥0∞` (representing
  `ω : {1, 2, ..., ∞} → [0, ∞]`, with no monotonicity or continuity hypotheses)
  for `0 < C`, together with the `ω ∞ = 0` extension for all `C : ℝ`;
- two-sided equality of positive constants and unconditional equality of
  `sparseBestConstant`, plus the rational positive diagonal subspace instance;
- one-way and two-sided generation relabelling for endpoint, strong and sparse
  overlap estimates;
- comparison of the shifted exponential Bochner integral and `HalfSparseExponential`
  against `CountableSparseOverlapBound` with weight `ω(t) = exp(c t^ξ)`.
-/

open BoxIntegral MeasureTheory
open scoped BigOperators ENNReal Classical

namespace Zygmund.DyadicFamilies.HalfOpen.Relabelling.Sparse

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification
open Zygmund.DyadicFamilies.Continuous Zygmund.DyadicFamilies.Relabelling
open Zygmund.DyadicFamilies.FixedFamily
open Zygmund.DyadicFamilies.HalfOpen.Relabelling.Finite
open Zygmund.DyadicFamilies.HalfOpen.Relabelling.Countable
open Zygmund.DyadicFamilies.HalfOpen.Relabelling.Endpoint
open Zygmund.DyadicFamilies.HalfOpen.Relabelling.Strong

noncomputable section

/-- The best constant in `[0, ∞]` for the full all-subfamily sparse overlap
estimate of the transfer under generation relabelling with sparsity `eta` and weight
`ω : ℝ≥0∞ → ℝ≥0∞` on `E`: the infimum of `ENNReal.ofReal C` over all `C ≥ 0`
satisfying `CountableSparseOverlapBound E eta ω C` (and `∞` when no finite
constant holds). -/
@[expose] public def sparseBestConstant {m : ℕ} {d : Fin m → ℕ}
    (E : Set (Rectangle d)) (eta : ℝ) (ω : ℝ≥0∞ → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (C : ℝ) (_ : 0 ≤ C) (_ : CountableSparseOverlapBound E eta ω C), ENNReal.ofReal C

/-- Passing to a subfamily cannot increase the best sparse overlap constant. -/
public theorem sparseBestConstant_mono {m : ℕ} {d : Fin m → ℕ}
    {E E' : Set (Rectangle d)} (h : E ⊆ E') (eta : ℝ) (ω : ℝ≥0∞ → ℝ≥0∞) :
    sparseBestConstant E eta ω ≤ sparseBestConstant E' eta ω := by
  unfold sparseBestConstant
  refine le_iInf fun C => le_iInf fun hC => le_iInf fun hE' => ?_
  exact iInf_le_of_le C (iInf_le_of_le hC (iInf_le_of_le (hE'.mono h) le_rfl))

/-- In `[0, ∞]`, the best sparse overlap constant over `C ≥ 0` equals the
infimum over strictly positive constants `0 < C`: whenever `C = 0` holds, every
`ε > 0` also holds and the infimum is `0`. -/
public theorem sparseBestConstant_eq_iInf_pos {m : ℕ} {d : Fin m → ℕ}
    (E : Set (Rectangle d)) (eta : ℝ) (ω : ℝ≥0∞ → ℝ≥0∞) :
    sparseBestConstant E eta ω =
      ⨅ (C : ℝ) (_ : 0 < C) (_ : CountableSparseOverlapBound E eta ω C), ENNReal.ofReal C := by
  apply le_antisymm
  · unfold sparseBestConstant
    refine le_iInf fun C => le_iInf fun hC => le_iInf fun hB => ?_
    exact iInf_le_of_le C (iInf_le_of_le hC.le (iInf_le_of_le hB le_rfl))
  · refine le_iInf fun C => le_iInf fun hC => le_iInf fun hB => ?_
    by_cases hpos : 0 < C
    · exact iInf_le_of_le C (iInf_le_of_le hpos (iInf_le_of_le hB le_rfl))
    · have hC0 : C = 0 := le_antisymm (not_lt.mp hpos) hC
      rw [hC0, ENNReal.ofReal_zero]
      set x : ℝ≥0∞ :=
        ⨅ (C' : ℝ) (_ : 0 < C') (_ : CountableSparseOverlapBound E eta ω C'), ENNReal.ofReal C'
      have hxle : ∀ ε : ℝ, 0 < ε → x ≤ ENNReal.ofReal ε := by
        intro ε hε
        have hBε : CountableSparseOverlapBound E eta ω ε := fun G hG hsp =>
          (hB G hG hsp).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (hC0 ▸ hε.le)) le_rfl)
        exact iInf_le_of_le ε (iInf_le_of_le hε (iInf_le_of_le hBε le_rfl))
      have hxtop : x ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hxle 1 zero_lt_one)
      by_contra hx0
      have hxne : x ≠ 0 := fun h => hx0 (h ▸ le_rfl)
      have htr : 0 < x.toReal := ENNReal.toReal_pos hxne hxtop
      have hhalf := hxle (x.toReal / 2) (half_pos htr)
      have htr_le : x.toReal ≤ (ENNReal.ofReal (x.toReal / 2)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hhalf
      rw [ENNReal.toReal_ofReal (half_pos htr).le] at htr_le
      linarith

/-- **Normalized overlap integral equality on a root** (the transfer under generation relabelling).
Under the average and pointwise overlap identities on paired roots `(Q, Q')`,
for finite families `F` of subrectangles of `Q` and `F'` of subrectangles of
`Q'` and arbitrary `ω : ℝ≥0∞ → ℝ≥0∞`,
`|Q|⁻¹ ∫_{sh F} ω(h_F) dx = |Q'|⁻¹ ∫_{sh F'} ω(h_{F'}) dx`. -/
public theorem normalized_overlap_eq {m : ℕ} {d : Fin m → ℕ}
    {Q Q' : Rectangle d} {F F' : Set (Rectangle d)} (hF : F.Finite) (hF' : F'.Finite)
    (hFQ : ∀ I ∈ F, rectangle I ⊆ rectangle Q)
    (hF'Q' : ∀ J ∈ F', rectangle J ⊆ rectangle Q')
    {π : Point d → Point d}
    (havg : ∀ g : Point d → ℝ≥0∞, AEMeasurable g (volume.restrict (rectangle Q)) →
      (∫⁻ y in rectangle Q', g (π y)) / volume (rectangle Q') =
        (∫⁻ x in rectangle Q, g x) / volume (rectangle Q))
    (hovl : ∀ y ∈ rectangle Q', overlap F' y = overlap F (π y))
    (ω : ℝ≥0∞ → ℝ≥0∞) :
    (∫⁻ x in shadow F, ω (overlap F x)) / volume (rectangle Q) =
      (∫⁻ y in shadow F', ω (overlap F' y)) / volume (rectangle Q') := by
  have hshQ : shadow F ⊆ rectangle Q := Set.iUnion_subset fun R => hFQ R.1 R.2
  have hshQ' : shadow F' ⊆ rectangle Q' := Set.iUnion_subset fun R => hF'Q' R.1 R.2
  have hpre : shadow F' = rectangle Q' ∩ π ⁻¹' shadow F :=
    Finite.shadow_preimage_eq_of_overlap_eq hF'Q' hovl
  have hiff : ∀ y ∈ rectangle Q', y ∈ shadow F' ↔ π y ∈ shadow F := fun y hy => by
    rw [hpre]
    simp [hy]
  let g : Point d → ℝ≥0∞ := (shadow F).indicator fun x => ω (overlap F x)
  have hg : Measurable g :=
    (measurable_comp_overlap hF ω).indicator (measurableSet_shadow hF.countable)
  have h1 : ∫⁻ x in shadow F, ω (overlap F x) = ∫⁻ x in rectangle Q, g x := by
    rw [setLIntegral_eq_of_support_subset (Set.support_indicator_subset.trans hshQ),
      lintegral_indicator (measurableSet_shadow hF.countable)]
  have h2 : ∫⁻ y in shadow F', ω (overlap F' y) = ∫⁻ y in rectangle Q', g (π y) := by
    calc ∫⁻ y in shadow F', ω (overlap F' y)
        = ∫⁻ y, (shadow F').indicator (fun y => ω (overlap F' y)) y :=
          (lintegral_indicator (measurableSet_shadow hF'.countable) _).symm
      _ = ∫⁻ y in rectangle Q', (shadow F').indicator (fun y => ω (overlap F' y)) y :=
          (setLIntegral_eq_of_support_subset (Set.support_indicator_subset.trans hshQ')).symm
      _ = ∫⁻ y in rectangle Q', g (π y) := by
          refine setLIntegral_congr_fun (measurableSet_rectangle Q') fun y hy => ?_
          by_cases hs : π y ∈ shadow F
          · simp only [g, Set.indicator_of_mem ((hiff y hy).mpr hs), Set.indicator_of_mem hs,
              hovl y hy]
          · simp only [g, Set.indicator_of_notMem (mt (hiff y hy).mp hs), Set.indicator_of_notMem hs]
  rw [h1, h2]
  exact (havg g hg.aemeasurable).symm

/-- **Normalized shadow measure equality on a root** (the transfer under generation relabelling).
Taking `ω ≡ 1` in `normalized_overlap_eq` equates the normalized shadow measures
`|sh F| / |Q| = |sh F'| / |Q'|`. -/
public theorem normalized_shadow_eq {m : ℕ} {d : Fin m → ℕ}
    {Q Q' : Rectangle d} {F F' : Set (Rectangle d)} (hF : F.Finite) (hF' : F'.Finite)
    (hFQ : ∀ I ∈ F, rectangle I ⊆ rectangle Q)
    (hF'Q' : ∀ J ∈ F', rectangle J ⊆ rectangle Q')
    {π : Point d → Point d}
    (havg : ∀ g : Point d → ℝ≥0∞, AEMeasurable g (volume.restrict (rectangle Q)) →
      (∫⁻ y in rectangle Q', g (π y)) / volume (rectangle Q') =
        (∫⁻ x in rectangle Q, g x) / volume (rectangle Q))
    (hovl : ∀ y ∈ rectangle Q', overlap F' y = overlap F (π y)) :
    volume (shadow F) / volume (rectangle Q) =
      volume (shadow F') / volume (rectangle Q') := by
  have h := normalized_overlap_eq hF hF' hFQ hF'Q' havg hovl (fun _ => 1)
  simpa only [lintegral_const, Measure.restrict_apply_univ, one_mul] using h

/-- **One-root sparse overlap transfer** (the transfer under generation relabelling). A finite
`η`-sparse overlap estimate with weight `ω` and constant `C` on `𝒟_{κ(Γ)}`
transfers via `Finite.measurableRelabelling` to any finite `η`-sparse
`H ⊆ 𝒟_Γ` of subrectangles of a grid root `Q`, with the same constant `C`. -/
public theorem sparse_root_transfer {m : ℕ} {d : Fin m → ℕ} (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i)) {Γ : Set (Fin m → ℤ)} {κ : Fin m → ℤ → ℤ}
    (hκ : ∀ i, StrictMono (κ i)) {eta : ℝ} {ω : ℝ≥0∞ → ℝ≥0∞} {C : ℝ}
    (hT : SparseOverlapBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D (relabelTuple κ '' Γ)) eta ω C)
    {c : Fin m → ℤ} {Q : Rectangle d} (hQ : ∀ i, Q i ∈ (D i).cubes (c i))
    {H : Set (Rectangle d)} (hH : H.Finite) (hHΓ : H ⊆ _root_.Zygmund.DyadicFamilies.scaleRectangles D Γ)
    (hHQ : ∀ I ∈ H, rectangle I ⊆ rectangle Q) (hsp : Sparse eta H) :
    ∫⁻ x in shadow H, ω (overlap H x) ≤ ENNReal.ofReal C * volume (shadow H) := by
  set Q' := rootAt D (relabelTuple κ c) 0 with hQ'def
  have hQ' : ∀ i, Q' i ∈ (D i).cubes (κ i (c i)) := rootAt_mem D (relabelTuple κ c) 0
  obtain ⟨H', π, hH'fin, hH'Γ, hH'Q', _, _, havg, _, hovl, hsp'⟩ :=
    Finite.measurableRelabelling m d hd D Γ κ hκ Q Q' c hQ hQ' H hH hHΓ hHQ
  have hnorm :
      (∫⁻ x in shadow H, ω (overlap H x)) / volume (rectangle Q) ≤
        ENNReal.ofReal C * (volume (shadow H) / volume (rectangle Q)) := by
    rw [normalized_overlap_eq hH hH'fin hHQ hH'Q' havg hovl ω,
      normalized_shadow_eq hH hH'fin hHQ hH'Q' havg hovl]
    calc (∫⁻ y in shadow H', ω (overlap H' y)) / volume (rectangle Q')
        ≤ (ENNReal.ofReal C * volume (shadow H')) / volume (rectangle Q') := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul' (hT H' hH'Γ hH'fin (hsp' eta hsp)) le_rfl
      _ = ENNReal.ofReal C * (volume (shadow H') / volume (rectangle Q')) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
  calc ∫⁻ x in shadow H, ω (overlap H x)
      = ((∫⁻ x in shadow H, ω (overlap H x)) / volume (rectangle Q)) * volume (rectangle Q) :=
        (ENNReal.div_mul_cancel (volume_rectangle_ne_zero Q) (volume_rectangle_ne_top Q)).symm
    _ ≤ (ENNReal.ofReal C * (volume (shadow H) / volume (rectangle Q))) * volume (rectangle Q) :=
        mul_le_mul' hnorm le_rfl
    _ = ENNReal.ofReal C * volume (shadow H) := by
        rw [mul_assoc, ENNReal.div_mul_cancel (volume_rectangle_ne_zero Q)
          (volume_rectangle_ne_top Q)]

/-- **Finite-family sparse overlap transfer via root partition**
(the transfer under generation relabelling). Partition a finite `η`-sparse family `H ⊆ 𝒟_Γ`
across disjoint grid roots via `Finite.finite_root_partition` and sum
`sparse_root_transfer` over the roots. -/
public theorem sparse_finite_transfer_of_roots {m : ℕ} {d : Fin m → ℕ} (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i)) {Γ : Set (Fin m → ℤ)} {κ : Fin m → ℤ → ℤ}
    (hκ : ∀ i, StrictMono (κ i)) {eta : ℝ} {ω : ℝ≥0∞ → ℝ≥0∞} {C : ℝ}
    (hT : SparseOverlapBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D (relabelTuple κ '' Γ)) eta ω C) :
    SparseOverlapBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) eta ω C := by
  intro H hHΓ hH hsp
  obtain ⟨c, Rs, hRsQ, hdisj, hcover, hparts⟩ := Finite.finite_root_partition D hH hHΓ
  let HQ : Rectangle d → Set (Rectangle d) := fun Q => {I | I ∈ H ∧ rectangle I ⊆ rectangle Q}
  have hshU : shadow H = ⋃ Q ∈ Rs, shadow (HQ Q) := by
    ext x
    constructor
    · intro hx
      obtain ⟨I, hxI⟩ := Set.mem_iUnion.mp hx
      obtain ⟨Q, hQ, hIQ⟩ := hcover I.1 I.2
      exact Set.mem_iUnion₂.mpr ⟨Q, hQ, Set.mem_iUnion.mpr ⟨⟨I.1, I.2, hIQ⟩, hxI⟩⟩
    · intro hx
      obtain ⟨Q, _, hxQ⟩ := Set.mem_iUnion₂.mp hx
      obtain ⟨I, hxI⟩ := Set.mem_iUnion.mp hxQ
      exact Set.mem_iUnion.mpr ⟨⟨I.1, I.2.1⟩, hxI⟩
  have hshDisj : (Rs : Set (Rectangle d)).PairwiseDisjoint (fun Q => shadow (HQ Q)) := by
    intro Q hQ Q' hQ' hne
    have hsubQ : shadow (HQ Q) ⊆ rectangle Q := Set.iUnion_subset fun I => I.2.2
    have hsubQ' : shadow (HQ Q') ⊆ rectangle Q' := Set.iUnion_subset fun I => I.2.2
    exact (hdisj hQ hQ' hne).mono hsubQ hsubQ'
  have hshMeas : ∀ Q ∈ Rs, MeasurableSet (shadow (HQ Q)) := fun Q hQ =>
    measurableSet_shadow (hparts Q hQ).2.1.countable
  calc ∫⁻ x in shadow H, ω (overlap H x)
      = ∫⁻ x in ⋃ Q ∈ Rs, shadow (HQ Q), ω (overlap H x) := by rw [hshU]
    _ = ∑ Q ∈ Rs, ∫⁻ x in shadow (HQ Q), ω (overlap H x) :=
        lintegral_biUnion_finset hshDisj hshMeas _
    _ = ∑ Q ∈ Rs, ∫⁻ x in shadow (HQ Q), ω (overlap (HQ Q) x) := by
        refine Finset.sum_congr rfl fun Q hQ => ?_
        obtain ⟨_, _, _, hHQQ, _, hovlQ, _⟩ := hparts Q hQ
        refine setLIntegral_congr_fun (hshMeas Q hQ) fun x hx => ?_
        have hxQ : x ∈ rectangle Q := by
          obtain ⟨I, hxI⟩ := Set.mem_iUnion.mp hx
          exact hHQQ I.1 I.2 hxI
        exact congrArg ω (hovlQ x hxQ)
    _ ≤ ∑ Q ∈ Rs, ENNReal.ofReal C * volume (shadow (HQ Q)) := by
        refine Finset.sum_le_sum fun Q hQ => ?_
        obtain ⟨_, hHQfin, hHQΓ, hHQQ, _, _, _⟩ := hparts Q hQ
        exact sparse_root_transfer hd D hκ hT (hRsQ Q hQ) hHQfin hHQΓ hHQQ
          (Sparse.mono' (fun I hI => hI.1) hsp)
    _ = ENNReal.ofReal C * ∑ Q ∈ Rs, volume (shadow (HQ Q)) := by
        rw [Finset.mul_sum]
    _ = ENNReal.ofReal C * volume (shadow H) := by
        rw [← measure_biUnion_finset hshDisj hshMeas, ← hshU]

/-- **The transfer under generation relabelling (full all-subfamily sparse clause)**.
For fixed `0 < η ≤ 1`, arbitrary `ω : ℝ≥0∞ → ℝ≥0∞` (representing
`ω : {1, 2, ..., ∞} → [0, ∞]`, with no monotonicity or continuity hypotheses),
and `0 < C`, the sparse overlap bound for all `η`-sparse subfamilies (finite or
infinite) transfers from `𝒟_{κ(Γ)}` to `𝒟_Γ` with the exact same constant `C`. -/
public theorem sparse_countable_transfer {m : ℕ} {d : Fin m → ℕ} (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i)) {Γ : Set (Fin m → ℤ)} {κ : Fin m → ℤ → ℤ}
    (hκ : ∀ i, StrictMono (κ i)) {eta : ℝ} (heta : 0 < eta) (heta1 : eta ≤ 1)
    {ω : ℝ≥0∞ → ℝ≥0∞} {C : ℝ} (hC : 0 < C)
    (hT : CountableSparseOverlapBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D (relabelTuple κ '' Γ)) eta ω C) :
    CountableSparseOverlapBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) eta ω C := by
  have _ := heta1
  exact Countable.countableSparse_of_finite_pos (scaleRectangles_countable D Γ) heta hC
    (sparse_finite_transfer_of_roots hd D hκ hT.toFinite)

/-- **All-subfamily sparse transfer when `ω(∞) = 0`**. When `ω ∞ = 0`, the
all-subfamily sparse overlap bound transfers from `𝒟_{κ(Γ)}` to `𝒟_Γ` for every
`C : ℝ` (including `C ≤ 0`) and every `eta : ℝ`. -/
public theorem sparse_countable_transfer_of_top_zero {m : ℕ} {d : Fin m → ℕ} (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i)) {Γ : Set (Fin m → ℤ)} {κ : Fin m → ℤ → ℤ}
    (hκ : ∀ i, StrictMono (κ i)) {eta : ℝ} {ω : ℝ≥0∞ → ℝ≥0∞} (hω : ω ∞ = 0) {C : ℝ}
    (hT : CountableSparseOverlapBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D (relabelTuple κ '' Γ)) eta ω C) :
    CountableSparseOverlapBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) eta ω C := by
  exact Countable.countableSparse_of_finite_of_top_zero (scaleRectangles_countable D Γ) hω
    (sparse_finite_transfer_of_roots hd D hκ hT.toFinite)

/-- **One direction of the two-sided generation relabelling estimate (full sparse clause)**. If
`κ(Γ) ⊆ Γ'`, `0 < η ≤ 1`, and `ω : ℝ≥0∞ → ℝ≥0∞`, then every positive constant
`0 < C` for `𝒟_{Γ'}` holds for `𝒟_Γ`, and
`sparseBestConstant 𝒟_Γ eta ω ≤ sparseBestConstant 𝒟_{Γ'} eta ω`. -/
public theorem sparse_transfer_of_subset {m : ℕ} {d : Fin m → ℕ} (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i)) {Γ Γ' : Set (Fin m → ℤ)} {κ : Fin m → ℤ → ℤ}
    (hκ : ∀ i, StrictMono (κ i)) (hsub : relabelTuple κ '' Γ ⊆ Γ')
    {eta : ℝ} (heta : 0 < eta) (heta1 : eta ≤ 1) (ω : ℝ≥0∞ → ℝ≥0∞) :
    (∀ C : ℝ, 0 < C →
      CountableSparseOverlapBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ') eta ω C →
        CountableSparseOverlapBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) eta ω C) ∧
    sparseBestConstant (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) eta ω ≤
      sparseBestConstant (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ') eta ω := by
  have h1 : ∀ C : ℝ, 0 < C →
      CountableSparseOverlapBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ') eta ω C →
        CountableSparseOverlapBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) eta ω C := fun C hC hb =>
    sparse_countable_transfer hd D hκ heta heta1 hC
      (hb.mono (scaleRectangles_mono D hsub))
  refine ⟨h1, ?_⟩
  rw [sparseBestConstant_eq_iInf_pos, sparseBestConstant_eq_iInf_pos]
  refine le_iInf fun C => le_iInf fun hC => le_iInf fun hb => ?_
  exact iInf_le_of_le C (iInf_le_of_le hC (iInf_le_of_le (h1 C hC hb) le_rfl))

/-- **The two-sided generation relabelling estimate (full sparse clause, both directions)**.
If `κ(Γ) ⊆ Γ'` and `κ'(Γ') ⊆ Γ` for coordinatewise strictly increasing maps
`κ, κ'`, then for every `0 < η ≤ 1` and arbitrary `ω : ℝ≥0∞ → ℝ≥0∞`, `𝒟_Γ` and
`𝒟_{Γ'}` have the same positive sparse overlap constants and the exact same best
constant `sparseBestConstant`. -/
public theorem sparse_twoSided_constants {m : ℕ} {d : Fin m → ℕ} (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i)) {Γ Γ' : Set (Fin m → ℤ)} {κ κ' : Fin m → ℤ → ℤ}
    (hκ : ∀ i, StrictMono (κ i)) (hκ' : ∀ i, StrictMono (κ' i))
    (hsub : relabelTuple κ '' Γ ⊆ Γ') (hsub' : relabelTuple κ' '' Γ' ⊆ Γ) :
    (∀ (eta : ℝ) (ω : ℝ≥0∞ → ℝ≥0∞) (C : ℝ), 0 < eta → eta ≤ 1 → 0 < C →
      (CountableSparseOverlapBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) eta ω C ↔
        CountableSparseOverlapBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ') eta ω C)) ∧
    (∀ (eta : ℝ) (ω : ℝ≥0∞ → ℝ≥0∞), 0 < eta → eta ≤ 1 →
      sparseBestConstant (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) eta ω =
        sparseBestConstant (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ') eta ω) := by
  refine ⟨fun eta ω C heta heta1 hC =>
      ⟨(sparse_transfer_of_subset hd D hκ' hsub' heta heta1 ω).1 C hC,
        (sparse_transfer_of_subset hd D hκ hsub heta heta1 ω).1 C hC⟩,
    fun eta ω heta heta1 => le_antisymm
      (sparse_transfer_of_subset hd D hκ hsub heta heta1 ω).2
      (sparse_transfer_of_subset hd D hκ' hsub' heta heta1 ω).2⟩

/-- **The two-sided generation relabelling estimate (rational diagonal subspace, full sparse clause)**.
For a linear subspace `V ⊆ ℝ^m` and a diagonal matrix with positive rational
entries `A i > 0`, the families `𝒟_{V ∩ ℤ^m}` and `𝒟_{AV ∩ ℤ^m}` have the same
positive sparse overlap constants and the exact same best constant
`sparseBestConstant` for every `0 < η ≤ 1` and arbitrary `ω : ℝ≥0∞ → ℝ≥0∞`. -/
public theorem sparse_diagonal_subspace {m : ℕ} {d : Fin m → ℕ} (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i)) (V : Submodule ℝ (Fin m → ℝ)) (A : Fin m → ℚ)
    (hA : ∀ i, 0 < A i) :
    let Γ : Set (Fin m → ℤ) := {k : Fin m → ℤ | (fun i => (k i : ℝ)) ∈ V}
    let Γ' : Set (Fin m → ℤ) := {k : Fin m → ℤ | ∃ v ∈ V, ∀ i, (k i : ℝ) = (A i : ℝ) * v i}
    (∀ (eta : ℝ) (ω : ℝ≥0∞ → ℝ≥0∞) (C : ℝ), 0 < eta → eta ≤ 1 → 0 < C →
      (CountableSparseOverlapBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) eta ω C ↔
        CountableSparseOverlapBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ') eta ω C)) ∧
    (∀ (eta : ℝ) (ω : ℝ≥0∞ → ℝ≥0∞), 0 < eta → eta ≤ 1 →
      sparseBestConstant (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) eta ω =
        sparseBestConstant (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ') eta ω) := by
  obtain ⟨κ, κ', hκ, hκ', hsub, hsub'⟩ := Endpoint.exists_diagonal_relabellings V A hA
  exact sparse_twoSided_constants hd D hκ hκ' hsub hsub'

/-- **The transfer under generation relabelling (unified three-estimate statement)**.
Under coordinatewise strictly increasing relabellings `κ`, the logarithmic endpoint
inequality, the `L^p` operator-norm bound (`1 < p < ∞`), and
the full all-subfamily sparse overlap estimate (`0 < η ≤ 1`, arbitrary
`ω : ℝ≥0∞ → ℝ≥0∞`, `0 < C`) all transfer from `𝒟_{κ(Γ)}` to `𝒟_Γ` with the
exact same constant. -/
public theorem relabelling_transfer_all {m : ℕ} {d : Fin m → ℕ} (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i)) (Γ : Set (Fin m → ℤ)) (κ : Fin m → ℤ → ℤ)
    (hκ : ∀ i, StrictMono (κ i)) :
    (∀ α C : ℝ,
      EndpointBound volume rectangle (_root_.Zygmund.DyadicFamilies.scaleRectangles D (relabelTuple κ '' Γ)) α C →
        EndpointBound volume rectangle (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) α C) ∧
    (∀ p C : ℝ, 1 < p →
      LpMaximalBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D (relabelTuple κ '' Γ)) p C →
        LpMaximalBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) p C) ∧
    (∀ (eta : ℝ) (ω : ℝ≥0∞ → ℝ≥0∞) (C : ℝ), 0 < eta → eta ≤ 1 → 0 < C →
      CountableSparseOverlapBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D (relabelTuple κ '' Γ)) eta ω C →
        CountableSparseOverlapBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) eta ω C) := by
  exact ⟨fun _ _ hT => Endpoint.endpoint_transfer hd D hκ hT,
    fun _ _ hp hT => Strong.lp_transfer hd D hκ hp hT,
    fun _ _ _ heta heta1 hC hT => Sparse.sparse_countable_transfer hd D hκ heta heta1 hC hT⟩

/-- **The two-sided generation relabelling estimate (unified three-estimate statement)**.
If `κ(Γ) ⊆ Γ'` and `κ'(Γ') ⊆ Γ` for coordinatewise strictly increasing maps
`κ, κ'`, then `𝒟_Γ` and `𝒟_{Γ'}` have the same admissible constants and best
constants for the endpoint, strong and sparse overlap estimates. -/
public theorem twoSided_relabelling_all {m : ℕ} {d : Fin m → ℕ} (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i)) {Γ Γ' : Set (Fin m → ℤ)} {κ κ' : Fin m → ℤ → ℤ}
    (hκ : ∀ i, StrictMono (κ i)) (hκ' : ∀ i, StrictMono (κ' i))
    (hsub : relabelTuple κ '' Γ ⊆ Γ') (hsub' : relabelTuple κ' '' Γ' ⊆ Γ) :
    ((∀ α C : ℝ,
        EndpointBound volume rectangle (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) α C ↔
          EndpointBound volume rectangle (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ') α C) ∧
      (∀ α : ℝ,
        endpointBestConstant (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) α =
          endpointBestConstant (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ') α)) ∧
    ((∀ p C : ℝ, 1 < p →
        (LpMaximalBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) p C ↔
          LpMaximalBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ') p C)) ∧
      (∀ p : ℝ, 1 < p →
        lpBestConstant (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) p =
          lpBestConstant (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ') p)) ∧
    ((∀ (eta : ℝ) (ω : ℝ≥0∞ → ℝ≥0∞) (C : ℝ), 0 < eta → eta ≤ 1 → 0 < C →
        (CountableSparseOverlapBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) eta ω C ↔
          CountableSparseOverlapBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ') eta ω C)) ∧
      (∀ (eta : ℝ) (ω : ℝ≥0∞ → ℝ≥0∞), 0 < eta → eta ≤ 1 →
        sparseBestConstant (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) eta ω =
          sparseBestConstant (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ') eta ω)) := by
  exact ⟨Endpoint.endpoint_twoSided_constants hd D hκ hκ' hsub hsub',
    Strong.lp_twoSided_constants hd D hκ hκ' hsub hsub',
    Sparse.sparse_twoSided_constants hd D hκ hκ' hsub hsub'⟩

/-- **The two-sided generation relabelling estimate (unified rational positive diagonal subspace)**.
For a linear subspace `V ⊆ ℝ^m` and a diagonal matrix with positive rational
entries `A i > 0`, `𝒟_{V ∩ ℤ^m}` and `𝒟_{AV ∩ ℤ^m}` have the same constants
and best constants for the endpoint, strong and sparse overlap estimates. -/
public theorem diagonal_subspace_all {m : ℕ} {d : Fin m → ℕ} (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i)) (V : Submodule ℝ (Fin m → ℝ)) (A : Fin m → ℚ)
    (hA : ∀ i, 0 < A i) :
    let Γ : Set (Fin m → ℤ) := {k : Fin m → ℤ | (fun i => (k i : ℝ)) ∈ V}
    let Γ' : Set (Fin m → ℤ) := {k : Fin m → ℤ | ∃ v ∈ V, ∀ i, (k i : ℝ) = (A i : ℝ) * v i}
    ((∀ α C : ℝ,
        EndpointBound volume rectangle (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) α C ↔
          EndpointBound volume rectangle (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ') α C) ∧
      (∀ α : ℝ,
        endpointBestConstant (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) α =
          endpointBestConstant (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ') α)) ∧
    ((∀ p C : ℝ, 1 < p →
        (LpMaximalBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) p C ↔
          LpMaximalBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ') p C)) ∧
      (∀ p : ℝ, 1 < p →
        lpBestConstant (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) p =
          lpBestConstant (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ') p)) ∧
    ((∀ (eta : ℝ) (ω : ℝ≥0∞ → ℝ≥0∞) (C : ℝ), 0 < eta → eta ≤ 1 → 0 < C →
        (CountableSparseOverlapBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) eta ω C ↔
          CountableSparseOverlapBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ') eta ω C)) ∧
      (∀ (eta : ℝ) (ω : ℝ≥0∞ → ℝ≥0∞), 0 < eta → eta ≤ 1 →
        sparseBestConstant (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) eta ω =
          sparseBestConstant (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ') eta ω)) := by
  obtain ⟨κ, κ', hκ, hκ', hsub, hsub'⟩ := Endpoint.exists_diagonal_relabellings V A hA
  exact twoSided_relabelling_all hd D hκ hκ' hsub hsub'

/-- **The sparse-overlap sharpness argument comparison identity** (sharpness of sparse overlap under weak incomparability). For any
finite family `G : Finset (Rectangle d)` and parameters `0 < c`, `0 < ξ`, the
extended-real overlap integral `∫⁻_{sh G} exp(c h_G^ξ) dx` used in
`CountableSparseOverlapBound` equals the shifted Bochner integral
`∫_{sh G} (exp(c h_G^ξ) - 1) dx` from `Zygmund/SparseOverlap/Sharpness/Statements.lean` plus
`volume (shadow G)`. -/
public theorem shiftedExponentialOverlapIntegral_eq {m : ℕ} {d : Fin m → ℕ}
    (G : Finset (Rectangle d)) {c ξ : ℝ} (hc : 0 < c) (hξ : 0 < ξ) :
    ∫⁻ x in shadow (G : Set (Rectangle d)),
        exp (ENNReal.ofReal c * overlap (G : Set (Rectangle d)) x ^ ξ) =
      ENNReal.ofReal (∫ x in shadow (G : Set (Rectangle d)),
        (Real.exp (c * (∑ R ∈ G, (rectangle R).indicator (fun _ => (1 : ℝ)) x) ^ ξ) - 1)) +
      volume (shadow (G : Set (Rectangle d))) := by
  let hReal : Point d → ℝ := fun x => ∑ R ∈ G, (rectangle R).indicator (fun _ => (1 : ℝ)) x
  have hReal_nonneg : ∀ x, 0 ≤ hReal x := fun x =>
    Finset.sum_nonneg fun R _ => Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have hReal_le : ∀ x, hReal x ≤ (G.card : ℝ) := fun x => by
    calc hReal x ≤ ∑ _R ∈ G, (1 : ℝ) := Finset.sum_le_sum fun R _ => by
          by_cases hx : x ∈ rectangle R <;> simp [hx]
      _ = (G.card : ℝ) := by simp
  have hReal_meas : Measurable hReal :=
    Finset.measurable_sum G fun R _ => measurable_const.indicator (measurableSet_rectangle R)
  have hovl_eq : ∀ x, overlap (G : Set (Rectangle d)) x = ENNReal.ofReal (hReal x) := by
    intro x
    rw [overlap, tsum_subtype (G : Set (Rectangle d))
      (fun R => (rectangle R).indicator (fun _ => (1 : ℝ≥0∞)) x),
      tsum_eq_sum (s := G) (fun R hR => Set.indicator_of_notMem (mt Finset.mem_coe.mp hR) _)]
    rw [ENNReal.ofReal_sum_of_nonneg (fun R _ => Set.indicator_nonneg (fun _ _ => zero_le_one) x)]
    refine Finset.sum_congr rfl fun R hR => ?_
    rw [Set.indicator_of_mem (Finset.mem_coe.mpr hR)]
    by_cases hx : x ∈ rectangle R <;> simp [hx]
  have hf_nonneg : ∀ x, 0 ≤ Real.exp (c * hReal x ^ ξ) - 1 := fun x =>
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hc.le (Real.rpow_nonneg (hReal_nonneg x) ξ)))
  have hf_meas : Measurable fun x => Real.exp (c * hReal x ^ ξ) - 1 :=
    (((hReal_meas.pow_const ξ).const_mul c).exp).sub_const 1
  have hsh_lt : volume (shadow (G : Set (Rectangle d))) < ∞ := by
    have hsub : shadow (G : Set (Rectangle d)) ⊆ ⋃ R ∈ G, rectangle R := by
      intro x hx
      obtain ⟨R, hxR⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion₂.mpr ⟨R.1, Finset.mem_coe.mp R.2, hxR⟩
    exact (measure_mono hsub).trans_lt ((measure_biUnion_finset_le G rectangle).trans_lt
      (ENNReal.sum_lt_top.mpr fun R _ => lt_top_iff_ne_top.mpr (volume_rectangle_ne_top R)))
  have hf_int : IntegrableOn (fun x => Real.exp (c * hReal x ^ ξ) - 1)
      (shadow (G : Set (Rectangle d))) volume := by
    refine IntegrableOn.of_bound hsh_lt hf_meas.aestronglyMeasurable
      (Real.exp (c * (G.card : ℝ) ^ ξ)) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg x)]
    have hpow : hReal x ^ ξ ≤ (G.card : ℝ) ^ ξ :=
      Real.rpow_le_rpow (hReal_nonneg x) (hReal_le x) hξ.le
    have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hpow hc.le)
    linarith
  have hpoint : ∀ x, exp (ENNReal.ofReal c * overlap (G : Set (Rectangle d)) x ^ ξ) =
      ENNReal.ofReal (Real.exp (c * hReal x ^ ξ) - 1) + 1 := by
    intro x
    have hv : 0 ≤ c * hReal x ^ ξ :=
      mul_nonneg hc.le (Real.rpow_nonneg (hReal_nonneg x) ξ)
    rw [hovl_eq x, ENNReal.ofReal_rpow_of_nonneg (hReal_nonneg x) hξ.le,
      ← ENNReal.ofReal_mul hc.le, exp_ofReal' hv, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (hf_nonneg x) zero_le_one, sub_add_cancel]
  calc ∫⁻ x in shadow (G : Set (Rectangle d)),
        exp (ENNReal.ofReal c * overlap (G : Set (Rectangle d)) x ^ ξ)
      = ∫⁻ x in shadow (G : Set (Rectangle d)),
          (ENNReal.ofReal (Real.exp (c * hReal x ^ ξ) - 1) + 1) :=
        lintegral_congr hpoint
    _ = (∫⁻ x in shadow (G : Set (Rectangle d)),
          ENNReal.ofReal (Real.exp (c * hReal x ^ ξ) - 1)) +
          volume (shadow (G : Set (Rectangle d))) := by
        rw [lintegral_add_right _ measurable_const, lintegral_one, Measure.restrict_apply_univ]
    _ = ENNReal.ofReal (∫ x in shadow (G : Set (Rectangle d)),
          (Real.exp (c * hReal x ^ ξ) - 1)) +
          volume (shadow (G : Set (Rectangle d))) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hf_int (Filter.Eventually.of_forall hf_nonneg)]

/-- **Equivalence with `HalfSparseExponential`** (the sparse exponential overlap bound). For
any countable ambient family `E` and strictly positive constant `0 < C`, the
finite-subfamily exponential overlap bound `HalfSparseExponential volume rectangle E γ c C`
is equivalent to the all-subfamily bound
`CountableSparseOverlapBound E (1 / 2) (fun t => exp (ENNReal.ofReal c * t ^ (1 / γ))) C`. -/
public theorem halfSparseExponential_iff_countableSparse {m : ℕ} {d : Fin m → ℕ}
    {E : Set (Rectangle d)} (hE : E.Countable) {γ c C : ℝ} (hC : 0 < C) :
    HalfSparseExponential volume rectangle E γ c C ↔
      CountableSparseOverlapBound E (1 / 2)
        (fun t => exp (ENNReal.ofReal c * t ^ (1 / γ))) C := by
  constructor
  · intro h
    refine Countable.countableSparse_of_finite_pos hE (by norm_num : (0 : ℝ) < 1 / 2) hC ?_
    intro H hHE hHfin hHsp
    exact h H hHE hHfin hHsp
  · intro h G hGE hGfin hGsp
    exact h.toFinite G hGE hGfin hGsp

/-- **Two-sided relabelling invariance for the sparse-overlap sharpness argument / the sparse exponential overlap bound weight**.
Under two-sided relabelling (`κ(Γ) ⊆ Γ'` and `κ'(Γ') ⊆ Γ`), the exponential
overlap weight `ω(t) = exp(c t^ξ)` (which satisfies `ω(∞) = ∞` for `c, ξ > 0`)
has the exact same positive constants and best constant on `𝒟_Γ` and `𝒟_{Γ'}`
for every `0 < η ≤ 1`, and `HalfSparseExponential` transfers in both directions
with the same positive constant. The explicit sparse examples supply the
corresponding lower bounds. -/
public theorem exponentialOverlap_twoSidedRelabelling {m : ℕ} {d : Fin m → ℕ} (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i)) {Γ Γ' : Set (Fin m → ℤ)} {κ κ' : Fin m → ℤ → ℤ}
    (hκ : ∀ i, StrictMono (κ i)) (hκ' : ∀ i, StrictMono (κ' i))
    (hsub : relabelTuple κ '' Γ ⊆ Γ') (hsub' : relabelTuple κ' '' Γ' ⊆ Γ)
    {eta : ℝ} (heta : 0 < eta) (heta1 : eta ≤ 1) (c ξ : ℝ) :
    (∀ C : ℝ, 0 < C →
      (CountableSparseOverlapBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) eta
          (fun t => exp (ENNReal.ofReal c * t ^ ξ)) C ↔
        CountableSparseOverlapBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ') eta
          (fun t => exp (ENNReal.ofReal c * t ^ ξ)) C)) ∧
    sparseBestConstant (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) eta
        (fun t => exp (ENNReal.ofReal c * t ^ ξ)) =
      sparseBestConstant (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ') eta
        (fun t => exp (ENNReal.ofReal c * t ^ ξ)) ∧
    (∀ γ C : ℝ, 0 < C →
      (HalfSparseExponential volume rectangle (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) γ c C ↔
        HalfSparseExponential volume rectangle (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ') γ c C)) := by
  have htwo := Sparse.sparse_twoSided_constants hd D hκ hκ' hsub hsub'
  refine ⟨fun C hC => htwo.1 eta (fun t => exp (ENNReal.ofReal c * t ^ ξ)) C heta heta1 hC,
    htwo.2 eta (fun t => exp (ENNReal.ofReal c * t ^ ξ)) heta heta1,
    fun γ C hC => ?_⟩
  rw [halfSparseExponential_iff_countableSparse (scaleRectangles_countable D Γ) hC,
    halfSparseExponential_iff_countableSparse (scaleRectangles_countable D Γ') hC]
  exact htwo.1 (1 / 2) (fun t => exp (ENNReal.ofReal c * t ^ (1 / γ))) C
    (by norm_num) (by norm_num) hC

end

end Zygmund.DyadicFamilies.HalfOpen.Relabelling.Sparse
