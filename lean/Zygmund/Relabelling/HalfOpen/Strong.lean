module

public import Zygmund.Relabelling.Lebesgue
public import Zygmund.Relabelling.Transfer
public import Zygmund.Relabelling.BestConstants
public import Zygmund.FixedFamily.HalfOpen.RectangleFamilies
public import Zygmund.Relabelling.HalfOpen.Finite
public import Zygmund.Relabelling.HalfOpen.Countable
public import Zygmund.Relabelling.HalfOpen.Endpoint

/-!
# Strong-type `L^p` transfer and best constants under relabelling (the transfer under generation relabelling, the two-sided generation relabelling estimate)

This module states and proves the `L^p` (`1 < p < ∞`) operator-norm clause of
the transfer under generation relabelling and both directions of the `L^p`
best-constants comparison in the two-sided generation relabelling estimate, including
the rational positive diagonal subspace specialization `Γ = V ∩ ℤ^m` and
`Γ' = AV ∩ ℤ^m`:
- normalized `p`-th-power integral identities on paired roots `(Q, Q')` for
  `M_F f` and `|f|`;
- one-root, finite-family, and full countable `𝒟_Γ` `L^p` transfer with the
  exact same constant;
- two-sided equality of `L^p` constants and of the best constant
  `lpBestConstant`;
- the diagonal rational subspace specialization reusing
  `Endpoint.exists_diagonal_relabellings`.
-/

open BoxIntegral MeasureTheory
open scoped ENNReal Classical

namespace Zygmund.DyadicFamilies.HalfOpen.Relabelling.Strong

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification
open Zygmund.DyadicFamilies.Continuous Zygmund.DyadicFamilies.Relabelling
open Zygmund.DyadicFamilies.HalfOpen.Relabelling.Finite
open Zygmund.DyadicFamilies.HalfOpen.Relabelling.Countable
open Zygmund.DyadicFamilies.HalfOpen.Relabelling.Endpoint

noncomputable section

/-- The best constant in `[0, ∞]` for the `L^p` operator norm bound on `G`: the
infimum of `ENNReal.ofReal C` over all `C ≥ 0` satisfying `LpMaximalBound G p C`
(and `∞` when no finite constant holds). -/
@[expose] public def lpBestConstant {m : ℕ} {d : Fin m → ℕ}
    (G : Set (Rectangle d)) (p : ℝ) : ℝ≥0∞ :=
  ⨅ (C : ℝ) (_ : 0 ≤ C) (_ : LpMaximalBound G p C), ENNReal.ofReal C

/-- Passing to a subfamily of a countable family cannot increase the best `L^p`
constant. -/
public theorem lpBestConstant_mono {m : ℕ} {d : Fin m → ℕ}
    {G G' : Set (Rectangle d)} (hG' : G'.Countable) (h : G ⊆ G') (p : ℝ) :
    lpBestConstant G p ≤ lpBestConstant G' p := by
  unfold lpBestConstant
  refine le_iInf fun C => le_iInf fun hC => le_iInf fun hG'b => ?_
  exact iInf_le_of_le C (iInf_le_of_le hC (iInf_le_of_le (LpMaximalBound.mono hG' h hG'b) le_rfl))

/-- **Normalized `L^p` maximal integral equality on a root**
(the transfer under generation relabelling). Under the average and pointwise maximal identities
on `(Q, Q')`, for any measurable `f : Point d → ℝ` and `p : ℝ`, the normalized
`p`-th-power integrals of `M_F f` on `Q` and `M_{F'}(f ∘ π)` on `Q'` agree. -/
public theorem normalized_rpow_maximal_eq {m : ℕ} {d : Fin m → ℕ}
    {Q Q' : Rectangle d} {F F' : Set (Rectangle d)} (hF : F.Finite)
    {π : Point d → Point d}
    (havg : ∀ g : Point d → ℝ≥0∞, AEMeasurable g (volume.restrict (rectangle Q)) →
      (∫⁻ y in rectangle Q', g (π y)) / volume (rectangle Q') =
        (∫⁻ x in rectangle Q, g x) / volume (rectangle Q))
    (hmax : ∀ g : Point d → ℝ, AEMeasurable g (volume.restrict (rectangle Q)) →
      ∀ y ∈ rectangle Q', maximal F' (g ∘ π) y = maximal F g (π y))
    {f : Point d → ℝ} (hfm : Measurable f) (p : ℝ) :
    (∫⁻ x in rectangle Q, maximal F f x ^ p) / volume (rectangle Q) =
      (∫⁻ y in rectangle Q', maximal F' (f ∘ π) y ^ p) / volume (rectangle Q') := by
  have hMm : Measurable fun x => maximal F f x ^ p :=
    (measurable_setAverageMaximal hF.countable f).pow_const p
  rw [(havg (fun x => maximal F f x ^ p) hMm.aemeasurable).symm]
  congr 1
  refine setLIntegral_congr_fun (measurableSet_rectangle Q') fun y hy => ?_
  rw [hmax f hfm.aemeasurable y hy]

/-- **Normalized `L^p` input integral equality on a root**
(the transfer under generation relabelling). Under the average identity on `(Q, Q')`, for any
measurable `f : Point d → ℝ` and `p : ℝ`, the normalized `p`-th-power integrals
of `|f|` on `Q` and `|f ∘ π|` on `Q'` agree. -/
public theorem normalized_rpow_input_eq {m : ℕ} {d : Fin m → ℕ}
    {Q Q' : Rectangle d} {π : Point d → Point d}
    (havg : ∀ g : Point d → ℝ≥0∞, AEMeasurable g (volume.restrict (rectangle Q)) →
      (∫⁻ y in rectangle Q', g (π y)) / volume (rectangle Q') =
        (∫⁻ x in rectangle Q, g x) / volume (rectangle Q))
    {f : Point d → ℝ} (hfm : Measurable f) (p : ℝ) :
    (∫⁻ x in rectangle Q, ENNReal.ofReal |f x| ^ p) / volume (rectangle Q) =
      (∫⁻ y in rectangle Q', ENNReal.ofReal |(f ∘ π) y| ^ p) / volume (rectangle Q') := by
  exact (havg (fun x => ENNReal.ofReal |f x| ^ p)
    ((ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hfm)).pow_const p).aemeasurable).symm

/-- **One-root `L^p` transfer** (the transfer under generation relabelling). An `L^p` operator
norm bound (`1 < p < ∞`) with constant `C` on `𝒟_{κ(Γ)}` transfers in integral
form to any finite `F ⊆ 𝒟_Γ` of subrectangles of a grid root `Q`, restricted to
`Q`, with the same constant `C`. -/
public theorem lp_root_transfer {m : ℕ} {d : Fin m → ℕ} (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i)) {Γ : Set (Fin m → ℤ)} {κ : Fin m → ℤ → ℤ}
    (hκ : ∀ i, StrictMono (κ i)) {p C : ℝ} (hp : 1 < p)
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
    Finite.measurableRelabelling m d hd D Γ κ hκ Q Q' c hQ hQ' F hF hFΓ hFQ
  set G' := _root_.Zygmund.DyadicFamilies.scaleRectangles D (relabelTuple κ '' Γ) with hG'
  set fh := (rectangle Q').indicator (f ∘ π) with hfh
  have hfhm : Measurable fh := (hfm.comp hπ).indicator (measurableSet_rectangle Q')
  have hM'm : Measurable fun y => setAverageMaximal volume rectangle G' fh y ^ p :=
    (measurable_setAverageMaximal (scaleRectangles_countable D _) fh).pow_const p
  have hfp : ∫⁻ x, ENNReal.ofReal |fh x| ^ p =
      ∫⁻ y in rectangle Q', ENNReal.ofReal |(f ∘ π) y| ^ p := by
    have h1 : (fun x => ENNReal.ofReal |fh x| ^ p) =
        (rectangle Q').indicator fun y => ENNReal.ofReal |(f ∘ π) y| ^ p := by
      funext x
      by_cases hx : x ∈ rectangle Q' <;> simp [hfh, hx, ENNReal.zero_rpow_of_pos hp0]
    rw [h1, lintegral_indicator (measurableSet_rectangle Q')]
  have hnorm :
      (∫⁻ x in rectangle Q, maximal F f x ^ p) / volume (rectangle Q) ≤
        ENNReal.ofReal C ^ p *
          ((∫⁻ x in rectangle Q, ENNReal.ofReal |f x| ^ p) / volume (rectangle Q)) := by
    rw [normalized_rpow_maximal_eq hF havg hmax hfm p, normalized_rpow_input_eq havg hfm p]
    calc (∫⁻ y in rectangle Q', maximal F' (f ∘ π) y ^ p) / volume (rectangle Q')
        ≤ (∫⁻ y in rectangle Q', setAverageMaximal volume rectangle G' fh y ^ p) /
            volume (rectangle Q') := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          refine mul_le_mul' (setLIntegral_mono hM'm fun y _ => ?_) le_rfl
          have h1 : maximal F' (f ∘ π) y = maximal F' fh y :=
            (maximal_indicator hF'Q' (f ∘ π) y).symm
          rw [h1]
          exact ENNReal.rpow_le_rpow (setAverageMaximal_mono volume rectangle hF'Γ fh y) hp0.le
      _ ≤ (∫⁻ y, setAverageMaximal volume rectangle G' fh y ^ p) / volume (rectangle Q') := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul' (setLIntegral_le_lintegral _ _) le_rfl
      _ ≤ (ENNReal.ofReal C ^ p * ∫⁻ x, ENNReal.ofReal |fh x| ^ p) / volume (rectangle Q') := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul' (lpBound_lintegral (scaleRectangles_countable D _) hp hT hfhm) le_rfl
      _ = ENNReal.ofReal C ^ p *
            ((∫⁻ y in rectangle Q', ENNReal.ofReal |(f ∘ π) y| ^ p) / volume (rectangle Q')) := by
          rw [hfp, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
  calc ∫⁻ x in rectangle Q, maximal F f x ^ p
      = ((∫⁻ x in rectangle Q, maximal F f x ^ p) / volume (rectangle Q)) *
          volume (rectangle Q) :=
        (ENNReal.div_mul_cancel (volume_rectangle_ne_zero Q) (volume_rectangle_ne_top Q)).symm
    _ ≤ (ENNReal.ofReal C ^ p *
          ((∫⁻ x in rectangle Q, ENNReal.ofReal |f x| ^ p) / volume (rectangle Q))) *
          volume (rectangle Q) :=
        mul_le_mul' hnorm le_rfl
    _ = ENNReal.ofReal C ^ p * ∫⁻ x in rectangle Q, ENNReal.ofReal |f x| ^ p := by
        rw [mul_assoc, ENNReal.div_mul_cancel (volume_rectangle_ne_zero Q)
          (volume_rectangle_ne_top Q)]

/-- **Finite-family `L^p` transfer** (the transfer under generation relabelling). Partition a
finite family `F ⊆ 𝒟_Γ` among disjoint grid roots via `finite_root_partition`
and sum the one-root `L^p` integral estimate over the roots. -/
public theorem lp_finite_transfer {m : ℕ} {d : Fin m → ℕ} (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i)) {Γ : Set (Fin m → ℤ)} {κ : Fin m → ℤ → ℤ}
    (hκ : ∀ i, StrictMono (κ i)) {p C : ℝ} (hp : 1 < p)
    (hT : LpMaximalBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D (relabelTuple κ '' Γ)) p C)
    {F : Set (Rectangle d)} (hF : F.Finite) (hFΓ : F ⊆ _root_.Zygmund.DyadicFamilies.scaleRectangles D Γ)
    {f : Point d → ℝ} (hfm : Measurable f) :
    ∫⁻ x, maximal F f x ^ p ≤
      ENNReal.ofReal C ^ p * ∫⁻ x, ENNReal.ofReal |f x| ^ p := by
  have hp0 : (0 : ℝ) < p := by linarith
  obtain ⟨c, Rs, hRsQ, hdisj, hcover, hparts⟩ := Finite.finite_root_partition D hF hFΓ
  have hsupp : Function.support (fun x => maximal F f x ^ p) ⊆ ⋃ Q ∈ Rs, rectangle Q := by
    intro x hx
    by_contra hxn
    have h0 : maximal F f x = 0 := by
      unfold maximal
      refine le_antisymm (iSup₂_le fun I hI => iSup_le fun hxI => ?_) bot_le
      obtain ⟨Q, hQ, hIQ⟩ := hcover I hI
      exact absurd (Set.mem_iUnion₂.mpr ⟨Q, hQ, hIQ hxI⟩) hxn
    exact hx (by simp only [h0, ENNReal.zero_rpow_of_pos hp0])
  calc ∫⁻ x, maximal F f x ^ p
      = ∫⁻ x in ⋃ Q ∈ Rs, rectangle Q, maximal F f x ^ p :=
        (setLIntegral_eq_of_support_subset hsupp).symm
    _ = ∑ Q ∈ Rs, ∫⁻ x in rectangle Q, maximal F f x ^ p :=
        lintegral_biUnion_finset hdisj (fun Q _ => measurableSet_rectangle Q) _
    _ = ∑ Q ∈ Rs, ∫⁻ x in rectangle Q,
          maximal {I | I ∈ F ∧ rectangle I ⊆ rectangle Q} f x ^ p := by
        refine Finset.sum_congr rfl fun Q hQ => ?_
        obtain ⟨_, _, _, _, hmaxQ, _, _⟩ := hparts Q hQ
        refine setLIntegral_congr_fun (measurableSet_rectangle Q) fun x hx => ?_
        rw [hmaxQ f x hx]
    _ ≤ ∑ Q ∈ Rs, ENNReal.ofReal C ^ p * ∫⁻ x in rectangle Q, ENNReal.ofReal |f x| ^ p := by
        refine Finset.sum_le_sum fun Q hQ => ?_
        obtain ⟨_, hFQfin, hFQΓ, hFQQ, _, _, _⟩ := hparts Q hQ
        exact lp_root_transfer hd D hκ hp hT (hRsQ Q hQ) hFQfin hFQΓ hFQQ hfm
    _ = ENNReal.ofReal C ^ p * ∫⁻ x in ⋃ Q ∈ Rs, rectangle Q, ENNReal.ofReal |f x| ^ p := by
        rw [← Finset.mul_sum, lintegral_biUnion_finset hdisj
          (fun Q _ => measurableSet_rectangle Q)]
    _ ≤ ENNReal.ofReal C ^ p * ∫⁻ x, ENNReal.ofReal |f x| ^ p := by
        gcongr
        exact Measure.restrict_le_self

/-- **The transfer under generation relabelling (`L^p` clause)**. An `L^p` operator
norm bound (`1 < p < ∞`) with constant `C` on `𝒟_{κ(Γ)}` holds on `𝒟_Γ` with
the exact same constant `C`. -/
public theorem lp_transfer {m : ℕ} {d : Fin m → ℕ} (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i)) {Γ : Set (Fin m → ℤ)} {κ : Fin m → ℤ → ℤ}
    (hκ : ∀ i, StrictMono (κ i)) {p C : ℝ} (hp : 1 < p)
    (hT : LpMaximalBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D (relabelTuple κ '' Γ)) p C) :
    LpMaximalBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) p C := by
  exact Countable.lp_countable_of_finite (scaleRectangles_countable D Γ) hp
    fun F hFG hF f hfm => lp_finite_transfer hd D hκ hp hT hF hFG hfm

/-- **One direction of the two-sided generation relabelling estimate (`L^p` clause)**. If
`κ(Γ) ⊆ Γ'` and `1 < p < ∞`, every `L^p` operator-norm constant for `𝒟_{Γ'}`
holds for `𝒟_Γ`, and `lpBestConstant 𝒟_Γ p ≤ lpBestConstant 𝒟_{Γ'} p`. -/
public theorem lp_transfer_of_subset {m : ℕ} {d : Fin m → ℕ} (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i)) {Γ Γ' : Set (Fin m → ℤ)} {κ : Fin m → ℤ → ℤ}
    (hκ : ∀ i, StrictMono (κ i)) (hsub : relabelTuple κ '' Γ ⊆ Γ')
    {p : ℝ} (hp : 1 < p) :
    (∀ C : ℝ, LpMaximalBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ') p C →
      LpMaximalBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) p C) ∧
    lpBestConstant (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) p ≤
      lpBestConstant (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ') p := by
  have h1 : ∀ C : ℝ, LpMaximalBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ') p C →
      LpMaximalBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) p C := fun C hb =>
    Strong.lp_transfer hd D hκ hp
      (LpMaximalBound.mono (scaleRectangles_countable D Γ') (scaleRectangles_mono D hsub) hb)
  refine ⟨h1, ?_⟩
  unfold lpBestConstant
  refine le_iInf fun C => le_iInf fun hC => le_iInf fun hb => ?_
  exact iInf_le_of_le C (iInf_le_of_le hC (iInf_le_of_le (h1 C hb) le_rfl))

/-- **The two-sided generation relabelling estimate (`L^p` clause, both directions)**.
If `κ(Γ) ⊆ Γ'` and `κ'(Γ') ⊆ Γ` for coordinatewise strictly increasing maps
`κ, κ'`, then `𝒟_Γ` and `𝒟_{Γ'}` have the same `L^p` operator-norm constants
and the exact same best `L^p` constant for every `1 < p < ∞`. -/
public theorem lp_twoSided_constants {m : ℕ} {d : Fin m → ℕ} (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i)) {Γ Γ' : Set (Fin m → ℤ)} {κ κ' : Fin m → ℤ → ℤ}
    (hκ : ∀ i, StrictMono (κ i)) (hκ' : ∀ i, StrictMono (κ' i))
    (hsub : relabelTuple κ '' Γ ⊆ Γ') (hsub' : relabelTuple κ' '' Γ' ⊆ Γ) :
    (∀ p C : ℝ, 1 < p →
      (LpMaximalBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) p C ↔
        LpMaximalBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ') p C)) ∧
    (∀ p : ℝ, 1 < p →
      lpBestConstant (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) p =
        lpBestConstant (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ') p) := by
  refine ⟨fun p C hp =>
      ⟨(lp_transfer_of_subset hd D hκ' hsub' hp).1 C,
        (lp_transfer_of_subset hd D hκ hsub hp).1 C⟩,
    fun p hp => le_antisymm
      (lp_transfer_of_subset hd D hκ hsub hp).2
      (lp_transfer_of_subset hd D hκ' hsub' hp).2⟩

/-- **The two-sided generation relabelling estimate (rational diagonal subspace, `L^p` clause)**.
For a linear subspace `V ⊆ ℝ^m` and a diagonal matrix with positive rational
entries `A i > 0`, the families `𝒟_{V ∩ ℤ^m}` and `𝒟_{AV ∩ ℤ^m}` have the same
`L^p` operator-norm constants and the exact same best `L^p` constant for every
`1 < p < ∞`. -/
public theorem lp_diagonal_subspace {m : ℕ} {d : Fin m → ℕ} (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i)) (V : Submodule ℝ (Fin m → ℝ)) (A : Fin m → ℚ)
    (hA : ∀ i, 0 < A i) :
    let Γ : Set (Fin m → ℤ) := {k : Fin m → ℤ | (fun i => (k i : ℝ)) ∈ V}
    let Γ' : Set (Fin m → ℤ) := {k : Fin m → ℤ | ∃ v ∈ V, ∀ i, (k i : ℝ) = (A i : ℝ) * v i}
    (∀ p C : ℝ, 1 < p →
      (LpMaximalBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) p C ↔
        LpMaximalBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ') p C)) ∧
    (∀ p : ℝ, 1 < p →
      lpBestConstant (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) p =
        lpBestConstant (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ') p) := by
  obtain ⟨κ, κ', hκ, hκ', hsub, hsub'⟩ := Endpoint.exists_diagonal_relabellings V A hA
  exact lp_twoSided_constants hd D hκ hκ' hsub hsub'

end

end Zygmund.DyadicFamilies.HalfOpen.Relabelling.Strong
