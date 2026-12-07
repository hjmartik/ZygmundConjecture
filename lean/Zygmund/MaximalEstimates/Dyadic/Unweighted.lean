module

public import Zygmund.MaximalEstimates.Dyadic.Statements
public import Zygmund.MaximalEstimates.Dyadic.ProjectedEstimates
public import Zygmund.MaximalEstimates.LeafAveraging
public import Zygmund.MaximalEstimates.Countable
public import Zygmund.MaximalEstimates.Forest
public import Zygmund.MaximalEstimates.FamilyProperties
public import Zygmund.MaximalEstimates.Euclidean
public import Zygmund.MaximalEstimates.FiniteProductFamilies
public import Zygmund.DyadicGeometry.GridFamilies
public import Zygmund.DyadicGeometry.ProductLp
public import Zygmund.DyadicGeometry.ProductContainment
public import Zygmund.MartingaleProjection.FiniteFamilies
public import Zygmund.MartingaleEstimates.OperatorComparison
public import Zygmund.MeasureTheory.LpSeminorm
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# The maximal estimate from the finite maximal estimate

The maximal estimate for weakly incomparable families follows from the finite
maximal estimate (`FiniteMaximal`):

* a finite family lies in finitely many pairwise disjoint top rectangles `I₀`, all of whose
  factors have one common side length, and the `p`-th power integrals add over them
  (localization to disjoint large rectangles);
* on one `I₀`, the input is replaced by the averages `f̃ = ∑_J E_J |f|` on the smallest
  cubes, which have the same averages over every member of the family and no larger norm
  (replacement by averages on the smallest cubes);
* the finite estimate is applied to `f̃ + ε 1_{I₀}`, which is strictly positive on `I₀` and
  constant on the smallest product cubes, and `ε ↓ 0`;
* monotone convergence passes the uniform estimate from finite subfamilies to `G`.

The finite estimate is stated in grouped coordinates `∏_i ℝ^{d_i}` (`ProductPoint d`) with
the maximal function `productMaximal`, and the maximal estimate for weakly incomparable families in flattened coordinates
`ℝ^d` (`Point d`) with `maximal`. The measure-preserving regrouping of coordinates
identifies the two in the last step.

Localization, averaging, positive perturbation and exhaustion extend
`FiniteMaximal` to the whole grid with the same constant. The corresponding
arguments are in `GeneralInputs`, `FiniteGridFamilies`, and `CountableGridFamilies` under
`Zygmund.MaximalEstimates.WeakIncomparability`.
-/

open BoxIntegral MeasureTheory
open scoped BigOperators ENNReal Classical

@[expose] public section

namespace Zygmund.DyadicFamilies.Maximal

open Zygmund.RectangleGeometry Zygmund.Dyadic.Specification
open Zygmund.Dyadic Zygmund.Dyadic.Geometry Zygmund.Dyadic.Projection

noncomputable section

variable {m : ℕ} {d : Fin m → ℕ}

/-- The finite maximal estimate for fixed block dimensions `d`,
with constant `C`: for every finite setting `(𝒟, I₀, k, f)`, every weakly incomparable
`G ⊂ 𝒟₀` and `1 < p < ∞`, `‖M_G f‖_p ≤ C (p')^(m-1) ‖f‖_p`. -/
def FiniteBound (d : Fin m → ℕ) (C : ℝ) : Prop :=
  ∀ (D : ∀ i, CubeGrid (d i)) (I : Rectangle d) (k : ℤ) (f : ProductPoint d → ℝ),
    FiniteSetting D I k f →
    ∀ (G : Set (Rectangle d)), G ⊆ finiteRectangles D I k → WeaklyIncomparable G →
      ∀ (p : ℝ), 1 < p →
        eLpNorm (productMaximal G f) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal (C * (p / (p - 1)) ^ (m - 1)) * eLpNorm f (ENNReal.ofReal p) volume

/-! ## One top rectangle: the finite estimate in power-integral form -/

/-- On a top rectangle `R` whose factors are grid cubes of one generation `k`, with smallest
cubes `N` generations below, the finite estimate for a strictly positive input `f` constant on
the smallest product cubes, written with real power integrals over `R`. -/
theorem root_bound_of_finiteBound {C : ℝ} (hB : FiniteBound d C) (hC : 0 ≤ C)
    (hd : ∀ i, 0 < d i) (D : ∀ i, CubeGrid (d i)) (R : Rectangle d) (k : ℤ)
    (hR : ∀ i, R i ∈ (D i).cubesAtGeneration k) (N : ℕ)
    (G : Finset (Rectangle d)) (hG : G ⊆ productDescendants R (fun _ => N))
    (hweak : ∀ Q ∈ G, ∀ S ∈ G, (∀ i, Q i ≤ S i) → ∃ i, Q i = S i)
    (f : ProductPoint d → ℝ) (hf : ProductLeafConstant R (fun _ => N) f)
    (hfpos : ∀ x ∈ productRectangle R, 0 < f x) (p : ℝ) (hp : 1 < p) :
    Real.rpow (∫ x in productRectangle R,
      Real.rpow (finiteFamilyMaximal G (finiteInput R (fun _ => N) f hf) x) p) (1 / p) ≤
      C * (p / (p - 1)) ^ (m - 1) *
        Real.rpow (∫ x in productRectangle R, Real.rpow (f x) p) (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hI : ∀ i, R i ∈ (D i).cubes ((fun _ : Fin m => -k) i) := by
    intro i
    simpa only [Zygmund.RectangleGeometry.CubeGrid.cubesAtGeneration] using hR i
  have hcut : ∀ i, -(k + (N : ℤ)) ≤ (fun _ : Fin m => -k) i := by
    intro i
    change -(k + (N : ℤ)) ≤ -k
    omega
  have hN : (fun i => ((fun _ : Fin m => -k) i + (k + (N : ℤ))).toNat) =
      fun _ : Fin m => N := by
    funext i
    change (-k + (k + (N : ℤ))).toNat = N
    omega
  let u := finiteInput R (fun _ => N) f hf
  have hu : ProductLeafConstant R (fun _ => N) u.1 := productLeafConstant_indicator hf
  -- The localized input is an admissible input of the finite setting with cutoff `k + N`.
  have hset : FiniteSetting D R (k + N) u.1 := by
    refine ⟨fun i => ⟨-k, hI i, hcut i⟩, ?_, ?_, ?_⟩
    · intro x hx
      exact Set.indicator_of_notMem hx f
    · intro x hx
      change 0 < (productRectangle R).indicator f x
      rw [Set.indicator_of_mem hx]
      exact hfpos x hx
    · rw [constantOnBottomRectangles_iff D hI hcut, hN]
      exact hu
  have hGsub : (G : Set (Rectangle d)) ⊆ finiteRectangles D R (k + N) := by
    rw [finiteRectangles_eq_productDescendants D hd hI hcut, hN]
    exact_mod_cast hG
  have hweak' : WeaklyIncomparable (G : Set (Rectangle d)) :=
    (weaklyIncomparable_iff_equal_factor _).mpr hweak
  have h := hB D R (k + N) u.1 hset G hGsub hweak' p hp
  -- Identify both sides with the real power integrals on `R`.
  let M := finiteFamilyMaximal G u
  let μ := volume.restrict (productRectangle R)
  have hmax : productMaximal (G : Set (Rectangle d)) u.1 = fun x => ENNReal.ofReal (M x) :=
    productMaximal_eq_ofReal_finiteFamilyMaximal G u
  have hMleaf : ProductLeafConstant R (fun _ => N) M :=
    productLeafConstant_finiteFamilyMaximal R _ G hG u
  have hM0 (x : ProductPoint d) : 0 ≤ M x := finiteFamilyMaximal_nonneg G u x
  have hMs : (productRectangle R).indicator M = M := by
    funext x
    by_cases hx : x ∈ productRectangle R
    · exact Set.indicator_of_mem hx M
    · rw [Set.indicator_of_notMem hx]
      exact (finiteFamilyMaximal_eq_zero_of_notMem_root R _ G hG u x hx).symm
  have hMnorm : eLpNorm M (ENNReal.ofReal p) volume = eLpNorm M (ENNReal.ofReal p) μ := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict
      (measurableSet_productRectangle R).nullMeasurableSet, hMs]
  have hlhs : eLpNorm (productMaximal (G : Set (Rectangle d)) u.1) (ENNReal.ofReal p) volume =
      ENNReal.ofReal (Real.rpow (∫ x in productRectangle R, Real.rpow (M x) p) (1 / p)) := by
    rw [hmax]
    change eLpNorm (ENNReal.ofReal ∘ M) (ENNReal.ofReal p) volume = _
    rw [eLpNorm_ofReal M (Filter.Eventually.of_forall hM0), hMnorm,
      ← ofReal_lpNorm (memLp_productLeafConstant R _ M hMleaf p hp0),
      lpNorm_productLeafConstant_eq R _ M hMleaf p hp0]
    simp only [abs_of_nonneg (hM0 _)]
  have hfabs : (∫ x in productRectangle R, Real.rpow |f x| p) =
      ∫ x in productRectangle R, Real.rpow (f x) p := by
    apply setIntegral_congr_fun (measurableSet_productRectangle R)
    intro x hx
    dsimp only
    rw [abs_of_pos (hfpos x hx)]
  have hrhs : eLpNorm u.1 (ENNReal.ofReal p) volume =
      ENNReal.ofReal (Real.rpow (∫ x in productRectangle R, Real.rpow (f x) p) (1 / p)) := by
    change eLpNorm ((productRectangle R).indicator f) (ENNReal.ofReal p) volume = _
    rw [eLpNorm_indicator_eq_eLpNorm_restrict
      (measurableSet_productRectangle R).nullMeasurableSet,
      ← ofReal_lpNorm (memLp_productLeafConstant R _ f hf p hp0),
      lpNorm_productLeafConstant_eq R _ f hf p hp0, hfabs]
  have hCq : 0 ≤ C * (p / (p - 1)) ^ (m - 1) :=
    mul_nonneg hC (pow_nonneg (div_nonneg hp0.le (sub_pos.mpr hp).le) _)
  have hY : 0 ≤ Real.rpow (∫ x in productRectangle R, Real.rpow (f x) p) (1 / p) :=
    Real.rpow_nonneg (integral_nonneg_of_ae (ae_restrict_of_forall_mem
      (measurableSet_productRectangle R) (fun x hx => Real.rpow_nonneg (hfpos x hx).le p))) _
  rw [hlhs, hrhs, ← ENNReal.ofReal_mul hCq] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCq hY)).mp h

/-! ## Positive perturbation of the input -/

private theorem finiteFamilyMaximal_finiteInput_mono
    (I : ∀ i, Box (Fin (d i))) (N : Fin m → ℕ)
    (G : Finset (∀ i, Box (Fin (d i)))) (hG : G ⊆ productDescendants I N)
    (f g : ProductPoint d → ℝ)
    (hf : ProductLeafConstant I N f) (hg : ProductLeafConstant I N g)
    (hfg : ∀ x ∈ productRectangle I, |f x| ≤ |g x|) (x : ProductPoint d) :
    finiteFamilyMaximal G (finiteInput I N f hf) x ≤
      finiteFamilyMaximal G (finiteInput I N g hg) x := by
  have hfi : IntegrableOn (fun y => |(finiteInput I N f hf).1 y|)
      (productRectangle I) volume := by
    simpa only [IntegrableOn, Real.norm_eq_abs] using
      (integrableOn_productLeafConstant I N (finiteInput I N f hf).1
        (productLeafConstant_indicator hf)).norm
  have hgi : IntegrableOn (fun y => |(finiteInput I N g hg).1 y|)
      (productRectangle I) volume := by
    simpa only [IntegrableOn, Real.norm_eq_abs] using
      (integrableOn_productLeafConstant I N (finiteInput I N g hg).1
        (productLeafConstant_indicator hg)).norm
  by_cases h : G.Nonempty
  · rw [finiteFamilyMaximal, dite_eq_left h]
    apply Finset.sup'_le
    intro Q hQ
    apply le_trans _ (positiveMean_le_finiteFamilyMaximal G
      (finiteInput I N g hg) Q hQ x)
    have hQI : productRectangle Q ⊆ productRectangle I :=
      productRectangle_subset_root_of_mem_productDescendants (hG hQ)
    have hi : (∫ y in productRectangle Q, |(finiteInput I N f hf).1 y|) ≤
        ∫ y in productRectangle Q, |(finiteInput I N g hg).1 y| := by
      apply setIntegral_mono_on (hfi.mono_set hQI) (hgi.mono_set hQI)
        (measurableSet_productRectangle Q)
      intro y hy
      change |(productRectangle I).indicator f y| ≤ |(productRectangle I).indicator g y|
      rw [Set.indicator_of_mem (hQI hy), Set.indicator_of_mem (hQI hy)]
      exact hfg y (hQI hy)
    by_cases hxQ : x ∈ productRectangle Q
    · rw [Set.indicator_of_mem hxQ, Set.indicator_of_mem hxQ]
      exact div_le_div_of_nonneg_right hi measureReal_nonneg
    · rw [Set.indicator_of_notMem hxQ, Set.indicator_of_notMem hxQ]
  · simp only [finiteFamilyMaximal, dite_eq_right h, le_refl]

private theorem root_norm_abs_of_nonneg
    (I : ∀ i, Box (Fin (d i))) (f : ProductPoint d → ℝ)
    (hf : ∀ x ∈ productRectangle I, 0 ≤ f x) (p : ℝ) :
    Real.rpow (∫ x in productRectangle I, Real.rpow |f x| p) (1 / p) =
      Real.rpow (∫ x in productRectangle I, Real.rpow (f x) p) (1 / p) := by
  congr 1
  apply setIntegral_congr_fun (measurableSet_productRectangle I)
  intro x hx
  change Real.rpow |f x| p = Real.rpow (f x) p
  rw [abs_of_nonneg (hf x hx)]

private theorem root_norm_constant
    (I : ∀ i, Box (Fin (d i))) (N : Fin m → ℕ)
    (ε : ℝ) (hε : 0 ≤ ε) (p : ℝ) (hp : 0 < p) :
    Real.rpow (∫ _x in productRectangle I, Real.rpow |ε| p) (1 / p) =
      ε * Real.rpow (volume.real (productRectangle I)) (1 / p) := by
  have h := rootLp_const_mul I N (fun _ => (1 : ℝ))
    (by intro Q hQ x hx y hy; rfl) ε p hp
  simpa only [Real.rpow_eq_pow, mul_one, abs_of_nonneg hε, abs_one, Real.one_rpow,
    setIntegral_const, smul_eq_mul] using h

private theorem le_of_positive_perturbations (a b c : ℝ) (hc : 0 ≤ c)
    (h : ∀ ε : ℝ, 0 < ε → a ≤ b + ε * c) : a ≤ b := by
  by_contra hab
  have hgap : 0 < a - b := by linarith
  let ε : ℝ := (a - b) / (2 * (c + 1))
  have hε : 0 < ε := div_pos hgap (by positivity)
  have hεeq : ε * (2 * (c + 1)) = a - b := by
    dsimp only [ε]
    exact div_mul_cancel₀ _ (by positivity)
  have hb := h ε hε
  nlinarith [mul_nonneg hε.le hc]

/-- The finite estimate for nonnegative inputs: apply it to `f + ε` and let `ε ↓ 0`. -/
theorem root_bound_nonneg {C : ℝ} (hB : FiniteBound d C) (hC : 0 ≤ C)
    (hd : ∀ i, 0 < d i) (D : ∀ i, CubeGrid (d i)) (R : Rectangle d) (k : ℤ)
    (hR : ∀ i, R i ∈ (D i).cubesAtGeneration k) (N : ℕ)
    (G : Finset (Rectangle d)) (hG : G ⊆ productDescendants R (fun _ => N))
    (hweak : ∀ Q ∈ G, ∀ S ∈ G, (∀ i, Q i ≤ S i) → ∃ i, Q i = S i)
    (f : ProductPoint d → ℝ) (hf : ProductLeafConstant R (fun _ => N) f)
    (hfnonneg : ∀ x ∈ productRectangle R, 0 ≤ f x) (p : ℝ) (hp : 1 < p) :
    Real.rpow (∫ x in productRectangle R,
      Real.rpow (finiteFamilyMaximal G (finiteInput R (fun _ => N) f hf) x) p) (1 / p) ≤
      C * (p / (p - 1)) ^ (m - 1) *
        Real.rpow (∫ x in productRectangle R, Real.rpow (f x) p) (1 / p) := by
  let N' : Fin m → ℕ := fun _ => N
  let X := Real.rpow (∫ x in productRectangle R,
    Real.rpow (finiteFamilyMaximal G (finiteInput R N' f hf) x) p) (1 / p)
  let Y := Real.rpow (∫ x in productRectangle R, Real.rpow (f x) p) (1 / p)
  let K := C * (p / (p - 1)) ^ (m - 1)
  let B := Real.rpow (volume.real (productRectangle R)) (1 / p)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hK : 0 ≤ K := mul_nonneg hC (pow_nonneg (div_nonneg hp0.le (sub_pos.mpr hp).le) _)
  have hBnn : 0 ≤ B := Real.rpow_nonneg measureReal_nonneg _
  change X ≤ K * Y
  apply le_of_positive_perturbations X (K * Y) (K * B) (mul_nonneg hK hBnn)
  intro ε hε
  let g : ProductPoint d → ℝ := fun x => f x + ε
  have hg : ProductLeafConstant R N' g := by
    intro Q hQ x hx y hy
    exact congrArg (fun v => v + ε) (hf Q hQ x hx y hy)
  have hgpos : ∀ x ∈ productRectangle R, 0 < g x := by
    intro x hx
    exact add_pos_of_nonneg_of_pos (hfnonneg x hx) hε
  have hmono := rootLp_mono R N'
    (finiteFamilyMaximal G (finiteInput R N' f hf))
    (finiteFamilyMaximal G (finiteInput R N' g hg))
    (productLeafConstant_finiteFamilyMaximal R N' G hG _)
    (productLeafConstant_finiteFamilyMaximal R N' G hG _)
    (fun x _ => by
      rw [abs_of_nonneg (finiteFamilyMaximal_nonneg _ _ _),
        abs_of_nonneg (finiteFamilyMaximal_nonneg _ _ _)]
      apply finiteFamilyMaximal_finiteInput_mono R N' G hG f g hf hg _ x
      intro y hy
      rw [abs_of_nonneg (hfnonneg y hy), abs_of_nonneg (hgpos y hy).le]
      exact le_add_of_nonneg_right hε.le) p hp0
  have hmono' : X ≤ Real.rpow (∫ x in productRectangle R,
      Real.rpow (finiteFamilyMaximal G (finiteInput R N' g hg) x) p) (1 / p) := by
    simpa only [X, abs_of_nonneg (finiteFamilyMaximal_nonneg _ _ _)] using hmono
  have hstrict := root_bound_of_finiteBound hB hC hd D R k hR N G hG hweak
    g hg hgpos p hp
  have htri := rootLp_add_le R N' f (fun _ => ε) hf
    (by intro Q hQ x hx y hy; rfl) p hp.le
  change Real.rpow (∫ x in productRectangle R, Real.rpow |g x| p) (1 / p) ≤
    Real.rpow (∫ x in productRectangle R, Real.rpow |f x| p) (1 / p) +
      Real.rpow (∫ _x in productRectangle R, Real.rpow |ε| p) (1 / p) at htri
  have hga := root_norm_abs_of_nonneg R g (fun x hx => (hgpos x hx).le) p
  have hfa := root_norm_abs_of_nonneg R f hfnonneg p
  rw [hga, hfa, root_norm_constant R N' ε hε.le p hp0] at htri
  calc
    X ≤ Real.rpow (∫ x in productRectangle R,
        Real.rpow (finiteFamilyMaximal G (finiteInput R N' g hg) x) p) (1 / p) := hmono'
    _ ≤ K * Real.rpow (∫ x in productRectangle R, Real.rpow (g x) p) (1 / p) := hstrict
    _ ≤ K * (Y + ε * B) := mul_le_mul_of_nonneg_left htri hK
    _ = K * Y + ε * (K * B) := by ring

/-! ## Averaging the input on the smallest cubes (replacement by averages on the smallest cubes) -/

/-- The finite estimate on one top rectangle for an input that is integrable together with
its `p`-th power there. The input is replaced by its averages on the smallest cubes. -/
theorem root_bound_general {C : ℝ} (hB : FiniteBound d C) (hC : 0 ≤ C)
    (hd : ∀ i, 0 < d i) (D : ∀ i, CubeGrid (d i)) (R : Rectangle d) (k : ℤ)
    (hR : ∀ i, R i ∈ (D i).cubesAtGeneration k) (N : ℕ)
    (G : Finset (Rectangle d)) (hG : G ⊆ productDescendants R (fun _ => N))
    (hweak : ∀ Q ∈ G, ∀ S ∈ G, (∀ i, Q i ≤ S i) → ∃ i, Q i = S i)
    (f : ProductPoint d → ℝ) (p : ℝ) (hp : 1 < p)
    (hf : IntegrableOn f (productRectangle R) volume)
    (hpow : IntegrableOn (fun x => Real.rpow |f x| p) (productRectangle R) volume) :
    Real.rpow (∫ x in productRectangle R,
      Real.rpow (finiteFunctionMaximal G f x) p) (1 / p) ≤
      C * (p / (p - 1)) ^ (m - 1) *
        Real.rpow (∫ x in productRectangle R, Real.rpow |f x| p) (1 / p) := by
  let N' : Fin m → ℕ := fun _ => N
  let g := leafAverage R N' (fun x => |f x|)
  have hg : ProductLeafConstant R N' g := productLeafConstant_leafAverage R N' _
  have hnonneg : ∀ x, 0 ≤ g x :=
    leafAverage_nonneg R N' (fun x => |f x|) (fun x _ => abs_nonneg (f x))
  have hpower : (∫ x in productRectangle R, Real.rpow (g x) p) ≤
      ∫ x in productRectangle R, Real.rpow |f x| p := by
    have h := integral_abs_rpow_leafAverage_le R N' (fun x => |f x|) p hp.le hf.abs
      (by simpa only [abs_abs] using hpow)
    simpa only [g, abs_abs, abs_of_nonneg (hnonneg _)] using h
  have hnorm : Real.rpow (∫ x in productRectangle R, Real.rpow (g x) p) (1 / p) ≤
      Real.rpow (∫ x in productRectangle R, Real.rpow |f x| p) (1 / p) :=
    Real.rpow_le_rpow (integral_nonneg (fun x => Real.rpow_nonneg (hnonneg x) p))
      hpower (one_div_nonneg.mpr (zero_lt_one.trans hp).le)
  have hK : 0 ≤ C * (p / (p - 1)) ^ (m - 1) :=
    mul_nonneg hC (pow_nonneg (div_nonneg (zero_lt_one.trans hp).le (sub_pos.mpr hp).le) _)
  rw [finiteFunctionMaximal_leafAverage R N' G hG f hf]
  exact (root_bound_nonneg hB hC hd D R k hR N G hG hweak g hg (fun x _ => hnonneg x)
    p hp).trans (mul_le_mul_of_nonneg_left hnorm hK)

/-! ## Localization to disjoint top rectangles -/

private theorem power_bound_of_root_bound {A B C p : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hp : 0 < p)
    (h : Real.rpow A (1 / p) ≤ C * Real.rpow B (1 / p)) :
    A ≤ Real.rpow C p * B := by
  have hh := Real.rpow_le_rpow (Real.rpow_nonneg hA _) h hp.le
  simp only [Real.rpow_eq_pow, one_div] at hh ⊢
  rw [Real.rpow_inv_rpow hA hp.ne',
    Real.mul_rpow hC (Real.rpow_nonneg hB _), Real.rpow_inv_rpow hB hp.ne'] at hh
  exact hh

/-- The `p`-th power estimate for a finite weakly incomparable family of grid rectangles
and an `L^p` input, by summation over the disjoint top rectangles. -/
theorem finite_grid_maximal_integral {C : ℝ} (hB : FiniteBound d C) (hC : 0 ≤ C)
    (hd : ∀ i, 0 < d i) (D : ∀ i, CubeGrid (d i))
    (G : Finset (Rectangle d)) (hG : ↑G ⊆ gridRectangles D)
    (hweak : ∀ R ∈ G, ∀ S ∈ G, (∀ i, R i ≤ S i) → ∃ i, R i = S i)
    (f : ProductPoint d → ℝ) (p : ℝ) (hp : 1 < p)
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    (∫ x, Real.rpow (finiteFunctionMaximal G f x) p) ≤
      Real.rpow (C * (p / (p - 1)) ^ (m - 1)) p * ∫ x, Real.rpow |f x| p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpE : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le
  have hpow : Integrable (fun x => Real.rpow |f x| p) volume := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le, Real.rpow_eq_pow] using
      hf.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top
  have hlocal (R : Rectangle d) : IntegrableOn f (productRectangle R) volume := by
    let : IsFiniteMeasure (volume.restrict (productRectangle R)) :=
      isFiniteMeasure_restrict.mpr (productRectangle_volume_lt_top R).ne
    exact MemLp.integrable hpE (hf.restrict (productRectangle R))
  let K : ℝ := C * (p / (p - 1)) ^ (m - 1)
  have hK : 0 ≤ K := mul_nonneg hC (pow_nonneg (div_nonneg hp0.le (sub_pos.mpr hp).le) _)
  obtain ⟨k, N, T, hT, hdis, hcover, hcut⟩ := exists_finite_grid_roots D G hG
  have hroot (R : Rectangle d) (hR : R ∈ T) :
      (∫ x in productRectangle R,
        Real.rpow (finiteFunctionMaximal (G.filter (fun Q => ∀ i, Q i ≤ R i)) f x) p) ≤
      Real.rpow K p * ∫ x in productRectangle R, Real.rpow |f x| p := by
    have hi : ∀ Q ∈ G.filter (fun Q => ∀ i, Q i ≤ R i),
        ∀ S ∈ G.filter (fun Q => ∀ i, Q i ≤ R i), (∀ i, Q i ≤ S i) → ∃ i, Q i = S i :=
      fun Q hQ S hS => hweak Q (Finset.mem_filter.mp hQ).1 S (Finset.mem_filter.mp hS).1
    have h := root_bound_general hB hC hd D R k (hT R hR) N
      (G.filter (fun Q => ∀ i, Q i ≤ R i)) (hcut R hR) hi f p hp
      (hlocal R) hpow.integrableOn
    have hA : 0 ≤ ∫ x in productRectangle R,
        Real.rpow (finiteFunctionMaximal (G.filter (fun Q => ∀ i, Q i ≤ R i)) f x) p :=
      integral_nonneg (fun x => Real.rpow_nonneg (finiteFunctionMaximal_nonneg _ f x) p)
    have hB' : 0 ≤ ∫ x in productRectangle R, Real.rpow |f x| p :=
      integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg _) p)
    exact power_bound_of_root_bound hA hB' hK hp0 h
  have hsum : (∑ R ∈ T, ∫ x in productRectangle R, Real.rpow |f x| p) ≤
      ∫ x, Real.rpow |f x| p := by
    rw [← integral_biUnion_finset T (fun R _ => measurableSet_productRectangle R)
      hdis (fun _ _ => hpow.integrableOn)]
    exact setIntegral_le_integral hpow
      (Filter.Eventually.of_forall (fun x => Real.rpow_nonneg (abs_nonneg _) p))
  calc
    _ = ∑ R ∈ T, ∫ x in productRectangle R,
        Real.rpow (finiteFunctionMaximal (G.filter (fun Q => ∀ i, Q i ≤ R i)) f x) p :=
      integral_rpow_finiteFunctionMaximal_forest T G hdis hcover f p hp0
    _ ≤ ∑ R ∈ T, Real.rpow K p * ∫ x in productRectangle R, Real.rpow |f x| p :=
      Finset.sum_le_sum hroot
    _ = Real.rpow K p * ∑ R ∈ T, ∫ x in productRectangle R, Real.rpow |f x| p :=
      (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hK p)

/-- The extended-integral form of the finite estimate, used in the exhaustion. -/
theorem finite_grid_maximal_lintegral {C : ℝ} (hB : FiniteBound d C) (hC : 0 ≤ C)
    (hd : ∀ i, 0 < d i) (D : ∀ i, CubeGrid (d i))
    (G : Finset (Rectangle d)) (hG : ↑G ⊆ gridRectangles D)
    (hweak : ∀ R ∈ G, ∀ S ∈ G, (∀ i, R i ≤ S i) → ∃ i, R i = S i)
    (f : ProductPoint d → ℝ) (p : ℝ) (hp : 1 < p)
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    (∫⁻ x, (ENNReal.ofReal (finiteFunctionMaximal G f x)) ^ p) ≤
      (ENNReal.ofReal (C * (p / (p - 1)) ^ (m - 1))) ^ p *
          ∫⁻ x, (ENNReal.ofReal |f x|) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpow : Integrable (fun x => Real.rpow |f x| p) volume := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le, Real.rpow_eq_pow] using
      hf.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top
  have hout := integrable_rpow_finiteFunctionMaximal G f p hp0
  have houtE : (∫⁻ x, (ENNReal.ofReal (finiteFunctionMaximal G f x)) ^ p) =
      ENNReal.ofReal (∫ x, Real.rpow (finiteFunctionMaximal G f x) p) := by
    simp_rw [ENNReal.ofReal_rpow_of_nonneg (finiteFunctionMaximal_nonneg G f _) hp0.le]
    exact (ofReal_integral_eq_lintegral_ofReal hout
      (Filter.Eventually.of_forall (fun x =>
        Real.rpow_nonneg (finiteFunctionMaximal_nonneg G f x) p))).symm
  have hinE : (∫⁻ x, (ENNReal.ofReal |f x|) ^ p) =
      ENNReal.ofReal (∫ x, Real.rpow |f x| p) := by
    simp_rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
    exact (ofReal_integral_eq_lintegral_ofReal hpow
      (Filter.Eventually.of_forall (fun x => Real.rpow_nonneg (abs_nonneg _) p))).symm
  have hK : 0 ≤ C * (p / (p - 1)) ^ (m - 1) :=
    mul_nonneg hC (pow_nonneg (div_nonneg hp0.le (sub_pos.mpr hp).le) _)
  rw [houtE, hinE, ENNReal.ofReal_rpow_of_nonneg hK hp0.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hK p)]
  exact ENNReal.ofReal_le_ofReal (finite_grid_maximal_integral hB hC hd D G hG hweak f p hp hf)

/-! ## Exhaustion by finite subfamilies -/

/-- Monotone convergence over finite subfamilies gives the power-integral estimate for an
arbitrary weakly incomparable family of grid rectangles. -/
theorem grid_family_maximal_lintegral {C : ℝ} (hB : FiniteBound d C) (hC : 0 ≤ C)
    (hd : ∀ i, 0 < d i) (D : ∀ i, CubeGrid (d i))
    (G : Set (Rectangle d)) (hG : G ⊆ gridRectangles D)
    (hweak : ∀ R ∈ G, ∀ S ∈ G, (∀ i, R i ≤ S i) → ∃ i, R i = S i)
    (f : ProductPoint d → ℝ) (p : ℝ) (hp : 1 < p)
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    (∫⁻ x, (familyMaximal G f x) ^ p) ≤
      (ENNReal.ofReal (C * (p / (p - 1)) ^ (m - 1))) ^ p *
          ∫⁻ x, (ENNReal.ofReal |f x|) ^ p := by
  have hc : G.Countable := (countable_gridRectangles D).mono hG
  apply lintegral_familyMaximal_rpow_le G hc f p (zero_lt_one.trans hp)
  intro H
  have hHG : ∀ Q ∈ H.image Subtype.val, Q ∈ G := by
    intro Q hQ
    obtain ⟨R, _, rfl⟩ := Finset.mem_image.mp hQ
    exact R.property
  exact finite_grid_maximal_lintegral hB hC hd D (H.image Subtype.val)
    (fun Q hQ => hG (hHG Q hQ))
    (fun R hR S hS => hweak R (hHG R hR) S (hHG S hS)) f p hp hf

/-- The maximal function of an `L^p` input is finite almost everywhere. -/
theorem grid_family_maximal_ae_finite {C : ℝ} (hB : FiniteBound d C) (hC : 0 ≤ C)
    (hd : ∀ i, 0 < d i) (D : ∀ i, CubeGrid (d i))
    (G : Set (Rectangle d)) (hG : G ⊆ gridRectangles D)
    (hweak : ∀ R ∈ G, ∀ S ∈ G, (∀ i, R i ≤ S i) → ∃ i, R i = S i)
    (f : ProductPoint d → ℝ) (p : ℝ) (hp : 1 < p)
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    ∀ᵐ x ∂volume, familyMaximal G f x < ∞ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hin : (∫⁻ x, (ENNReal.ofReal |f x|) ^ p) < ∞ := by
    simpa only [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal hp0.le] using
      lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top
        (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top hf.eLpNorm_lt_top
  have hout : (∫⁻ x, (familyMaximal G f x) ^ p) < ∞ :=
    lt_of_le_of_lt (grid_family_maximal_lintegral hB hC hd D G hG hweak f p hp hf)
      (ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg hp0.le ENNReal.ofReal_ne_top) hin)
  have hc : G.Countable := (countable_gridRectangles D).mono hG
  have ha := ae_lt_top ((measurable_familyMaximal G hc f).pow_const p) hout.ne
  filter_upwards [ha] with x hx
  exact (ENNReal.rpow_lt_top_iff_of_pos hp0).mp hx

/-- The `L^p` form, for the almost everywhere finite real representative. -/
theorem grid_family_maximal_eLpNorm {C : ℝ} (hB : FiniteBound d C) (hC : 0 ≤ C)
    (hd : ∀ i, 0 < d i) (D : ∀ i, CubeGrid (d i))
    (G : Set (Rectangle d)) (hG : G ⊆ gridRectangles D)
    (hweak : ∀ R ∈ G, ∀ S ∈ G, (∀ i, R i ≤ S i) → ∃ i, R i = S i)
    (f : ProductPoint d → ℝ) (p : ℝ) (hp : 1 < p)
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    eLpNorm (fun x => (familyMaximal G f x).toReal) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (C * (p / (p - 1)) ^ (m - 1)) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpE := ENNReal.ofReal_ne_zero_iff.mpr hp0
  have hc : G.Countable := (countable_gridRectangles D).mono hG
  have hmM : AEStronglyMeasurable (fun x => (familyMaximal G f x).toReal) volume :=
    (measurable_familyMaximal G hc f).ennreal_toReal.aestronglyMeasurable
  have hfinite := grid_family_maximal_ae_finite hB hC hd D G hG hweak f p hp hf
  have heq : (∫⁻ x, ‖(familyMaximal G f x).toReal‖ₑ ^ p) =
      ∫⁻ x, (familyMaximal G f x) ^ p := by
    apply lintegral_congr_ae
    filter_upwards [hfinite] with x hx
    rw [Real.eNorm_toReal hx.ne]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpE ENNReal.ofReal_ne_top hmM,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hpE ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le, heq]
  simp_rw [Real.eNorm_eq_ofReal_abs]
  have h := ENNReal.rpow_le_rpow
    (grid_family_maximal_lintegral hB hC hd D G hG hweak f p hp hf)
      (one_div_nonneg.mpr hp0.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at h
  exact h

/-! ## Flattened coordinates `ℝ^d` -/

/-- Weak incomparability gives the equal-factor form: containment of the factors leaves one
factor unchanged. -/
theorem weaklyIncomparable_equal_factor (G : Set (Rectangle d))
    (hweak : WeaklyIncomparable G) :
    ∀ R ∈ G, ∀ S ∈ G, (∀ i, R i ≤ S i) → ∃ i, R i = S i :=
  (weaklyIncomparable_iff_equal_factor G).mp hweak

/-- Almost everywhere finiteness in flattened coordinates. -/
theorem euclidean_grid_maximal_ae_finite {C : ℝ} (hB : FiniteBound d C) (hC : 0 ≤ C)
    (hd : ∀ i, 0 < d i) (D : ∀ i, CubeGrid (d i))
    (G : Set (Rectangle d)) (hG : G ⊆ gridRectangles D) (hweak : WeaklyIncomparable G)
    (f : Point d → ℝ) (p : ℝ) (hp : 1 < p) (hf : MemLp f (ENNReal.ofReal p) volume) :
    ∀ᵐ x ∂volume, euclideanFamilyMaximal G f x < ∞ := by
  have hfin := grid_family_maximal_ae_finite hB hC hd D G hG
    (weaklyIncomparable_equal_factor G hweak)
      (fun y => f (flattenCoordinates d y)) p hp (memLp_comp_flattenCoordinates f _ hf)
  have hmap := (volume_preserving_flattenCoordinates d).map_eq
  rw [← hmap]
  apply (ae_map_iff (flattenCoordinates d).measurable.aemeasurable
    ((measurable_euclideanFamilyMaximal G ((countable_gridRectangles D).mono hG) f)
      measurableSet_Iio)).mpr
  simpa only [euclideanFamilyMaximal_flatten, Set.mem_Iio] using hfin

/-- The norm estimate in flattened coordinates, with the constant of the finite estimate. -/
theorem euclidean_grid_maximal_eLpNorm {C : ℝ} (hB : FiniteBound d C) (hC : 0 ≤ C)
    (hd : ∀ i, 0 < d i) (D : ∀ i, CubeGrid (d i))
    (G : Set (Rectangle d)) (hG : G ⊆ gridRectangles D) (hweak : WeaklyIncomparable G)
    (f : Point d → ℝ) (p : ℝ) (hp : 1 < p) (hf : MemLp f (ENNReal.ofReal p) volume) :
    eLpNorm (fun x => (euclideanFamilyMaximal G f x).toReal) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (C * (p / (p - 1)) ^ (m - 1)) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hmeas := (measurable_euclideanFamilyMaximal G
    ((countable_gridRectangles D).mono hG) f).ennreal_toReal
  rw [← eLpNorm_comp_flattenCoordinates _ _ hmeas.aestronglyMeasurable]
  simp_rw [euclideanFamilyMaximal_flatten]
  exact (grid_family_maximal_eLpNorm hB hC hd D G hG
    (weaklyIncomparable_equal_factor G hweak)
    (fun y => f (flattenCoordinates d y)) p hp (memLp_comp_flattenCoordinates f _ hf)).trans_eq
      (congrArg (ENNReal.ofReal (C * (p / (p - 1)) ^ (m - 1)) * ·)
        (eLpNorm_comp_flattenCoordinates f _ hf.aestronglyMeasurable))

/-! ## The maximal estimate for weakly incomparable families -/

/-- **Maximal estimate** (the maximal estimate for weakly incomparable families) from the finite maximal estimate
(the finite maximal estimate): the constant of the maximal estimate for weakly incomparable families is the constant of the finite
estimate for the same `m` and total dimension. -/
theorem maximalEstimate_of_finiteMaximal (h : FiniteMaximal) : MaximalEstimate := by
  intro m totalDim hm
  obtain ⟨C, hC, hfin⟩ := h m totalDim hm
  refine ⟨C, hC, ?_⟩
  intro d hd hdim D G hG hweak p hp f hf
  have hB : FiniteBound d C := fun D' I k g hset H hH hHw q hq =>
    hfin d hd hdim D' I k g hset H hH hHw q hq
  rw [maximal_eq_euclidean_of_memLp G f p hp hf,
    eLpNorm_eq_toReal (ENNReal.ofReal p)
      (euclidean_grid_maximal_ae_finite hB hC.le hd D G hG hweak f p hp hf)]
  exact euclidean_grid_maximal_eLpNorm hB hC.le hd D G hG hweak f p hp hf

/-- **Maximal estimate** (the maximal estimate for weakly incomparable families) through the martingale argument of the martingale projection estimates: the reduction to square functions gives the projected
maximal estimate (the maximal estimate for the projected function), hence the finite maximal estimate
(the finite maximal estimate), and localization, averaging and exhaustion give the theorem.
-/
theorem maximalEstimate_of_maximalToSquare (hMS : MaximalToSquare) : MaximalEstimate :=
  maximalEstimate_of_finiteMaximal
    (finiteMaximal_of_projectedMaximal (projectedMaximal_of_maximalToSquare hMS))

/-- **Maximal estimate** (the maximal estimate for weakly incomparable families): for `m ≥ 2` and weakly incomparable `G ⊂ 𝒟`,
`‖M_G f‖_p ≤ C_{m,d} (p')^(m-1) ‖f‖_p` for `1 < p < ∞`. -/
theorem maximalEstimate : MaximalEstimate :=
  maximalEstimate_of_maximalToSquare maximalToSquare

end

end Zygmund.DyadicFamilies.Maximal
