module

public import Zygmund.DependentSides.MonomialSides.IndependentAndZeroColumns
import Zygmund.DependentSides.MonomialSides.RealZero
import Zygmund.DependentSides.MonomialSides.IntegerZero
import Zygmund.DependentSides.IndependentFactors.Dilations
import Zygmund.Continuous.IndependentSide
import Zygmund.Continuous.WeightedTransfer
import Zygmund.DependentSides.Dyadic.IndependentFactor
import Zygmund.DependentSides.Dyadic.ProjectionUpper

/-! # Removing a zero monomial column

After moving the free coordinate to the last block, the remaining family
has one fewer free parameter. Its Lebesgue growth bound comes from the
projection estimate. The two independent-side estimates then give the
endpoint for the original family.
-/

open MeasureTheory
open scoped BigOperators ENNReal
open Zygmund.RectangleGeometry Zygmund.Weighted
open Zygmund.DyadicFamilies Zygmund.DyadicFamilies.Continuous Zygmund.DyadicFamilies.HalfOpen
open Zygmund.DyadicFamilies.HalfOpen.Continuous.WeightNorm
open Zygmund.DyadicFamilies.HalfOpen.MonomialSides

namespace Zygmund.WeightedFamilies.Applications

/-- The rectangular weight supplies both hypotheses of the continuous independent-side estimate. -/
private theorem rectangularIndependentSide_endpoint_of_doubling :
    IndependentSide.RectangularEndpoint := by
  intro n N hn s A B β hs hβ
  let D : ℝ := (8 : ℝ) ^ ((N : ℝ) * s) * A
  obtain ⟨C, hC⟩ := IndependentSide.independentSide.1 n N hn s A D B β hs hβ
  refine ⟨C, fun d hd hN S hS hBase w hw hA => ?_⟩
  apply hC d hd hN S hS hBase w hw
    (IndependentSide.rectangularWeight_lastSlice hn hd hs hw hA)
  rw [show D = (8 : ℝ) ^ (((∑ i, d i : ℕ) : ℝ) * s) * A by rw [hN]]
  apply _root_.Zygmund.WeightedFamilies.Continuous.familyDoubling_scaleRectangles_of_ap _ hs hw hA
  intro t ht i
  induction i using Fin.lastCases with
  | last => exact ht.2
  | cast j => exact hS (Fin.init t) ht.1 j

/-- Removing a zero column leaves a base with at least one free side when `2 ≤ k`. -/
public theorem realMonomialZeroEndpoint_of_two_le (m : ℕ) (d : Fin m → ℕ) (hd : ∀ i, 0 < d i)
    (k : ℕ) (hk2 : 2 ≤ k) (hkm : k < m) (s A : ℝ) (hs : 1 < s) :
    ∃ C : ℝ, ∀ a : Fin m → Fin m → ℝ,
      (∃ i : Fin m, (i : ℕ) < k ∧ ∀ j : Fin m, k ≤ (j : ℕ) → a j i = 0) →
      ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        EndpointBound (weightedMeasure w) openRectangle
          (_root_.Zygmund.DyadicFamilies.Continuous.scaleRectangles (monomialScales k a)) ((k : ℝ) - 1) C := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  have hβ : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    linarith
  -- For each omitted coordinate `i₀`, choose a block permutation sending `Fin.last n` to `i₀`
  -- and preserving the order of the remaining `n` coordinates.
  choose σ hσlast hσsucc using fun i₀ : Fin (n + 1) =>
    Zygmund.DyadicFamilies.Slicing.exists_perm_last i₀
  have hσcast : ∀ (i₀ : Fin (n + 1)) (j : Fin n), σ i₀ j.castSucc = i₀.succAbove j := by
    intro i₀ j
    rw [← Fin.succAbove_last_apply j]
    exact hσsucc i₀ j
  -- Uniform Lebesgue strong bound on all rounded base families across all `i₀` and matrices `a'`.
  have hBaseUnif : ∃ B : ℝ, ∀ (i₀ : Fin (n + 1)) (a' : Fin n → Fin n → ℝ),
      IndependentSide.BaseStrong (fun j : Fin n => d (σ i₀ j.castSucc))
        (_root_.Zygmund.DyadicFamilies.Continuous.monomialScales (k - 1) a') ((k : ℝ) - 1) B := by
    have hEach : ∀ i₀ : Fin (n + 1), ∃ B₀ : ℝ, ∀ a' : Fin n → Fin n → ℝ,
        IndependentSide.BaseStrong (fun j : Fin n => d (σ i₀ j.castSucc))
          (_root_.Zygmund.DyadicFamilies.Continuous.monomialScales (k - 1) a') ((k : ℝ) - 1) B₀ := by
      intro i₀
      let d₀ : Fin n → ℕ := fun j => d (σ i₀ j.castSucc)
      have hd₀ : ∀ j, 0 < d₀ j := fun j => hd (σ i₀ j.castSucc)
      obtain ⟨B₀, hB₀⟩ :=
        _root_.Zygmund.WeightedFamilies.Dyadic.projectionStrong_upper (by omega : 2 ≤ n) d₀ hd₀ 2 1 one_lt_two
          (k - 1) (by omega) (by omega)
      refine ⟨B₀, fun a' τ' p hp1 _ => ?_⟩
      let E' : Set (Rectangle d₀) := roundedFamily τ' (monomialScales (k - 1) a')
      have hex : k - 1 < n → ExcludesOnSubsets E' (k - 1) := fun _ =>
        excludesOnSubsets_of_excludesOnEverySubset
          ((Continuous.SliceCriteria.scaleExcludesPattern_monomialScales_and_rounded
            (d := d₀) (k := k - 1) a').2 τ')
      have hbound := hB₀ (fun _ => 1) (ae_of_all _ (fun _ => zero_lt_one)) Weighted.isWeight_one.2
        rectangularCharacteristic_one_le_ofReal_one (fun j => _root_.Zygmund.WeightedFamilies.Continuous.roundedHalfOpenGrid (τ' j))
        E' (_root_.Zygmund.WeightedFamilies.Continuous.roundedFamily_subset_halfOpenGrid τ' _) hex p hp1
      rwa [Weighted.weightedMeasure_one, Nat.cast_sub hk1, Nat.cast_one] at hbound
    choose B₀ hB₀ using hEach
    let B : ℝ := Finset.univ.sup' ⟨Fin.last n, Finset.mem_univ _⟩ B₀
    refine ⟨B, fun i₀ a' τ' p hp1 hp2 f hf => ?_⟩
    refine (hB₀ i₀ a' τ' p hp1 hp2 f hf).trans ?_
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    exact mul_le_mul_of_nonneg_right
      (Finset.le_sup' B₀ (Finset.mem_univ i₀))
      (Real.rpow_nonneg (div_pos (by linarith) (by linarith)).le _)
  obtain ⟨B, hBase⟩ := hBaseUnif
  let D := (8 : ℝ) ^ (((∑ i, d i : ℕ) : ℝ) * s) * A
  obtain ⟨C, hC⟩ :=
    _root_.Zygmund.WeightedFamilies.Continuous.independentSide_endpoint n (∑ i, d i) hn s A D B ((k : ℝ) - 1) hs hβ
  refine ⟨C, fun a ⟨i₀, hi₀, ha0⟩ w hw hA => ?_⟩
  let dσ : Fin (n + 1) → ℕ := fun i => d (σ i₀ i)
  have hdσ : ∀ i, 0 < dσ i := fun i => hd (σ i₀ i)
  have hsum : Finset.univ.sum dσ = Finset.univ.sum d := Equiv.sum_comp (σ i₀) d
  let a' : Fin n → Fin n → ℝ := fun j r => a (i₀.succAbove j) (i₀.succAbove r)
  -- Index correspondence under `i₀.succAbove` since `i₀ < k`.
  have hsucc_lt : ∀ j : Fin n, ((i₀.succAbove j : Fin (n + 1)) : ℕ) < k ↔ (j : ℕ) < k - 1 := by
    intro j
    by_cases hji : j.castSucc < i₀
    · rw [Fin.succAbove_of_castSucc_lt i₀ j hji]
      simp only [Fin.val_castSucc]
      have hlt : (j : ℕ) < (i₀ : ℕ) := hji
      omega
    · rw [Fin.succAbove_of_le_castSucc i₀ j (not_lt.1 hji)]
      simp only [Fin.val_succ]
      have hle : (i₀ : ℕ) ≤ (j : ℕ) := not_lt.1 hji
      omega
  have hsucc_ge : ∀ j : Fin n, k ≤ ((i₀.succAbove j : Fin (n + 1)) : ℕ) ↔ k - 1 ≤ (j : ℕ) := by
    intro j
    have := hsucc_lt j
    omega
  -- Dropping the zero-exponent factor `i₀` from the monomial product.
  have hprod_eq : ∀ (u : Fin (n + 1) → ℝ) (j : Fin n), k - 1 ≤ (j : ℕ) →
      (Finset.univ.filter (fun r : Fin (n + 1) => (r : ℕ) < k)).prod
          (fun r => u r ^ a (i₀.succAbove j) r) =
        (Finset.univ.filter (fun r : Fin n => (r : ℕ) < k - 1)).prod
          (fun r => u (i₀.succAbove r) ^ a' j r) := by
    intro u j hj
    let F₁ : Finset (Fin (n + 1)) := Finset.univ.filter (fun r : Fin (n + 1) => (r : ℕ) < k)
    let F₂ : Finset (Fin n) := Finset.univ.filter (fun r : Fin n => (r : ℕ) < k - 1)
    have hi₀_mem : i₀ ∈ F₁ := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀⟩
    have herase : F₁.erase i₀ = F₂.image i₀.succAbove := by
      ext r
      simp only [F₁, F₂, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image]
      constructor
      · rintro ⟨hne, hrk⟩
        obtain ⟨r', rfl⟩ := Fin.exists_succAbove_eq hne
        exact ⟨r', (hsucc_lt r').1 hrk, rfl⟩
      · rintro ⟨r', hr', rfl⟩
        exact ⟨Fin.succAbove_ne i₀ r', (hsucc_lt r').2 hr'⟩
    calc F₁.prod (fun r => u r ^ a (i₀.succAbove j) r)
        = u i₀ ^ a (i₀.succAbove j) i₀ *
            (F₁.erase i₀).prod (fun r => u r ^ a (i₀.succAbove j) r) :=
          (Finset.mul_prod_erase F₁ (fun r => u r ^ a (i₀.succAbove j) r) hi₀_mem).symm
      _ = (F₁.erase i₀).prod (fun r => u r ^ a (i₀.succAbove j) r) := by
          rw [ha0 (i₀.succAbove j) ((hsucc_ge j).2 hj), Real.rpow_zero, one_mul]
      _ = (F₂.image i₀.succAbove).prod (fun r => u r ^ a (i₀.succAbove j) r) := by
          rw [herase]
      _ = F₂.prod (fun r => u (i₀.succAbove r) ^ a' j r) := by
          rw [Finset.prod_image (fun x _ y _ hxy => Fin.succAbove_right_injective hxy)]
  -- Scale-set identity: permuting `i₀` to the last coordinate splits off a free side.
  have hscale : (fun u => u ∘ σ i₀) '' _root_.Zygmund.DyadicFamilies.Continuous.monomialScales k a =
      adjoinFreeSide (_root_.Zygmund.DyadicFamilies.Continuous.monomialScales (k - 1) a') := by
    ext t
    constructor
    · rintro ⟨u, ⟨hupos, humon⟩, rfl⟩
      refine ⟨⟨fun j => hupos (σ i₀ j.castSucc), fun j hj => ?_⟩, hupos (σ i₀ (Fin.last n))⟩
      change u (σ i₀ j.castSucc) =
        (Finset.univ.filter (fun r : Fin n => (r : ℕ) < k - 1)).prod
          (fun r => u (σ i₀ r.castSucc) ^ a' j r)
      simp_rw [hσcast i₀]
      rw [humon (i₀.succAbove j) ((hsucc_ge j).2 hj)]
      exact hprod_eq u j hj
    · rintro ⟨⟨htpos, htmon⟩, htlast⟩
      refine ⟨t ∘ (σ i₀).symm, ⟨?_, ?_⟩, funext fun i => by simp⟩
      · intro r
        exact Fin.lastCases (motive := fun q => 0 < t q) htlast htpos ((σ i₀).symm r)
      · intro r hr
        have hne : r ≠ i₀ := by
          intro h
          subst h
          omega
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
        have hj : k - 1 ≤ (j : ℕ) := (hsucc_ge j).1 hr
        have hval : ∀ q : Fin n, (t ∘ (σ i₀).symm) (i₀.succAbove q) = Fin.init t q := by
          intro q
          rw [Function.comp_apply, ← hσcast i₀ q, Equiv.symm_apply_apply]
          rfl
        rw [hprod_eq (t ∘ (σ i₀).symm) j hj]
        simp_rw [hval]
        exact htmon j hj
  let w' : Point dσ → ℝ := w ∘ (Slicing.permPoint (σ i₀)).symm
  have hw' : IsWeight w' := Slicing.isWeight_comp_permPoint_symm (σ i₀) hw
  have hA' : rectangularCharacteristic s w' ≤ ENNReal.ofReal A := by
    dsimp only [w']
    rwa [Uncoupled.rectangularCharacteristic_comp_permPoint_symm]
  have hS := monomialScales_pos (k := k - 1) a'
  have hnorm : ∀ (τ : ∀ j : Fin n, Fin (dσ j.castSucc) → Fin 3) (p : ℝ), 1 < p → p ≤ 2 →
      maximalOpNorm volume rectangleIco (roundedFamily τ (monomialScales (k - 1) a')) p ≤
        ENNReal.ofReal (B * (p / (p - 1)) ^ ((k : ℝ) - 1)) :=
    fun τ p hp hp₂ => maximalOpNorm_le_of_strongBound (hBase i₀ a' τ p hp hp₂)
  have hD : FamilyDoubling (weightedMeasure w') D
      (_root_.Zygmund.DyadicFamilies.Continuous.scaleRectangles (adjoinFreeSide (monomialScales (k - 1) a'))) := by
    rw [show D = (8 : ℝ) ^ (((∑ i, dσ i : ℕ) : ℝ) * s) * A by rw [hsum]]
    apply _root_.Zygmund.WeightedFamilies.Continuous.familyDoubling_scaleRectangles_of_ap _ hs hw' hA'
    intro t ht i
    induction i using Fin.lastCases with
    | last => exact ht.2
    | cast j => exact hS (Fin.init t) ht.1 j
  have hperm := hC dσ hdσ hsum _ hS hnorm w' hw'
    (IndependentSide.rectangularWeight_lastSlice hn hdσ hs hw' hA') hD
  change _root_.Zygmund.DyadicFamilies.Continuous.EndpointBound
    (Weighted.weightedMeasure (w ∘ (Slicing.permPoint (σ i₀)).symm))
    _root_.Zygmund.DyadicFamilies.Continuous.openRectangle
    (_root_.Zygmund.DyadicFamilies.Continuous.scaleRectangles
      (adjoinFreeSide (_root_.Zygmund.DyadicFamilies.Continuous.monomialScales (k - 1) a')))
    ((k : ℝ) - 1) C at hperm
  rw [← hscale, ← Uncoupled.image_permRect_scaleRectangles (d := d) (σ i₀)] at hperm
  exact Uncoupled.endpointBound_of_perm (σ i₀) hperm

private theorem realMonomialZeroEndpoint : RealZeroColumn := by
  intro m d hd k hk1 hkm s A hs
  by_cases hk2 : 2 ≤ k
  · exact realMonomialZeroEndpoint_of_two_le m d hd k hk2 hkm s A hs
  · have hk : k = 1 := by omega
    subst k
    exact realZeroEndpoint_of_transfer rectangularIndependentSide_endpoint_of_doubling
      m d hd 1 hk1 hkm s A hs

private theorem integerMonomialZeroEndpoint (m : ℕ) (d : Fin m → ℕ) (hd : ∀ i, 0 < d i)
    (k : ℕ) (hk1 : 1 ≤ k) (hkm : k < m) (s A : ℝ) (hs : 1 < s) :
    ∃ C : ℝ, ∀ (a : Fin m → Fin m → ℤ) (D : ∀ i, HalfOpenGrid (d i)),
      (∃ i : Fin m, (i : ℕ) < k ∧ ∀ j : Fin m, k ≤ (j : ℕ) → a j i = 0) →
      ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        FixedFamily.EndpointEstimate (weightedMeasure w) rectangleIco
          (_root_.Zygmund.DyadicFamilies.scaleRectangles (fun i => (D i).toCubeGrid) (integerMonomialTuples k a))
          ((k : ℝ) - 1) C := by
  by_cases hk2 : ¬ 2 ≤ k
  · have hk : k = 1 := by omega
    subst k
    obtain ⟨C, hC⟩ := integerZeroEndpoint.2 m d hd 1 hk1 hkm s A hs
    refine ⟨C, fun a D hzero w hw hA => ?_⟩
    let D' := fun i => (D i).toCubeGrid
    have hsub : _root_.Zygmund.DyadicFamilies.scaleRectangles D' (integerMonomialTuples 1 a) ⊆ gridRectangles D' :=
      fun _ ⟨u, _, hu⟩ i => ⟨u i, hu i⟩
    exact (endpointBound_rectangleIco_iff_of_grid hsub w).2 (hC a D' hzero w hw hA)
  push Not at hk2
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  have hβ : 0 ≤ (k : ℝ) - 1 := by
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    linarith
  have h_per_i0 : ∀ i₀ : Fin (n + 1), (i₀ : ℕ) < k →
      ∃ C : ℝ, ∀ (a : Fin (n + 1) → Fin (n + 1) → ℤ) (D : ∀ i, HalfOpenGrid (d i)),
        (∀ j : Fin (n + 1), k ≤ (j : ℕ) → a j i₀ = 0) →
        ∀ w : _root_.Zygmund.RectangleGeometry.Point d → ℝ, Weighted.IsWeight w →
          Weighted.rectangularCharacteristic s w ≤ ENNReal.ofReal A →
          FixedFamily.EndpointEstimate (Weighted.weightedMeasure w) rectangleIco
            (_root_.Zygmund.DyadicFamilies.scaleRectangles (fun i => (D i).toCubeGrid) (integerMonomialTuples k a)) ((k : ℝ) - 1) C := by
    intro i₀ hi₀
    obtain ⟨σ, hσ_last, hσ_succ⟩ := Slicing.exists_perm_last i₀
    have hσ_cast : ∀ j : Fin n, σ j.castSucc = i₀.succAbove j := fun j => by
      rw [← Fin.succAbove_last_apply j]
      exact hσ_succ j
    let dσ : Fin (n + 1) → ℕ := fun i => d (σ i)
    let dσ' : Fin n → ℕ := fun j => dσ j.castSucc
    have hdσ : ∀ i, 0 < dσ i := fun i => hd (σ i)
    have hdσ' : ∀ j, 0 < dσ' j := fun j => hdσ j.castSucc
    have hBase : ∃ B : ℝ, ∀ (a' : Fin n → Fin n → ℤ) (D' : ∀ j, HalfOpenGrid (dσ' j)),
        FixedFamily.StrongEstimate volume rectangleIco
          (_root_.Zygmund.DyadicFamilies.scaleRectangles (fun j => (D' j).toCubeGrid) (integerMonomialTuples (k - 1) a'))
            ((k : ℝ) - 1) B := by
      obtain ⟨B, hB⟩ := _root_.Zygmund.WeightedFamilies.Dyadic.projectionStrong_upper (by omega : 2 ≤ n) dσ' hdσ'
        2 1 one_lt_two (k - 1) (by omega) (by omega)
      refine ⟨B, fun a' D' p hp _ => ?_⟩
      let D₀ := fun j => (D' j).toCubeGrid
      let E' := _root_.Zygmund.DyadicFamilies.scaleRectangles D₀ (integerMonomialTuples (k - 1) a')
      have hsub : E' ⊆ halfOpenGridRectangles D' := fun _ ⟨u, _, hu⟩ j => ⟨u j, hu j⟩
      have hId := integerZeroEndpoint.1 n dσ' hdσ' (k - 1) a' D₀
      have hex : k - 1 < n → ExcludesOnSubsets E' (k - 1) := by
        intro _
        apply excludesOnSubsets_of_excludesOnEverySubset
        intro T hT
        obtain ⟨δ, hδ⟩ := dyadic_monomial_excludes D₀ (fun j i => (a' j i : ℝ)) hT
        refine ⟨δ, fun I hI J hJ hIJ hsign => ?_⟩
        change I ∈ _root_.Zygmund.DyadicFamilies.scaleRectangles D₀ (integerMonomialTuples (k - 1) a') at hI
        change J ∈ _root_.Zygmund.DyadicFamilies.scaleRectangles D₀ (integerMonomialTuples (k - 1) a') at hJ
        rw [← hId] at hI hJ
        refine hδ I hI J hJ ((rectangleIco_inter_nonempty_iff I J).1 hIJ) ?_
        intro i hi
        exact (realizesSign_iff_coe I J i (δ i)).1 (hsign i hi)
      have h := hB (fun _ => 1) (ae_of_all _ (fun _ => zero_lt_one)) Weighted.isWeight_one.2
        rectangularCharacteristic_one_le_ofReal_one D' E' hsub hex p hp
      rwa [Weighted.weightedMeasure_one, Nat.cast_sub hk1, Nat.cast_one] at h
    obtain ⟨B, hB⟩ := hBase
    obtain ⟨C, _, hC⟩ :=
      _root_.Zygmund.WeightedFamilies.Dyadic.independentFactor_endpoint_uniform hn (∑ i, dσ i) s A B ((k : ℝ) - 1) hs hβ
    refine ⟨C, fun a G ha0 w hw hchar => ?_⟩
    let D := fun i => (G i).toCubeGrid
    let Gσ : ∀ i : Fin (n + 1), HalfOpenGrid (dσ i) := fun i => G (σ i)
    let Dσ := fun i => (Gσ i).toCubeGrid
    let Dσ' : ∀ j : Fin n, _root_.Zygmund.RectangleGeometry.CubeGrid (dσ' j) := fun j => Dσ j.castSucc
    let a' : Fin n → Fin n → ℤ := fun j r => a (i₀.succAbove j) (i₀.succAbove r)
    have hsucc_lt : ∀ j : Fin n, (i₀.succAbove j : ℕ) < k ↔ (j : ℕ) < k - 1 := by
      intro j
      by_cases hj : j.castSucc < i₀
      · rw [Fin.succAbove_of_castSucc_lt i₀ j hj, Fin.val_castSucc]
        have hj' : (j : ℕ) < (i₀ : ℕ) := hj
        omega
      · rw [Fin.succAbove_of_le_castSucc i₀ j (le_of_not_gt hj), Fin.val_succ]
        have hj' : (i₀ : ℕ) ≤ (j : ℕ) := le_of_not_gt hj
        omega
    have hsucc_ge : ∀ j : Fin n, k ≤ (i₀.succAbove j : ℕ) ↔ k - 1 ≤ (j : ℕ) := fun j => by
      rw [← not_lt, ← not_lt, hsucc_lt j]
    have hsum_eq : ∀ (v : Fin (n + 1) → ℤ) (j : Fin n), k - 1 ≤ (j : ℕ) →
        Finset.sum (Finset.univ.filter fun i : Fin (n + 1) => (i : ℕ) < k)
            (fun i => a (i₀.succAbove j) i * v i) =
          Finset.sum (Finset.univ.filter fun r : Fin n => (r : ℕ) < k - 1)
            (fun r => a' j r * v (i₀.succAbove r)) := by
      intro v j hj
      have hj' : k ≤ (i₀.succAbove j : ℕ) := (hsucc_ge j).2 hj
      have hi₀_mem : i₀ ∈ Finset.univ.filter fun i : Fin (n + 1) => (i : ℕ) < k :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀⟩
      rw [← Finset.add_sum_erase _ _ hi₀_mem, ha0 (i₀.succAbove j) hj', zero_mul, zero_add]
      have herase : (Finset.univ.filter fun i : Fin (n + 1) => (i : ℕ) < k).erase i₀ =
          (Finset.univ.filter fun r : Fin n => (r : ℕ) < k - 1).map
            ⟨i₀.succAbove, Fin.succAbove_right_injective⟩ := by
        ext i
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨hne, hik⟩
          obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hne
          exact ⟨r, (hsucc_lt r).1 hik, rfl⟩
        · rintro ⟨r, hr, rfl⟩
          exact ⟨Fin.succAbove_ne i₀ r, (hsucc_lt r).2 hr⟩
      rw [herase, Finset.sum_map]
      rfl
    have hFamEq : Slicing.permRect σ '' _root_.Zygmund.DyadicFamilies.scaleRectangles D (integerMonomialTuples k a) =
        Factors.TensorUpper.productFamily
          (_root_.Zygmund.DyadicFamilies.scaleRectangles Dσ' (integerMonomialTuples (k - 1) a'))
          (Factors.TensorUpper.allGridCubes (Dσ (Fin.last n))) := by
      ext R'
      constructor
      · rintro ⟨R, ⟨u, huΓ, hRu⟩, rfl⟩
        refine ⟨⟨fun j => u (i₀.succAbove j), fun j hj => ?_, fun j => ?_⟩,
          ⟨u (σ (Fin.last n)), hRu (σ (Fin.last n))⟩⟩
        · dsimp only
          rw [huΓ (i₀.succAbove j) ((hsucc_ge j).2 hj), hsum_eq u j hj]
        · change R (σ j.castSucc) ∈ (D (σ j.castSucc)).cubes (u (i₀.succAbove j))
          rw [← hσ_cast j]
          exact hRu (σ j.castSucc)
      · intro hR'
        obtain ⟨R, rfl⟩ := Uncoupled.permRect_surjective σ R'
        obtain ⟨⟨u', hu'Γ, hRu'⟩, ⟨l₀, hRl₀⟩⟩ := hR'
        let v : Fin (n + 1) → ℤ := Fin.lastCases l₀ u'
        let u : Fin (n + 1) → ℤ := fun i => v (σ.symm i)
        have hu_succ : ∀ j : Fin n, u (i₀.succAbove j) = u' j := fun j => by
          dsimp only [u, v]
          rw [← hσ_cast j, Equiv.symm_apply_apply, Fin.lastCases_castSucc]
        refine ⟨R, ⟨u, fun i hi => ?_, fun i => ?_⟩, rfl⟩
        · have hne : i ≠ i₀ := fun h => by
            subst h
            omega
          obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
          have hj : k - 1 ≤ (j : ℕ) := (hsucc_ge j).1 hi
          rw [hsum_eq u j hj, hu_succ j, hu'Γ j hj]
          exact Finset.sum_congr rfl fun r _ => by rw [hu_succ r]
        · obtain ⟨p, rfl⟩ := σ.surjective i
          dsimp only [u, v]
          rw [Equiv.symm_apply_apply]
          induction p using Fin.lastCases with
          | last =>
            rw [Fin.lastCases_last]
            exact hRl₀
          | cast j =>
            rw [Fin.lastCases_castSucc]
            exact hRu' j
    let w' : _root_.Zygmund.RectangleGeometry.Point dσ → ℝ := w ∘ (Slicing.permPoint σ).symm
    have hw' : Weighted.IsWeight w' := Slicing.isWeight_comp_permPoint_symm σ hw
    have hchar' : Weighted.rectangularCharacteristic s w' ≤ ENNReal.ofReal A := by
      rw [Uncoupled.rectangularCharacteristic_comp_permPoint_symm]
      exact hchar
    have hslice' : Slicing.SliceCoordinateWeight (Fin.last n) s A w' :=
      IndependentSide.rectangularWeight_lastSlice hn hdσ hs hw' hchar'
    have hE'_sub : _root_.Zygmund.DyadicFamilies.scaleRectangles Dσ' (integerMonomialTuples (k - 1) a') ⊆
        halfOpenGridRectangles (fun j : Fin n => Gσ j.castSucc) := fun _ ⟨u, _, hu⟩ j => ⟨u j, hu j⟩
    have hend' := hC dσ hdσ rfl Gσ (_root_.Zygmund.DyadicFamilies.scaleRectangles Dσ' (integerMonomialTuples (k - 1) a'))
      hE'_sub (hB a' (fun j => Gσ j.castSucc)) w' (ae_of_all _ hw'.1) hw'.2 hslice'
    rw [← hFamEq] at hend'
    have hEsub : _root_.Zygmund.DyadicFamilies.scaleRectangles D (integerMonomialTuples k a) ⊆ gridRectangles D :=
      fun _ ⟨u, _, hu⟩ i => ⟨u i, hu i⟩
    have hPsub : Slicing.permRect σ '' _root_.Zygmund.DyadicFamilies.scaleRectangles D (integerMonomialTuples k a) ⊆
        gridRectangles Dσ := by
      rintro _ ⟨R, hR, rfl⟩ i
      exact hEsub hR (σ i)
    have hEnd := (endpointBound_rectangleIco_iff_of_grid hPsub w').1 hend'
    apply (endpointBound_rectangleIco_iff_of_grid hEsub w).2
    intro f hf lam hlam
    dsimp only [w'] at hEnd
    rw [Slicing.weightedMeasure_comp_permPoint_symm] at hEnd
    have h' := hEnd (f ∘ (Slicing.permPoint σ).symm)
      (Slicing.locallyIntegrable_comp_permPoint_symm σ hf) lam hlam
    rw [MeasurableEquiv.map_apply, MeasureTheory.lintegral_map_equiv] at h'
    simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply] at h'
    have hset : Slicing.permPoint σ ⁻¹' {y | ENNReal.ofReal lam <
        Endpoint.Specification.setAverageMaximal
          ((Weighted.weightedMeasure w).map (Slicing.permPoint σ))
          _root_.Zygmund.RectangleGeometry.rectangle
          (Slicing.permRect σ '' _root_.Zygmund.DyadicFamilies.scaleRectangles D (integerMonomialTuples k a))
          (f ∘ (Slicing.permPoint σ).symm) y} =
        {x | ENNReal.ofReal lam <
          Endpoint.Specification.setAverageMaximal (Weighted.weightedMeasure w)
            _root_.Zygmund.RectangleGeometry.rectangle
            (_root_.Zygmund.DyadicFamilies.scaleRectangles D (integerMonomialTuples k a)) f x} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Slicing.setAverageMaximal_map_permPoint]
    rw [← hset]
    exact h'
  classical
  let Cfn : Fin (n + 1) → ℝ := fun i₀ =>
    if hi : (i₀ : ℕ) < k then Classical.choose (h_per_i0 i₀ hi) else 0
  let C : ℝ := Finset.univ.sup' ⟨Fin.last n, Finset.mem_univ _⟩ Cfn
  refine ⟨C, fun a D ⟨i₀, hi₀, ha0⟩ w hw hchar => ?_⟩
  have hle : Cfn i₀ ≤ C := Finset.le_sup' Cfn (Finset.mem_univ i₀)
  have hspec := Classical.choose_spec (h_per_i0 i₀ hi₀) a D ha0 w hw hchar
  have hCfn : Cfn i₀ = Classical.choose (h_per_i0 i₀ hi₀) := by
    simp only [Cfn, hi₀, ↓reduceDIte]
  exact _root_.Zygmund.DyadicFamilies.HalfOpen.endpointEstimate_of_le hspec (hCfn ▸ hle)

/-- Both zero-column endpoints with one constant for all block dimensions
of fixed total dimension and all choices of the free coordinates. -/
public theorem monomial_zeroEndpoint_uniform (m N : ℕ) (s A : ℝ) (hs : 1 < s) :
    ∃ C : ℝ, ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) → ∑ i, d i = N →
      ∀ (k : ℕ), 1 ≤ k → k < m →
        (∀ (a : Fin m → Fin m → ℝ),
          (∃ i : Fin m, (i : ℕ) < k ∧ ∀ j : Fin m, k ≤ (j : ℕ) → a j i = 0) →
          ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
            EndpointBound (weightedMeasure w) openRectangle
              (_root_.Zygmund.DyadicFamilies.Continuous.scaleRectangles (monomialScales k a)) ((k : ℝ) - 1) C) ∧
        (∀ (a : Fin m → Fin m → ℤ) (D : ∀ i, HalfOpenGrid (d i)),
          (∃ i : Fin m, (i : ℕ) < k ∧ ∀ j : Fin m, k ≤ (j : ℕ) → a j i = 0) →
          ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
            EndpointBound (weightedMeasure w) rectangleIco
              (_root_.Zygmund.DyadicFamilies.scaleRectangles (fun i => (D i).toCubeGrid) (integerMonomialTuples k a))
              ((k : ℝ) - 1) C) := by
  apply Slicing.exists_uniform_of_dims
  · intro d C C' hle h k hk hkm
    exact ⟨fun a hzero w hw hA => ((h k hk hkm).1 a hzero w hw hA).mono_const hle,
      fun a D hzero w hw hA => ((h k hk hkm).2 a D hzero w hw hA).mono_const hle⟩
  · intro d hd
    let P (k : ℕ) (C : ℝ) :=
      (∀ (a : Fin m → Fin m → ℝ),
        (∃ i : Fin m, (i : ℕ) < k ∧ ∀ j : Fin m, k ≤ (j : ℕ) → a j i = 0) →
        ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
          EndpointBound (weightedMeasure w) openRectangle
            (_root_.Zygmund.DyadicFamilies.Continuous.scaleRectangles (monomialScales k a)) ((k : ℝ) - 1) C) ∧
      (∀ (a : Fin m → Fin m → ℤ) (D : ∀ i, HalfOpenGrid (d i)),
        (∃ i : Fin m, (i : ℕ) < k ∧ ∀ j : Fin m, k ≤ (j : ℕ) → a j i = 0) →
        ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
          EndpointBound (weightedMeasure w) rectangleIco
            (_root_.Zygmund.DyadicFamilies.scaleRectangles (fun i => (D i).toCubeGrid) (integerMonomialTuples k a))
            ((k : ℝ) - 1) C)
    have hEach (j : Fin m) : ∃ C, 1 ≤ j.val → P j.val C := by
      by_cases hj : 1 ≤ j.val
      · obtain ⟨C₁, h₁⟩ := realMonomialZeroEndpoint m d hd j hj j.isLt s A hs
        obtain ⟨C₂, h₂⟩ := integerMonomialZeroEndpoint m d hd j hj j.isLt s A hs
        exact ⟨max C₁ C₂, fun _ =>
          ⟨fun a hzero w hw hA => _root_.Zygmund.DyadicFamilies.HalfOpen.endpointEstimate_of_le (h₁ a hzero w hw hA) (le_max_left _ _),
            fun a D hzero w hw hA => _root_.Zygmund.DyadicFamilies.HalfOpen.endpointEstimate_of_le (h₂ a D hzero w hw hA) (le_max_right _ _)⟩⟩
      · exact ⟨0, fun h => False.elim (hj h)⟩
    choose C hC using hEach
    obtain ⟨K, hK⟩ := (Set.finite_range C).bddAbove
    refine ⟨K, fun k hk hkm => ?_⟩
    let j : Fin m := ⟨k, hkm⟩
    have hle : C j ≤ K := hK (Set.mem_range_self j)
    exact ⟨fun a hzero w hw hA => ((hC j hk).1 a hzero w hw hA).mono_const hle,
      fun a D hzero w hw hA => ((hC j hk).2 a D hzero w hw hA).mono_const hle⟩

end Zygmund.WeightedFamilies.Applications
