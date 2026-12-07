module

public import Zygmund.Statements.MainStatements
import Zygmund.Proofs.MainBounds
import Zygmund.DependentSides.SuccessiveMonotonicity.SuccessiveChain
import Zygmund.Continuous.ProjectionStrong
import Zygmund.Continuous.DependentSides.SoriaIndependent
import Zygmund.DependentSides.Dyadic.ProjectionUpper
import Zygmund.Continuous.WeightedTransfer
import Zygmund.DyadicFamilies.Estimates.GraphAndSoriaBounds
import Zygmund.DependentSides.SuccessiveMonotonicity.Endpoint
import Zygmund.Slicing.SingletonSignEndpoint
import Zygmund.DependentSides.IndependentFactors.Dilations
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic

/-! # Maximal estimates and sharpness for successive dependent sides -/

namespace Zygmund.Proofs

open Zygmund.Specification MeasureTheory
open Zygmund.SuccessiveMonotonicity
open scoped BigOperators Classical ENNReal

private def chainOrder (a b : ℕ) : Fin (a + (b + 2)) ≃ Fin ((a + 1) + (b + 1)) :=
  finSumFinEquiv.symm.trans
    ((Equiv.sumCongr (Equiv.refl (Fin a)) (finRotate (b + 2))).trans
      (finSumFinEquiv.trans (finCongr (by omega))))

private theorem chainOrder_free (a b : ℕ) (i : Fin a) :
    chainOrder a b (chainFree i) = Fin.castAdd (b + 1) i.castSucc := by
  apply Fin.ext
  simp [chainOrder, chainFree]

private theorem chainOrder_last (a b : ℕ) :
    chainOrder a b chainLast = Fin.castAdd (b + 1) (Fin.last a) := by
  apply Fin.ext
  change (finSumFinEquiv (Sum.map id (finRotate (b + 2))
    (finSumFinEquiv.symm (Fin.natAdd a (Fin.last (b + 1)))))).val = a
  rw [finSumFinEquiv_symm_apply_natAdd]
  change (finSumFinEquiv (Sum.inr (finRotate (b + 2) (Fin.last (b + 1))))).val = a
  rw [finRotate_last, finSumFinEquiv_apply_right]
  exact Nat.add_zero a

private theorem chainOrder_dep (a b : ℕ) (j : Fin (b + 1)) :
    chainOrder a b (chainDep j) = Fin.natAdd (a + 1) j := by
  apply Fin.ext
  simp [chainOrder, chainDep, Nat.add_comm, Nat.add_left_comm]

private theorem successiveChainPattern {a b : ℕ} (ha : 1 ≤ a) (hk : 0 < a + 1)
    (φ : SideLengthMap (a + 1)) (χ : Fin (b + 1) → PositiveSide → PositiveSide → PositiveSide)
    (hφ : Monotone φ) (hχ : ∀ j : Fin (b + 1), 0 < j.val → Monotone (Function.uncurry (χ j)))
    (p : Fin (a + 2) → Fin (a + (b + 2))) (hp : StrictMono p) :
    let U := (fun s => s ∘ chainOrder a b) '' successiveSideLengths hk φ χ
    Zygmund.DyadicFamilies.HalfOpen.Chains.Definitions.TuplesExclude U
      (chainPatternPos p) (chainPatternNeg p) := by
  intro U
  let f := fun (s : Fin a → PositiveSide) t => φ (Fin.snoc s t)
  let g := fun j : Fin b => χ j.succ
  have hf {s s' : Fin a → PositiveSide} {t t' : PositiveSide}
      (hs : s ≤ s') (ht : t ≤ t') : f s t ≤ f s' t' := by
    apply hφ
    intro i
    induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using ht
    | cast i => simpa only [Fin.snoc_castSucc] using hs i
  have hmono : SeparatelyMonotoneChainMaps f g := by
    refine ⟨fun s t q x y h => hf ?_ le_rfl, fun s t t' h => hf le_rfl h, ?_, ?_⟩
    · intro i
      by_cases hi : i = q
      · subst i
        simpa only [Function.update_self] using h
      · simp only [Function.update_of_ne hi, le_refl]
    · intro j t c c' h
      exact hχ j.succ (Nat.succ_pos _) (show (c, t) ≤ (c', t) from ⟨h, le_rfl⟩)
    · intro j c t t' h
      exact hχ j.succ (Nat.succ_pos _) (show (c, t) ≤ (c, t') from ⟨le_rfl, h⟩)
  have hchain : IsSuccessiveChain f g U := by
    rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
    have hlast : (⟨a + 1 - 1, Nat.pred_lt hk.ne'⟩ : Fin (a + 1)) = Fin.last a := Fin.ext rfl
    simp only [Function.comp_apply, chainOrder_free, chainOrder_last, chainOrder_dep,
      Fin.append_left, Fin.append_right]
    constructor
    · change φ s = φ (Fin.snoc (fun q => s q.castSucc) (s (Fin.last a)))
      exact congrArg φ (Fin.snoc_init_self s).symm
    · intro j
      change successiveSide hk φ χ s (j.val + 1) j.succ.isLt =
        χ j.succ (successiveSide hk φ χ s j.val j.castSucc.isLt) (s (Fin.last a))
      rw [successiveSide, hlast]
      rfl
  exact coupledGraph a b ha PositiveSide f g U hmono hchain p hp

private theorem successiveScales_positive {k r : ℕ} (hk : 0 < k)
    (φ : SideLengthMap k) (χ : Fin r → PositiveSide → PositiveSide → PositiveSide) :
    ∀ s ∈ realSideLengths (successiveSideLengths hk φ χ), ∀ i, 0 < s i := by
  rintro _ ⟨u, _, rfl⟩ i
  exact (u i).2

private theorem successiveScalePattern {a b : ℕ} (ha : 1 ≤ a) (hk : 0 < a + 1)
    (φ : SideLengthMap (a + 1)) (χ : Fin (b + 1) → PositiveSide → PositiveSide → PositiveSide)
    (hφ : Monotone φ) (hχ : ∀ j : Fin (b + 1), 0 < j.val → Monotone (Function.uncurry (χ j)))
    (p : Fin (a + 2) → Fin (a + (b + 2))) (hp : StrictMono p) :
    Zygmund.DyadicFamilies.HalfOpen.Continuous.SliceCriteria.ScaleExcludesPattern
      (Set.range (chainOrder a b ∘ p))
      (fun i => decide (i ≠ chainOrder a b (p (chainMinusPlace a))))
      (realSideLengths (successiveSideLengths hk φ χ)) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ h
  apply successiveChainPattern ha hk φ χ hφ hχ p hp
  refine ⟨u ∘ chainOrder a b, ⟨u, hu, rfl⟩, v ∘ chainOrder a b, ⟨v, hv, rfl⟩, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
    have hne : chainOrder a b (p j) ≠ chainOrder a b (p (chainMinusPlace a)) :=
      (chainOrder a b).injective.ne (hp.injective.ne (Finset.mem_erase.1 hj).1)
    have hh := h (chainOrder a b (p j)) ⟨j, rfl⟩
    simp only [Zygmund.DyadicFamilies.HalfOpen.Continuous.SliceCriteria.ScaleRealizesSign,
      decide_eq_true_eq, ite_eq_left hne] at hh
    exact hh
  · intro i hi
    rw [Finset.mem_singleton.1 hi]
    have hh := h (chainOrder a b (p (chainMinusPlace a))) ⟨chainMinusPlace a, rfl⟩
    simp only [Zygmund.DyadicFamilies.HalfOpen.Continuous.SliceCriteria.ScaleRealizesSign,
      ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false] at hh
    exact hh

private theorem successiveProjectionPatterns {k r : ℕ} (hk : 0 < k) (hk₂ : 2 ≤ k) (hr : 1 ≤ r)
    (φ : SideLengthMap k) (χ : Fin r → PositiveSide → PositiveSide → PositiveSide)
    (hφ : Monotone φ) (hχ : ∀ j : Fin r, 0 < j.val → Monotone (Function.uncurry (χ j))) :
    ∀ J : Finset (Fin (k + r)), J.card = k + 1 →
      ∃ σ : Fin (k + r) → Bool,
        Zygmund.DyadicFamilies.HalfOpen.Continuous.SliceCriteria.ScaleExcludesPattern
          (J : Set (Fin (k + r))) σ (realSideLengths (successiveSideLengths hk φ χ)) := by
  obtain ⟨a, rfl⟩ : ∃ a, k = a + 1 := ⟨k - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, r = b + 1 := ⟨r - 1, by omega⟩
  intro J hJ
  let order := chainOrder a b
  let J' := J.map order.symm.toEmbedding
  have hJ' : J'.card = a + 2 := (Finset.card_map _).trans hJ
  let e := J'.orderIsoOfFin hJ'
  let p : Fin (a + 2) → Fin (a + (b + 2)) := fun i => (e i).val
  have hp : StrictMono p := fun _ _ h => e.strictMono h
  have hset : Set.range (order ∘ p) = (J : Set (Fin ((a + 1) + (b + 1)))) := by
    ext i
    constructor
    · rintro ⟨l, rfl⟩
      obtain ⟨j, hj, h⟩ := Finset.mem_map.1 (e l).2
      have heq : p l = order.symm j := h.symm
      change order (p l) ∈ J
      rw [heq, Equiv.apply_symm_apply]
      exact hj
    · intro hi
      have he : order.symm i ∈ J' := Finset.mem_map.2 ⟨i, hi, rfl⟩
      obtain ⟨l, hl⟩ := e.surjective ⟨order.symm i, he⟩
      refine ⟨l, ?_⟩
      change order (p l) = i
      rw [show p l = order.symm i from congrArg Subtype.val hl, Equiv.apply_symm_apply]
  refine ⟨fun i => decide (i ≠ order (p (chainMinusPlace a))), ?_⟩
  rw [← hset]
  exact successiveScalePattern (by omega) hk φ χ hφ hχ p hp

/-- Strong estimate for all successively dependent side lengths. -/
public theorem weightedSuccessiveSideStrongBounds : ∀ k r totalDim : ℕ, ∀ hk : 0 < k, 2 ≤ k → 1 ≤ r → ∀ s A : ℝ, 1 < s →
    ∃ C > (0 : ℝ), ∀ d : Fin (k + r) → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = totalDim →
    ∀ (φ : SideLengthMap k) (χ : Fin r → PositiveSide → PositiveSide → PositiveSide),
      Monotone φ → (∀ j : Fin r, 0 < j.val → Monotone (Function.uncurry (χ j))) →
    ∀ w : Point d → ℝ, IsWeight w → ApBound s A w →
      StrongEstimate (weightedMeasure w) openRectangle (successiveRectangles d hk φ χ) k C := by
  intro k r N hk hk₂ hr s A hs
  obtain ⟨C, hC, h⟩ :=
    Zygmund.WeightedFamilies.Continuous.projectionStrong_of_scaleExclusions (k + r) N (by omega) s A hs
  exact ⟨C, hC, fun d hd hN φ χ hφ hχ w hw hA =>
    h d hd hN k (by omega) (by omega) _
      (successiveScales_positive hk φ χ) (successiveProjectionPatterns hk hk₂ hr φ χ hφ hχ)
      w hw.2 hw.1 ((rectangularCharacteristic_eq_library s w).ge.trans hA)⟩

/-- Weighted endpoint and strong estimates after adding a free side. -/
public theorem weightedSuccessiveEndpointWithIndependentSide : ∀ k r totalDim : ℕ, ∀ hk : 0 < k, 2 ≤ k → 1 ≤ r → ∀ s A : ℝ, 1 < s →
    ∃ C > (0 : ℝ), ∀ d : Fin ((k + r) + 1) → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = totalDim →
    ∀ (φ : SideLengthMap k) (χ : Fin r → PositiveSide → PositiveSide → PositiveSide),
      Monotone φ → (∀ j : Fin r, 0 < j.val → Monotone (Function.uncurry (χ j))) →
    ∀ w : Point d → ℝ, IsWeight w → ApBound s A w →
      let E := scaleRectangles (adjoinSideLength (realSideLengths (successiveSideLengths hk φ χ)))
      EndpointEstimate (weightedMeasure w) openRectangle E k C ∧
      StrongEstimate (weightedMeasure w) openRectangle E ((k : ℝ) + 1) C := by
  intro k r N hk hk₂ hr s A hs
  let P (d : Fin ((k + r) + 1) → ℕ) (C : ℝ) : Prop :=
    ∀ (φ : SideLengthMap k) (χ : Fin r → PositiveSide → PositiveSide → PositiveSide),
      Monotone φ → (∀ j : Fin r, 0 < j.val → Monotone (Function.uncurry (χ j))) →
    ∀ w : Point d → ℝ, IsWeight w → ApBound s A w →
      EndpointEstimate (weightedMeasure w) openRectangle
        (scaleRectangles (adjoinSideLength (realSideLengths (successiveSideLengths hk φ χ)))) k C
  have hmono (d) (C C' : ℝ) (hle : C ≤ C') (h : P d C) : P d C' := by
    intro φ χ hφ hχ w hw hA f hf lam hlam
    exact (h φ χ hφ hχ w hw hA f hf lam hlam).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal hle) le_rfl)
  have fixed (d : Fin ((k + r) + 1) → ℕ) (hd : ∀ i, 0 < d i) : ∃ C, P d C := by
    let d' : Fin (k + r) → ℕ := fun i => d i.castSucc
    obtain ⟨B, hB⟩ := Zygmund.WeightedFamilies.Dyadic.projectionStrong_upper (by omega) d'
      (fun i => hd i.castSucc) 2 1 one_lt_two k (by omega) (by omega)
    let D := (8 : ℝ) ^ (((∑ i, d i : ℕ) : ℝ) * s) * A
    obtain ⟨C, hC⟩ := Zygmund.WeightedFamilies.Continuous.independentSide_endpoint
      (k + r) (∑ i, d i) (by omega) s A D B k hs (Nat.cast_nonneg k)
    refine ⟨C, fun φ χ hφ hχ w hw hA => ?_⟩
    let v := Zygmund.Weighted.positiveRepresentative w
    have hv := Zygmund.Weighted.isWeight_positiveRepresentative hw.2 hw.1
    have hae := Zygmund.Weighted.positiveRepresentative_ae_eq hw.2
    have hvA : Zygmund.Weighted.rectangularCharacteristic s v ≤ ENNReal.ofReal A :=
      (Zygmund.Weighted.rectangularCharacteristic_congr_ae s hae).le.trans
        ((rectangularCharacteristic_eq_library s w).ge.trans hA)
    let S := realSideLengths (successiveSideLengths hk φ χ)
    have hS := successiveScales_positive hk φ χ
    have hAdjoined : ∀ t ∈ adjoinSideLength S, ∀ i, 0 < t i := by
      intro t ht i
      induction i using Fin.lastCases with
      | last => exact ht.2
      | cast j => exact hS (Fin.init t) ht.1 j
    change EndpointEstimate (Zygmund.Weighted.weightedMeasure w) _ _ _ _
    rw [← Zygmund.Weighted.weightedMeasure_congr_ae hae]
    refine hC d hd rfl S hS ?_ v hv
      (Zygmund.DyadicFamilies.HalfOpen.IndependentSide.rectangularWeight_lastSlice
        (by omega) hd hs hv hvA)
      (Zygmund.WeightedFamilies.Continuous.familyDoubling_scaleRectangles_of_ap hAdjoined hs hv hvA)
    intro τ p hp _
    let G := Zygmund.DyadicFamilies.Continuous.roundedFamily (d := d') τ S
    have hEx : k < k + r → Zygmund.DyadicFamilies.ExcludesOnSubsets G k := by
      intro _
      apply Zygmund.DyadicFamilies.Continuous.excludesOnSubsets_of_excludesOnEverySubset
      intro J hJ
      obtain ⟨sgn, hex⟩ := successiveProjectionPatterns hk hk₂ hr φ χ hφ hχ J hJ
      exact ⟨sgn, Zygmund.DyadicFamilies.HalfOpen.Continuous.SliceCriteria.roundedFamily_excludesPattern_of_scaleExcludesPattern
        hS hex τ⟩
    have hDy := hB (fun _ => 1) (ae_of_all _ (fun _ => zero_lt_one))
      Zygmund.Weighted.isWeight_one.2
      Zygmund.DyadicFamilies.HalfOpen.rectangularCharacteristic_one_le_ofReal_one
      (fun i => Zygmund.WeightedFamilies.Continuous.roundedHalfOpenGrid (τ i)) G
      (Zygmund.WeightedFamilies.Continuous.roundedFamily_subset_halfOpenGrid τ _) hEx p hp
    rw [Zygmund.Weighted.weightedMeasure_one] at hDy
    exact Zygmund.DyadicFamilies.HalfOpen.Continuous.WeightNorm.maximalOpNorm_le_of_strongBound hDy
  obtain ⟨Ce, hCe⟩ := Zygmund.DyadicFamilies.Slicing.exists_uniform_of_dims N P hmono fixed
  obtain ⟨Cs, hCs⟩ := Zygmund.DyadicFamilies.HalfOpen.Continuous.WeightNorm.exists_strongEstimateAllP_of_endpointBound
    (k : ℝ) Ce (Nat.cast_nonneg k)
  let C := max (max Ce Cs) 1
  refine ⟨C, zero_lt_one.trans_le (le_max_right _ _), fun d hd hN φ χ hφ hχ w hw hA => ?_⟩
  have hend := hCe d hd hN φ χ hφ hχ w hw hA
  let S := scaleRectangles (d := d) (adjoinSideLength (realSideLengths (successiveSideLengths hk φ χ)))
  let hloc : IsLocallyFiniteMeasure (weightedMeasure w) :=
    Zygmund.DyadicFamilies.Continuous.isLocallyFiniteMeasure_weightedMeasure hw.1
  have hdata :=
    Zygmund.DyadicFamilies.HalfOpen.Continuous.SliceCriteria.measurableFiniteExhaustion_openRectangle (weightedMeasure w) S
  have hstrong := hCs _ _ _ hloc hdata.1 hdata.2 hend
  constructor
  · exact hmono d Ce C ((le_max_left _ _).trans (le_max_left _ _))
      (hCe d hd hN) φ χ hφ hχ w hw hA
  · intro p hp
    exact Zygmund.DyadicFamilies.HalfOpen.Exhaustion.StrongRange.strongBound_const_mono
      (mul_le_mul_of_nonneg_right ((le_max_right Ce Cs).trans (le_max_left _ _))
        (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _)) (hstrong p hp)

open Zygmund.DyadicFamilies.HalfOpen.Continuous.SliceCriteria
  (ScaleExcludesPattern ScaleRealizesSign roundedFamily_excludesPattern_of_scaleExcludesPattern)
open Zygmund.DyadicFamilies.HalfOpen.Chains.Definitions
  (FamilyExcludes)
open Zygmund.DyadicFamilies.Continuous (roundedFamily RealizesSign)

private theorem successiveOrderedRoundedCommon {a : ℕ} (ha : 1 ≤ a)
    (hk : 0 < a + 1) (φ : SideLengthMap (a + 1)) (χ : Fin 2 → PositiveSide → PositiveSide → PositiveSide)
    (hφ : Monotone φ) (hχ : ∀ j : Fin 2, 0 < j.val → Monotone (Function.uncurry (χ j)))
    {d : Fin (a + 3) → ℕ} (τ : ∀ i, Fin (d i) → Fin 3) :
    let S := (fun s => s ∘ chainOrder a 1) '' realSideLengths (successiveSideLengths hk φ χ)
    FamilyCommonExclusion (roundedFamily τ S)
      (fun j => decide (j ≠ chainMinusPlace a)) := by
  intro S l
  let j := chainMinusPlace a
  let σ := chainOrder a 1
  let ε : Fin (a + 2) → Bool := fun i => decide (i ≠ j)
  have hε (i) : ε i = false ↔ i = j := by simp [ε]
  have hS : ∀ s ∈ S, ∀ i, 0 < s i := by
    rintro _ ⟨s, hs, rfl⟩ i
    exact successiveScales_positive hk φ χ s hs (σ i)
  let p := l.succAbove
  have hsource : ScaleExcludesPattern ({l}ᶜ : Set (Fin (a + 3)))
      (fun i => decide (i ≠ p j)) S := by
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩ h
    apply successiveChainPattern ha hk φ χ hφ hχ p (Fin.strictMono_succAbove _)
    refine ⟨u ∘ σ, ⟨u, hu, rfl⟩, v ∘ σ, ⟨v, hv, rfl⟩, ?_, ?_⟩
    · intro i hi
      obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 hi
      have hne : p l' ≠ p j := Fin.succAbove_right_injective.ne (Finset.mem_erase.1 hl').1
      have hh := h (p l') (Fin.succAbove_ne l l')
      simp only [ScaleRealizesSign, decide_eq_true_eq, ite_eq_left hne] at hh
      exact hh
    · intro i hi
      rw [Finset.mem_singleton.1 hi]
      have hh := h (p j) (Fin.succAbove_ne l j)
      simp only [ScaleRealizesSign, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ite_false] at hh
      exact hh
  have hRounded := roundedFamily_excludesPattern_of_scaleExcludesPattern hS hsource τ
  change FamilyExcludes (roundedFamily τ S) (omittedPatternPos ε l) (omittedPatternNeg ε l)
  rw [omittedPatternPos_eq_erase hε, omittedPatternNeg_eq_singleton hε]
  rintro ⟨I, hI, J, hJ, hIJ, hpos, hneg⟩
  apply hRounded I hI J hJ hIJ
  intro i hi
  by_cases hip : i = p j
  · subst i
    simp only [RealizesSign, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
    exact hneg (p j) (Finset.mem_singleton_self _)
  · have hi' : i ∈ (Finset.univ.erase l).erase (p j) :=
      Finset.mem_erase.2 ⟨hip, Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩⟩
    simp only [RealizesSign, decide_eq_true_eq, ite_eq_left hip]
    exact hpos i hi'

/-- Weighted endpoint for two dependent sides. -/
public theorem weightedTwoSuccessiveSideEndpoint : ∀ k totalDim : ℕ, ∀ hk : 0 < k, 2 ≤ k → ∀ s A : ℝ, 1 < s →
    ∃ C > (0 : ℝ), ∀ d : Fin (k + 2) → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = totalDim →
    ∀ (φ : SideLengthMap k) (χ : Fin 2 → PositiveSide → PositiveSide → PositiveSide),
      Monotone φ → (∀ j : Fin 2, 0 < j.val → Monotone (Function.uncurry (χ j))) →
    ∀ w : Point d → ℝ, IsWeight w → ApBound s A w →
      EndpointEstimate (weightedMeasure w) openRectangle (successiveRectangles d hk φ χ)
        ((k : ℝ) - 1 / 2) C := by
  intro k N hk hk₂ s A hs
  obtain ⟨a, rfl⟩ : ∃ a, k = a + 1 := ⟨k - 1, by omega⟩
  let P (d : Fin (a + 3) → ℕ) (C : ℝ) : Prop :=
    ∀ (φ : SideLengthMap (a + 1)) (χ : Fin 2 → PositiveSide → PositiveSide → PositiveSide),
      Monotone φ → (∀ j : Fin 2, 0 < j.val → Monotone (Function.uncurry (χ j))) →
      ∀ w : Point d → ℝ, IsWeight w → ApBound s A w →
        EndpointEstimate (weightedMeasure w) openRectangle (successiveRectangles (k := a + 1) (r := 2) d hk φ χ)
          (((a + 1 : ℕ) : ℝ) - 1 / 2) C
  have hmono (d) (C C' : ℝ) (hle : C ≤ C') (h : P d C) : P d C' := by
    intro φ χ hφ hχ w hw hA f hf lam hlam
    exact (h φ χ hφ hχ w hw hA f hf lam hlam).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal hle) le_rfl)
  have hfix (d : Fin (a + 3) → ℕ) (hd : ∀ i, 0 < d i) : ∃ C, P d C := by
    let σ : Equiv.Perm (Fin (a + 3)) := chainOrder a 1
    let d' := fun i => d (σ i)
    obtain ⟨B, hB, hdyad⟩ := dyadicSoriaUniform (a + 3) (by omega) d' (fun i => hd _) s A hs
    let D := (8 : ℝ) ^ (((∑ i, d' i : ℕ) : ℝ) * s) * A
    obtain ⟨K, _, htrans⟩ :=
      Zygmund.WeightedFamilies.Continuous.continuousTransfer_doubling_uniform (∑ i, d' i) D
    let α : ℝ := ((a + 1 : ℕ) : ℝ) - 1 / 2
    have hα : 0 ≤ α := by dsimp [α]; push_cast; linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
    refine ⟨(3 : ℝ) ^ (∑ i, d' i) * B * K * (1 + Real.log K) ^ α, ?_⟩
    intro φ χ hφ hχ w hw hA
    let v := Zygmund.Weighted.positiveRepresentative w
    have hv := Zygmund.Weighted.isWeight_positiveRepresentative hw.2 hw.1
    have hae := Zygmund.Weighted.positiveRepresentative_ae_eq hw.2
    have hvA : Zygmund.Weighted.rectangularCharacteristic s v ≤ ENNReal.ofReal A :=
      (Zygmund.Weighted.rectangularCharacteristic_congr_ae s hae).le.trans
        ((rectangularCharacteristic_eq_library s w).ge.trans hA)
    let v' := v ∘ (Zygmund.DyadicFamilies.Slicing.permPoint σ).symm
    have hv' : Zygmund.Weighted.IsWeight v' :=
      ⟨fun x => hv.1 _, Zygmund.SingletonSlices.locallyIntegrable_comp_permPoint_symm_volume σ hv.2⟩
    have hv'A : Zygmund.Weighted.rectangularCharacteristic s v' ≤ ENNReal.ofReal A :=
      (Zygmund.DyadicFamilies.HalfOpen.Uncoupled.rectangularCharacteristic_comp_permPoint_symm σ s v).le.trans hvA
    let S := realSideLengths (successiveSideLengths hk φ χ)
    let S' : Set (Fin (a + 3) → ℝ) := (fun u => u ∘ σ) '' S
    have hS' : ∀ u ∈ S', ∀ i, 0 < u i := by
      rintro _ ⟨u, hu, rfl⟩ i
      exact successiveScales_positive hk φ χ u hu (σ i)
    have hD : Zygmund.DyadicFamilies.Continuous.FamilyDoubling
        (Zygmund.Weighted.weightedMeasure v') D (Zygmund.DyadicFamilies.Continuous.scaleRectangles S') :=
      Zygmund.WeightedFamilies.Continuous.familyDoubling_scaleRectangles_of_ap hS' hs hv' hv'A
    change EndpointEstimate (Zygmund.Weighted.weightedMeasure w) _ _ _ _
    rw [← Zygmund.Weighted.weightedMeasure_congr_ae hae]
    have hE : Zygmund.DyadicFamilies.Continuous.EndpointBound (Zygmund.Weighted.weightedMeasure v')
        openRectangle (Zygmund.DyadicFamilies.Slicing.permRect σ '' Zygmund.DyadicFamilies.Continuous.scaleRectangles S)
        α ((3 : ℝ) ^ (∑ i, d' i) * B * K * (1 + Real.log K) ^ α) := by
      rw [Zygmund.DyadicFamilies.HalfOpen.Uncoupled.image_permRect_scaleRectangles]
      refine (htrans d' rfl S' hS' _ hD).2.1 hα hB.le ?_
      intro τ
      have hex := successiveOrderedRoundedCommon (by omega) hk φ χ hφ hχ τ
      have hone : OneDifferentSign (fun j => decide (j ≠ chainMinusPlace a)) (chainMinusPlace a) := by
        intro i hi
        simp [hi]
      have htwo := familyTwoCoordinateExclusions_of_familyCommonExclusion hone hex
      have he := hdyad v' hv' hv'A
        (fun i => Zygmund.WeightedFamilies.Continuous.roundedHalfOpenGrid (τ i))
        (roundedFamily τ S') (Zygmund.WeightedFamilies.Continuous.roundedFamily_subset_halfOpenGrid τ _)
        (chainMinusPlace a).castSucc (chainMinusPlace a).succ Fin.castSucc_lt_succ.ne htwo
      have hpow : (((a + 3 : ℕ) : ℝ) - 5 / 2) = α := by
        dsimp [α]
        push_cast
        ring
      rw [hpow] at he
      exact he
    exact Zygmund.DyadicFamilies.HalfOpen.Uncoupled.endpointBound_of_perm σ hE
  obtain ⟨C, hC⟩ := Zygmund.DyadicFamilies.Slicing.exists_uniform_of_dims N P hmono hfix
  exact ⟨max C 1, lt_max_of_lt_right zero_lt_one, fun d hd hN =>
    hmono d C _ (le_max_left _ _) (hC d hd hN)⟩

/-- Uniform weighted estimates for successive monotone dependence. -/
public theorem weightedSuccessiveSideMaximalBounds : SuccessiveSideMaximalBounds :=
  ⟨weightedSuccessiveSideStrongBounds, weightedTwoSuccessiveSideEndpoint, weightedSuccessiveEndpointWithIndependentSide⟩

/-- Weighted successive and monomial bounds with the Lebesgue free-side lower estimates. -/
public theorem successiveAndMonomialMaximalBoundsAndSharpness : _root_.Zygmund.Statements.DependentSideMaximalBounds :=
  ⟨weightedSuccessiveSideMaximalBounds, successiveSideLowerBounds, weightedMonomialStrongBounds, monomialLowerBoundsFromFreeSides⟩

end Zygmund.Proofs
