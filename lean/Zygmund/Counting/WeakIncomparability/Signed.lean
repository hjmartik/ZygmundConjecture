module

public import Zygmund.Counting.SignedCounts.MaximalAndSparseEstimates
public import Zygmund.Counting.SignedCounts.Anchor
import Zygmund.FixedFamily.Implications.FullGridStrong
public import Zygmund.ChangeOfMeasure.MeasureBoundary
public import Zygmund.DyadicFamilies.EstimateImplications
import Zygmund.Weights.Specification.AverageAndSparsityIdentities
import Zygmund.Counting.DistinctGrowth
import Zygmund.FixedFamily.Exhaustion.FixedFamily
import Zygmund.Continuous.Comparison

/-! # Distinct labels for a family excluding any one full sign pattern -/

open Zygmund.RectangleGeometry Zygmund.DyadicFamilies
open Zygmund.DyadicFamilies.LabelCounting
open Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection

namespace Zygmund.WeightedFamilies

/-- The diagonal through a reflected label vector meets the lower boundary of the
integer box in one point. A full signed exclusion permits only one label vector there. -/
public theorem card_le_boundary_of_excludesSigns {m T : ℕ} (hm : 0 < m)
    (P : Fin m → Bool) (V : Finset (Fin m → Fin (T+1)))
    (hex : ExcludesSigns (V : Set (Fin m → Fin (T+1))) Finset.univ P) :
    V.card ≤ (T + 1) ^ m - T ^ m := by
  classical
  let reflect (u : Fin m → Fin (T+1)) (i : Fin m) : Fin (T+1) :=
    if P i then u i else (u i).rev
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let low (u : Fin m → Fin (T+1)) := Finset.univ.inf' Finset.univ_nonempty (reflect u)
  have low_le (u : Fin m → Fin (T+1)) (i : Fin m) : low u ≤ reflect u i :=
    Finset.inf'_le _ (Finset.mem_univ i)
  let norm (u : Fin m → Fin (T+1)) (i : Fin m) : Fin (T+1) :=
    ⟨(reflect u i).val - (low u).val, lt_of_le_of_lt (Nat.sub_le _ _) (reflect u i).isLt⟩
  let shift : (Fin m → Fin T) ↪ (Fin m → Fin (T+1)) :=
    ⟨fun v i => (v i).succ, fun _ _ h => funext fun i => Fin.succ_injective _ (congrFun h i)⟩
  let positive := Finset.univ.map shift
  have onBoundary (u : Fin m → Fin (T+1)) : norm u ∈ Finset.univ \ positive := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (reflect u)
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    rintro h
    obtain ⟨v, _, hv⟩ := Finset.mem_map.mp h
    have hval := congrArg Fin.val (congrFun hv i)
    change (v i).val + 1 = (reflect u i).val - (low u).val at hval
    change low u = reflect u i at hi
    rw [hi, Nat.sub_self] at hval
    omega
  have strict {u v : Fin m → Fin (T+1)} (h : ∀ i, reflect u i < reflect v i) :
      RealizesSigns Finset.univ P u v := by
    intro i _
    have hi := h i
    cases hP : P i <;> simpa [reflect, StrictSign, hP] using hi
  have injective : Set.InjOn norm (V : Set (Fin m → Fin (T+1))) := by
    intro u hu v hv heq
    have hdiff (i : Fin m) := congrArg Fin.val (congrFun heq i)
    have same (i : Fin m) : (reflect u i).val + (low v).val =
        (reflect v i).val + (low u).val := by
      have h := hdiff i
      change (reflect u i).val - (low u).val = (reflect v i).val - (low v).val at h
      have h1 := Fin.le_def.mp (low_le u i)
      have h2 := Fin.le_def.mp (low_le v i)
      omega
    rcases lt_trichotomy (low u).val (low v).val with h | h | h
    · exact (hex u hu v hv (strict fun i => Fin.lt_def.mpr (by have := same i; omega))).elim
    · funext i
      have hr : reflect u i = reflect v i := Fin.ext (by have := same i; omega)
      cases hP : P i <;> simpa [reflect, hP] using hr
    · exact (hex v hv u hu (strict fun i => Fin.lt_def.mpr (by have := same i; omega))).elim
  calc
    V.card ≤ (Finset.univ \ positive).card :=
      Finset.card_le_card_of_injOn norm (fun u _ => onBoundary u) injective
    _ = _ := by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]; simp [positive]

/-- The weak incomparability with signs for the pairwise-intersection count on the original dyadic family.
The pattern can have either sign class empty. -/
public theorem signedDistinctCount {m T : ℕ} (hm : 0 < m) {d : Fin m → ℕ}
    {D : ∀ i, CubeGrid (d i)} {E : Set (Rectangle d)} (hE : E ⊆ gridRectangles D)
    (P : Fin m → Bool) (hP : ExcludesPattern E Finset.univ (fun i => if P i then 1 else -1)) :
    pairwiseDistinctCount E T ≤ (T + 1) ^ m - T ^ m := by
  apply pairwiseDistinctCount_le
  intro H r hadm
  apply card_le_boundary_of_excludesSigns hm P
  have hsign (i : Fin m) : (if P i then (1 : SignType) else -1) ≠ 0 := by cases P i <;> decide
  have h := excludesSigns_labelImage_of_pairwise hE hadm (fun i _ => hsign i) hP
  have heq : (fun i => decide ((if P i then (1 : SignType) else -1) = 1)) = P := by
    funext i; cases P i <;> decide
  rwa [heq] at h

/-- The box boundary count gives growth at most `m (T + 1)^(m - 1)` for
the distinct labels of a family excluding one full sign pattern. -/
public theorem signedCountGrowth {m : ℕ} (hm : 0 < m) {d : Fin m → ℕ}
    {D : ∀ i, CubeGrid (d i)} {E : Set (Rectangle d)} (hE : E ⊆ gridRectangles D)
    (P : Fin m → Bool) (hP : ExcludesPattern E Finset.univ (fun i => if P i then 1 else -1))
    (T : ℕ) : (pairwiseDistinctCount E T : ℝ) ≤ m * ((T : ℝ) + 1) ^ ((m - 1 : ℕ) : ℝ) := by
  have h := signedDistinctCount (T := T) hm hE P hP
  have hle : T ^ m ≤ (T + 1) ^ m := Nat.pow_le_pow_left (by omega) m
  have hcast := (Nat.cast_le (α := ℝ)).mpr h
  rw [Nat.cast_sub hle] at hcast
  push_cast at hcast
  have hT : 0 ≤ (T : ℝ) := by positivity
  have hb : (T : ℝ) ^ m ≤ ((T : ℝ) + 1) ^ m := pow_le_pow_left₀ hT (by linarith) _
  have hpow := abs_pow_sub_pow_le ((T : ℝ) + 1) (T : ℝ) m
  rw [abs_of_nonneg (sub_nonneg.2 hb), show (T : ℝ) + 1 - T = 1 by ring, abs_one, one_mul,
    abs_of_nonneg (by positivity : 0 ≤ (T : ℝ) + 1), abs_of_nonneg hT, max_eq_left (by linarith)] at hpow
  rw [Real.rpow_natCast]
  exact hcast.trans hpow

open MeasureTheory
open scoped ENNReal
open Zygmund.Weighted Zygmund.DyadicFamilies.FixedFamily
open Zygmund.DyadicFamilies.HalfOpen.Counts.Applications
open Zygmund.DyadicFamilies.HalfOpen.MeasureComparison

/-- The maximal estimate for all signs. One excluded full sign pattern gives the strong bound and
both sparse overlap estimates on the original half-open rectangles. -/
public theorem signedStrongAndOverlap {m : ℕ} (hm : 2 ≤ m) (d : Fin m → ℕ)
    (hd : ∀ i, 0 < d i) (s A : ℝ) (hs : 1 < s) :
    let β : ℝ := (m - 1 : ℕ)
    ∃ K c C : ℝ, 0 < K ∧ 0 < c ∧ 0 < C ∧
      ∀ (w : Point d → ℝ), (∀ᵐ x ∂volume, 0 < w x) → LocallyIntegrable w volume →
      rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d)), E ⊆ halfOpenGridRectangles D →
      ∀ P : Fin m → Bool, ExcludesPattern E Finset.univ (fun i => if P i then 1 else -1) →
      (∀ p : ℝ, 1 < p → StrongBound (weightedMeasure w) rectangleIco E p (K * (p / (p - 1)) ^ β)) ∧
      ∀ G ⊆ E, ∀ η : ℝ, 0 < η → η ≤ 1 → SetSparse (weightedMeasure w) rectangleIco η G →
        (∀ q : ℝ, 1 ≤ q → eLpNorm (setOverlap rectangleIco G) (ENNReal.ofReal q) (weightedMeasure w) ≤
          ENNReal.ofReal (C * η⁻¹ * q ^ β) * weightedMeasure w (setShadow rectangleIco G) ^ (1 / q)) ∧
        (∫⁻ x in setShadow rectangleIco G, exp (ENNReal.ofReal c *
          (ENNReal.ofReal η * setOverlap rectangleIco G x) ^ (1 / β)) ∂weightedMeasure w) ≤
          ENNReal.ofReal C * weightedMeasure w (setShadow rectangleIco G) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 1 := ⟨m - 1, by omega⟩
  intro β
  have hβ : 0 < β := by dsimp [β]; exact_mod_cast (by omega : 0 < n + 1 - 1)
  obtain ⟨C₀, hC₀, hstrong⟩ :=
    _root_.Zygmund.HalfOpen.Density.labelCountLogarithmicStrong d hm hd (A := A) hs hβ.le
  let B : ℝ := ((n + 1 : ℕ) : ℝ)
  have hB : 0 < B := by dsimp [B]; positivity
  let K := C₀ * B
  have hK : 0 < K := mul_pos hC₀ hB
  let c : ℝ := 1 / 2 * (Real.exp 1 * K) ^ (-1 / β)
  let C := max K (Real.exp 1 + 1)
  refine ⟨K, c, C, hK, by dsimp [c]; positivity, hK.trans_le (le_max_left _ _), ?_⟩
  intro w hw hl hchar D E hE P hP
  let v := positiveRepresentative w
  have hv := isWeight_positiveRepresentative hw hl
  have hae := positiveRepresentative_ae_eq hw
  have hA : rectangularCharacteristic s v ≤ ENNReal.ofReal A := by
    rwa [rectangularCharacteristic_congr_ae s hae]
  have hgrid : E ⊆ gridRectangles (fun i => (D i).toCubeGrid) := hE
  have hgrowth (T : ℝ) (hT : 0 ≤ T) :
      (pairwiseDistinctCount E ⌊T⌋₊ : ℝ) ≤ B * (1 + T) ^ β *
        Real.log (Real.exp 1 + T) ^ (0 : ℝ) := by
    rw [Real.rpow_zero, mul_one]
    refine (signedCountGrowth (by omega) hgrid P hP ⌊T⌋₊).trans ?_
    change B * ((⌊T⌋₊ : ℝ) + 1) ^ β ≤ B * (1 + T) ^ β
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by linarith [Nat.floor_le hT]) hβ.le) hB.le
  let μ := weightedMeasure v
  have hbound : _root_.Zygmund.DyadicFamilies.HalfOpen.Exhaustion.StrongRange.FullStrongEstimate μ rectangleIco E β K := by
    intro p hp
    simpa only [Real.rpow_zero, mul_one, K] using
      hstrong B 0 hB le_rfl v hv hA D E hE hgrowth p hp
  rw [← weightedMeasure_congr_ae hae]
  refine ⟨hbound, ?_⟩
  intro G hG η hη _ hsp
  let _ : IsLocallyFiniteMeasure μ := _root_.Zygmund.DyadicFamilies.Continuous.isLocallyFiniteMeasure_weightedMeasure hv.2
  obtain ⟨hmom, hexp⟩ := _root_.Zygmund.DyadicFamilies.HalfOpen.Exhaustion.FixedFamily.fixedStrongOverlap_dyadicOrOpenFamily
    (dyadicOrOpenFamily_of_halfOpenGrid D hE) hβ hK hbound hG hη hsp
  refine ⟨fun q hq => ?_, hexp.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl)⟩
  have hGc := (Weighted.gridRectangles_countable _).mono (hG.trans hgrid)
  have hmeas := _root_.Zygmund.DyadicFamilies.HalfOpen.Exhaustion.Measurability.measurable_setOverlap_of_countable hGc
    (fun I _ => measurableSet_rectangleIco I)
  have hm := hmom q hq
  rw [Weighted.eLpNorm_ofReal_mul hmeas.aemeasurable η (by linarith : 0 < q)] at hm
  have hCancel : ENNReal.ofReal η⁻¹ * ENNReal.ofReal η = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hη.le), inv_mul_cancel₀ hη.ne', ENNReal.ofReal_one]
  have hqβ : 0 ≤ q ^ β := Real.rpow_nonneg (by linarith) _
  calc
    _ = ENNReal.ofReal η⁻¹ * (ENNReal.ofReal η *
        eLpNorm (setOverlap rectangleIco G) (ENNReal.ofReal q) μ) := by
      rw [← mul_assoc, hCancel, one_mul]
    _ ≤ ENNReal.ofReal η⁻¹ * (ENNReal.ofReal (K * q ^ β) *
        μ (setShadow rectangleIco G) ^ (1 / q)) :=
      mul_le_mul' le_rfl hm
    _ ≤ ENNReal.ofReal (C * η⁻¹ * q ^ β) * μ (setShadow rectangleIco G) ^ (1 / q) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hη.le)]
      apply mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      rw [show η⁻¹ * (K * q ^ β) = K * η⁻¹ * q ^ β by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (inv_nonneg.2 hη.le)) hqβ

end Zygmund.WeightedFamilies
