module

public import Zygmund.Specification.ContinuousTransfer
public import Zygmund.Proofs.MainBounds
import Zygmund.Continuous.DoublingTransfer
import Zygmund.Continuous.WeightedTransfer
import Zygmund.Continuous.Zygmund
import Zygmund.FixedFamily.Exhaustion.StrongRange
import Zygmund.Proofs.NamedTheorems
import Zygmund.Slicing.SingletonSignEndpoint

/-! # Continuous transfer to adjacent grids -/

open MeasureTheory
open scoped BigOperators ENNReal

namespace Zygmund.Proofs

open Zygmund.Specification
open Zygmund.DyadicFamilies.Continuous (EndpointBound graphScales graphScales_pos roundedFamily)
open Zygmund.DyadicFamilies.HalfOpen.Continuous.SliceCriteria
  (measurableFiniteExhaustion_openRectangle slicingSignedWeaklyIncomparable_roundedFamily_of_singleton)
open Zygmund.DyadicFamilies.HalfOpen.Continuous.WeightNorm (exists_strongEstimateAllP_of_endpointBound)
open Zygmund.WeightedFamilies.Continuous (roundedHalfOpenGrid roundedFamily_subset_halfOpenGrid)

private theorem endpoint_of_domination {N m : ℕ} {d : Fin m → ℕ} (hN : ∑ i, d i = N)
    {μ : Measure (Point d)} {S : Set (Fin m → ℝ)} {K DΘ : ℝ}
    (hK : 1 ≤ K) (hDΘ : 1 ≤ DΘ) (l : ℕ) (hl : K ≤ (2 : ℝ) ^ l)
    (hdom : ∀ (f : Point d → ℝ) (x : Point d),
      setAverageMaximal μ openRectangle (scaleRectangles S) f x ≤
        ENNReal.ofReal K * ⨆ τ : ∀ i, Fin (d i) → Fin 3,
          setAverageMaximal μ rectangleIco (adjacentRoundedRectangles τ S) f x)
    (Θ : ℝ → ℝ) (hΘ : ∀ t ≥ 0, 0 ≤ Θ t) (hmono : MonotoneOn Θ (Set.Ici 0))
    (hdoubling : ∀ t > 0, Θ (2 * t) ≤ DΘ * Θ t) {C₀ : ℝ} (_hC₀ : 0 < C₀)
    (hF : ∀ τ : ∀ i, Fin (d i) → Fin 3, WeakEndpoint μ rectangleIco
      (adjacentRoundedRectangles τ S) Θ C₀) :
    WeakEndpoint μ openRectangle (scaleRectangles S) Θ (((3 : ℝ) ^ N * DΘ ^ l) * C₀) := by
  classical
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hDΘ₀ : 0 ≤ DΘ := zero_le_one.trans hDΘ
  have hpow (k : ℕ) (t : ℝ) (ht : 0 ≤ t) : Θ ((2 : ℝ) ^ k * t) ≤ DΘ ^ k * Θ t := by
    rcases ht.eq_or_lt with rfl | ht
    · simpa only [mul_zero] using
        (le_mul_of_one_le_left (hΘ 0 le_rfl) (one_le_pow₀ hDΘ) : Θ 0 ≤ DΘ ^ k * Θ 0)
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, pow_succ', mul_assoc]
      exact (hdoubling _ (mul_pos (pow_pos two_pos _) ht)).trans
        (mul_le_mul_of_nonneg_left ih hDΘ₀)
  intro f hf lam hlam
  have hpt (x : Point d) :
      ENNReal.ofReal (Θ (|f x| / (lam / K))) ≤
        ENNReal.ofReal (DΘ ^ l) * ENNReal.ofReal (Θ (|f x| / lam)) := by
    rw [← ENNReal.ofReal_mul (pow_nonneg hDΘ₀ _)]
    apply ENNReal.ofReal_le_ofReal
    rw [show |f x| / (lam / K) = K * (|f x| / lam) by field_simp]
    have hu : 0 ≤ |f x| / lam := div_nonneg (abs_nonneg _) hlam.le
    exact (hmono (mul_nonneg hK₀.le hu) (mul_nonneg (pow_nonneg zero_le_two _) hu)
      (mul_le_mul_of_nonneg_right hl hu)).trans (hpow l _ hu)
  have hint : ∫⁻ x, ENNReal.ofReal (Θ (|f x| / (lam / K))) ∂μ ≤
      ENNReal.ofReal (DΘ ^ l) * ∫⁻ x, ENNReal.ofReal (Θ (|f x| / lam)) ∂μ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono hpt
  let A (τ : ∀ i, Fin (d i) → Fin 3) :=
    {x | ENNReal.ofReal (lam / K) <
      setAverageMaximal μ rectangleIco (adjacentRoundedRectangles τ S) f x}
  have hsub : {x | ENNReal.ofReal lam <
      setAverageMaximal μ openRectangle (scaleRectangles S) f x} ⊆ ⋃ τ, A τ := by
    intro x hx
    have hlt := hx.trans_le (hdom f x)
    have h : ENNReal.ofReal (lam / K) < ⨆ τ : ∀ i, Fin (d i) → Fin 3,
        setAverageMaximal μ rectangleIco (adjacentRoundedRectangles τ S) f x := by
      rw [ENNReal.ofReal_div_of_pos hK₀, ENNReal.div_lt_iff
        (Or.inl (ENNReal.ofReal_pos.2 hK₀).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      exact hlt
    obtain ⟨τ, hτ⟩ := lt_iSup_iff.1 h
    exact Set.mem_iUnion.2 ⟨τ, hτ⟩
  have hcard : Fintype.card (∀ i, Fin (d i) → Fin 3) = 3 ^ N := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fun, Fintype.card_fin]
    rw [Finset.prod_pow_eq_pow_sum _ _, hN]
  calc
    _ ≤ μ (⋃ τ, A τ) := measure_mono hsub
    _ ≤ ∑ τ, μ (A τ) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _τ : ∀ i, Fin (d i) → Fin 3, ENNReal.ofReal C₀ *
        (ENNReal.ofReal (DΘ ^ l) * ∫⁻ x, ENNReal.ofReal (Θ (|f x| / lam)) ∂μ) := by
      apply Finset.sum_le_sum
      intro τ _
      exact (hF τ f hf _ (div_pos hlam hK₀)).trans (mul_le_mul' le_rfl hint)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num [Nat.cast_pow]
      ac_rfl

/-- The adjacent-grid comparison, the doubling-integrand endpoint and the strong norm transfer. -/
public theorem continuousTransfer : ContinuousTransfer := by
  refine ⟨?_, ?_, ?_⟩
  · intro N D _
    obtain ⟨K, hK, h⟩ := Zygmund.WeightedFamilies.Continuous.continuousTransfer_doubling_uniform N D
    exact ⟨K, hK, fun m _ d _ hN S hS μ _ hD => (h d hN S hS μ hD).1⟩
  · intro N D DΘ _ hDΘ
    obtain ⟨K, hK, h⟩ := Zygmund.WeightedFamilies.Continuous.continuousTransfer_doubling_uniform N D
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt K (by norm_num : (1 : ℝ) < 2)
    refine ⟨(3 : ℝ) ^ N * DΘ ^ k, by positivity, ?_⟩
    intro m _ d _ hN S hS μ _ hD Θ hΘ hmono hdoubling C₀ hC₀ hF
    exact endpoint_of_domination hN hK hDΘ k hk.le (h d hN S hS μ hD).1
      Θ hΘ hmono hdoubling hC₀ hF
  · intro N D _
    obtain ⟨K, hK, h⟩ := Zygmund.WeightedFamilies.Continuous.continuousTransfer_doubling_uniform N D
    exact ⟨K, hK, fun m _ d _ hN S hS μ _ hD p hp => (h d hN S hS μ hD).2.2 hp⟩

/-- Each rounded graph retains the singleton sign. The dyadic estimate by slicing
and doubling give the continuous endpoint, which then gives the strong estimate. -/
public theorem continuousSliceWeightBounds : ContinuousSliceWeightBounds := by
  intro n N hn s A D hs
  obtain ⟨B, hB, hdyadic⟩ := singletonSignDyadicEndpoint n N hn s A hs
  obtain ⟨K, hK, htransfer⟩ :=
    Zygmund.WeightedFamilies.Continuous.continuousTransfer_doubling_uniform N D
  have hα : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ n))
  let C : ℝ := (3 : ℝ) ^ N * B * K * (1 + Real.log K) ^ ((n : ℝ) - 1)
  have hC : 0 < C := by
    have hKpos := zero_lt_one.trans_le hK
    have hlog : 0 < 1 + Real.log K := by linarith [Real.log_nonneg hK]
    dsimp only [C]
    positivity
  obtain ⟨C', hstrong⟩ := exists_strongEstimateAllP_of_endpointBound ((n : ℝ) - 1) C hα
  refine ⟨max C C', hC.trans_le (le_max_left _ _), ?_⟩
  intro d hd hN φ j hφ w hw hslice hD
  let μ := weightedMeasure w
  have hrounded (τ : ∀ i, Fin (d i) → Fin 3) :
      EndpointBound μ rectangleIco (roundedFamily τ (graphScales φ)) ((n : ℝ) - 1) B := by
    let grid (i : Fin (n + 1)) : HalfOpenGrid (d i) :=
      let G := roundedHalfOpenGrid (τ i)
      ⟨G.cubes, G.side_length, G.pairwise_disjoint, G.covers, G.nested⟩
    -- A strict comparison of rounded scales gives the same comparison of the original scales.
    have hex := slicingSignedWeaklyIncomparable_roundedFamily_of_singleton
      hn (phi := φ) (j := j) hφ τ
    have hsign : SignedWeaklyIncomparable (roundedFamily τ (graphScales φ)) ({j}ᶜ) := by
      rintro ⟨I, hI, J, hJ, hIJ, hplus, hminus⟩
      exact (Zygmund.SingletonSlices.signedWeaklyIncomparable_iff_excludes.mp hex).2.2
        I hI J hJ hIJ ⟨hplus, hminus⟩
    have hend := hdyadic d hd hN grid j ({j}ᶜ) (Or.inr (compl_compl {j})) _
      (roundedFamily_subset_halfOpenGrid τ (graphScales φ)) hsign w hw hslice
    change EndpointEstimate μ rectangleIco _ ((n : ℝ) - 1) B
    simpa only [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] using hend
  have hend : EndpointBound μ openRectangle (zygmundRectangles d φ) ((n : ℝ) - 1) C :=
    (htransfer d hN (graphScales φ) (graphScales_pos φ) μ hD).2.1 hα hB.le hrounded
  let : IsLocallyFiniteMeasure μ :=
    Zygmund.DyadicFamilies.Continuous.isLocallyFiniteMeasure_weightedMeasure hw.1
  have hdata := measurableFiniteExhaustion_openRectangle μ (zygmundRectangles d φ)
  have hLp := hstrong μ openRectangle (zygmundRectangles d φ) inferInstance hdata.1 hdata.2 hend
  rw [sub_add_cancel] at hLp
  refine ⟨hend.mono_const (le_max_left _ _), ?_⟩
  intro p hp
  exact Zygmund.DyadicFamilies.HalfOpen.Exhaustion.StrongRange.strongBound_const_mono
    (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _)) (hLp p hp)

end Zygmund.Proofs
