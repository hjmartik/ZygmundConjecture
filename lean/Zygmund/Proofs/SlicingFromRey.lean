module

public import Zygmund.Statements.MainStatements
import Zygmund.Proofs.Maximal.OrderedSliceSelection
import Zygmund.Proofs.Maximal.SliceEndpoints
import Zygmund.Slicing.SingletonSignEndpoint
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! # Rey's slicing argument

On almost every complementary slice the selected rectangles are weakly incomparable and
sparse for the slice measure. The weighted overlap moment estimate therefore
applies to these rectangles. Integrating those moments gives the dyadic endpoint. -/

open MeasureTheory
open scoped BigOperators ENNReal

namespace Zygmund.Proofs

open Zygmund.Specification

/-- The weighted overlap moment estimate on the selected slices gives the last-coordinate endpoint.
The density needs a uniform rectangular characteristic bound on those slices. -/
public theorem dyadicZygmundEndpointOfOverlap
    (overlap : WeaklyIncomparableOverlap) :
    Zygmund.Statements.DyadicZygmundEndpoint := by
  intro n N hn s A hs
  let P (d : Fin (n + 1) → ℕ) (C : ℝ) : Prop :=
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d)), E ⊆ halfOpenGridRectangles D →
      SignedWeaklyIncomparable E ({Fin.last n}ᶜ) →
      ∀ w : Point d → ℝ, IsWeight w → SliceApBoundAt (Fin.last n) s A w →
        EndpointEstimate (weightedMeasure w) rectangleIco E (n - 1 : ℕ) C
  have hmono (d) (C C' : ℝ) (hle : C ≤ C') (h : P d C) : P d C' := by
    intro D E hE hsign w hw hslice f hf a ha
    exact (h D E hE hsign w hw hslice f hf a ha).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal hle) le_rfl)
  -- There are finitely many block dimensions with sum N.
  obtain ⟨C, hC⟩ := Zygmund.DyadicFamilies.Slicing.exists_uniform_of_dims N P hmono (by
    intro d hd
    let d' : Fin n → ℕ := fun i => d i.castSucc
    obtain ⟨B, _, _, hB, _, _, hOverlap⟩ := overlap n (∑ i, d' i) hn s A hs
    let K : ℝ := B * (2 : ℝ) ^ s * max A 1
    have hK : 0 < K :=
      mul_pos (mul_pos hB (Real.rpow_pos_of_pos two_pos s)) (lt_max_of_lt_right one_pos)
    obtain ⟨C, _, hEnd⟩ := selectedSliceEndpoint.2 n (by omega) (∑ i, d i) s A K
      (n - 1 : ℕ) hs hK (Nat.cast_nonneg _)
    refine ⟨C, ?_⟩
    intro D E hE hsign w hw hslice
    have hAp : SliceApBound s A w := by
      filter_upwards [hslice] with t ht
      exact (rectangularCharacteristic_eq_library _ _).le.trans
        ((Zygmund.DyadicFamilies.Slicing.rectangularCharacteristic_slice_last s w t).ge.trans
          ((rectangularCharacteristic_eq_library _ _).ge.trans ht))
    apply hEnd d hd rfl D w hw hAp E hE
    intro F hFE hF G hchosen
    have hsel := isSliceSelection_of_chosen D hd hF (hFE.trans hE) hchosen
    have hGE := hsel.1.trans hFE
    have hweak := weakIncomparabilityOfSlices n (by omega) d hd D E hE hsign G hGE hsel.2.1
    have hsparse := selectedSliceSparse n (by omega) d hd s A hs D w hw hAp F G hF
      (hFE.trans hE) hchosen
    have hAp' : Zygmund.Endpoint.Specification.SliceApBound s A w := by
      filter_upwards [hAp] with t ht
      exact Zygmund.Endpoint.apBound_iff_characteristic.mpr
        ((rectangularCharacteristic_eq_library _ _).ge.trans ht)
    -- The positive representative gives the same measure on almost every slice.
    obtain ⟨hr, hsr, _⟩ := Zygmund.Endpoint.positiveRepresentative_slice_data hw.2 hw.1 hAp'
    have he := Zygmund.Weighted.positiveRepresentative_ae_eq hw.2
    filter_upwards [hsr, Zygmund.Endpoint.ae_locallyIntegrable_slice hr.2,
      Zygmund.Endpoint.ae_slice_ae_eq he, hsparse] with t ht hloc heq hsp
    let v : Point d' → ℝ := fun x => Zygmund.Weighted.positiveRepresentative w (appendLastPoint x t)
    have hv : IsWeight v := ⟨hloc, Filter.Eventually.of_forall fun _ => hr.1 _⟩
    have hvAp : ApBound s A v := (rectangularCharacteristic_eq_library _ _).le.trans
      (Zygmund.Endpoint.apBound_iff_characteristic.mp ht)
    have hμ : sliceMeasure w t = weightedMeasure v :=
      (withDensity_congr_ae (heq.fun_comp ENNReal.ofReal)).symm
    rw [hμ] at hsp ⊢
    let H := sliceFamilyIco G t
    have hHD : H ⊆ halfOpenGridRectangles (fun i : Fin n => D i.castSucc) := by
      rintro _ ⟨R, ⟨hR, _⟩, rfl⟩ i
      exact hE (hGE hR) i.castSucc
    have hA : 1 ≤ A := Zygmund.DyadicFamilies.Slicing.one_le_of_apBound' hs (fun _ => hr.1 _) hloc ht
    let η : ℝ := (2 : ℝ) ^ (-s) * A⁻¹
    have hη : 0 < η := mul_pos (Real.rpow_pos_of_pos two_pos _) (inv_pos.mpr (one_pos.trans_le hA))
    have hη1 : η ≤ 1 := by
      calc η ≤ 1 * A⁻¹ := mul_le_mul_of_nonneg_right
                (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith))
                (inv_nonneg.mpr (zero_le_one.trans hA))
           _ ≤ 1 := by simpa only [one_mul] using (inv_le_one₀ (one_pos.trans_le hA)).mpr hA
    -- Apply the overlap bound in n factors and divide by the slice sparsity parameter.
    have hmom := (hOverlap d' (fun i => hd i.castSucc) rfl _ H hHD (hweak t) v hv hvAp
      η hη hη1).1 H Set.Subset.rfl hsp
    intro q hq
    have h := hmom q (by linarith)
    rw [eLpNorm_const_mul_ennreal_of_pos (ENNReal.ofReal_pos.mpr (by linarith : 0 < q))] at h
    have hcancel : ENNReal.ofReal η⁻¹ * ENNReal.ofReal η = 1 := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hη.le), inv_mul_cancel₀ hη.ne', ENNReal.ofReal_one]
    have hconst : η⁻¹ * (B * q ^ ((n - 1 : ℕ) : ℝ)) = K * q ^ ((n - 1 : ℕ) : ℝ) := by
      dsimp [η, K]
      rw [max_eq_left hA, mul_inv, Real.rpow_neg zero_le_two, inv_inv, inv_inv]
      ring
    calc
      _ = ENNReal.ofReal η⁻¹ * (ENNReal.ofReal η *
          eLpNorm (setOverlap rectangleIco H) (ENNReal.ofReal q) (weightedMeasure v)) := by
            rw [← mul_assoc, hcancel, one_mul]
      _ ≤ _ := mul_le_mul' (le_refl (ENNReal.ofReal η⁻¹)) h
      _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hη.le), hconst])
  exact ⟨max C 1, lt_max_of_lt_right one_pos, fun d hd hN => hmono d C _ (le_max_left _ _) (hC d hd hN)⟩

/-- Move the singleton coordinate to the last position and exchange the sign sets if needed.
The block permutation carries the slice weight bound and the endpoint estimate with it. -/
public theorem singletonSignDyadicEndpointOfLast
    (last : Zygmund.Statements.DyadicZygmundEndpoint) :
    Zygmund.Statements.SingletonSignDyadicEndpoint := by
  intro n N hn s A hs
  obtain ⟨C, hC, hend⟩ := last n N hn s A hs
  refine ⟨C, hC, ?_⟩
  intro d hd hN D j P hj E hE hsign w hw hslice
  have hnegative : SignedWeaklyIncomparable E ({j}ᶜ) := by
    rcases hj with rfl | hneg
    · rintro ⟨I, hI, J, hJ, ⟨x, hxI, hxJ⟩, hplus, hminus⟩
      exact hsign ⟨J, hJ, I, hI, ⟨x, hxJ, hxI⟩, by simpa only [compl_compl] using hminus, hplus⟩
    · rwa [← hneg, compl_compl]
  obtain ⟨σ, hσl, hσ⟩ := Zygmund.DyadicFamilies.Slicing.exists_perm_last j
  subst hσl
  have hpre : σ ⁻¹' {σ (Fin.last n)} = {Fin.last n} := by ext i; simp
  have hpre' : σ ⁻¹' ({σ (Fin.last n)}ᶜ) = {Fin.last n}ᶜ := by rw [Set.preimage_compl, hpre]
  let i : Fin n := ⟨0, by omega⟩
  have hne : ({σ (Fin.last n)}ᶜ : Set (Fin (n + 1))).Nonempty :=
    ⟨σ i.castSucc, fun heq => Fin.castSucc_ne_last i (σ.injective heq)⟩
  have hsig : Zygmund.DyadicFamilies.Slicing.SignedWeaklyIncomparable ({σ (Fin.last n)}ᶜ) E :=
    Zygmund.SingletonSlices.signedWeaklyIncomparable_iff_excludes.mpr
      ⟨hne, by simp, fun I hI J hJ hinter hpat => hnegative ⟨I, hI, J, hJ, hinter, hpat.1, hpat.2⟩⟩
  have hsig' := hsig.perm σ
  rw [hpre'] at hsig'
  have hweight : Zygmund.DyadicFamilies.Slicing.SliceCoordinateWeight (σ (Fin.last n)) s A w := by
    filter_upwards [hslice] with t ht
    exact (rectangularCharacteristic_eq_library _ _).ge.trans ht
  have hweight' := Zygmund.DyadicFamilies.Slicing.sliceCoordinateWeight_perm σ hσ hweight
  apply Zygmund.SingletonSlices.endpointEstimate_of_perm σ
  refine hend (fun k => d (σ k)) (fun k => hd _) ((Equiv.sum_comp σ d).trans hN)
    (fun k => D (σ k)) _ ?_ ?_ _
    ⟨Zygmund.SingletonSlices.locallyIntegrable_comp_permPoint_symm_volume σ hw.1,
     Zygmund.SingletonSlices.ae_pos_comp_permPoint_symm σ hw.2⟩ ?_
  · rintro _ ⟨R, hR, rfl⟩ k
    exact hE hR (σ k)
  · rintro ⟨I, hI, J, hJ, hinter, hp, hm⟩
    exact (Zygmund.SingletonSlices.signedWeaklyIncomparable_iff_excludes.mp hsig').2.2
      I hI J hJ hinter ⟨hp, hm⟩
  · filter_upwards [hweight'] with t ht
    exact (rectangularCharacteristic_eq_library _ _).le.trans ht

end Zygmund.Proofs
