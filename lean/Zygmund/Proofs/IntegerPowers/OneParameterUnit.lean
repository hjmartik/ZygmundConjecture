module

public import Zygmund.FixedFamily.ProductFactors.TensorUpper

/-! # Averaging on the unit cubes of one generation -/

open BoxIntegral MeasureTheory Set
open scoped ENNReal

namespace Zygmund.Statements.IntegerPowers

open Zygmund.RectangleGeometry
open Zygmund.DyadicFamilies.HalfOpen.Factors.TensorUpper

/-- The maximal operator on all cubes of side one of a dyadic grid is an
averaging operator on a disjoint partition and has operator norm one. -/
public theorem cubeFamilyOpNorm_unitGrid {n : ℕ} (D : CubeGrid n) {p : ℝ} (hp : 1 < p) :
    cubeFamilyOpNorm (D.cubes 0) p = 1 := by
  classical
  let H := D.cubes 0
  have hcount : H.Countable := Zygmund.Endpoint.cubes_countable D 0
  let : Countable H := hcount.to_subtype
  let U (Q : H) : Set (Fin n → ℝ) := (Q.val : Set (Fin n → ℝ))
  have hmeas (Q : H) : MeasurableSet (U Q) := Q.val.measurableSet_coe
  have hdis : Pairwise (Function.onFun Disjoint U) := by
    intro Q R hQR
    exact D.disjoint 0 Q.property R.property (fun e => hQR (Subtype.ext e))
  have hcover : ⋃ Q, U Q = univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨Q, hQ, hx⟩ := D.covers 0 x
    exact mem_iUnion.mpr ⟨⟨Q, hQ⟩, hx⟩
  have hmass (Q : H) : volume (U Q) = 1 := by
    change volume (Q.val : Set (Fin n → ℝ)) = 1
    rw [Box.coe_eq_pi, Real.volume_pi_Ioc]
    simp [fun j => D.side_length 0 Q.val Q.property j]
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hMaxMeas (K : Set (Box (Fin n))) (hK : K.Countable) (h : (Fin n → ℝ) → ℝ) :
      Measurable (cubeFamilyMaximal K h) := by
    unfold cubeFamilyMaximal
    refine Measurable.biSup K hK fun Q _ => ?_
    let carrier : Set (Fin n → ℝ) := Q
    let average := (∫⁻ z in carrier, ENNReal.ofReal |h z|) / volume carrier
    change Measurable (fun y => ⨆ (_ : y ∈ carrier), average)
    have hind : (fun y => ⨆ (_ : y ∈ carrier), average) =
        carrier.indicator (fun _ => average) := by
      funext y
      by_cases hy : y ∈ carrier <;> simp [hy]
    rw [hind]
    exact measurable_const.indicator Q.measurableSet_coe
  have hnorm (h : (Fin n → ℝ) → ℝ) (hh : AEMeasurable h volume) :
      eLpNorm (cubeFamilyMaximal H h) (ENNReal.ofReal p) volume ≤
        eLpNorm h (ENNReal.ofReal p) volume := by
    have hQeq (Q : H) (x : Fin n → ℝ) (hx : x ∈ U Q) :
        cubeFamilyMaximal H h x = ∫⁻ z in U Q, ENNReal.ofReal |h z| := by
      unfold cubeFamilyMaximal
      refine le_antisymm (iSup₂_le fun R hR => iSup_le fun hRx => ?_) ?_
      · have heq : R = Q.val := by
          by_contra hne
          exact (Set.disjoint_left.mp (D.disjoint 0 hR Q.property hne)) hRx hx
        subst R
        rw [show volume (Q.val : Set (Fin n → ℝ)) = 1 from hmass Q, div_one]
      · refine le_iSup₂_of_le Q.val Q.property (le_iSup_of_le hx ?_)
        rw [show volume (Q.val : Set (Fin n → ℝ)) = 1 from hmass Q, div_one]
    have hQint (Q : H) :
        ∫⁻ x in U Q, cubeFamilyMaximal H h x ^ p ≤ ∫⁻ x in U Q, ENNReal.ofReal |h x| ^ p := by
      rw [setLIntegral_congr_fun (hmeas Q) (g := fun _ => (∫⁻ z in U Q, ENNReal.ofReal |h z|) ^ p)
        (fun x hx => congrArg (fun t : ℝ≥0∞ => t ^ p) (hQeq Q x hx)),
          setLIntegral_const, hmass Q, mul_one]
      have havg := Zygmund.DyadicFamilies.FixedFamily.setLIntegral_ofReal_abs_div_le
        (S := U Q) hh hp.le
      rw [hmass Q, div_one, div_one] at havg
      have hpow := ENNReal.rpow_le_rpow havg hp0.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow
      exact hpow.trans_eq (lintegral_congr fun x =>
        (ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (h x)) hp0.le).symm)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top
        (hMaxMeas H hcount h).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top hh.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le]
    simp only [eNorm_eq_self, Real.eNorm_eq_ofReal_abs]
    apply ENNReal.rpow_le_rpow _ (by positivity)
    calc
      _ = ∑' Q, ∫⁻ x in U Q, cubeFamilyMaximal H h x ^ p := by
        rw [← lintegral_iUnion hmeas hdis, hcover, Measure.restrict_univ]
      _ ≤ ∑' Q, ∫⁻ x in U Q, ENNReal.ofReal |h x| ^ p := tsum_le_tsum hQint
      _ = _ := by rw [← lintegral_iUnion hmeas hdis, hcover, Measure.restrict_univ]
  refine le_antisymm (iSup₂_le fun h hh => ?_) ?_
  · exact (ENNReal.div_le_div_right (hnorm h hh) _).trans ENNReal.div_self_le_one
  · obtain ⟨Q, hQ, _⟩ := D.covers 0 0
    rw [← cubeFamilyOpNorm_singleton Q hp]
    refine iSup₂_le fun h hh => ?_
    have hmono (x : Fin n → ℝ) : cubeFamilyMaximal {Q} h x ≤ cubeFamilyMaximal H h x := by
      unfold cubeFamilyMaximal
      refine iSup₂_le fun R hR => iSup_le fun hx => ?_
      have heq := Set.mem_singleton_iff.mp hR
      exact le_iSup₂_of_le R (heq.symm ▸ hQ) (le_iSup_of_le hx le_rfl)
    have hs : ({Q} : Set (Box (Fin n))).Countable := countable_singleton Q
    refine (ENNReal.div_le_div_right (eLpNorm_mono_eNorm_ae
      (hMaxMeas {Q} hs h).aestronglyMeasurable ?_) _).trans (le_iSup₂_of_le h hh le_rfl)
    exact Filter.Eventually.of_forall fun x => by simpa only [eNorm_eq_self] using hmono x

end Zygmund.Statements.IntegerPowers
