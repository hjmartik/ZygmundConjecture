module

import Zygmund.Proofs.GridConversions
public import Zygmund.Specification.CountingOverlap
import Zygmund.Proofs.LabelCounting.StoppingLabels
import Zygmund.Proofs.LabelCounting.LocalOverlap
import Zygmund.Proofs.MainBounds
import Zygmund.Counting.Comparable.SmallOverlapMoments
import Zygmund.Slicing.Endpoint
import Zygmund.Continuous.GridTransport

/-! # Small mutual overlap and mixed-sign exclusions -/

namespace Zygmund.Proofs.Supporting
open _root_.Zygmund.Specification _root_.Zygmund.Statements
open MeasureTheory
open scoped ENNReal Classical BigOperators

private theorem mixedSigns_library {m : ℕ} {d : Fin m → ℕ} {G : Set (Rectangle d)}
    {P : Set (Fin m)} (h : WeaklyIncomparableWithMixedSigns G P) :
    Zygmund.DyadicFamilies.SignedWeaklyIncomparable G P.toFinset := by
  obtain ⟨⟨hPne, hPcne⟩, hE⟩ := h
  refine ⟨by simpa using hPne, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hPcne
    exact ⟨i, Finset.mem_compl.2 (fun hmem => hi (Set.mem_toFinset.1 hmem))⟩
  · rintro I hI J hJ ⟨hpos, hneg⟩
    have hS (i : Fin m) : I i ≤ J i ∨ J i ≤ I i := by
      by_cases hi : i ∈ P
      · exact Or.inl (Zygmund.DyadicFamilies.coe_ssubset_coe_iff.1
          (Zygmund.DyadicFamilies.Continuous.cubeIco_ssubset_iff_coe.1 (hpos i (by simpa)))).le
      · exact Or.inr (Zygmund.DyadicFamilies.coe_ssubset_coe_iff.1
          (Zygmund.DyadicFamilies.Continuous.cubeIco_ssubset_iff_coe.1 (hneg i (by simpa)))).le
    exact hE ⟨I, hI, J, hJ, Zygmund.DyadicFamilies.rectanglesIntersect_of_le_or_le hS,
      fun i hi => hpos i (by simpa), fun i hi => hneg i (by simpa using hi)⟩

private theorem expOverlap_mono {m : ℕ} {d : Fin m → ℕ} (μ : Measure (Point d))
    (G : Set (Rectangle d)) (β : ℝ) {c c' C C' : ℝ} (hc : c ≤ c') (hC : C ≤ C')
    (h : (∫⁻ x in setShadow rectangleIco G,
      exp (ENNReal.ofReal c' * setOverlap rectangleIco G x ^ β) ∂μ) ≤
        ENNReal.ofReal C * μ (setShadow rectangleIco G)) :
    (∫⁻ x in setShadow rectangleIco G,
      exp (ENNReal.ofReal c * setOverlap rectangleIco G x ^ β) ∂μ) ≤
        ENNReal.ofReal C' * μ (setShadow rectangleIco G) := by
  have hle (x : Point d) :
      ENNReal.ofReal c * setOverlap rectangleIco G x ^ β ≤
        ENNReal.ofReal c' * setOverlap rectangleIco G x ^ β :=
    mul_le_mul' (ENNReal.ofReal_le_ofReal hc) le_rfl
  refine (lintegral_mono fun x => ?_).trans
    (h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hC) le_rfl))
  exact EReal.exp_monotone (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hle x))

private theorem smallOverlap_threshold_mono {m : ℕ} {d : Fin m → ℕ}
    {G : Set (Rectangle d)} {ρ ρ' : ℝ} (hρ : ρ ≤ ρ') (h : SmallMutualOverlap G ρ) :
    SmallMutualOverlap G ρ' :=
  fun R hR => (h R hR).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hρ) le_rfl)

/-- The mixed-sign restrictions give power `1 / (m - 2)` for the exponential
integral. The common weighted threshold also serves the local width estimate. -/
public theorem mixedSignSmallOverlap : MixedSignSmallOverlap := by
  intro m N hm
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  let β : ℝ := 1 / ((n + 1 : ℕ) - 2 : ℝ)
  constructor
  · intro s A hs
    obtain ⟨B, hB, hb⟩ := localWidthOverlap (n + 1) (by omega)
    obtain ⟨ρ₀, K, hρ₀, hρ₀half, hK, hw⟩ := hb N s A hs
    let P (d : Fin (n + 1) → ℕ) (R : ℝ) : Prop :=
      ∀ (w : Point d → ℝ), HasRectangularWeightBound s A w →
        ∀ (D : ∀ i, HalfOpenGrid (d i)), ∀ G ⊆ halfOpenGridRectangles D,
          ∀ Q : Set (Fin (n + 1)), WeaklyIncomparableWithMixedSigns G Q →
            SmallMutualOverlap G (max 1 R)⁻¹ →
              (∫⁻ x in setShadow rectangleIco G,
                exp (ENNReal.ofReal ((max 1 R)⁻¹) * setOverlap rectangleIco G x ^ β) ∂weightedMeasure w) ≤
                ENNReal.ofReal (max 1 R) * weightedMeasure w (setShadow rectangleIco G)
    have hmono (d) (R R' : ℝ) (hRR : R ≤ R') (h : P d R) : P d R' := by
      intro w hw D G hG Q hQ hsmall
      have hmax : max (1 : ℝ) R ≤ max 1 R' := max_le_max le_rfl hRR
      have hinv := (inv_le_inv₀
        (zero_lt_one.trans_le (le_max_left 1 R')) (zero_lt_one.trans_le (le_max_left 1 R))).mpr hmax
      exact expOverlap_mono _ G β hinv hmax (h w hw D G hG Q hQ
        (smallOverlap_threshold_mono hinv hsmall))
    obtain ⟨R, hR⟩ := Zygmund.DyadicFamilies.Slicing.exists_uniform_of_dims N P hmono (by
      intro d hd
      obtain ⟨ρ, c, C, hρ, _, hc, _, h⟩ :=
        Zygmund.HalfOpen.Density.smallOverlap_signedExponential d hm hd (A := A) hs
      let R := max C (max ρ⁻¹ c⁻¹)
      have hi {t : ℝ} (ht : 0 < t) (hle : t⁻¹ ≤ R) : (max 1 R)⁻¹ ≤ t := by
        calc
          _ ≤ (t⁻¹)⁻¹ := (inv_le_inv₀ (by positivity) (inv_pos.mpr ht)).2
            (hle.trans (le_max_right _ _))
          _ = t := inv_inv _
      refine ⟨R, ?_⟩
      intro w hw D G hG Q hQ hsmall
      let v := Zygmund.Weighted.positiveRepresentative w
      have hvw := Zygmund.Weighted.positiveRepresentative_ae_eq hw.1.2
      have hv := Zygmund.Weighted.isWeight_positiveRepresentative hw.1.2 hw.1.1
      have hμ : weightedMeasure v = weightedMeasure w :=
        Zygmund.Weighted.weightedMeasure_congr_ae hvw
      have hchar := (Zygmund.Weighted.rectangularCharacteristic_congr_ae s hvw).le.trans
        ((Zygmund.Proofs.rectangularCharacteristic_eq_library s w).ge.trans hw.2)
      have ht := h v hv hchar (fun i => (D i).toProofGrid) G Q.toFinset hG
        (mixedSigns_library hQ) (smallOverlap_threshold_mono
          (hi hρ ((le_max_left _ _).trans (le_max_right _ _))) hsmall)
      rw [← hμ]
      exact expOverlap_mono _ G β (hi hc ((le_max_right _ _).trans (le_max_right _ _)))
        ((le_max_left _ _).trans (le_max_right _ _)) ht)
    let r := (max 1 R)⁻¹
    have hr : 0 < r := inv_pos.mpr (zero_lt_one.trans_le (le_max_left _ _))
    refine ⟨min ρ₀ r, B, K, r, max 1 R, lt_min hρ₀ hr,
      (min_le_left _ _).trans_lt hρ₀half, hB, hK, hr,
      zero_lt_one.trans_le (le_max_left _ _), ?_⟩
    intro d hd hN w hweight D
    refine ⟨?_, ?_⟩
    · intro E G hE hGE hG hsmall
      exact hw d hd hN w hweight D E G hE hGE hG
        (smallOverlap_threshold_mono (min_le_left _ _) hsmall)
    · intro G hG Q hQ hsmall
      exact hR d hd hN w hweight D G hG Q hQ
        (smallOverlap_threshold_mono (min_le_right _ _) hsmall)
  · let ρ : ℝ := ((16 * (↑(n + 1) : ℝ)) ^ (n + 1))⁻¹
    have hρ : (16 * (↑(n + 1) : ℝ)) ^ (-(↑(n + 1) : ℝ)) = ρ := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
    let P (d : Fin (n + 1) → ℕ) (R : ℝ) : Prop :=
      ∀ (D : ∀ i, HalfOpenGrid (d i)), ∀ G ⊆ halfOpenGridRectangles D,
        ∀ Q : Set (Fin (n + 1)), WeaklyIncomparableWithMixedSigns G Q →
          SmallMutualOverlap G ρ →
            (∫⁻ x in setShadow rectangleIco G,
              exp (ENNReal.ofReal ((max 1 R)⁻¹) * setOverlap rectangleIco G x ^ β)) ≤
              ENNReal.ofReal (max 1 R) * volume (setShadow rectangleIco G)
    have hmono (d) (R R' : ℝ) (hRR : R ≤ R') (h : P d R) : P d R' := by
      intro D G hG Q hQ hsmall
      have hmax : max (1 : ℝ) R ≤ max 1 R' := max_le_max le_rfl hRR
      have hinv := (inv_le_inv₀
        (zero_lt_one.trans_le (le_max_left 1 R')) (zero_lt_one.trans_le (le_max_left 1 R))).mpr hmax
      exact expOverlap_mono volume G β hinv hmax (h D G hG Q hQ hsmall)
    obtain ⟨R, hR⟩ := Zygmund.DyadicFamilies.Slicing.exists_uniform_of_dims N P hmono (by
      intro d hd
      obtain ⟨c, C, hc, _, h⟩ := Zygmund.HalfOpen.Density.smallOverlap_signedExponential_volume
        d hm hd
      refine ⟨max c⁻¹ C, ?_⟩
      intro D G hG Q hQ hsmall
      have hi : (max 1 (max c⁻¹ C))⁻¹ ≤ c := by
        calc
          _ ≤ (c⁻¹)⁻¹ := (inv_le_inv₀ (by positivity) (inv_pos.mpr hc)).2
            ((le_max_left _ _).trans (le_max_right _ _))
          _ = c := inv_inv _
      exact expOverlap_mono volume G β hi ((le_max_right _ _).trans (le_max_right _ _))
        (h (fun i => (D i).toProofGrid) G Q.toFinset hG (mixedSigns_library hQ) hsmall))
    refine ⟨(max 1 R)⁻¹, max 1 R, by positivity, by positivity, ?_⟩
    intro d hd hN D G hG Q hQ hsmall
    rw [hρ] at hsmall
    exact hR d hd hN D G hG Q hQ hsmall

end Zygmund.Proofs.Supporting
