module

import Zygmund.Proofs.GridConversions
public import Zygmund.Specification.CountingOverlap
public import Zygmund.Proofs.LabelCounting.DensityLevels
import Zygmund.Proofs.MainBounds
import Zygmund.Proofs.LabelCounting.StoppingLabels
import Zygmund.Counting.Comparable.LocalLimits
import Zygmund.Slicing.Endpoint

/-! # The finite local density estimates from stopping labels -/

namespace Zygmund.Proofs.Supporting
open _root_.Zygmund.Specification _root_.Zygmund.Statements
open MeasureTheory
open scoped ENNReal Classical

private theorem smallMutualOverlap_mono {m : ℕ} {d : Fin m → ℕ}
    {G : Set (Rectangle d)} {ρ ρ' : ℝ} (hρ : ρ ≤ ρ') (h : SmallMutualOverlap G ρ) :
    SmallMutualOverlap G ρ' :=
  fun I hI => (h I hI).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hρ) le_rfl)

/-- The local width estimate has a label budget depending only on the number
of factors. Choose a common smaller positive overlap threshold for the
dimension vectors of the given total dimension. -/
public theorem localWidthOverlap : LocalWidthOverlap := by
  intro m hm
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨B, hB, hb⟩ := Zygmund.HalfOpen.Density.localWidthUniform n
  refine ⟨B, hB, ?_⟩
  intro N s A hs
  let P (d : Fin (n + 1) → ℕ) (K : ℝ) : Prop :=
    ∀ w, HasRectangularWeightBound s A w →
      ∀ D : ∀ i, HalfOpenGrid (d i),
        LocalWidthOverlapAt (weightedMeasure w) D (max 4 K)⁻¹ B 4
  have hmono (d) (K L : ℝ) (hKL : K ≤ L) (h : P d K) : P d L := by
    intro w hw D E G hE hGE hG hsmall
    exact h w hw D E G hE hGE hG (smallMutualOverlap_mono
      ((inv_le_inv₀ (by positivity) (by positivity)).2
        (max_le_max le_rfl hKL)) hsmall)
  obtain ⟨K, hK⟩ := Zygmund.DyadicFamilies.Slicing.exists_uniform_of_dims N P hmono (by
    intro d hd
    obtain ⟨ρ, hρ, _, h⟩ := hb d hd s A hs
    refine ⟨ρ⁻¹, ?_⟩
    intro w hw D E G hE hGE hG hsmall F hF _ q hq
    let v := Zygmund.Weighted.positiveRepresentative w
    have hwv := Zygmund.Weighted.positiveRepresentative_ae_eq hw.1.2
    have hv := Zygmund.Weighted.isWeight_positiveRepresentative hw.1.2 hw.1.1
    have hμ : weightedMeasure v = weightedMeasure w :=
      Zygmund.Weighted.weightedMeasure_congr_ae hwv
    have hchar := (Zygmund.Weighted.rectangularCharacteristic_congr_ae s hwv).le.trans
      ((Zygmund.Proofs.rectangularCharacteristic_eq_library s w).ge.trans hw.2)
    have hFv : NullMeasurableSet F volume :=
      hF.mono_ac (hμ ▸ Zygmund.Weighted.volume_absolutelyContinuous_weightedMeasure hv)
    have hρ' : (max (4 : ℝ) ρ⁻¹)⁻¹ ≤ ρ := by
      calc
        _ ≤ (ρ⁻¹)⁻¹ := (inv_le_inv₀ (by positivity) (inv_pos.mpr hρ)).2 (le_max_right _ _)
        _ = ρ := inv_inv _
    let Gf := hG.toFinset
    have hGf : (Gf : Set (Rectangle d)) = G := Set.Finite.coe_toFinset hG
    have ht := h v hv hchar (fun i => (D i).toProofGrid) E hE Gf (hGf.symm ▸ hGE)
      (hGf.symm ▸ smallMutualOverlap_mono hρ' hsmall) F hFv q hq
    rw [← hGf, ← hμ, densityMassSum_finset]
    simpa only [ENNReal.ofReal_ofNat] using! ht)
  have hk : 0 < max (4 : ℝ) K := (by norm_num : (0 : ℝ) < 4).trans_le (le_max_left _ _)
  refine ⟨(max 4 K)⁻¹, 4, inv_pos.mpr hk, ?_, by norm_num, ?_⟩
  · exact ((inv_le_inv₀ hk (by norm_num : (0 : ℝ) < 4)).2 (le_max_left _ _)).trans_lt (by norm_num)
  · intro d hd hN w hw D
    exact hK d hd hN w hw D

/-- The ordered competitors give a distinct-label estimate. Uniformity in
the dimension vector only enlarges the coefficient of the distinct count. -/
public theorem localSparseOverlap : LocalSparseOverlap := by
  intro m hm
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨B, hB, hb⟩ := Zygmund.HalfOpen.Density.localSparseUniform n
  refine ⟨B, hB, ?_⟩
  intro N s A hs
  let P (d : Fin (n + 1) → ℕ) (C : ℝ) : Prop :=
    ∀ (w : Point d → ℝ), HasRectangularWeightBound s A w →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (E G : Set (Rectangle d)),
      E ⊆ halfOpenGridRectangles D → G ⊆ E → G.Finite →
      SetSparse (weightedMeasure w) rectangleIco (1 / 2) G →
      ∀ F : Set (Point d), NullMeasurableSet F (weightedMeasure w) →
        weightedMeasure w F < ⊤ → ∀ K : ℝ, 0 ≤ K →
        densityMassSum (weightedMeasure w) G F K ≤ ENNReal.ofReal C *
          (distinctCount E (B * (K + 1)) : ℝ≥0∞) * weightedMeasure w F
  have hmono (d) (C C' : ℝ) (hle : C ≤ C') (h : P d C) : P d C' := by
    intro w hw D E G hE hGE hG hsp F hF hfin K hK
    exact (h w hw D E G hE hGE hG hsp F hF hfin K hK).trans
      (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hle) le_rfl) le_rfl)
  obtain ⟨C, hC⟩ := Zygmund.DyadicFamilies.Slicing.exists_uniform_of_dims N P hmono (by
    intro d hd
    obtain ⟨t, _, h⟩ := hb d hd s A hs
    refine ⟨4 * (t : ℝ), ?_⟩
    intro w hw D E G hE hGE hG hsp F hF _ K hK
    let v := Zygmund.Weighted.positiveRepresentative w
    have hwv := Zygmund.Weighted.positiveRepresentative_ae_eq hw.1.2
    have hv := Zygmund.Weighted.isWeight_positiveRepresentative hw.1.2 hw.1.1
    have hμ : weightedMeasure v = weightedMeasure w :=
      Zygmund.Weighted.weightedMeasure_congr_ae hwv
    have hchar := (Zygmund.Weighted.rectangularCharacteristic_congr_ae s hwv).le.trans
      ((Zygmund.Proofs.rectangularCharacteristic_eq_library s w).ge.trans hw.2)
    have hFv : NullMeasurableSet F volume :=
      hF.mono_ac (hμ ▸ Zygmund.Weighted.volume_absolutelyContinuous_weightedMeasure hv)
    let Gf := hG.toFinset
    have hGf : (Gf : Set (Rectangle d)) = G := Set.Finite.coe_toFinset hG
    have hspv : SetSparse (weightedMeasure v) rectangleIco (1 / 2) (Gf : Set (Rectangle d)) := by
      rw [hμ, hGf]
      exact hsp
    have ht := h v hv hchar (fun i => (D i).toProofGrid) E hE Gf (hGf.symm ▸ hGE) hspv F hFv K hK
    rw [← hGf, ← hμ, densityMassSum_finset, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
    exact ht)
  exact ⟨max C 1, zero_lt_one.trans_le (le_max_right _ _), fun d hd hN =>
    hmono d C _ (le_max_left _ _) (hC d hd hN)⟩

end Zygmund.Proofs.Supporting
