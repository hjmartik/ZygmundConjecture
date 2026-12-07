module

public import Zygmund.Relabelling.Transfer

/-! # Relabelling on the Lebesgue completion
The average and pointwise maximal identities in the relabelling construction also hold for functions
Lebesgue measurable on the original root. -/

open MeasureTheory
open scoped ENNReal
@[expose] public section
noncomputable section

namespace Zygmund.DyadicFamilies.Relabelling

open Zygmund.RectangleGeometry Zygmund.Dyadic.Geometry

private theorem maximal_congr_on_root {m : ℕ} {d : Fin m → ℕ} {F : Set (Rectangle d)}
    {Q : Rectangle d} (hF : ∀ I ∈ F, rectangle I ⊆ rectangle Q) {f g : Point d → ℝ}
    (hfg : f =ᵐ[volume.restrict (rectangle Q)] g) (x : Point d) :
    maximal F f x = maximal F g x := by
  unfold maximal
  refine iSup_congr fun I => iSup_congr fun hI => iSup_congr fun _ => ?_
  congr 1
  apply lintegral_congr_ae
  filter_upwards [hfg.filter_mono (ae_mono (Measure.restrict_mono_set volume (hF I hI)))] with y hy
  rw [hy]

/-- The same family and map in the relabelling construction work for every function which is Lebesgue
measurable on the source root. The maximal-function identity holds at every point of
the target root. -/
theorem relabellingLebesgue {m : ℕ} {d : Fin m → ℕ} (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i)) (Γ : Set (Fin m → ℤ)) (κ : Fin m → ℤ → ℤ)
    (hκ : ∀ i, StrictMono (κ i)) (Q Q' : Rectangle d) (c : Fin m → ℤ)
    (hQ : ∀ i, Q i ∈ (D i).cubes (c i)) (hQ' : ∀ i, Q' i ∈ (D i).cubes (κ i (c i)))
    (F : Set (Rectangle d)) (hF : F.Finite) (hFΓ : F ⊆ _root_.Zygmund.DyadicFamilies.scaleRectangles D Γ)
    (hFQ : ∀ I ∈ F, rectangle I ⊆ rectangle Q) :
    ∃ (F' : Set (Rectangle d)) (π : Point d → Point d),
      F'.Finite ∧ F' ⊆ _root_.Zygmund.DyadicFamilies.scaleRectangles D (relabelTuple κ '' Γ) ∧
      (∀ I ∈ F', rectangle I ⊆ rectangle Q') ∧
      Measurable π ∧ Set.MapsTo π (rectangle Q') (rectangle Q) ∧
      (∀ g : Point d → ℝ≥0∞, AEMeasurable g (volume.restrict (rectangle Q)) →
        (∫⁻ y in rectangle Q', g (π y)) / volume (rectangle Q') =
          (∫⁻ x in rectangle Q, g x) / volume (rectangle Q)) ∧
      (∀ g : Point d → ℝ, AEMeasurable g (volume.restrict (rectangle Q)) →
        ∀ y ∈ rectangle Q', maximal F' (g ∘ π) y = maximal F g (π y)) ∧
      (∀ y ∈ rectangle Q', overlap F' y = overlap F (π y)) ∧
      (∀ eta : ℝ, Sparse eta F → Sparse eta F') := by
  obtain ⟨F', π, fin, scales, sub, hπ, maps, avg, mx, ov, sp⟩ :=
    relabelling m d hd D Γ κ hκ Q Q' c hQ hQ' F hF hFΓ hFQ
  have hac : (volume.restrict (rectangle Q')).map π ≪ volume.restrict (rectangle Q) := by
    apply Measure.AbsolutelyContinuous.mk
    intro s hs hz
    have h := avg (s.indicator 1) (measurable_const.indicator hs)
    rw [lintegral_indicator_one hs, hz, ENNReal.zero_div] at h
    have hzero := lintegral_eq_of_div_eq (volume_rectangle_ne_zero Q')
      (volume_rectangle_ne_top Q') (b := 0) (B := volume (rectangle Q)) (by simpa using h)
    rw [Measure.map_apply hπ hs, ← lintegral_indicator_one (hπ hs)]
    have hpull (a : Point d) :
        (π ⁻¹' s).indicator (1 : Point d → ℝ≥0∞) a = s.indicator 1 (π a) := by
      by_cases h : π a ∈ s <;> simp [Set.indicator, h]
    simpa only [hpull, mul_zero] using hzero
  refine ⟨F', π, fin, scales, sub, hπ, maps, ?_, ?_, ov, sp⟩
  · intro g hg
    have hpre := ae_of_ae_map hπ.aemeasurable (hac.ae_eq hg.ae_eq_mk)
    rw [lintegral_congr_ae hpre, lintegral_congr_ae hg.ae_eq_mk]
    exact avg _ hg.measurable_mk
  · intro g hg y hy
    have hpre := ae_of_ae_map hπ.aemeasurable (hac.ae_eq hg.ae_eq_mk)
    exact (maximal_congr_on_root sub hpre y).trans
      ((mx _ hg.measurable_mk y hy).trans (maximal_congr_on_root hFQ hg.ae_eq_mk (π y)).symm)

end Zygmund.DyadicFamilies.Relabelling
