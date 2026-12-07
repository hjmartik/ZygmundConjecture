module

public import Zygmund.Specification.DensityFibres
import Zygmund.Proofs.MainBounds
import all Zygmund.Counting.Fibre.Characteristic
import all Zygmund.Counting.Fibre.Rectangles
import Zygmund.Counting.FiniteFamilies.Density

/-! # Rectangular weight control on each coordinate fibre -/

namespace Zygmund.Proofs.Supporting
open _root_.Zygmund.Specification _root_.Zygmund.Statements
open MeasureTheory
open Density
open scoped ENNReal

private theorem fibreDensity_ae_eq {m : ℕ} {d : Fin m → ℕ} {w v : Point d → ℝ}
    (h : w =ᵐ[volume] v) (i : Fin m) :
    ∀ᵐ x ∂volume, (fun y => w (updateBlock x i y)) =ᵐ[volume]
      (fun y => v (updateBlock x i y)) := by
  let N := toMeasurable volume {x | w x ≠ v x}
  have hN : volume N = 0 := by
    rw [show N = _ from rfl, measure_toMeasurable]
    exact ae_iff.mp h
  have hbad := Zygmund.DyadicFamilies.LabelCounting.nullFibres d N
    (measurableSet_toMeasurable _ _) hN i
  have hgood : ∀ᵐ x ∂(volume : Measure (Point d)),
      volume {y : Fin (d i) → ℝ | updateBlock x i y ∈ N} = 0 := by
    exact ae_iff.mpr hbad
  filter_upwards [hgood] with x hx
  have hy : ∀ᵐ y ∂(volume : Measure (Fin (d i) → ℝ)), updateBlock x i y ∉ N := by
    apply ae_iff.mpr
    simpa only [not_not] using hx
  filter_upwards [hy] with y hy
  by_contra hn
  exact hy (subset_toMeasurable _ _ hn)

private theorem oneFactor_weight {k : ℕ} (f : (Fin k → ℝ) → ℝ) (s A : ℝ)
    (hf : LocallyIntegrable f volume) (hp : ∀ y, 0 < f y)
    (hchar : ∀ Q : BoxIntegral.Box (Fin k),
      (∀ j j', Q.upper j - Q.lower j = Q.upper j' - Q.lower j') →
      Zygmund.Weighted.cubeAverage volume Q (fun y => ENNReal.ofReal (f y)) *
        Zygmund.Weighted.cubeAverage volume Q
          (fun y => ENNReal.ofReal (f y ^ (-(s - 1)⁻¹))) ^ (s - 1) ≤ ENNReal.ofReal A) :
    HasRectangularWeightBound s A
      (fun y : Point (fun _ : Fin 1 => k) => f (block y 0)) := by
  let b : Fin 1 → ℕ := fun _ => k
  let e := Zygmund.DyadicFamilies.LabelCounting.oneFactorEquiv b
  have he := Zygmund.DyadicFamilies.LabelCounting.measurePreserving_oneFactorEquiv (d := b)
  have heinv : (⇑e.symm) = (fun y => block y 0) := by
    funext y
    have h := Zygmund.DyadicFamilies.LabelCounting.block_oneFactorEquiv (e.symm y)
    rw [show Zygmund.DyadicFamilies.LabelCounting.oneFactorEquiv b (e.symm y) = y from
      e.apply_symm_apply y] at h
    exact h.symm
  have hc : Continuous e.symm := by
    rw [heinv]
    exact continuous_pi fun _ => continuous_apply _
  refine ⟨⟨?_, ae_of_all _ fun _ => hp _⟩, ?_⟩
  · change LocallyIntegrable (f ∘ (fun y : Point b => block y 0)) volume
    rw [← heinv]
    apply (locallyIntegrable_iff).mpr
    intro S hS
    have h := hf.integrableOn_isCompact (hS.image hc)
    rw [← (MeasurePreserving.symm e he).integrableOn_comp_preimage e.symm.measurableEmbedding] at h
    rwa [Set.preimage_image_eq _ e.symm.injective] at h
  · change rectangularCharacteristic s (fun y : Point b => f (block y 0)) ≤ _
    rw [Zygmund.Proofs.rectangularCharacteristic_eq_library]
    unfold Zygmund.Weighted.rectangularCharacteristic
    apply iSup₂_le
    intro Q hQ
    rw [Zygmund.HalfOpen.Fibre.measureAverage_oneFactor,
      Zygmund.HalfOpen.Fibre.measureAverage_oneFactor]
    have hblock (y : Fin k → ℝ) : block (e y) 0 = y :=
      Zygmund.DyadicFamilies.LabelCounting.block_oneFactorEquiv (d := b) y
    change Zygmund.Weighted.cubeAverage volume (Q 0)
        (fun y => ENNReal.ofReal (f (block (e y) 0))) *
      Zygmund.Weighted.cubeAverage volume (Q 0)
        (fun y => ENNReal.ofReal (f (block (e y) 0) ^ (-(s - 1)⁻¹))) ^ (s - 1) ≤ _
    simp only [hblock]
    exact hchar (Q 0) (hQ 0)

private theorem weightOnFibre_representative {n : ℕ} {d : Fin (n + 1) → ℕ}
    (hn : 1 ≤ n) (hd : ∀ i, 0 < d i) (s A : ℝ) (hs : 1 < s)
    (w : Point d → ℝ) (hw : Zygmund.Weighted.IsWeight w)
    (hchar : Zygmund.Weighted.rectangularCharacteristic s w ≤ ENNReal.ofReal A)
    (i : Fin (n + 1)) :
    ∀ᵐ x ∂volume,
      HasRectangularWeightBound s A
        (fun y : Point (fun _ : Fin 1 => d i) => w (updateBlock x i (block y 0))) := by
  let d' := fun j : Fin n => d (i.succAbove j)
  let fl := Zygmund.Dyadic.Geometry.flattenCoordinates d'
  let e := Zygmund.HalfOpen.Fibre.insertCoordinate (d := d) i
  have hfl := Zygmund.Dyadic.Geometry.volume_preserving_flattenCoordinates d'
  have he := Zygmund.HalfOpen.Fibre.measurePreserving_insertCoordinate (d := d) i
  have hwa : Zygmund.Weighted.RectangularAp s w :=
    ⟨hs, hw, hchar.trans_lt ENNReal.ofReal_lt_top⟩
  have hgood := Zygmund.HalfOpen.Fibre.fibre_allCubeCharacteristic hn hd hwa i
  have hgood' := hfl.quasiMeasurePreserving.ae hgood
  have hgood'' := (Measure.quasiMeasurePreserving_fst
    (μ := (volume : Measure (∀ j : Fin n, Fin (d' j) → ℝ)))
    (ν := (volume : Measure (Fin (d i) → ℝ)))).ae hgood'
  have ht := (MeasurePreserving.symm e he).quasiMeasurePreserving.ae hgood''
  filter_upwards [ht] with x hx
  let p := e.symm x
  let f := fun y => w (Zygmund.DyadicFamilies.Slicing.insertBlock i (fl p.1) y)
  have heq (y : Fin (d i) → ℝ) :
      updateBlock x i y = Zygmund.DyadicFamilies.Slicing.insertBlock i (fl p.1) y := by
    have h := Zygmund.HalfOpen.Fibre.updateBlock_insertCoordinate i p.1 p.2 y
    change updateBlock (e p) i y = e (p.1, y) at h
    rw [show e p = x from e.apply_symm_apply x] at h
    rw [h]
    funext k
    obtain ⟨⟨j, l⟩, rfl⟩ := (finSigmaFinEquiv (n := d)).surjective k
    have hl := congrFun (congrFun
      (Zygmund.HalfOpen.Fibre.block_insertCoordinate (d := d) i p.1 y) j) l
    change e (p.1, y) (finSigmaFinEquiv ⟨j, l⟩) = _ at hl
    rw [hl]
    unfold Zygmund.DyadicFamilies.Slicing.insertBlock
    rw [Equiv.symm_apply_apply]
    simp only [fl, Zygmund.Dyadic.Geometry.flattenCoordinates_apply]
  have h := oneFactor_weight f s A hx.2.1 hx.1
    (fun Q hQ => (hx.2.2 Q hQ).trans hchar)
  simpa only [f, heq] using! h

/-- The rectangular characteristic bounds the one-factor characteristic on
almost every coordinate fibre. -/
public theorem rectangularWeightOnEachFibre : RectangularWeightOnEachFibre := by
  intro m d hm hd s A hs w hw i
  rcases hm.eq_or_lt with hmeq | hm
  · subst m
    obtain ⟨k, rfl⟩ : ∃ k, d = fun _ => k :=
      ⟨d 0, funext fun j => congrArg d (Subsingleton.elim j 0)⟩
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    refine ae_of_all _ fun x => ?_
    have he (y : Point (fun _ : Fin 1 => k)) : updateBlock x 0 (block y 0) = y := by
      change Zygmund.DyadicFamilies.LabelCounting.updateBlock x 0
        (Zygmund.DyadicFamilies.LabelCounting.block y 0) = y
      let e := Zygmund.DyadicFamilies.LabelCounting.oneFactorEquiv (fun _ : Fin 1 => k)
      obtain ⟨t, rfl⟩ := e.surjective y
      rw [Zygmund.DyadicFamilies.LabelCounting.block_oneFactorEquiv,
        ← Zygmund.DyadicFamilies.LabelCounting.oneFactorEquiv_apply x]
    change HasRectangularWeightBound s A (fun y : Point (fun _ : Fin 1 => k) =>
      w (updateBlock x 0 (block y 0)))
    simpa only [he] using! hw
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  let v := Zygmund.Weighted.positiveRepresentative w
  have hvw := Zygmund.Weighted.positiveRepresentative_ae_eq hw.1.2
  have hv := Zygmund.Weighted.isWeight_positiveRepresentative hw.1.2 hw.1.1
  have hchar := (Zygmund.Weighted.rectangularCharacteristic_congr_ae s hvw).le.trans
    ((Zygmund.Proofs.rectangularCharacteristic_eq_library s w).ge.trans hw.2)
  have hf := weightOnFibre_representative (by omega) hd s A hs v hv hchar i
  filter_upwards [hf, fibreDensity_ae_eq hvw.symm i] with x hx hEq
  let e := Zygmund.DyadicFamilies.LabelCounting.oneFactorEquiv (fun _ : Fin 1 => d i)
  have he := Zygmund.DyadicFamilies.LabelCounting.measurePreserving_oneFactorEquiv
    (d := fun _ : Fin 1 => d i)
  have heinv : (⇑e.symm) = (fun y => block y 0) := by
    funext y
    obtain ⟨t, rfl⟩ := e.surjective y
    exact (e.symm_apply_apply t).trans
      (Zygmund.DyadicFamilies.LabelCounting.block_oneFactorEquiv
        (d := fun _ : Fin 1 => d i) t).symm
  have hEq' := (MeasurePreserving.symm e he).quasiMeasurePreserving.ae hEq
  change (fun y => w (updateBlock x i (e.symm y))) =ᵐ[volume]
    (fun y => v (updateBlock x i (e.symm y))) at hEq'
  rw [heinv] at hEq'
  refine ⟨⟨hx.1.1.congr hEq'.symm, ?_⟩, ?_⟩
  · filter_upwards [hx.1.2, hEq'] with y h hy
    exact hy ▸ h
  · change ApBound s A (fun y : Point (fun _ : Fin 1 => d i) => w (updateBlock x i (block y 0)))
    unfold ApBound
    rw [Zygmund.Proofs.rectangularCharacteristic_eq_library,
      Zygmund.Weighted.rectangularCharacteristic_congr_ae s hEq',
      ← Zygmund.Proofs.rectangularCharacteristic_eq_library]
    exact hx.2

end Zygmund.Proofs.Supporting
