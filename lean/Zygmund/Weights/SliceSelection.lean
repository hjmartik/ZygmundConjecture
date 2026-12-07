module

public import Zygmund.Weights.Definitions

/-!
# The last coordinate block

Write `Point d = ℝ^{d₁+⋯+d_n} × ℝ^{d_{n+1}}`, splitting off the last coordinate block,
and `I = I' × I^{n+1}` for a rectangle, where `I' = initialProjection I`.
This module identifies the two descriptions of points:

* `appendLastPoint x t ∈ I` exactly when `x ∈ I'` and `t ∈ I^{n+1}`;
* the map `(x, t) ↦ appendLastPoint x t` is a measure-preserving measurable equivalence,
  so `|I| = |I'| |I^{n+1}|`;
* the slice of a shadow above `t` is the shadow of the slice family `G_t`;
* Fubini's theorem over the last block: `|S ∩ I| = ∫_{I^{n+1}} |S_t ∩ I'| dt`, where
  `S_t = {x : (x, t) ∈ S}`. In particular, if the slices `S_t` occupy a fraction `c` of
  `I'` for every `t ∈ I^{n+1}`, then `S` occupies the fraction `c` of `I`.
-/

open MeasureTheory
open scoped ENNReal

public section

namespace Zygmund.Weighted

open Zygmund.RectangleGeometry

variable {n : ℕ} {d : Fin (n + 1) → ℕ}

/-! ## Coordinates of `appendLastPoint` -/

/-- The scalar index of the block `i ≤ n` and position `j` is the same in `ℝ^{d₁+⋯+d_n}`
and in `ℝ^{d₁+⋯+d_{n+1}}`. -/
theorem cast_finSigmaFinEquiv_castSucc (i : Fin n) (j : Fin (d i.castSucc)) :
    Fin.cast (Fin.sum_univ_castSucc d) (finSigmaFinEquiv (n := d) ⟨i.castSucc, j⟩) =
      Fin.castAdd (d (Fin.last n))
        (finSigmaFinEquiv (n := fun i : Fin n => d i.castSucc) ⟨i, j⟩) := by
  apply Fin.ext
  simp only [Fin.val_cast, Fin.val_castAdd, finSigmaFinEquiv_apply]
  rfl

/-- The scalar indices of the last block follow those of the first `n` blocks. -/
theorem cast_finSigmaFinEquiv_last (j : Fin (d (Fin.last n))) :
    Fin.cast (Fin.sum_univ_castSucc d) (finSigmaFinEquiv (n := d) ⟨Fin.last n, j⟩) =
      Fin.natAdd (∑ i : Fin n, d i.castSucc) j := by
  apply Fin.ext
  simp only [Fin.val_cast, Fin.val_natAdd, finSigmaFinEquiv_apply]
  rfl

theorem appendLastPoint_apply_castSucc (x : Point (fun i : Fin n => d i.castSucc))
    (t : Fin (d (Fin.last n)) → ℝ) (i : Fin n) (j : Fin (d i.castSucc)) :
    appendLastPoint x t (finSigmaFinEquiv (n := d) ⟨i.castSucc, j⟩) =
      x (finSigmaFinEquiv (n := fun i : Fin n => d i.castSucc) ⟨i, j⟩) := by
  unfold appendLastPoint
  rw [cast_finSigmaFinEquiv_castSucc, Fin.addCases_left]

theorem appendLastPoint_apply_last (x : Point (fun i : Fin n => d i.castSucc))
    (t : Fin (d (Fin.last n)) → ℝ) (j : Fin (d (Fin.last n))) :
    appendLastPoint x t (finSigmaFinEquiv (n := d) ⟨Fin.last n, j⟩) = t j := by
  unfold appendLastPoint
  rw [cast_finSigmaFinEquiv_last, Fin.addCases_right]

/-- `(x, t) ∈ I' × I^{n+1}` exactly when `x ∈ I'` and `t ∈ I^{n+1}`. -/
theorem appendLastPoint_mem_rectangle_iff (R : Rectangle d)
    (x : Point (fun i : Fin n => d i.castSucc)) (t : Fin (d (Fin.last n)) → ℝ) :
    appendLastPoint x t ∈ rectangle R ↔
      x ∈ rectangle (initialProjection R) ∧
        t ∈ (R (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)) := by
  rw [mem_rectangle_iff, mem_rectangle_iff, Fin.forall_fin_succ']
  simp only [appendLastPoint_apply_castSucc, appendLastPoint_apply_last, initialProjection]

/-! ## The measurable equivalence -/

/-- The measurable equivalence `ℝ^{d₁+⋯+d_n} × ℝ^{d_{n+1}} ≃ ℝ^{d₁+⋯+d_{n+1}}`, obtained from the splitting of a sum of two index sets and the identification of the dimensions.
-/
noncomputable def appendLastEquiv :
    Point (fun i : Fin n => d i.castSucc) × (Fin (d (Fin.last n)) → ℝ) ≃ᵐ Point d :=
  (MeasurableEquiv.sumPiEquivProdPi
      (fun _ : Fin (∑ i : Fin n, d i.castSucc) ⊕ Fin (d (Fin.last n)) => ℝ)).symm.trans
    ((MeasurableEquiv.piCongrLeft (fun _ => ℝ) finSumFinEquiv).trans
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (finCongr (Fin.sum_univ_castSucc d).symm)))

theorem appendLastEquiv_apply
    (p : Point (fun i : Fin n => d i.castSucc) × (Fin (d (Fin.last n)) → ℝ)) :
    appendLastEquiv p = appendLastPoint p.1 p.2 := by
  funext k
  obtain ⟨k', rfl⟩ : ∃ k', finCongr (Fin.sum_univ_castSucc d).symm k' = k :=
    ⟨Fin.cast (Fin.sum_univ_castSucc d) k, by simp⟩
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k'
  simp only [appendLastEquiv, MeasurableEquiv.coe_trans, Function.comp_apply]
  rw [MeasurableEquiv.piCongrLeft_apply_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  rcases s with a | b
  · simp [appendLastPoint, MeasurableEquiv.sumPiEquivProdPi]
  · simp [appendLastPoint, MeasurableEquiv.sumPiEquivProdPi]

theorem measurePreserving_appendLastEquiv :
    MeasurePreserving (appendLastEquiv (d := d)) (volume.prod volume) volume := by
  unfold appendLastEquiv
  simp only [MeasurableEquiv.coe_trans]
  refine (volume_measurePreserving_piCongrLeft (fun _ => ℝ) _).comp
    ((volume_measurePreserving_piCongrLeft (fun _ => ℝ) _).comp ?_)
  exact measurePreserving_sumPiEquivProdPi_symm (fun _ => (volume : Measure ℝ))

theorem measurable_appendLastPoint :
    Measurable (fun p : Point (fun i : Fin n => d i.castSucc) × (Fin (d (Fin.last n)) → ℝ) =>
      appendLastPoint p.1 p.2) := by
  simpa only [← appendLastEquiv_apply] using (appendLastEquiv (d := d)).measurable

/-- The rectangle `I` is the product `I' × I^{n+1}` under `appendLastEquiv`. -/
theorem appendLastEquiv_preimage_rectangle (R : Rectangle d) :
    appendLastEquiv ⁻¹' rectangle R =
      rectangle (initialProjection R) ×ˢ
        (R (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)) := by
  ext p
  simp only [Set.mem_preimage, appendLastEquiv_apply, appendLastPoint_mem_rectangle_iff,
    Set.mem_prod]

/-- The intersection of two rectangles is `(I' ∩ J') × (I^{n+1} ∩ J^{n+1})`. -/
theorem appendLastEquiv_preimage_rectangle_inter (R S : Rectangle d) :
    appendLastEquiv ⁻¹' (rectangle R ∩ rectangle S) =
      (rectangle (initialProjection R) ∩ rectangle (initialProjection S)) ×ˢ
        ((R (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)) ∩ S (Fin.last n)) := by
  rw [Set.preimage_inter, appendLastEquiv_preimage_rectangle,
    appendLastEquiv_preimage_rectangle, Set.prod_inter_prod]

/-- Products of sets in the two factors have product measure. -/
theorem volume_appendLastEquiv_image_prod (A : Set (Point (fun i : Fin n => d i.castSucc)))
    (I : Set (Fin (d (Fin.last n)) → ℝ)) :
    volume (appendLastEquiv '' (A ×ˢ I)) = volume A * volume I := by
  rw [← measurePreserving_appendLastEquiv.measure_preimage_equiv,
    MeasurableEquiv.preimage_image, Measure.prod_prod]

/-- `|I| = |I'| |I^{n+1}|`. -/
theorem volume_rectangle_eq_mul (R : Rectangle d) :
    volume (rectangle R) = volume (rectangle (initialProjection R)) *
      volume (R (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)) := by
  rw [← measurePreserving_appendLastEquiv.measure_preimage_equiv,
    appendLastEquiv_preimage_rectangle, Measure.prod_prod]

/-! ## Slices -/

/-- Above a point `t ∈ I^{n+1}`, the slice of `I` is `I'`. -/
theorem setOf_appendLastPoint_mem_rectangle_of_mem {R : Rectangle d}
    {t : Fin (d (Fin.last n)) → ℝ} (ht : t ∈ (R (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ))) :
    {x | appendLastPoint x t ∈ rectangle R} = rectangle (initialProjection R) := by
  ext x
  simp only [Set.mem_ofPred_eq, appendLastPoint_mem_rectangle_iff, ht, and_true]

/-- Above a point `t ∉ I^{n+1}`, the slice of `I` is empty. -/
theorem setOf_appendLastPoint_mem_rectangle_of_notMem {R : Rectangle d}
    {t : Fin (d (Fin.last n)) → ℝ} (ht : t ∉ (R (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ))) :
    {x | appendLastPoint x t ∈ rectangle R} = ∅ := by
  ext x
  simp only [Set.mem_ofPred_eq, appendLastPoint_mem_rectangle_iff, ht, and_false,
    Set.mem_empty_iff_false]

/-- The slice of the shadow `sh(G)` above `t` is the shadow `sh(G_t)` of the slice family. -/
theorem setOf_appendLastPoint_mem_shadow (G : Set (Rectangle d))
    (t : Fin (d (Fin.last n)) → ℝ) :
    {x | appendLastPoint x t ∈ shadow G} = shadow (sliceFamily G t) := by
  ext x
  simp only [Set.mem_ofPred_eq, mem_shadow_iff, appendLastPoint_mem_rectangle_iff, sliceFamily,
    Set.mem_image, BoxIntegral.Box.mem_coe]
  constructor
  · rintro ⟨R, hR, hx, ht⟩
    exact ⟨initialProjection R, ⟨R, ⟨hR, ht⟩, rfl⟩, hx⟩
  · rintro ⟨_, ⟨R, ⟨hR, ht⟩, rfl⟩, hx⟩
    exact ⟨R, hR, hx, ht⟩

/-- **Fubini over the last block.** For measurable `S`,
`|S ∩ I| = ∫_{I^{n+1}} |S_t ∩ I'| dt` with `S_t = {x : (x, t) ∈ S}`. -/
theorem volume_inter_rectangle_eq_lintegral {S : Set (Point d)} (hS : MeasurableSet S)
    (R : Rectangle d) :
    volume (S ∩ rectangle R) =
      ∫⁻ t in (R (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)),
        volume ({x | appendLastPoint x t ∈ S} ∩ rectangle (initialProjection R)) := by
  have hmeas : MeasurableSet (appendLastEquiv ⁻¹' (S ∩ rectangle R)) :=
    appendLastEquiv.measurable (hS.inter (measurableSet_rectangle R))
  rw [← measurePreserving_appendLastEquiv.measure_preimage_equiv,
    Measure.prod_apply_symm hmeas,
    ← lintegral_indicator (measurableSet_box _)]
  congr 1
  funext t
  by_cases ht : t ∈ (R (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ))
  · rw [Set.indicator_of_mem ht]
    congr 1
    ext x
    simp only [Set.mem_preimage, Set.preimage_inter, appendLastEquiv_preimage_rectangle,
      Set.mem_inter_iff, Set.mem_prod, appendLastEquiv_apply, Set.mem_ofPred_eq]
    tauto
  · rw [Set.indicator_of_notMem ht]
    convert measure_empty (μ := (volume : Measure (Point (fun i : Fin n => d i.castSucc))))
    ext x
    simp only [Set.mem_preimage, Set.preimage_inter, appendLastEquiv_preimage_rectangle,
      Set.mem_inter_iff, Set.mem_prod, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun _ _ => ht

/-- If, for every `t ∈ I^{n+1}`, the slice `S_t` fills at least the fraction `c` of `I'`,
then `S` fills at least the fraction `c` of `I`. This averages the slice averages over
the last factor. -/
theorem mul_volume_rectangle_le_of_slices {S : Set (Point d)} (hS : MeasurableSet S)
    (R : Rectangle d) (c : ℝ≥0∞)
    (h : ∀ t ∈ (R (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)),
      c * volume (rectangle (initialProjection R)) ≤
        volume ({x | appendLastPoint x t ∈ S} ∩ rectangle (initialProjection R))) :
    c * volume (rectangle R) ≤ volume (S ∩ rectangle R) := by
  rw [volume_inter_rectangle_eq_lintegral hS, volume_rectangle_eq_mul, ← mul_assoc,
    ← setLIntegral_const]
  exact setLIntegral_mono' (measurableSet_box _) h

end Zygmund.Weighted
