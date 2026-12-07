module

public import Zygmund.Measures.Reflection
public import Zygmund.FixedFamily.Definitions
import Zygmund.Weights.OrderedSelection
import Zygmund.DependentSides.IndependentFactors.Dilations

open MeasureTheory Set
open scoped ENNReal

namespace Zygmund.HalfOpen.Projection

open _root_.Zygmund.RectangleGeometry Weighted
open _root_.Zygmund.DyadicFamilies.HalfOpen.Measures _root_.Zygmund.DyadicFamilies.FixedFamily
open Endpoint.Specification (setAverageMaximal)

private theorem reflectRect_involutive {m : ℕ} {d : Fin m → ℕ} :
    Function.Involutive (reflectRect (d := d)) :=
  fun R => funext fun i => box_eq_of_lower_upper (neg_neg (R i).lower) (neg_neg (R i).upper)

private theorem reflect_fullGrid {m : ℕ} {d : Fin m → ℕ}
    (D : ∀ i, CubeGrid (d i)) (hD : ∀ i, IcoGrid (D i)) :
    reflectRect '' gridRectangles D = gridRectangles (fun i => reflectGrid (D i) (hD i)) := by
  refine Subset.antisymm (reflectRect_image_subset_gridRectangles hD Subset.rfl) ?_
  intro R hR
  have hchoose : ∀ i, ∃ S ∈ (⋃ k, (D i).cubes k), reflectBox S = R i := by
    intro i
    obtain ⟨k, S, hS, he⟩ := hR i
    exact ⟨S, mem_iUnion.2 ⟨k, hS⟩, he⟩
  choose S hS hreflect using hchoose
  exact ⟨S, fun i => mem_iUnion.1 (hS i), funext hreflect⟩

private theorem shadow_reflectRect_neg {m : ℕ} {d : Fin m → ℕ}
    (G : Set (Rectangle d)) (x : Point d) :
    -x ∈ shadow (reflectRect '' G) ↔ x ∈ setShadow rectangleIco G := by
  simp only [shadow, setShadow, mem_iUnion]
  constructor
  · rintro ⟨⟨_, R, hR, rfl⟩, hx⟩
    exact ⟨⟨R, hR⟩, by simpa only [mem_rectangle_reflectRect_iff, neg_neg] using hx⟩
  · rintro ⟨⟨R, hR⟩, hx⟩
    exact ⟨⟨reflectRect R, R, hR, rfl⟩, by
      simpa only [mem_rectangle_reflectRect_iff, neg_neg] using hx⟩

private theorem slice_reflectRect {n : ℕ} {d : Fin (n + 1) → ℕ}
    (G : Set (Rectangle d)) (t : Fin (d (Fin.last n)) → ℝ) :
    reflectRect '' sliceFamilyIco G t = sliceFamily (reflectRect '' G) (-t) := by
  ext R
  simp only [sliceFamilyIco, sliceFamily, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨R', ⟨S, ⟨hS, ht⟩, rfl⟩, rfl⟩
    exact ⟨reflectRect S, ⟨⟨S, hS, rfl⟩, by
      simpa only [reflectRect, BoxIntegral.Box.mem_coe, mem_reflectBox_iff, neg_neg] using ht⟩, rfl⟩
  · rintro ⟨_, ⟨⟨S, hS, rfl⟩, ht⟩, rfl⟩
    exact ⟨initialProjection S, ⟨S, ⟨hS, by
      simpa only [reflectRect, BoxIntegral.Box.mem_coe, mem_reflectBox_iff, neg_neg] using ht⟩, rfl⟩, rfl⟩

private theorem sparseIco_of_reflect {m : ℕ} {d : Fin m → ℕ}
    {G : Set (Rectangle d)} {η : ℝ} (h : Sparse η (reflectRect '' G)) :
    SetSparse volume rectangleIco η G := by
  obtain ⟨E, hE, hdisj⟩ := h
  have hpres : MeasurePreserving (Neg.neg : Point d → Point d) volume volume :=
    Measure.measurePreserving_neg volume
  let e : Point d ≃ᵐ Point d := MeasurableEquiv.neg (Point d)
  have hvol (A : Set (Point d)) : volume (Neg.neg ⁻¹' A) = volume A := by
    change volume (e ⁻¹' A) = volume A
    rw [← e.measurableEmbedding.map_apply volume A]
    exact congrArg (fun μ : Measure (Point d) => μ A) hpres.map_eq
  refine ⟨fun R => Neg.neg ⁻¹' E (reflectRect R), fun R hR => ?_, ?_⟩
  · have hR' : reflectRect R ∈ reflectRect '' G := ⟨R, hR, rfl⟩
    obtain ⟨hEm, hER, hEvol⟩ := hE _ hR'
    refine ⟨hEm.preimage hpres.quasiMeasurePreserving, ?_, ?_⟩
    · rw [rectangleIco_eq_preimage_neg]
      exact preimage_mono hER
    · rw [rectangleIco_eq_preimage_neg, hvol, hvol]
      exact hEvol
  · intro R hR S hS hRS
    have hne : reflectRect R ≠ reflectRect S := fun he =>
      hRS (reflectRect_involutive.injective he)
    exact (hdisj ⟨R, hR, rfl⟩ ⟨S, hS, rfl⟩ hne).preimage _

private theorem incomparableIco_of_reflect {m : ℕ} {d : Fin m → ℕ}
    {G : Set (Rectangle d)} (h : Incomparable (reflectRect '' G)) :
    IncomparableIco G := by
  intro R hR S hS hRS
  apply reflectRect_involutive.injective
  refine h _ ⟨R, hR, rfl⟩ _ ⟨S, hS, rfl⟩ ?_
  intro x hx
  rw [mem_rectangle_reflectRect_iff] at hx ⊢
  exact hRS hx

private theorem shadow_halo_of_reflect {m : ℕ} {d : Fin m → ℕ}
    {E F G : Set (Rectangle d)}
    (h : shadow (reflectRect '' F) ⊆ {x | (1 / 2 : ℝ≥0∞) ≤
      maximal (reflectRect '' E) ((shadow (reflectRect '' G)).indicator fun _ => (1 : ℝ)) x}) :
    setShadow rectangleIco F ⊆ {x | (1 / 2 : ℝ≥0∞) ≤
      maximalIco E ((setShadow rectangleIco G).indicator fun _ => (1 : ℝ)) x} := by
  intro x hx
  let e : Point d ≃ᵐ Point d := MeasurableEquiv.neg (Point d)
  have hpres : MeasurePreserving e volume volume := Measure.measurePreserving_neg volume
  have hset (R : Rectangle d) : e ⁻¹' rectangle (reflectRect R) = rectangleIco R :=
    (rectangleIco_eq_preimage_neg R).symm
  let f := (setShadow rectangleIco G).indicator (fun _ => (1 : ℝ))
  have hf : f ∘ e.symm = (shadow (reflectRect '' G)).indicator (fun _ => (1 : ℝ)) := by
    funext y
    have hy := shadow_reflectRect_neg G (-y)
    simp only [neg_neg] at hy
    change (setShadow rectangleIco G).indicator (fun _ => (1 : ℝ)) (-y) =
      (shadow (reflectRect '' G)).indicator (fun _ => (1 : ℝ)) y
    by_cases hw : y ∈ shadow (reflectRect '' G)
    · rw [indicator_of_mem (hy.mp hw), indicator_of_mem hw]
    · rw [indicator_of_notMem (fun hx' => hw (hy.mpr hx')), indicator_of_notMem hw]
  have hmax := _root_.Zygmund.DyadicFamilies.HalfOpen.Uncoupled.setAverageMaximal_map_equiv
    volume e rectangleIco rectangle reflectRect hset E f x
  rw [hpres.map_eq, hf] at hmax
  exact (h ((shadow_reflectRect_neg F x).2 hx)).trans_eq hmax

/-- The ordered Córdoba–Fefferman selection on half-open grids. The same
subfamily gives the full shadow halo and the sparse shadow halo on every
complementary slice. -/
public theorem cordobaFeffermanSelectionIco {n : ℕ} (hn : 1 ≤ n)
    (d : Fin (n + 1) → ℕ) (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i)) (hD : ∀ i, IcoGrid (D i))
    (F : Set (Rectangle d)) (hFD : F ⊆ gridRectangles D) (hF : F.Finite) :
    ∃ G ⊆ F, IncomparableIco G ∧ SetSparse volume rectangleIco (1 / 2) G ∧
      (∀ t, SetSparse volume rectangleIco (1 / 2) (sliceFamilyIco G t)) ∧
      (∀ t, setShadow rectangleIco (sliceFamilyIco F t) ⊆
        {x | (1 / 2 : ℝ≥0∞) ≤ maximalIco (gridRectangles fun i : Fin n => D i.castSucc)
          ((setShadow rectangleIco (sliceFamilyIco G t)).indicator fun _ => (1 : ℝ)) x}) ∧
      setShadow rectangleIco F ⊆
        {x | (1 / 2 : ℝ≥0∞) ≤ maximalIco (gridRectangles D)
          ((setShadow rectangleIco G).indicator fun _ => (1 : ℝ)) x} := by
  let D' := fun i => reflectGrid (D i) (hD i)
  let F' := reflectRect '' F
  obtain ⟨H, hHF, hinc, hsp, hslice, hsliceHalo, hhalo⟩ :=
    cordobaFeffermanSelection hn d hd D' F' (reflectRect_image_subset_gridRectangles hD hFD)
      (hF.image reflectRect)
  let G := reflectRect '' H
  have hG : G ⊆ F := by
    rintro _ ⟨R, hR, rfl⟩
    obtain ⟨Q, hQ, rfl⟩ := hHF hR
    simpa only [reflectRect_involutive Q] using hQ
  have hG' : reflectRect '' G = H := by
    change reflectRect '' (reflectRect '' H) = H
    rw [image_image]
    have hi : (fun R : Rectangle d => reflectRect (reflectRect R)) = id :=
      funext reflectRect_involutive
    rw [hi, image_id]
  refine ⟨G, hG, incomparableIco_of_reflect (hG' ▸ hinc),
    sparseIco_of_reflect (hG' ▸ hsp), ?_, ?_, ?_⟩
  · intro t
    apply sparseIco_of_reflect
    rw [slice_reflectRect, hG']
    exact hslice (-t)
  · intro t
    apply shadow_halo_of_reflect
    rw [slice_reflectRect, slice_reflectRect, hG',
      reflect_fullGrid _ (fun i : Fin n => hD i.castSucc)]
    exact hsliceHalo (-t)
  · apply shadow_halo_of_reflect
    rw [hG', reflect_fullGrid D hD]
    exact hhalo

end Zygmund.HalfOpen.Projection
