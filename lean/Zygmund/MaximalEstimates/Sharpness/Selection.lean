module

public import Zygmund.MaximalEstimates.Sharpness.ReySimplex
public import Zygmund.Counting.FiniteFamilies.Selection
public import Zygmund.FixedFamily.Implications.LowerWitnesses

/-!
# The half-sparse family selected from Rey's simplex example

Apply Rey's variational selection to the simplex family `E_N` at overlap threshold
`1/2`. Each selected rectangle loses at most half its measure to the other selected
rectangles. The part outside their shadow is its sparse witness. The full-grid
`L²` maximal estimate gives `|sh(E_N)| ≤ K |sh(F_N)|` with `K` independent of `N`.

Since the members of `E_N` have volume one and `E_N` is `1/4`-sparse,
`#F_N ≥ |sh(F_N)| ≥ K^{-1} |sh(E_N)| ≥ (4K)^{-1} (2N + 1)`: the selected family keeps a fixed
proportion of the `2N + 1` members.
-/

open MeasureTheory BoxIntegral
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.HalfOpen.Witnesses

open Zygmund.RectangleGeometry Zygmund.DyadicFamilies.FixedFamily Zygmund.Weighted

noncomputable section

/-- **The two-parameter half-sparse antichain witness.** For positive block dimensions there
are constants `c > 0` and `K` such that for every `N` some `F ⊆ E_N`
* is `1/2`-sparse;
* is incomparable, and every member contains the common rectangle of `E_N`
  (whose volume is `2^{-2 d₀ d₁ N}` by `ReySimplexWitness`);
* has shadow comparable to that of `E_N`: `|sh(E_N)| ≤ K |sh(F)|`;
* has at least `c (2N + 1)` members;
* has shadow of measure at most its number of members. -/
def ReyHalfSparseWitness : Prop :=
  ∀ d : Fin 2 → ℕ, (∀ i, 0 < d i) → ∃ c K : ℝ, 0 < c ∧ ∀ N : ℕ,
    ∃ F ⊆ reySimplexFamily d N,
      SetSparse volume rectangleIco (1 / 2) (F : Set (Rectangle d)) ∧
      Incomparable (F : Set (Rectangle d)) ∧
      (∀ R ∈ F, rectangleIco (reyCommonRectangle d N) ⊆ rectangleIco R) ∧
      volume (setShadow rectangleIco (reySimplexFamily d N : Set (Rectangle d))) ≤
        ENNReal.ofReal K * volume (setShadow rectangleIco (F : Set (Rectangle d))) ∧
      c * (2 * N + 1) ≤ F.card ∧
      volume (setShadow rectangleIco (F : Set (Rectangle d))) ≤ F.card

/-! ## Shadows of finite families -/

section Shadows

variable {m : ℕ} {d : Fin m → ℕ}

/-- The shadow of a finite family is the finite union of its members. -/
theorem setShadow_finset (S : Rectangle d → Set (Point d)) (s : Finset (Rectangle d)) :
    setShadow S (s : Set (Rectangle d)) = ⋃ R ∈ s, S R := by
  ext x
  simp [setShadow]

/-- A finite family of rectangles of volume one has shadow of measure at most its number of
members. -/
theorem volume_setShadow_le_card {s : Finset (Rectangle d)}
    (h : ∀ R ∈ s, volume (rectangleIco R) = 1) :
    volume (setShadow rectangleIco (s : Set (Rectangle d))) ≤ s.card := by
  rw [setShadow_finset]
  calc volume (⋃ R ∈ s, rectangleIco R) ≤ ∑ R ∈ s, volume (rectangleIco R) :=
        measure_biUnion_finset_le s _
    _ = s.card := by
        rw [Finset.sum_congr rfl h]
        simp

/-- If the members of an `η`-sparse finite family satisfy `c ≤ η |R|`, its shadow has measure
at least `c` times the number of members: the shadow contains the disjoint sparse sets. -/
theorem card_mul_le_volume_setShadow {s : Finset (Rectangle d)} {eta : ℝ} {c : ℝ≥0∞}
    (hs : SetSparse volume rectangleIco eta (s : Set (Rectangle d)))
    (hc : ∀ R ∈ s, c ≤ ENNReal.ofReal eta * volume (rectangleIco R)) :
    s.card * c ≤ volume (setShadow rectangleIco (s : Set (Rectangle d))) := by
  obtain ⟨W, hW, hdisj⟩ := hs
  calc (s.card : ℝ≥0∞) * c = ∑ _R ∈ s, c := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ R ∈ s, volume (W R) := Finset.sum_le_sum fun R hR => (hc R hR).trans (hW R hR).2.2
    _ = volume (⋃ R ∈ s, W R) :=
        (measure_biUnion_finset₀ (fun R hR S hS hRS => (hdisj hR hS hRS).aedisjoint)
          fun R hR => (hW R hR).1).symm
    _ ≤ volume (setShadow rectangleIco (s : Set (Rectangle d))) := by
        rw [setShadow_finset]
        exact measure_mono (Set.iUnion₂_mono fun R hR => (hW R hR).2.1)

end Shadows

/-! ## The selection -/

/-- The rectangles of `E_N` belong to the standard half-open dyadic grids. The cubes of the
standard half-open grid are those of the shifted grid with zero shift. -/
theorem reySimplexFamily_subset_halfOpenGridRectangles (d : Fin 2 → ℕ) (N : ℕ) :
    (reySimplexFamily d N : Set (Rectangle d)) ⊆
      halfOpenGridRectangles fun i => _root_.Zygmund.DyadicFamilies.EstimateImplications.standardHalfOpenGrid (d i) := by
  intro R hR i
  obtain ⟨a, -, rfl⟩ := mem_reySimplexFamily.1 (Finset.mem_coe.1 hR)
  exact ⟨reyScale d a i, reyCube_mem_shiftedCubes (d i) _⟩

private theorem halfSparse_of_smallOverlap {m : ℕ} {d : Fin m → ℕ}
    {F : Finset (Rectangle d)} (h : LabelCounting.SmallOverlap (1 / 2) (F : Set (Rectangle d))) :
    Sparse (1 / 2) (F : Set (Rectangle d)) := by
  classical
  refine ⟨fun R => rectangle R \ shadow ((F : Set (Rectangle d)) \ {R}),
    fun R hR => ?_, fun R hR J hJ hRJ => ?_⟩
  · have hs : MeasurableSet (shadow ((F : Set (Rectangle d)) \ {R})) :=
      measurableSet_shadow (F.countable_toSet.mono Set.sdiff_subset)
    refine ⟨((measurableSet_rectangle R).diff hs).nullMeasurableSet, Set.sdiff_subset, ?_⟩
    have he : ((F : Set (Rectangle d)) \ {R}) = (F.erase R : Set (Rectangle d)) :=
      (Finset.coe_erase R F).symm
    change ENNReal.ofReal (1 / 2) * volume (rectangle R) ≤
      volume (rectangle R \ shadow ((F : Set (Rectangle d)) \ {R}))
    rw [he]
    have hp := h R hR
    rw [he] at hp
    have hd : volume (rectangle R \ shadow (F.erase R : Set (Rectangle d))) ≠ ⊤ :=
      measure_ne_top_of_subset Set.sdiff_subset (volume_rectangle_ne_top R)
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (volume_rectangle_ne_top R)) hp
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : 0 ≤ (1 / 2 : ℝ))] at hreal
    have hsplit := LabelCounting.Selection.toReal_inter_add_diff R (F.erase R)
    rw [← ENNReal.ofReal_toReal (volume_rectangle_ne_top R), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_toReal hd]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · refine Set.disjoint_left.2 fun x hxR hxJ => hxR.2 ?_
    exact mem_shadow_iff.2 ⟨J, ⟨hJ, by simpa using hRJ.symm⟩, hxJ.1⟩

/-- The half-sparse antichain selected from Rey's two-parameter simplex family. -/
theorem reyHalfSparseWitness : ReyHalfSparseWitness := by
  intro d hd
  obtain ⟨K, hK⟩ := LabelCounting.labelSelection hd 2 one_lt_two 1 (1 / 2)
    (by norm_num) (by norm_num)
  refine ⟨1 / (4 * max K 1), max K 1, by positivity, fun N => ?_⟩
  obtain ⟨-, hinc, hsp, hcard, hvol, hcommon, -⟩ := reySimplexWitness d hd N
  have hunit : Weighted.rectangularCharacteristic 2 (fun _ : Point d => (1 : ℝ)) ≤
      ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_one]
    exact Weighted.rectangularCharacteristic_one_le 2
  obtain ⟨F, hFE, hoverlap, hshadow⟩ := hK _ Weighted.isWeight_one hunit
    (fun i => (_root_.Zygmund.DyadicFamilies.EstimateImplications.standardHalfOpenGrid (d i)).toCubeGrid) (reySimplexFamily d N)
    (reySimplexFamily_subset_halfOpenGridRectangles d N)
  rw [Weighted.weightedMeasure_one] at hshadow
  have hsparse := _root_.Zygmund.DyadicFamilies.EstimateImplications.setSparse_rectangleIco_of_sparse (halfSparse_of_smallOverlap hoverlap)
  have hhalo : volume (setShadow rectangleIco (reySimplexFamily d N : Set (Rectangle d))) ≤
      ENNReal.ofReal (max K 1) * volume (setShadow rectangleIco (F : Set (Rectangle d))) := by
    rw [measure_congr (_root_.Zygmund.DyadicFamilies.EstimateImplications.setShadow_rectangleIco_ae_eq (reySimplexFamily d N).countable_toSet),
      measure_congr (_root_.Zygmund.DyadicFamilies.EstimateImplications.setShadow_rectangleIco_ae_eq F.countable_toSet)]
    refine hshadow.trans ?_
    gcongr
    exact le_max_left _ _
  -- The members of `F` have volume one.
  have hFvol : ∀ R ∈ F, volume (rectangleIco R) = 1 := fun R hR => hvol R (hFE hR)
  -- `(2N + 1)/4 ≤ |sh(E_N)|` from the disjoint sparse sets of `E_N`.
  have hlow := card_mul_le_volume_setShadow (c := ENNReal.ofReal (1 / 4)) hsp
    fun R hR => by rw [hvol R hR, mul_one]
  rw [hcard] at hlow
  have hchain : ((2 * N + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / 4) ≤
      ENNReal.ofReal (max K 1) * (F.card : ℝ≥0∞) :=
    hlow.trans (hhalo.trans (by gcongr; exact volume_setShadow_le_card hFvol))
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast F.card,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hchain
  refine ⟨F, hFE, hsparse,
    fun R hR S hS h => hinc R (hFE hR) S (hFE hS) h,
    fun R hR => hcommon R (hFE hR), hhalo, ?_, volume_setShadow_le_card hFvol⟩
  push_cast at hchain
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  linarith

end

end Zygmund.DyadicFamilies.HalfOpen.Witnesses
