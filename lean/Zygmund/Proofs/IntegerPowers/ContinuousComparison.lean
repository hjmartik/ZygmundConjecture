module

public import Zygmund.Proofs.IntegerPowers.ScalePower
import Zygmund.Proofs.ReverseCountProduct
import Zygmund.Continuous.WeightedTransfer
import Zygmund.Continuous.Slicing.SlicingUpper
import Zygmund.Endpoint.RoundedScales

/-! # From rounded scales to all translates

The lower comparison enlarges each half-open dyadic rectangle to an open
rectangle with prescribed sides. The upper comparison uses the transfer of dyadic maximal estimates.
-/

open BoxIntegral MeasureTheory
open scoped BigOperators ENNReal

namespace Zygmund.Statements.IntegerPowers
open _root_.Zygmund.Specification
noncomputable section

variable {m : ℕ} {d : Fin m → ℕ}

private theorem ceiling_sides {s : ℝ} (hs : 0 < s) :
    (2 : ℝ) ^ (⌈Real.logb 2 s⌉ - 1 : ℤ) < s ∧
    s ≤ 2 * (2 : ℝ) ^ (⌈Real.logb 2 s⌉ - 1 : ℤ) := by
  let k : ℤ := ⌈Real.logb 2 s⌉
  have h := (Zygmund.Endpoint.rounding_eq_iff hs (k + 2)).1 rfl
  have hpow : (2 : ℝ) ^ k = 2 * 2 ^ (k - 1) := by
    calc
      _ = (2 : ℝ) ^ ((k - 1) + 1) := by congr 1; omega
      _ = _ := by rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm]
  change (2 : ℝ) ^ (k - 1) < s ∧ s ≤ 2 * (2 : ℝ) ^ (k - 1)
  simpa only [show k + 2 - 3 = k - 1 by omega, add_sub_cancel_right, ← hpow] using h

private def centeredEnlargement (R : Rectangle d) (s : Fin m → ℝ) (hs : ∀ i, 0 < s i) :
    Rectangle d := fun i =>
  ⟨fun j => ((R i).upper j + (R i).lower j - s i) / 2,
   fun j => ((R i).upper j + (R i).lower j + s i) / 2,
   fun _ => by linarith [hs i]⟩

private theorem centeredEnlargement_hasSides (R : Rectangle d) (s : Fin m → ℝ)
    (hs : ∀ i, 0 < s i) : HasSides (centeredEnlargement R s hs) s := by
  intro i j
  dsimp [centeredEnlargement]
  ring

private theorem openVolume (R : Rectangle d) :
    volume (openRectangle R) = ∏ i, ∏ j, ENNReal.ofReal ((R i).upper j - (R i).lower j) :=
  (measure_congr (Zygmund.DyadicFamilies.Continuous.openRectangle_ae_eq R)).trans
    (Zygmund.DyadicFamilies.Continuous.volume_rectangle_eq R)

private theorem halfOpenVolume (R : Rectangle d) :
    volume (rectangleIco R) = ∏ i, ∏ j, ENNReal.ofReal ((R i).upper j - (R i).lower j) :=
  (measure_congr (Zygmund.Endpoint.rectangleIco_ae_eq_rectangle
    Measure.AbsolutelyContinuous.rfl R)).trans (Zygmund.DyadicFamilies.Continuous.volume_rectangle_eq R)

/-- Use a shape whose rounded log is one scale above the given dyadic cube.
Its translate about the same centre contains the entire half-open rectangle.
The factor two in each scalar coordinate bounds the increase in volume. -/
public theorem halfOpenRectangle_cover_of_ceil (D : ∀ i, HalfOpenGrid (d i))
    {S : Set (Fin m → ℝ)} (hS : ∀ s ∈ S, ∀ i, 0 < s i)
    {R : Rectangle d} (hR : R ∈ dyadicScaleRectangles D
      ((fun (s : Fin m → ℝ) i => (⌈Real.logb 2 (s i)⌉ : ℤ) - 1) '' S)) :
    ∃ Q ∈ scaleRectangles S, rectangleIco R ⊆ openRectangle Q ∧
      volume (openRectangle Q) ≤ (2 : ℝ≥0∞) ^ (∑ i, d i) * volume (rectangleIco R) := by
  classical
  obtain ⟨_, ⟨s, hs, rfl⟩, hr⟩ := hR
  let Q := centeredEnlargement R s (hS s hs)
  have hlen := centeredEnlargement_hasSides R s (hS s hs)
  have ratios (i) (j : Fin (d i)) :
      (R i).upper j - (R i).lower j < s i ∧ s i ≤ 2 * ((R i).upper j - (R i).lower j) := by
    rw [(D i).side_length _ _ (hr i) j]
    exact ceiling_sides (hS s hs i)
  refine ⟨Q, ⟨s, hs, hlen⟩, ?_, ?_⟩
  · intro x hx i j
    obtain ⟨h₁, h₂⟩ := hx i j
    have h := (ratios i j).1
    dsimp only [Q, centeredEnlargement]
    constructor <;> linarith
  · rw [openVolume, halfOpenVolume]
    calc
      _ ≤ ∏ i, ∏ j, (2 : ℝ≥0∞) * ENNReal.ofReal ((R i).upper j - (R i).lower j) := by
        apply Finset.prod_le_prod fun i _ => Finset.prod_le_prod fun j _ => ?_
        rw [show (Q i).upper j - (Q i).lower j = s i from hlen i j]
        simpa using ENNReal.ofReal_le_ofReal (ratios i j).2
      _ = _ := by
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [Finset.prod_pow_eq_pow_sum]

/-- The maximal function over the grids of one smaller scale is dominated
pointwise by the continuous maximal function. -/
public theorem dyadicMaximal_le_continuous (D : ∀ i, HalfOpenGrid (d i))
    {S : Set (Fin m → ℝ)} (hS : ∀ s ∈ S, ∀ i, 0 < s i) (f : Point d → ℝ) (x : Point d) :
    setAverageMaximal volume rectangleIco (dyadicScaleRectangles D
      ((fun (s : Fin m → ℝ) i => (⌈Real.logb 2 (s i)⌉ : ℤ) - 1) '' S)) f x ≤
    (2 : ℝ≥0∞) ^ (∑ i, d i) * setAverageMaximal volume openRectangle (scaleRectangles S) f x := by
  refine iSup₂_le fun R hR => iSup_le fun hx => ?_
  obtain ⟨Q, hQ, hsub, hvol⟩ := halfOpenRectangle_cover_of_ceil D hS hR
  have hav := Zygmund.DyadicFamilies.Continuous.setAverage_le_mul_setAverage_of_ne_top
    volume hsub (by finiteness) hvol (fun y => ENNReal.ofReal |f y|)
  change setAverage volume (rectangleIco R) _ ≤ _ at hav
  refine hav.trans (mul_le_mul_right ?_ _)
  exact le_iSup₂_of_le Q hQ (le_iSup_of_le (hsub hx) le_rfl)

end

end Zygmund.Statements.IntegerPowers
