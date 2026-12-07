module

import Zygmund.Proofs.GridConversions
public import Zygmund.Proofs.IntegerPowers.DyadicComparison
public import Zygmund.Proofs.IntegerPowers.OneParameterLabels
public import Zygmund.Proofs.IntegerPowers.OneParameterUnit
import Zygmund.Continuous.Slicing.WeightNorm
import Zygmund.FixedFamily.Implications.FullGridStrong

/-! # Reduction of one dyadic parameter to two

Adjoin the partition into unit cubes in one further coordinate. Averaging on
that partition has norm one, so the product family has the original norm.
-/

open BoxIntegral MeasureTheory
open scoped Classical ENNReal

namespace Zygmund.Statements.IntegerPowers
open _root_.Zygmund.Specification
open Zygmund.DyadicFamilies.HalfOpen.Factors.TensorUpper
  (productFamily prodLastMeasure maximalOpNorm_productFamily)
open Zygmund.DyadicFamilies.HalfOpen.Continuous.WeightNorm
  (eLpNorm_le_maximalOpNorm_mul maximalOpNorm_rectangleIco_eq_rectangle
    maximalOpNorm_le_of_strongBound strongBound_of_maximalOpNorm_le
    ofReal_le_maximalOpNorm_iff_normLowerBound)

local notation "tensorNorm" => Zygmund.DyadicFamilies.HalfOpen.Factors.TensorUpper.maximalOpNorm
local notation "boxRectangle" => Zygmund.RectangleGeometry.rectangle

private theorem norm_eq_tensorNorm {m : ℕ} {d : Fin m → ℕ} (G : Set (Rectangle d))
    {p : ℝ} (hp : 0 < p) :
    maximalOpNorm volume boxRectangle G p = tensorNorm volume G p := by
  apply le_antisymm
  · refine sInf_le fun f hf => ?_
    let a := eLpNorm f (ENNReal.ofReal p) (volume : Measure (Point d))
    have hfin : a ≠ ⊤ := hf.eLpNorm_ne_top
    change eLpNorm (setAverageMaximal volume boxRectangle G f)
      (ENNReal.ofReal p) volume ≤ tensorNorm volume G p * a
    by_cases h0 : a = 0
    · have hle := eLpNorm_le_maximalOpNorm_mul (S := boxRectangle) (G := G) hp hf
      change eLpNorm (setAverageMaximal volume boxRectangle G f) (ENNReal.ofReal p) volume ≤
        Zygmund.DyadicFamilies.HalfOpen.Continuous.WeightNorm.maximalOpNorm volume boxRectangle G p * a at hle
      simpa only [h0, mul_zero] using hle
    · have hle : eLpNorm (setAverageMaximal volume boxRectangle G f)
          (ENNReal.ofReal p) volume / a ≤ tensorNorm volume G p :=
        le_iSup₂_of_le f hf.aestronglyMeasurable.aemeasurable le_rfl
      simpa only [ENNReal.div_mul_cancel h0 hfin] using mul_le_mul' hle (le_rfl : a ≤ a)
  · refine iSup₂_le fun f hf => ?_
    let a := eLpNorm f (ENNReal.ofReal p) (volume : Measure (Point d))
    change eLpNorm (setAverageMaximal volume boxRectangle G f)
      (ENNReal.ofReal p) volume / a ≤ _
    by_cases hfin : a = ⊤
    · rw [hfin, ENNReal.div_top]
      exact zero_le
    · have hmem : MemLp f (ENNReal.ofReal p) volume := lt_top_iff_ne_top.mpr hfin
      have hle := eLpNorm_le_maximalOpNorm_mul (S := boxRectangle) (G := G) hp hmem
      change eLpNorm (setAverageMaximal volume boxRectangle G f) (ENNReal.ofReal p) volume ≤
        maximalOpNorm volume boxRectangle G p * a at hle
      by_cases h0 : a = 0
      · rw [h0, mul_zero, nonpos_iff_eq_zero] at hle
        rw [hle, ENNReal.zero_div]
        exact zero_le
      · simpa only [mul_div_assoc, ENNReal.div_self h0 hfin, mul_one] using
          ENNReal.div_le_div_right hle a

private theorem appendUnitFamily {n : ℕ} {d : Fin (n + 1) → ℕ}
    (D : ∀ i, HalfOpenGrid (d i)) (Γ : Set (Fin n → ℤ)) :
    dyadicScaleRectangles D ((fun g : Fin n → ℤ => Fin.snoc g 0) '' Γ) =
      productFamily
        (dyadicScaleRectangles (fun i : Fin n => D i.castSucc) Γ) ((D (Fin.last n)).cubes 0) := by
  ext R
  constructor
  · rintro ⟨_, ⟨g, hg, rfl⟩, hR⟩
    refine ⟨⟨g, hg, fun i => ?_⟩, ?_⟩
    · simpa only [Fin.snoc_castSucc, Zygmund.RectangleGeometry.initialProjection] using hR i.castSucc
    · simpa only [Fin.snoc_last] using hR (Fin.last n)
  · rintro ⟨⟨g, hg, hR⟩, hlast⟩
    refine ⟨Fin.snoc g 0, ⟨g, hg, rfl⟩, ?_⟩
    intro i
    induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using hlast
    | cast i => simpa only [Fin.snoc_castSucc, Zygmund.RectangleGeometry.initialProjection] using hR i

private theorem scaleFamily_countable {m : ℕ} {d : Fin m → ℕ}
    (D : ∀ i, HalfOpenGrid (d i)) (Γ : Set (Fin m → ℤ)) :
    (dyadicScaleRectangles D Γ).Countable := by
  let G (i : Fin m) : Zygmund.DyadicFamilies.HalfOpenGrid (d i) := (D i).toProofGrid
  apply (Zygmund.DyadicFamilies.EstimateImplications.halfOpenGridRectangles_countable G).mono
  intro R hR i
  obtain ⟨k, _, hk⟩ := hR
  exact ⟨k i, hk i⟩

/-- The operator norm of the full dyadic product with one fixed unit scale
equals the original norm. -/
public theorem maximalOpNorm_append_unit {n : ℕ} {d : Fin (n + 1) → ℕ}
    (D : ∀ i, HalfOpenGrid (d i)) (Γ : Set (Fin n → ℤ)) {p : ℝ} (hp : 1 < p) :
    maximalOpNorm volume rectangleIco
        (dyadicScaleRectangles D ((fun g : Fin n → ℤ => Fin.snoc g 0) '' Γ)) p =
      maximalOpNorm volume rectangleIco
        (dyadicScaleRectangles (fun i : Fin n => D i.castSucc) Γ) p := by
  let E := dyadicScaleRectangles (fun i : Fin n => D i.castSucc) Γ
  let F := dyadicScaleRectangles D ((fun g : Fin n → ℤ => Fin.snoc g 0) '' Γ)
  have hE : E.Countable := scaleFamily_countable _ _
  have hF : F.Countable := scaleFamily_countable _ _
  let last := D (Fin.last n)
  let lastGrid := last.toProofGrid.toCubeGrid
  have hlast : (lastGrid.cubes 0).Countable := Zygmund.Endpoint.cubes_countable lastGrid 0
  have hvolume : prodLastMeasure (d := d) volume = volume := by
    exact (Zygmund.Endpoint.measurePreserving_appendLastPoint (d := d)).map_eq
  change maximalOpNorm volume rectangleIco F p = maximalOpNorm volume rectangleIco E p
  have hFboundary : maximalOpNorm volume rectangleIco F p = maximalOpNorm volume boxRectangle F p :=
    maximalOpNorm_rectangleIco_eq_rectangle Measure.AbsolutelyContinuous.rfl hF p
  have hEboundary : maximalOpNorm volume rectangleIco E p = maximalOpNorm volume boxRectangle E p :=
    maximalOpNorm_rectangleIco_eq_rectangle Measure.AbsolutelyContinuous.rfl hE p
  rw [hFboundary, hEboundary, norm_eq_tensorNorm F (zero_lt_one.trans hp),
    norm_eq_tensorNorm E (zero_lt_one.trans hp)]
  have hF' : F = productFamily E (lastGrid.cubes 0) := appendUnitFamily D Γ
  rw [hF', ← hvolume, maximalOpNorm_productFamily volume hE hlast hp,
    cubeFamilyOpNorm_unitGrid lastGrid hp, mul_one]

/-- The one-parameter dyadic comparison follows from the two-parameter
comparison by adjoining a unit interval in the second factor. -/
public theorem dyadicStrongAt_one
    (two : ∀ (d : Fin 2 → ℕ), (∀ i, 0 < d i) → ∀ Γ : Set (Fin 2 → ℤ),
      Γ.Nonempty → DyadicStrongAt d Γ)
    (d : Fin 1 → ℕ) (hd : ∀ i, 0 < d i) (Γ : Set (Fin 1 → ℤ)) (hΓ : Γ.Nonempty) :
    DyadicStrongAt d Γ := by
  let dims : Fin 2 → ℕ := Fin.snoc (α := fun _ => ℕ) d 1
  have hfirst : (fun i : Fin 1 => dims i.castSucc) = d := by
    funext i
    simp only [dims, Fin.snoc_castSucc]
  have hdims (i : Fin 2) : 0 < dims i := by
    induction i using Fin.lastCases with
    | last => simp only [dims, Fin.snoc_last, zero_lt_one]
    | cast i => simpa only [dims, Fin.snoc_castSucc] using hd i
  let scales := (fun g : Fin 1 → ℤ => Fin.snoc (α := fun _ : Fin 2 => ℤ) g 0) '' Γ
  obtain ⟨c, C, hc, hC, htwo⟩ := two dims hdims scales (hΓ.image _)
  have hPower : scalePower scales = scalePower Γ := scalePower_append_zero Γ
  suffices result : DyadicStrongAt (fun i : Fin 1 => dims i.castSucc) Γ by
    rwa [hfirst] at result
  refine ⟨c, C, hc, hC, fun D => ?_⟩
  let U : HalfOpenGrid (dims (Fin.last 1)) :=
    let G := Zygmund.DyadicFamilies.EstimateImplications.standardHalfOpenGrid (dims (Fin.last 1))
    ⟨G.cubes, G.side_length, G.pairwise_disjoint, G.covers, G.nested⟩
  let D₂ : ∀ i, HalfOpenGrid (dims i) := Fin.lastCases (motive := fun i => HalfOpenGrid (dims i)) U D
  have hproj : (fun i : Fin 1 => D₂ i.castSucc) = D := by
    funext i
    simp only [D₂, Fin.lastCases_castSucc]
  obtain ⟨hUpper, hLower⟩ := htwo D₂
  change StrongEstimate volume rectangleIco (dyadicScaleRectangles D₂ scales) (scalePower scales) C at hUpper
  change StrongGrowthLowerBound volume rectangleIco (dyadicScaleRectangles D₂ scales) (scalePower scales) c at hLower
  rw [hPower] at hUpper hLower
  have hnorm {p : ℝ} (hp : 1 < p) :
      maximalOpNorm volume rectangleIco (dyadicScaleRectangles D₂ scales) p =
        maximalOpNorm volume rectangleIco (dyadicScaleRectangles D Γ) p := by
    simpa only [hproj] using maximalOpNorm_append_unit D₂ Γ hp
  constructor
  · intro p hp
    apply strongBound_of_maximalOpNorm_le (zero_lt_one.trans hp) (by positivity)
    change maximalOpNorm volume rectangleIco (dyadicScaleRectangles D Γ) p ≤ _
    rw [← hnorm hp]
    exact maximalOpNorm_le_of_strongBound (hUpper p hp)
  · intro p hp
    have hpos : 0 < c * (p / (p - 1)) ^ (scalePower Γ : ℝ) := by positivity
    apply (ofReal_le_maximalOpNorm_iff_normLowerBound hpos).mp
    change _ ≤ maximalOpNorm volume rectangleIco (dyadicScaleRectangles D Γ) p
    rw [← hnorm hp]
    exact (ofReal_le_maximalOpNorm_iff_normLowerBound hpos).mpr (hLower p hp)

end Zygmund.Statements.IntegerPowers
