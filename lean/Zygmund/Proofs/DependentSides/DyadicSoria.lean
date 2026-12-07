module

public import Zygmund.Statements.SupportingEstimates
import Zygmund.Proofs.MainBounds
import Zygmund.Proofs.DependentSides.ProjectionExclusions
import Zygmund.Proofs.DependentSides.FreeSideNormLowerBounds
import Zygmund.FixedFamily.Exhaustion.StrongRange
import Zygmund.DependentSides.Soria.Dyadic.Sharpness
import Zygmund.Continuous.Monomial
import Zygmund.Counting.SignedCounts.Polynomial
import Mathlib.Tactic

/-! # The standard dyadic Soria family -/

namespace Zygmund.Proofs
open Zygmund.Specification MeasureTheory
open scoped Classical ENNReal BigOperators

open Zygmund.DyadicFamilies.HalfOpen.Counts.Polynomial
  (soria_lower_count soriaStandardFamily_subset_standardGrid)

private theorem soriaOrdered_form :
    soriaOrderedDyadicSideLengths =
      Set.range (fun ab : ℤ × ℤ => ![ab.1, ab.1 + ab.2, ab.1 + 2 * ab.2, ab.2]) := by
  rw [soriaOrderedDyadicSideLengths, soriaDyadicSideLengths, ← Set.range_comp]
  apply congrArg Set.range
  funext ab i
  fin_cases i <;> rfl

private theorem soriaOrderedCommon : HasCommonExclusion soriaOrderedDyadicSideLengths (1 : Fin 3) := by
  rw [soriaOrdered_form]
  intro e
  rintro ⟨_, ⟨ab, rfl⟩, _, ⟨cd, rfl⟩, hp, hn⟩
  have h0 := hp (e 0) ⟨0, by decide, rfl⟩
  have h1 := hn (e 1) rfl
  have h2 := hp (e 2) ⟨2, by decide, rfl⟩
  have h01 : e 0 < e 1 := e.strictMono (by decide)
  have h12 : e 1 < e 2 := e.strictMono (by decide)
  have hcases : ∀ i j k : Fin 4, i < j → j < k →
      (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 1 ∧ k = 3) ∨
      (i = 0 ∧ j = 2 ∧ k = 3) ∨ (i = 1 ∧ j = 2 ∧ k = 3) := by decide
  rcases hcases (e 0) (e 1) (e 2) h01 h12 with h | h | h | h <;>
    simp [h.1, h.2.1, h.2.2] at h0 h1 h2 <;> omega

private theorem strictLevel_of_strictFactor {m : ℕ} {d : Fin m → ℕ}
    {D : ∀ i, HalfOpenGrid (d i)} {I J : Rectangle d} {u v : Fin m → ℤ}
    (hI : ∀ i, I i ∈ (D i).cubes (u i)) (hJ : ∀ i, J i ∈ (D i).cubes (v i))
    {i : Fin m} (h : FactorSSubset I J i) : u i < v i := by
  apply (zpow_lt_zpow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).1
  exact Zygmund.DyadicFamilies.Continuous.side_lt_of_ssubset
    ((D i).side_length _ _ (hI i)) ((D i).side_length _ _ (hJ i))
    (Zygmund.DyadicFamilies.Continuous.cubeIco_ssubset_iff_coe.1 h)

private theorem dyadicSoriaExclusion (d : Fin 4 → ℕ) (_ : ∀ i, 0 < d i)
    (D : ∀ i, HalfOpenGrid (d i)) :
    HasCommonContainmentExclusion (dyadicScaleRectangles D soriaOrderedDyadicSideLengths) (1 : Fin 3) := by
  intro e
  rintro ⟨I, ⟨u, hu, hI⟩, J, ⟨v, hv, hJ⟩, -, hp, hn⟩
  exact soriaOrderedCommon e ⟨u, hu, v, hv, fun i hi => strictLevel_of_strictFactor hI hJ (hp i hi),
    fun i hi => strictLevel_of_strictFactor hJ hI (hn i hi)⟩

private theorem soriaTwoExclusions {d : Fin 4 → ℕ} (D : ∀ i, HalfOpenGrid (d i)) :
    HasTwoContainmentExclusions (dyadicScaleRectangles D soriaDyadicSideLengths) 2 3 := by
  let E := dyadicScaleRectangles D soriaDyadicSideLengths
  have hF : ({2,3}ᶜ : Set (Fin 4)) = {0,1} := by ext i; fin_cases i <;> decide
  change ExcludesContainmentPattern E {2,3}ᶜ {2} ∧ ExcludesContainmentPattern E {2,3}ᶜ {3} ∧ _
  rw [hF]
  have hlift {P N : Set (Fin 4)} (h : TuplesExclude soriaDyadicSideLengths P N) :
      ExcludesContainmentPattern E P N := by
    rintro ⟨I, ⟨u, hu, hI⟩, J, ⟨v, hv, hJ⟩, -, hp, hn⟩
    exact h ⟨u, hu, v, hv, fun i hi => strictLevel_of_strictFactor hI hJ (hp i hi),
      fun i hi => strictLevel_of_strictFactor hJ hI (hn i hi)⟩
  refine ⟨hlift ?_, hlift ?_, fun a ha => ?_⟩
  · rintro ⟨_, ⟨u,rfl⟩, _, ⟨v,rfl⟩, hp, hn⟩
    have h0 := hp 0 (by decide)
    have h1 := hp 1 (by decide)
    have h2 := hn 2 rfl
    change u.1 < v.1 at h0
    change u.2 < v.2 at h1
    change v.1+v.2 < u.1+u.2 at h2
    omega
  · rintro ⟨_, ⟨u,rfl⟩, _, ⟨v,rfl⟩, hp, hn⟩
    have h0 := hp 0 (by decide)
    have h1 := hp 1 (by decide)
    have h3 := hn 3 rfl
    change u.1 < v.1 at h0
    change u.2 < v.2 at h1
    change v.1+2*v.2 < u.1+2*u.2 at h3
    omega
  ·
    rcases (show a = 0 ∨ a = 1 from ha) with rfl | rfl
    · refine ⟨{1,2}, {3}, ⟨Set.disjoint_left.2 (by intro i; fin_cases i <;> simp), by
          ext i; fin_cases i <;> decide⟩, Or.inl ⟨by decide, by decide⟩, hlift ?_⟩
      rintro ⟨_, ⟨u,rfl⟩, _, ⟨v,rfl⟩, hp, hn⟩
      have h1 := hp 1 (by decide)
      have h2 := hp 2 (by decide)
      have h3 := hn 3 rfl
      change u.2 < v.2 at h1
      change u.1+u.2 < v.1+v.2 at h2
      change v.1+2*v.2 < u.1+2*u.2 at h3
      omega
    · refine ⟨{0,3}, {2}, ⟨Set.disjoint_left.2 (by intro i; fin_cases i <;> simp), by
          ext i; fin_cases i <;> decide⟩, Or.inr ⟨by decide, by decide⟩, hlift ?_⟩
      rintro ⟨_, ⟨u,rfl⟩, _, ⟨v,rfl⟩, hp, hn⟩
      have h0 := hp 0 (by decide)
      have h3 := hp 3 (by decide)
      have h2 := hn 2 rfl
      change u.1 < v.1 at h0
      change u.1+2*u.2 < v.1+2*v.2 at h3
      change v.1+v.2 < u.1+u.2 at h2
      omega

private theorem dyadicSoriaUpper : ∀ N : ℕ, ∀ s A : ℝ, 1 < s → ∃ C > (0 : ℝ),
    ∀ d : Fin 4 → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (w : Point d → ℝ), IsWeight w → ApBound s A w →
      let E := dyadicScaleRectangles (d := d) D soriaDyadicSideLengths
      StrongEstimate (weightedMeasure w) rectangleIco E 2 C ∧
      EndpointEstimate (weightedMeasure w) rectangleIco E (3 / 2) C := by
  intro N s A hs
  obtain ⟨Cs, hCs, hsUpper⟩ := dyadicProjectionStrong 4 N 2 (by decide) (by decide) (by decide) s A hs
  obtain ⟨Ce, _, heUpper⟩ := dyadicTwoCoordinateEndpoint 4 N (by decide) s A hs
  refine ⟨max Cs Ce, hCs.trans_le (le_max_left _ _), fun d hd hN D w hw hA => ?_⟩
  let E := dyadicScaleRectangles D soriaDyadicSideLengths
  have hE : E ⊆ halfOpenGridRectangles D := by
    rintro I ⟨a, _, ha⟩ i
    exact ⟨a i, ha i⟩
  have hProj : HasDyadicProjectionExclusions E 2 :=
    twoCoordinateDyadicProjection 4 (by decide) d E 2 3 (by decide) (soriaTwoExclusions D)
  have hstrong := hsUpper d hd hN D E hE (fun _ => hProj) w hw hA
  have hend := heUpper d hd hN D E hE ⟨2, 3, by decide, soriaTwoExclusions D⟩ w hw hA
  norm_num at hstrong hend
  refine ⟨fun p hp => ?_, fun f hf lam hlam => ?_⟩
  · exact Zygmund.DyadicFamilies.HalfOpen.Exhaustion.StrongRange.strongBound_const_mono
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg
        (div_nonneg (by linarith) (by linarith)) _)) (hstrong p hp)
  · exact (hend f hf lam hlam).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl)

private theorem soriaFreeExponents : soriaDyadicSideLengths =
    Set.range (fun a : Fin 2 → ℤ => Fin.append a ![a 0 + a 1, a 0 + 2 * a 1]) := by
  ext u
  constructor
  · rintro ⟨ab, rfl⟩
    exact ⟨![ab.1, ab.2], by funext i; fin_cases i <;> rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨(a 0, a 1), by funext i; fin_cases i <;> rfl⟩

public theorem dyadicSoriaExample : _root_.Zygmund.Statements.DyadicSoriaExample := by
  refine ⟨dyadicSoriaExclusion, dyadicSoriaUpper, ?_⟩
  intro N
  obtain ⟨c, hc, h⟩ := Zygmund.Proofs.FamilyEstimates.freeSideLower.dyadic 2 2 N (by decide) (by decide)
  refine ⟨c, hc, fun d hd hN D => ?_⟩
  rw [soriaFreeExponents]
  exact (h d hd hN D (fun a => ![a 0 + a 1, a 0 + 2 * a 1])).1

private theorem soriaStandardFamily_eq (D : ∀ _ : Fin 4, HalfOpenGrid 1)
    (hD : ∀ i, (D i).cubes = shiftedCubes (fun _ => 0)) :
    dyadicScaleRectangles D soriaDyadicSideLengths =
      Zygmund.DyadicFamilies.Soria.soriaStandardFamily := by
  ext R
  change (∃ a ∈ soriaDyadicSideLengths, ∀ i, R i ∈ (D i).cubes (a i)) ↔ _
  simp only [hD]
  rfl

public theorem soriaCountLowerBound : SoriaCountLowerBound := by
  intro D hD
  change (∀ N : ℕ, 2 ≤ N → N ^ 3 ≤ LabelCounts.pairwiseWidthCount
    (dyadicScaleRectangles D soriaDyadicSideLengths) (N ^ 2 - 1)) ∧ _
  have heq := soriaStandardFamily_eq D hD
  rw [heq]
  refine ⟨fun N hN => soria_lower_count hN, ?_⟩
  intro α B _ h
  apply Zygmund.HalfOpen.Soria.soriaUnshiftedWidthPowerLower α B
  intro T
  rw [Zygmund.DyadicFamilies.LabelCounting.widthCountIco_eq,
    ← Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection.pairwiseWidthCount_eq_widthCount
      soriaStandardFamily_subset_standardGrid]
  exact h T

end Zygmund.Proofs
