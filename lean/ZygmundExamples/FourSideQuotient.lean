module

public import Zygmund.Specification.SignedDyadic
import Zygmund.Proofs.MainBounds
import Zygmund.Continuous.WeightedTransfer
import Zygmund.Continuous.Monomial
import Zygmund.DyadicFamilies.Estimates.GraphAndSoriaBounds
import Mathlib.Tactic

/-! # The four-side quotient family -/

namespace Zygmund.Examples
open Zygmund.Specification Zygmund.Proofs MeasureTheory
open scoped Classical BigOperators ENNReal

/-- The four-side dyadic example with the relation `ℓ₁ ℓ₂ = ℓ₃ ℓ₄`. -/
@[expose] public noncomputable def fourSideQuotientFamily : Set (Rectangle (fun _ : Fin 4 => 1)) :=
  {R ∈ standardDyadicRectangles (fun _ : Fin 4 => 1) |
    cubeSide (R 0) (by decide) * cubeSide (R 1) (by decide) =
      cubeSide (R 2) (by decide) * cubeSide (R 3) (by decide)}

/-- The four-side quotient family excludes `(+,+,-,-)` and realizes every
pattern with either sign occurring only once. -/
@[expose] public noncomputable def FourSideQuotientExample : Prop :=
  (∃ I ∈ fourSideQuotientFamily, ∃ J ∈ fourSideQuotientFamily,
    HasSides I ![1, 1, 1, 1] ∧ HasSides J ![1 / 2, 8, 2, 2] ∧
    (∀ i j, (I i).lower j = 0 ∧ (J i).lower j = 0) ∧
    (0 : Point (fun _ : Fin 4 => 1)) ∈ rectangleIco I ∩ rectangleIco J ∧
    (∀ i, i ≠ 0 → FactorSSubset I J i) ∧ FactorSSubset J I 0) ∧
  ExcludesContainmentPattern fourSideQuotientFamily {0, 1} {2, 3} ∧
  (∀ j : Fin 4, FamilyRealizes fourSideQuotientFamily {j} {j}ᶜ ∧
    FamilyRealizes fourSideQuotientFamily {j}ᶜ {j}) ∧
  (∃ C > (0 : ℝ), EndpointEstimate volume rectangleIco fourSideQuotientFamily 2 C)

private abbrev scalarDims : Fin 4 → ℕ := fun _ => 1

private noncomputable def cornerCube (a : ℤ) : BoxIntegral.Box (Fin 1) where
  lower := fun _ => 0
  upper := fun _ => (2 : ℝ) ^ a
  lower_lt_upper := fun _ => zpow_pos two_pos a

private noncomputable def cornerRect (a : Fin 4 → ℤ) : Rectangle scalarDims :=
  fun i => cornerCube (a i)

private theorem cornerRect_mem (a : Fin 4 → ℤ) (ha : a 0 + a 1 = a 2 + a 3) :
    cornerRect a ∈ fourSideQuotientFamily := by
  refine ⟨fun i => ⟨a i, fun _ => 0, fun _ => by simp [cornerRect, cornerCube]⟩, ?_⟩
  simp only [cubeSide, cornerRect, cornerCube, sub_zero]
  rw [← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero, ha]

private theorem cornerRect_zero (a : Fin 4 → ℤ) :
    (0 : Point scalarDims) ∈ rectangleIco (cornerRect a) := by
  intro i j
  exact ⟨le_rfl, zpow_pos two_pos _⟩

private theorem cornerRect_strict (a b : Fin 4 → ℤ) (i : Fin 4) (h : a i < b i) :
    FactorSSubset (cornerRect a) (cornerRect b) i := by
  have hlt : (2 : ℝ) ^ a i < (2 : ℝ) ^ b i := zpow_lt_zpow_right₀ one_lt_two h
  refine ⟨fun x hx j => ⟨(hx j).1, (hx j).2.trans hlt⟩, ?_⟩
  intro hsub
  let x : Fin 1 → ℝ := fun _ => (2 : ℝ) ^ a i
  exact (lt_irrefl _ ((hsub (show x ∈ cubeIco (cornerRect b i) from
    fun _ => ⟨(zpow_pos two_pos _).le, hlt⟩)) 0).2)

private theorem quotientExcludes :
    ExcludesContainmentPattern fourSideQuotientFamily {0,1} {2,3} := by
  rintro ⟨I, hI, J, hJ, -, hp, hn⟩
  let len (R : Rectangle scalarDims) (i : Fin 4) := cubeSide (R i) (Nat.zero_lt_one)
  have hlen (R : Rectangle scalarDims) (i : Fin 4) (j : Fin 1) :
      (R i).upper j - (R i).lower j = len R i := by
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rfl
  have hpositive (R : Rectangle scalarDims) (i : Fin 4) : 0 < len R i :=
    sub_pos.2 ((R i).lower_lt_upper 0)
  have hstrict {I J : Rectangle scalarDims} {i : Fin 4}
      (h : FactorSSubset I J i) : len I i < len J i :=
    Zygmund.DyadicFamilies.Continuous.side_lt_of_ssubset (hlen I i) (hlen J i)
      (Zygmund.DyadicFamilies.Continuous.cubeIco_ssubset_iff_coe.1 h)
  have hfirst := (mul_lt_mul_of_pos_right (hstrict (hp 0 (by simp))) (hpositive I 1)).trans
    (mul_lt_mul_of_pos_left (hstrict (hp 1 (by simp))) (hpositive J 0))
  have hlast := (mul_lt_mul_of_pos_right (hstrict (hn 2 (by simp))) (hpositive J 3)).trans
    (mul_lt_mul_of_pos_left (hstrict (hn 3 (by simp))) (hpositive I 2))
  exact hfirst.not_ge (le_of_lt (calc
    len J 0 * len J 1 = len J 2 * len J 3 := hJ.2
    _ < len I 2 * len I 3 := hlast
    _ = len I 0 * len I 1 := hI.2.symm))

private def quotientScales (j : Fin 4) : Fin 4 → ℤ :=
  ![![-1,3,1,1], ![3,-1,1,1], ![1,1,-1,3], ![1,1,3,-1]] j

public theorem fourSideQuotientExample : FourSideQuotientExample := by
  let a : Fin 4 → ℤ := fun _ => 0
  let b : Fin 4 → ℤ := quotientScales 0
  have ha := cornerRect_mem a (by decide)
  have hb := cornerRect_mem b (by decide)
  refine ⟨⟨cornerRect a, ha, cornerRect b, hb, ?_, ?_, fun _ _ => ⟨rfl,rfl⟩,
      ⟨cornerRect_zero a, cornerRect_zero b⟩, ?_, cornerRect_strict b a 0 (by decide)⟩,
    quotientExcludes, ?_, ?_⟩
  · intro i j
    fin_cases i <;> norm_num [cornerRect, cornerCube, a]
  · intro i j
    fin_cases i <;> norm_num [cornerRect, cornerCube, b, quotientScales]
  · intro i hi
    exact cornerRect_strict a b i ((show ∀ i : Fin 4, i ≠ 0 → a i < b i from by decide) i hi)
  · intro j
    have hm : ∀ j : Fin 4, quotientScales j 0 + quotientScales j 1 =
        quotientScales j 2 + quotientScales j 3 := by decide
    have hpos : ∀ j i : Fin 4, i ≠ j → 0 < quotientScales j i := by decide
    have hneg : ∀ j : Fin 4, quotientScales j j < 0 := by decide
    let J := cornerRect (quotientScales j)
    have hJ := cornerRect_mem _ (hm j)
    have hizero : (0 : Point scalarDims) ∈ rectangleIco (cornerRect a) := cornerRect_zero a
    have hjzero : (0 : Point scalarDims) ∈ rectangleIco J := cornerRect_zero _
    have hp : ∀ i ∈ ({j}ᶜ : Set (Fin 4)), FactorSSubset (cornerRect a) J i :=
      fun i hi => cornerRect_strict a _ i (hpos j i hi)
    have hn : ∀ i ∈ ({j} : Set (Fin 4)), FactorSSubset J (cornerRect a) i := by
      intro i hi
      have hieq : i = j := hi
      subst i
      exact cornerRect_strict _ a j (hneg j)
    exact ⟨⟨J, hJ, cornerRect a, ha, ⟨0, hjzero, hizero⟩, hn, hp⟩,
      ⟨cornerRect a, ha, J, hJ, ⟨0, hizero, hjzero⟩, hp, hn⟩⟩
  · obtain ⟨C, hC, h⟩ := signedDyadicMaximalEstimateAndSharpness.mixedEndpoint 4 4 (by decide) 2 1 one_lt_two
    let D : ∀ i, HalfOpenGrid (scalarDims i) := fun _ =>
      let H := Zygmund.WeightedFamilies.Continuous.roundedHalfOpenGrid (fun _ : Fin 1 => 0)
      ⟨H.cubes, H.side_length, H.pairwise_disjoint, H.covers, H.nested⟩
    let P : Set (Fin 4) := {0,1}
    have hPc : Pᶜ = ({2,3} : Set (Fin 4)) := by ext i; fin_cases i <;> decide
    have hmix : WeaklyIncomparableWithMixedSigns fourSideQuotientFamily P :=
      ⟨⟨⟨0, by simp [P]⟩, ⟨2, by simp [hPc]⟩⟩, by
        change ExcludesContainmentPattern fourSideQuotientFamily P Pᶜ
        rw [hPc]
        exact quotientExcludes⟩
    have hgrid : fourSideQuotientFamily ⊆ halfOpenGridRectangles D := fun R hR i => hR.1 i
    have hw : HasRectangularWeightBound 2 1 (fun _ : Point scalarDims => 1) := by
      refine ⟨⟨Zygmund.Weighted.isWeight_one.2, ae_of_all _ (fun _ => zero_lt_one)⟩, ?_⟩
      unfold ApBound
      rw [rectangularCharacteristic_eq_library]
      exact Zygmund.DyadicFamilies.HalfOpen.rectangularCharacteristic_one_le_ofReal_one
    have he := h scalarDims (fun _ => Nat.zero_lt_one) (by decide)
      (fun _ => 1) hw D fourSideQuotientFamily hgrid P hmix
    have hm : weightedMeasure (fun _ : Point scalarDims => 1) = volume :=
      Zygmund.Weighted.weightedMeasure_one
    rw [hm] at he
    norm_num at he
    exact ⟨C, hC, he⟩

end Zygmund.Examples
