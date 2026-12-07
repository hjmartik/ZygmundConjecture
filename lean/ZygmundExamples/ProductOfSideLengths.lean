module

public import Zygmund.Specification.DyadicContainment
import Zygmund.Proofs.Geometry.DyadicGrids
import Zygmund.Continuous.GridTransport
import Zygmund.Continuous.Monomial
import Mathlib.Tactic

/-! # Containment patterns when the fourth side is the product of two sides -/

namespace Zygmund.Examples
open Zygmund.Specification Zygmund.Proofs BoxIntegral
open scoped Classical

/-- The example whose fourth side is the product of its first and second sides. -/
@[expose] public noncomputable def productOfSideLengthsFamily : Set (Rectangle (fun _ : Fin 4 => 1)) :=
  {R ∈ standardDyadicRectangles (fun _ : Fin 4 => 1) |
    cubeSide (R 3) (by decide) = cubeSide (R 0) (by decide) * cubeSide (R 1) (by decide)}

/-- The family realizes the mixed pattern `(+,-,+)` on coordinates `1,2,4`
and excludes `(+,+,-)` and its reversal. -/
@[expose] public noncomputable def ProductOfSideLengthsExample : Prop :=
  (∃ I ∈ productOfSideLengthsFamily, ∃ J ∈ productOfSideLengthsFamily,
    HasSides I ![1, 1, 1, 1] ∧ HasSides J ![4, 1 / 2, 1, 2] ∧
    (∀ i j, (I i).lower j = 0 ∧ (J i).lower j = 0) ∧
    (0 : Point (fun _ : Fin 4 => 1)) ∈ rectangleIco I ∩ rectangleIco J ∧
    FactorSSubset I J 0 ∧ FactorSSubset J I 1 ∧ FactorSSubset I J 3) ∧
  (∀ K ∈ productOfSideLengthsFamily, ∀ L ∈ productOfSideLengthsFamily,
    RectanglesIntersect K L → FactorSSubset K L 0 → FactorSSubset K L 1 →
      cubeSide (K 3) (by decide) < cubeSide (L 3) (by decide)) ∧
  ExcludesContainmentPattern productOfSideLengthsFamily {0, 1} {3} ∧
    ExcludesContainmentPattern productOfSideLengthsFamily {3} {0, 1}

private noncomputable def origin (k : ℤ) : Box (Fin 1) :=
  ⟨fun _ => 0, fun _ => (2:ℝ)^k, fun _ => zpow_pos two_pos _⟩

private theorem origin_mem (k : ℤ) : origin k ∈ standardDyadicCubes 1 k := by
  exact ⟨fun _ => 0, fun j => by simp [origin]⟩

private theorem origin_strict {k l : ℤ} (h : k < l) :
    cubeIco (origin k) ⊂ cubeIco (origin l) := by
  have hl := (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ)<2)).2 h
  refine ⟨fun x hx j => ⟨(hx j).1, ((hx j).2).trans hl⟩, ?_⟩
  intro sub
  have hx : (fun _ : Fin 1 => (2:ℝ)^k) ∈ cubeIco (origin l) :=
    fun _ => ⟨(zpow_pos two_pos _).le, hl⟩
  exact ((sub hx 0).2).false

public theorem productOfSideLengthsExample : ProductOfSideLengthsExample := by
  let e : Fin 4 → ℤ := ![2,-1,0,1]
  let I : Rectangle (fun _ : Fin 4 => 1) := fun _ => origin 0
  let J : Rectangle (fun _ : Fin 4 => 1) := fun i => origin (e i)
  have sideStrict {R S : Rectangle (fun _ : Fin 4 => 1)} {i : Fin 4} (h : FactorSSubset R S i) :
      cubeSide (R i) Nat.zero_lt_one < cubeSide (S i) Nat.zero_lt_one := by
    apply Zygmund.DyadicFamilies.Continuous.side_lt_of_ssubset (I := R i) (J := S i)
    · intro j
      rw [Fin.eq_zero j]
      rfl
    · intro j
      rw [Fin.eq_zero j]
      rfl
    · exact (Zygmund.DyadicFamilies.Continuous.cubeIco_ssubset_iff_coe).mp h
  have side {R S : Rectangle (fun _ : Fin 4 => 1)} (hR : R ∈ productOfSideLengthsFamily)
      (hS : S ∈ productOfSideLengthsFamily) (h0 : FactorSSubset R S 0) (h1 : FactorSSubset R S 1) :
      cubeSide (R 3) (by decide) < cubeSide (S 3) (by decide) := by
    rw [hR.2,hS.2]
    exact mul_lt_mul_of_pos (sideStrict h0) (sideStrict h1)
      (sub_pos.mpr ((R 0).lower_lt_upper 0)) (sub_pos.mpr ((S 1).lower_lt_upper 0))
  have ex : ExcludesContainmentPattern productOfSideLengthsFamily {0,1} {3} := by
    rintro ⟨R,hR,S,hS,_,hpos,hneg⟩
    exact (side hR hS (hpos 0 (by simp)) (hpos 1 (by simp))).asymm (sideStrict (hneg 3 (by simp)))
  refine ⟨?_, fun _ hR _ hS _ => side hR hS, ex, (exclusionReverses _ _ _ _ _).mp ex⟩
  refine ⟨I, ⟨fun _ => ⟨0,origin_mem _⟩, ?_⟩, J, ⟨fun i => ⟨e i,origin_mem _⟩, ?_⟩,
    ?_, ?_, fun _ _ => ⟨rfl,rfl⟩, ?_, origin_strict (by decide : (0:ℤ)<2),
    origin_strict (by decide : (-1:ℤ)<0), origin_strict (by decide : (0:ℤ)<1)⟩
  · norm_num [I,cubeSide,origin]
  · norm_num [J,e,cubeSide,origin]
  · intro i j
    fin_cases i <;> norm_num [I,origin]
  · intro i j
    fin_cases i <;> norm_num [J,e,origin]
  · exact ⟨fun i j => ⟨le_rfl, zpow_pos two_pos _⟩, fun i j => ⟨le_rfl, zpow_pos two_pos _⟩⟩

end Zygmund.Examples
