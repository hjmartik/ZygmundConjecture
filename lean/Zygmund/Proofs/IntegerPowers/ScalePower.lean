module

public import Zygmund.Statements.IntegerPowers

/-! # Translation of scale labels and the supporting corollary -/

open MeasureTheory
open scoped Classical

namespace Zygmund.Statements.IntegerPowers
open _root_.Zygmund.Specification
noncomputable section

variable {m : ℕ}

/-- Relabelling a translated family by subtracting the shift preserves all the
vectors attained on a given set of coordinates. -/
public theorem realizesLabels_translate (Γ : Set (Fin m → ℤ)) (a : Fin m → ℤ)
    (A : Finset (Fin m)) (q : ℕ) :
    RealizesLabels ((fun g => g + a) '' Γ) A q ↔ RealizesLabels Γ A q := by
  constructor
  · rintro ⟨l, hl⟩
    refine ⟨fun i => ⟨fun t => l i (t + a i), fun _ _ h => (l i).monotone (by omega)⟩, ?_⟩
    intro w
    obtain ⟨_, ⟨g, hg, rfl⟩, hw⟩ := hl w
    exact ⟨g, hg, hw⟩
  · rintro ⟨l, hl⟩
    refine ⟨fun i => ⟨fun t => l i (t - a i), fun _ _ h => (l i).monotone (sub_le_sub_right h _)⟩, ?_⟩
    intro w
    obtain ⟨g, hg, hw⟩ := hl w
    exact ⟨g + a, ⟨g, hg, rfl⟩, fun i => by change l i (g i + a i - a i) = w i; simpa using hw i⟩

public theorem scalePower_translate (Γ : Set (Fin m → ℤ)) (a : Fin m → ℤ) :
    scalePower ((fun g => g + a) '' Γ) = scalePower Γ := by
  classical
  have hinj : Function.Injective (fun g : Fin m → ℤ => g + a) := fun _ _ h => add_right_cancel h
  have hfin := Set.finite_image_iff (s := Γ) hinj.injOn
  simp only [scalePower, hfin, realizesLabels_translate]

public theorem scalePower_le (Γ : Set (Fin m → ℤ)) : scalePower Γ ≤ m := by
  classical
  unfold scalePower
  split
  · exact Nat.zero_le m
  · exact Finset.sup_le fun A _ => (Finset.card_le_univ A).trans_eq (Fintype.card_fin m)

/-- In scalar coordinate blocks the dyadic scale count determines the strong norm of the
continuous maximal operator. -/
public theorem integerStrongGrowth_of_sideLengthPower (h : SideLengthPowerTheorem) :
    IntegerStrongGrowth := by
  intro m hm S hS hs
  let Γ := (fun (s : Fin m → ℝ) i => (⌈Real.logb 2 (s i)⌉ : ℤ)) '' S
  obtain ⟨c, C, hc, hC, bounds⟩ := h.continuousStrong hm (fun _ => 1) (by simp) Γ (hS.image _)
  exact ⟨scalePower Γ, scalePower_le Γ, C, c, hC, hc, bounds S hS hs rfl⟩

end

end Zygmund.Statements.IntegerPowers
