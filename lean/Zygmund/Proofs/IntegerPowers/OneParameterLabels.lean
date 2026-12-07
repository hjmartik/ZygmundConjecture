module

public import Zygmund.Proofs.IntegerPowers.ScalePower

/-! # Appending a constant scale to a one-parameter family -/

open scoped Classical

namespace Zygmund.Statements.IntegerPowers
open _root_.Zygmund.Specification
/-- Appending a unit side leaves the possible coordinate labels, and hence
the integer power, unchanged. -/
public theorem scalePower_append_zero (Γ : Set (Fin 1 → ℤ)) :
    scalePower ((fun g : Fin 1 → ℤ => Fin.snoc g 0) '' Γ) = scalePower Γ := by
  classical
  let pad (g : Fin 1 → ℤ) : Fin 2 → ℤ := Fin.snoc g 0
  have hfirst (g : Fin 1 → ℤ) : pad g 0 = g 0 := by
    change Fin.snoc (α := fun _ : Fin 2 => ℤ) g 0 ((0 : Fin 1).castSucc) = g 0
    simp only [Fin.snoc_castSucc]
  have hlast (g : Fin 1 → ℤ) : pad g 1 = 0 := by
    change Fin.snoc (α := fun _ : Fin 2 => ℤ) g 0 (Fin.last 1) = 0
    simp only [Fin.snoc_last]
  have hinj : Function.Injective pad := by
    intro g h hgh
    funext i
    simpa [pad] using congrFun hgh i.castSucc
  have hfinite : (pad '' Γ).Finite ↔ Γ.Finite := Set.finite_image_iff hinj.injOn
  have singletonLabels {n : ℕ} (G : Set (Fin (n + 1) → ℤ)) (q : ℕ) :
      RealizesLabels G {0} q ↔
        ∃ l : ℤ →o Fin q, ∀ w : Fin q, ∃ g ∈ G, l (g 0) = w := by
    let i₀ : ({0} : Finset (Fin (n + 1))) := ⟨0, by simp⟩
    have hi (i : ({0} : Finset (Fin (n + 1)))) : i = i₀ :=
      Subtype.ext (Finset.mem_singleton.mp i.property)
    constructor
    · rintro ⟨l, hl⟩
      refine ⟨l i₀, fun w => ?_⟩
      obtain ⟨g, hg, hw⟩ := hl (fun _ => w)
      exact ⟨g, hg, hw i₀⟩
    · rintro ⟨l, hl⟩
      refine ⟨fun _ => l, fun w => ?_⟩
      obtain ⟨g, hg, hw⟩ := hl (w i₀)
      exact ⟨g, hg, fun i => by rw [hi i]; exact hw⟩
  have hrealizes (q : ℕ) : RealizesLabels (pad '' Γ) {0} q ↔ RealizesLabels Γ {0} q := by
    rw [singletonLabels, singletonLabels]
    constructor
    · rintro ⟨l, hl⟩
      refine ⟨l, fun w => ?_⟩
      obtain ⟨_, ⟨g, hg, rfl⟩, hw⟩ := hl w
      exact ⟨g, hg, by simpa only [hfirst] using hw⟩
    · rintro ⟨l, hl⟩
      refine ⟨l, fun w => ?_⟩
      obtain ⟨g, hg, hw⟩ := hl w
      exact ⟨pad g, ⟨g, hg, rfl⟩,
        by simpa only [hfirst] using hw⟩
  have hone (A : Finset (Fin 1)) (hA : A.Nonempty) : A = {0} := by
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    obtain ⟨j, hj⟩ := hA
    have hji : j = i := Subsingleton.elim _ _
    exact iff_of_true (hji ▸ hj) (Finset.mem_singleton.mpr hi)
  have htwo (A : Finset (Fin 2)) (hA : A.Nonempty)
      (hr : RealizesLabels (pad '' Γ) A 2) : A = {0} := by
    have hn : (1 : Fin 2) ∉ A := by
      intro h
      obtain ⟨l, hl⟩ := hr
      obtain ⟨_, ⟨g, _, rfl⟩, hg⟩ := hl (fun _ => 0)
      obtain ⟨_, ⟨j, _, rfl⟩, hj⟩ := hl (fun _ => 1)
      have hg₀ : l ⟨1, h⟩ 0 = 0 := by
        simpa only [hlast] using hg ⟨1, h⟩
      have hj₁ : l ⟨1, h⟩ 0 = 1 := by
        simpa only [hlast] using hj ⟨1, h⟩
      exact (by decide : (0 : Fin 2) ≠ 1) (hg₀.symm.trans hj₁)
    have hz : (0 : Fin 2) ∈ A := by
      obtain ⟨i, hi⟩ := hA
      fin_cases i
      · exact hi
      · exact False.elim (hn hi)
    ext i
    fin_cases i <;> simp_all
  change scalePower (pad '' Γ) = scalePower Γ
  by_cases hΓ : Γ.Finite
  · simp [scalePower, hΓ, hfinite.mpr hΓ]
  · simp only [scalePower, hfinite, ite_eq_right hΓ]
    apply le_antisymm
    · apply Finset.sup_le
      intro A hA
      obtain ⟨hAn, hAr⟩ := (Finset.mem_filter.mp hA).2
      obtain rfl := htwo A hAn (hAr 2 le_rfl)
      have hmem : ({0} : Finset (Fin 1)) ∈ Finset.univ.filter
          (fun B : Finset (Fin 1) => B.Nonempty ∧ ∀ q : ℕ, 2 ≤ q → RealizesLabels Γ B q) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, fun q hq => (hrealizes q).mp (hAr q hq)⟩
      simpa using Finset.le_sup (f := Finset.card) hmem
    · apply Finset.sup_le
      intro A hA
      obtain ⟨hAn, hAr⟩ := (Finset.mem_filter.mp hA).2
      obtain rfl := hone A hAn
      have hmem : ({0} : Finset (Fin 2)) ∈ Finset.univ.filter
          (fun B : Finset (Fin 2) => B.Nonempty ∧ ∀ q : ℕ, 2 ≤ q → RealizesLabels (pad '' Γ) B q) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, fun q hq => (hrealizes q).mpr (hAr q hq)⟩
      simpa using Finset.le_sup (f := Finset.card) hmem

end Zygmund.Statements.IntegerPowers
