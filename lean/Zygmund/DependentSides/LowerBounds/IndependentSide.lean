module

public import Zygmund.DependentSides.LowerBounds.MonomialAndCoupledStatements
import Zygmund.Continuous.FreeSides.Lower
import Zygmund.DependentSides.IndependentFactors.Dilations
import Zygmund.Continuous.Soria

public section

namespace Zygmund.DyadicFamilies.HalfOpen.DependentSideLowerBounds

/-- Permute the adjoined side to the free coordinates and return to the original family. -/
theorem coupledIndependentLower :
    CoupledIndependentLower := by
  intro N
  obtain ⟨c, hc, hlow⟩ := freeScaleLowerAllExponents N
  refine ⟨c, hc, fun d hd hsum phi chi _ _ p hp => ?_⟩
  let σ : Equiv.Perm (Fin 5) := Equiv.swap (2 : Fin 5) (4 : Fin 5)
  let S : Set (Fin 5 → ℝ) :=
    {s | Fin.init s ∈ Continuous.soriaScales phi chi ∧ 0 < s (Fin.last 4)}
  let Sσ : Set (Fin 5 → ℝ) := (fun s => s ∘ σ) '' S
  have hdσ : ∀ i : Fin 5, 0 < d (σ i) := fun i => hd (σ i)
  have hsumσ := (Equiv.sum_comp σ d).trans hsum
  have hSσpos : ∀ t ∈ Sσ, ∀ i : Fin 5, 0 < t i := by
    rintro _ ⟨s, ⟨hinit, hlast⟩, rfl⟩ i
    change 0 < s (σ i)
    refine Fin.lastCases hlast (fun j => ?_) (σ i)
    exact Continuous.soriaScales_pos (Fin.init s) hinit j
  have hcomp : ∀ a : Fin 5 → ℤ, ∃ t ∈ Sσ,
      ∀ i : Fin 5, (i : ℕ) < 3 → t i = (2 : ℝ) ^ a i := by
    intro a
    let st : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) :=
      (⟨(2 : ℝ) ^ a 0, zpow_pos two_pos _⟩, ⟨(2 : ℝ) ^ a 1, zpow_pos two_pos _⟩)
    let u : ℝ := (2 : ℝ) ^ a 2
    let s : Fin 5 → ℝ := Fin.snoc (Continuous.soriaTuple phi chi st) u
    have hs : s ∈ S := by
      refine ⟨?_, ?_⟩
      · show Fin.init s ∈ Continuous.soriaScales phi chi
        rw [Fin.init_snoc]
        exact ⟨st, rfl⟩
      · show 0 < s (Fin.last 4)
        simpa [s, u] using zpow_pos two_pos (a 2)
    refine ⟨s ∘ σ, ⟨s, hs, rfl⟩, fun i hi => ?_⟩
    fin_cases i
    · have h0 : σ 0 = (0 : Fin 4).castSucc := by decide
      change s (σ 0) = (2 : ℝ) ^ a 0
      rw [h0]
      simp [s, st]
    · have h1 : σ 1 = (1 : Fin 4).castSucc := by decide
      change s (σ 1) = (2 : ℝ) ^ a 1
      rw [h1]
      simp [s, st]
    · have h2 : σ 2 = Fin.last 4 := by decide
      change s (σ 2) = (2 : ℝ) ^ a 2
      rw [h2]
      simp [s, u]
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
  have hperm :=
    (hlow 5 (fun i => d (σ i)) hdσ hsumσ 3 (by decide) (by decide) Sσ hSσpos).1 hcomp p hp
  rw [← Uncoupled.image_permRect_scaleRectangles (d := d) σ S] at hperm
  exact Uncoupled.normLowerBound_of_perm σ hperm

end Zygmund.DyadicFamilies.HalfOpen.DependentSideLowerBounds
