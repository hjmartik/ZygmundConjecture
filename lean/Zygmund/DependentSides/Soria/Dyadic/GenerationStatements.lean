module

public import Zygmund.DependentSides.Soria.Rectangles.RetainedIntervals

open MeasureTheory Set
open scoped ENNReal

namespace Zygmund.HalfOpen.Soria

open Zygmund.DyadicFamilies.Soria

/-- The four generation indices in the scale construction, with `L = 4N`. -/
@[expose] public def tableGeneration (b N : ℕ) (z : ScaleIndex N) (i : Fin 4) : ℤ :=
  let L : ℤ := 4 * (N : ℤ)
  let u : ℤ := z.1.val
  let v : ℤ := z.2.1.val
  let j : ℤ := z.2.2.val
  (b : ℤ) * ![((N : ℤ) + 2 * u) * L ^ 2 - L * v + 3 * j,
    ((N : ℤ) - u) * L ^ 2 + L * v - 2 * j,
    (2 * (N : ℤ) + u) * L ^ 2 + j,
    3 * (N : ℤ) * L ^ 2 + L * v - j] i

/-- The generation translation in the existing retained intervals. -/
@[expose] public def generationShift (b : ℕ) (i : Fin 4) : ℕ :=
  b * ![1, 1, 2, 3] i

/-- The minimum of the generation indices in group `g`.
The construction uses the nonempty groups with indices from 1 through `N^2`. -/
@[expose] public noncomputable def tableGroupFirst (b N : ℕ) (i : Fin 4) (g : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ z : ScaleIndex N, soriaGroup N z i = g ∧
    (tableGeneration b N z i).toNat = n}

/-- The half-open retained sets, defined using the unshifted
minima and the leftmost descendant of each eligible parent interval. -/
@[expose] public noncomputable def tableRetained (b N : ℕ) (i : Fin 4) : ℕ → Set ℝ
  | 0 => Ico 0 1
  | k + 1 =>
    ⋃ q ∈ {q : ℤ | leftCell (tableGroupFirst b N i (k + 1) - b) q ⊆ tableRetained b N i k},
      leftCell (tableGroupFirst b N i (k + 1)) (2 ^ b * q)

/-- The exact table and its group minima identify the translation used by
the retained-interval construction. The separation statement uses the original generation indices. -/
@[expose] public def TableGenerations : Prop :=
  ∀ b N : ℕ, 1 ≤ b → 2 ≤ N → ∀ i : Fin 4,
    (∀ z : ScaleIndex N,
      (b : ℤ) ≤ tableGeneration b N z i ∧
      soriaGen b N z i = tableGeneration b N z i + (generationShift b i : ℤ) ∧
      gen b N z i = (tableGeneration b N z i).toNat + generationShift b i) ∧
    (∀ g : ℕ, 1 ≤ g → g ≤ N ^ 2 →
      b ≤ tableGroupFirst b N i g ∧
      groupFirst b N i g = tableGroupFirst b N i g + generationShift b i) ∧
    ∀ z z' : ScaleIndex N, soriaGroup N z i < soriaGroup N z' i →
      tableGeneration b N z i + b ≤ tableGeneration b N z' i ∧
      (2 : ℝ) ^ (-tableGeneration b N z' i) ≤
        (2 : ℝ) ^ (-(b : ℤ)) * (2 : ℝ) ^ (-tableGeneration b N z i)

/-- In the first interval of the translated starting generation, each shifted retained set
is exactly the scaled image of the retained set for the unshifted indices at the same step.
The same dilation sends each cell to one with the same index. -/
@[expose] public def RetainedIntervalNormalization : Prop :=
  ∀ b N : ℕ, 1 ≤ b → 2 ≤ N → ∀ i : Fin 4,
    (∀ (n : ℕ) (q : ℤ),
      (fun x : ℝ => x / (2 : ℝ) ^ generationShift b i) '' leftCell n q =
        leftCell (n + generationShift b i) q) ∧
    ∀ k : ℕ, k ≤ N ^ 2 →
      retainedSet b N i k ∩ leftCell (generationShift b i) 0 =
        (fun x : ℝ => x / (2 : ℝ) ^ generationShift b i) '' tableRetained b N i k

/-- The one-step retention factor, the containment of `Q`, and the density identity
in the actual unshifted construction from the proof of the local overlap lower-bound construction. -/
@[expose] public def TableRetainedDensity : Prop :=
  ∀ b N : ℕ, 1 ≤ b → 2 ≤ N → ∀ i : Fin 4,
    (∀ k : ℕ, k < N ^ 2 →
      volume (tableRetained b N i (k + 1)) =
        (2⁻¹ : ℝ≥0∞) ^ b * volume (tableRetained b N i k)) ∧
    ∀ (z : ScaleIndex N) (q : ℤ),
      let Q := leftCell (tableGeneration b N z i).toNat q
      (Q ∩ tableRetained b N i (N ^ 2)).Nonempty →
      Q ⊆ tableRetained b N i (soriaGroup N z i) ∧
      ∀ l : ℕ, soriaGroup N z i ≤ l → l ≤ N ^ 2 →
        volume (Q ∩ tableRetained b N i l) =
          (2⁻¹ : ℝ≥0∞) ^ (b * (l - soriaGroup N z i)) * volume Q

end Zygmund.HalfOpen.Soria
