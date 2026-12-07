module

public import Zygmund.Specification.DependentSideExamples

/-! # The continuous Soria examples and two ordered dependent sides

The continuous families with sides `(s,t,st,st²)` and
`(s,t,(st)^(1/2),(st²)^(1/3))` each have strong power two. Adjoining an
independent fifth side gives sharp endpoint power two. When the last two
sides are `st` and `(st)²`, those sides are ordered together, so the
incomparable count for the rounded family is at most `2T+1`.
-/

open MeasureTheory
open scoped Classical ENNReal

@[expose] public section

namespace Zygmund.Specification

noncomputable section

/-- The positive tuples `(s,t,st,st²)`, in coordinate order. -/
def soriaSideLengths : Set (Fin 4 → ℝ) :=
  monomialSideLengths (k := 2) (r := 2) ![![1, 1], ![1, 2]]

/-- The positive tuples `(s,t,(st)^(1/2),(st²)^(1/3))`. -/
def originalSoriaSideLengths : Set (Fin 4 → ℝ) :=
  monomialSideLengths (k := 2) (r := 2) ![![1 / 2, 1 / 2], ![1 / 3, 2 / 3]]

/-- Both successive constructions let the free side lengths range over all positive reals. -/
def SoriaSuccessiveRealizations : Prop :=
  let productSide : SideLengthMap 2 :=
    fun a => ⟨(a 0 : ℝ) * (a 1 : ℝ), mul_pos (a 0).2 (a 1).2⟩
  let productNext : PositiveSide → PositiveSide → PositiveSide :=
    fun c t => ⟨(c : ℝ) * (t : ℝ), mul_pos c.2 t.2⟩
  let originalSide : SideLengthMap 2 :=
    fun a => ⟨((a 0 : ℝ) * (a 1 : ℝ)) ^ (1 / 2 : ℝ),
      Real.rpow_pos_of_pos (mul_pos (a 0).2 (a 1).2) _⟩
  let originalNext : PositiveSide → PositiveSide → PositiveSide :=
    fun c t => ⟨(c : ℝ) ^ (2 / 3 : ℝ) * (t : ℝ) ^ (1 / 3 : ℝ),
      mul_pos (Real.rpow_pos_of_pos c.2 _) (Real.rpow_pos_of_pos t.2 _)⟩
  Monotone productSide ∧ Monotone (Function.uncurry productNext) ∧
    soriaSideLengths = twoDependentSideLengths productSide productNext ∧
    Monotone originalSide ∧ Monotone (Function.uncurry originalNext) ∧
    originalSoriaSideLengths = twoDependentSideLengths originalSide originalNext

/-- For the two Soria families in four scalar coordinates, the strong power
is exactly two and the endpoint power belongs to `[1, 3/2]` in Lebesgue
measure. The upper bounds also hold for rectangular weights. -/
def ContinuousSoriaExamples : Prop :=
  (∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ S : Set (Fin 4 → ℝ), S = soriaSideLengths ∨ S = originalSoriaSideLengths →
      let E := scaleRectangles (d := fun _ : Fin 4 => 1) S
      StrongEstimate volume openRectangle E 2 C ∧
        StrongGrowthLowerBound volume openRectangle E 2 c ∧
        EndpointEstimate volume openRectangle E (3 / 2) C ∧
        EndpointPowerLowerBound volume openRectangle E 1) ∧
  (∀ s A : ℝ, 1 < s → ∃ C > (0 : ℝ),
    ∀ w : Point (fun _ : Fin 4 => 1) → ℝ, IsWeight w → ApBound s A w →
    ∀ S : Set (Fin 4 → ℝ), S = soriaSideLengths ∨ S = originalSoriaSideLengths →
      let E := scaleRectangles (d := fun _ : Fin 4 => 1) S
      StrongEstimate (weightedMeasure w) openRectangle E 2 C ∧
        EndpointEstimate (weightedMeasure w) openRectangle E (3 / 2) C)

/-- Adjoining a free final side to either Soria family gives sharp strong
power three and sharp endpoint power two in Lebesgue measure. -/
def ContinuousSoriaIndependentExamples : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ S : Set (Fin 4 → ℝ), S = soriaSideLengths ∨ S = originalSoriaSideLengths →
      let E := scaleRectangles (d := fun _ : Fin 5 => 1) (adjoinSideLength S)
      StrongEstimate volume openRectangle E 3 C ∧
        StrongGrowthLowerBound volume openRectangle E 3 c ∧
        EndpointEstimate volume openRectangle E 2 C ∧
        EndpointPowerLowerBound volume openRectangle E 2

/-- The family with sides `(s,t,u,stu,st²u³)` has strong power three
in Lebesgue measure. Its two endpoint bounds are in `FiveSideEndpointExamples`. -/
def ThreeFreeMonomialStrongBound : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    let E := scaleRectangles (d := fun _ : Fin 5 => 1) threeFreeMonomialSideLengths
    StrongEstimate volume openRectangle E 3 C ∧
      StrongGrowthLowerBound volume openRectangle E 3 c

/-- In a rounded `(s,t,st,(st)²)` family the first two labels determine every
vector in an incomparable set. The labels need only be defined monotonically
on the cubes in each coordinate of the finite pairwise intersecting family. -/
def RoundedOrderedPairLabelBound : Prop :=
  ∀ D : ∀ _ : Fin 4, HalfOpenGrid 1, ∀ T : ℕ,
    let E := roundedRectangles (d := fun _ : Fin 4 => 1) D orderedPairSideLengths
    (∀ H r, LabelCounts.AdmissiblePairwiseLabels E T H r →
      ∀ U : Finset (Fin 4 → Fin (T + 1)), U ⊆ LabelCounts.labelImage r H →
      LabelCounts.IsIncomparable U →
        Set.InjOn (fun v : Fin 4 → Fin (T + 1) => (v 0, v 1)) (U : Set _) ∧
          U.card ≤ 2 * T + 1) ∧
    LabelCounts.pairwiseWidthCount E T ≤ 2 * T + 1

end

end Zygmund.Specification
