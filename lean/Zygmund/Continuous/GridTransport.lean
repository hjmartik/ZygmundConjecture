module

public import Zygmund.Continuous.Zygmund
public import Zygmund.DyadicFamilies.Containment
public import Zygmund.Slicing.Statements
public import Zygmund.FixedFamily.Forward
public import Zygmund.Endpoint.ShiftedGrid
public import Zygmund.Endpoint.BoundaryConvention

/-!
# Shifted grids, boundary conventions and sign classes

The continuous comparison with dyadic families (the transfer of dyadic maximal estimates) uses the rounded families
`𝓔^τ(S)` of the shifted grids `𝒟_τ`, with the `[lower, upper)` rectangles `rectangleIco` and the
sign classes `SignedWeaklyIncomparable`, `ExcludesPattern` of `Zygmund/Continuous/PrescribedCover.lean`.
The dyadic estimates are stated for families of a product `D` of `CubeGrid`s,
with the `(lower, upper]` rectangles `rectangle` and strict inclusion of the boxes. This file
identifies the two formulations.

* The cubes of `Endpoint.shiftedGrid τᵢ` are the shifted cubes, so `𝒟_τ` is
  `gridRectangles (fun i => shiftedGrid (τ i))` and in particular a countable family.
* Inclusion and intersection of boxes depend only on their corners: `[lower, upper)` cubes
  are strictly nested exactly when the `(lower, upper]` boxes are, and two `[lower, upper)`
  rectangles intersect exactly when the `(lower, upper]` rectangles do. Hence the sign classes
  of the two formulations coincide.
* For `μ ≪ dx`, in particular for `dμ = ϱ dx`, the boundaries are `μ`-null. For a countable
  family the maximal functions over the `[lower, upper)` and the `(lower, upper]` rectangles
  agree `μ`-almost everywhere, so the endpoint and strong estimates hold for one convention
  exactly when they hold for the other, with the same constants.
-/

open BoxIntegral MeasureTheory
open scoped ENNReal

public section

namespace Zygmund.DyadicFamilies.Continuous

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification

variable {m : ℕ} {d : Fin m → ℕ}

/-! ## The shifted grids -/

/-- The rectangles `𝒟_τ` of the shifted grids are the products of cubes of the grids
`Endpoint.shiftedGrid (τ i)` (the dyadic covering at a prescribed scale), at independent scales. -/
theorem shiftedRectangles_eq_gridRectangles (tau : ∀ i, Fin (d i) → Fin 3) :
    shiftedRectangles tau = gridRectangles fun i => Endpoint.shiftedGrid (tau i) :=
  rfl

/-- The rectangles of the shifted grids form a countable family. -/
theorem shiftedRectangles_countable (tau : ∀ i, Fin (d i) → Fin 3) :
    (shiftedRectangles tau).Countable := by
  rw [shiftedRectangles_eq_gridRectangles]
  exact FixedFamily.gridRectangles_countable _

/-! ## Inclusion and intersection in the two boundary conventions -/

/-- Strict inclusion of `[lower, upper)` cubes is strict inclusion of the `(lower, upper]` boxes
with the same corners. -/
theorem cubeIco_ssubset_iff_coe {k : ℕ} {Q R : Box (Fin k)} :
    cubeIco Q ⊂ cubeIco R ↔ (Q : Set (Fin k → ℝ)) ⊂ R := by
  rw [_root_.Zygmund.DyadicFamilies.cubeIco_ssubset_iff, _root_.Zygmund.DyadicFamilies.coe_ssubset_coe_iff]

/-- Two `[lower, upper)` rectangles intersect exactly when the `(lower, upper]` rectangles with
the same corners intersect: both mean that the factors overlap in every scalar coordinate. -/
theorem rectangleIco_inter_nonempty_iff (I J : Rectangle d) :
    (rectangleIco I ∩ rectangleIco J).Nonempty ↔ (rectangle I ∩ rectangle J).Nonempty := by
  change _root_.Zygmund.DyadicFamilies.RectanglesIntersect I J ↔ _
  rw [_root_.Zygmund.DyadicFamilies.rectanglesIntersect_iff, _root_.Zygmund.DyadicFamilies.rectangle_inter_nonempty_iff]
  simp only [_root_.Zygmund.DyadicFamilies.cubeIco_inter_nonempty_iff_coe]

/-- The sign `σ` realized by `I` against `J` in coordinate `i`, in terms of the
`(lower, upper]` boxes. -/
theorem realizesSign_iff_coe (I J : Rectangle d) (i : Fin m) (σ : Bool) :
    RealizesSign I J i σ ↔
      if σ then (I i : Set (Fin (d i) → ℝ)) ⊂ (J i : Set (Fin (d i) → ℝ))
      else (J i : Set (Fin (d i) → ℝ)) ⊂ (I i : Set (Fin (d i) → ℝ)) := by
  unfold RealizesSign
  cases σ <;> simp only [Bool.false_eq_true, ↓reduceIte, cubeIco_ssubset_iff_coe]

/-! ## Sign classes -/

/-- `ExcludesPattern T σ G`, stated with the `[lower, upper)` rectangles, is the same exclusion
stated with the `(lower, upper]` rectangles, in the form used by the grid estimates. -/
theorem excludesPattern_iff_rectangle {T : Set (Fin m)} {σ : Fin m → Bool}
    {G : Set (Rectangle d)} :
    ExcludesPattern T σ G ↔
      ∀ I ∈ G, ∀ J ∈ G, (rectangle I ∩ rectangle J).Nonempty →
        ¬ ∀ i ∈ T, if σ i then (I i : Set (Fin (d i) → ℝ)) ⊂ (J i : Set (Fin (d i) → ℝ))
          else (J i : Set (Fin (d i) → ℝ)) ⊂ (I i : Set (Fin (d i) → ℝ)) := by
  unfold ExcludesPattern
  simp only [rectangleIco_inter_nonempty_iff, realizesSign_iff_coe]

/-- The exclusion on every `k + 1` coordinates, stated with the `[lower, upper)` rectangles, is
the hypothesis of the grid strong estimate from projection exclusions `DyadicProjectionStrongBound`, stated with the
`(lower, upper]` rectangles. -/
theorem excludesOnEverySubset_iff_rectangle {k : ℕ} {G : Set (Rectangle d)} :
    ExcludesOnEverySubset k G ↔
      ∀ T : Finset (Fin m), T.card = k + 1 → ∃ σ : Fin m → Bool,
        ∀ I ∈ G, ∀ J ∈ G, (rectangle I ∩ rectangle J).Nonempty →
          ¬ ∀ i ∈ T, if σ i then (I i : Set (Fin (d i) → ℝ)) ⊂ (J i : Set (Fin (d i) → ℝ))
            else (J i : Set (Fin (d i) → ℝ)) ⊂ (I i : Set (Fin (d i) → ℝ)) := by
  unfold ExcludesOnEverySubset
  simp only [excludesPattern_iff_rectangle, Finset.mem_coe]

/-- Two rectangles that are strictly nested in every factor, in either direction, intersect. -/
theorem rectangleIco_inter_nonempty_of_ssubset {I J : Rectangle d} {P : Set (Fin m)}
    (hP : ∀ i ∈ P, (I i : Set (Fin (d i) → ℝ)) ⊂ (J i : Set (Fin (d i) → ℝ)))
    (hN : ∀ i ∈ Pᶜ, (J i : Set (Fin (d i) → ℝ)) ⊂ (I i : Set (Fin (d i) → ℝ))) :
    (rectangleIco I ∩ rectangleIco J).Nonempty := by
  refine _root_.Zygmund.DyadicFamilies.rectanglesIntersect_of_le_or_le fun i => ?_
  by_cases hi : i ∈ P
  · exact Or.inl (_root_.Zygmund.DyadicFamilies.coe_ssubset_coe_iff.1 (hP i hi)).le
  · exact Or.inr (_root_.Zygmund.DyadicFamilies.coe_ssubset_coe_iff.1 (hN i hi)).le

/-- Weak incomparability with signs `(P₊, P₋)`, `P₊ = {i | σ i}`, in the formulation of this
section (no intersecting pair realizes `σ`) is the formulation of the slicing theorem (no pair
has `Iⁱ ⊊ Jⁱ` on `P₊` and `Jⁱ ⊊ Iⁱ` on `P₋`). A pair realizing all the strict signs is nested
in every factor and therefore intersects, so the intersection requirement is no restriction. -/
theorem signedWeaklyIncomparable_iff_slicing {σ : Fin m → Bool} {G : Set (Rectangle d)} :
    SignedWeaklyIncomparable σ G ↔ Slicing.SignedWeaklyIncomparable {i | σ i = true} G := by
  unfold SignedWeaklyIncomparable Slicing.SignedWeaklyIncomparable
  have hP : (∃ i, σ i = true) ↔ ({i | σ i = true} : Set (Fin m)).Nonempty := Iff.rfl
  have hN : (∃ i, σ i = false) ↔ ({i | σ i = true} : Set (Fin m))ᶜ.Nonempty := by
    simp [Set.Nonempty]
  rw [hP, hN]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro h I hI J hJ ⟨h₁, h₂⟩
    refine h I hI J hJ (rectangleIco_inter_nonempty_of_ssubset h₁ h₂) fun i _ => ?_
    rw [realizesSign_iff_coe]
    cases hσ : σ i
    · exact h₂ i (by simp [hσ])
    · exact h₁ i hσ
  · rintro h I hI J hJ - hsign
    refine h I hI J hJ ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have hi' : σ i = true := hi
      have := (realizesSign_iff_coe I J i (σ i)).1 (hsign i (Set.mem_univ i))
      simpa [hi'] using this
    · have hi' : ¬ σ i = true := hi
      have := (realizesSign_iff_coe I J i (σ i)).1 (hsign i (Set.mem_univ i))
      simpa [hi'] using this

/-- The sign groups `({j}ᶜ, {j})` of the weighted dyadic Zygmund endpoint: `σ i = true` exactly for `i ≠ j`. -/
theorem signedWeaklyIncomparable_singleton_iff_slicing {n : ℕ} {d : Fin (n + 1) → ℕ}
    {j : Fin (n + 1)} {G : Set (Rectangle d)} :
    SignedWeaklyIncomparable (fun i => decide (i ≠ j)) G ↔
      Slicing.SignedWeaklyIncomparable ({j}ᶜ) G := by
  rw [signedWeaklyIncomparable_iff_slicing]
  have h : {i | decide (i ≠ j) = true} = ({j}ᶜ : Set (Fin (n + 1))) := by
    ext i
    simp
  rw [h]

/-! ## The containment classes of the dyadic containment conditions

The classes of the dyadic containment conditions are also defined in `Zygmund.DyadicFamilies.Containment`, with
signs in `SignType` and the same `[lower, upper)` cubes. A Boolean sign `true` (`+`) is the sign
`1` and `false` (`-`) is the sign `-1`. -/

/-- The comparison sign of `I` against `J` in coordinate `i` is the strict sign given by `b`
exactly when `I` realizes `b` against `J` there. -/
theorem factorSign_eq_iff_realizesSign (I J : Rectangle d) (i : Fin m) (b : Bool) :
    _root_.Zygmund.DyadicFamilies.factorSign I J i = (if b then 1 else -1) ↔ RealizesSign I J i b := by
  unfold _root_.Zygmund.DyadicFamilies.factorSign RealizesSign _root_.Zygmund.DyadicFamilies.FactorSSubset
  by_cases h₁ : cubeIco (I i) ⊂ cubeIco (J i)
  · have h₂ : ¬ cubeIco (J i) ⊂ cubeIco (I i) := fun h => h₁.asymm h
    cases b <;> simp [h₁, h₂]
  · by_cases h₂ : cubeIco (J i) ⊂ cubeIco (I i)
    · cases b <;> simp [h₁, h₂]
    · cases b <;> simp [h₁, h₂]

/-- An exclusion on every set of `k + 1` coordinates in the formulation of the continuous estimates is the
exclusion `ExcludesOnSubsets` of the dyadic containment conditions, with the strict pattern `+ ↦ 1`, `- ↦ -1`. -/
theorem excludesOnSubsets_of_excludesOnEverySubset {k : ℕ} {G : Set (Rectangle d)}
    (h : ExcludesOnEverySubset k G) : _root_.Zygmund.DyadicFamilies.ExcludesOnSubsets G k := by
  intro A hA
  obtain ⟨σ, hσ⟩ := h A hA
  refine ⟨fun i => if σ i then 1 else -1, fun i _ => ?_, ?_⟩
  · dsimp only
    split_ifs <;> decide
  intro I hI J hJ hIJ hsign
  exact hσ I hI J hJ hIJ fun i hi =>
    (factorSign_eq_iff_realizesSign I J i (σ i)).1 (hsign i (Finset.mem_coe.1 hi))

/-- Coupled weak incomparability in the formulation of the continuous estimates (each ordered triple taken from
the order `[0, 2, 3, 1]`) is coupled weak incomparability of the dyadic containment conditions (each triple of increasing
positions of `coupledOrder`). -/
theorem coupledWeaklyIncomparable_dyadicClasses {d : Fin 4 → ℕ} {G : Set (Rectangle d)}
    (h : CoupledWeaklyIncomparable G) : _root_.Zygmund.DyadicFamilies.CoupledWeaklyIncomparable G := by
  intro a b c hab hbc hc I hI J hJ hIJ hsign
  have hc4 : c < 4 := hc
  -- The coordinates at three increasing positions of `[0, 2, 3, 1]` form a sublist of it, and
  -- the alternating pattern is `-` exactly at the middle one.
  have key : ∀ (a b c : ℕ) (hab : a < b) (hbc : b < c) (hc : c < _root_.Zygmund.DyadicFamilies.coupledOrder.length),
      [_root_.Zygmund.DyadicFamilies.coupledOrder[a], _root_.Zygmund.DyadicFamilies.coupledOrder[b], _root_.Zygmund.DyadicFamilies.coupledOrder[c]].Sublist
        [0, 2, 3, 1] := by
    intro a b c hab hbc hc
    have hc4 : c < 4 := hc
    interval_cases c <;> interval_cases b <;> interval_cases a <;>
      simp only [_root_.Zygmund.DyadicFamilies.coupledOrder, List.getElem_cons_succ, List.getElem_cons_zero] <;> decide
  refine h _ _ _ (key a b c hab hbc hc) I hI J hJ hIJ fun i hi => ?_
  have hi' : i ∈ ({_root_.Zygmund.DyadicFamilies.coupledOrder[a], _root_.Zygmund.DyadicFamilies.coupledOrder[b],
      _root_.Zygmund.DyadicFamilies.coupledOrder[c]} : Finset (Fin 4)) := by
    rcases hi with h | h | h <;> subst h
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hs := hsign i hi'
  rw [← factorSign_eq_iff_realizesSign]
  rw [hs]
  unfold _root_.Zygmund.DyadicFamilies.alternatingPattern
  by_cases hb : i = _root_.Zygmund.DyadicFamilies.coupledOrder[b]
  · simp [hb]
  · simp [hb]

/-! ## The conclusions of the label-count theorem

The counting principle for geometric maximal operators (`LabelCounting.LabelCountEndpoint`, `LabelCountStrong`) is stated with the
maximal function `Weighted.measureMaximal` over the `(lower, upper]` rectangles. -/

/-- The endpoint estimate over the `(lower, upper]` rectangles is the conclusion of the endpoint
part of the label-count theorem. -/
theorem endpointBound_rectangle_iff_measureMaximal (μ : Measure (Point d))
    (G : Set (Rectangle d)) (α C : ℝ) :
    EndpointBound μ rectangle G α C ↔
      ∀ f : Point d → ℝ, LocallyIntegrable f μ → ∀ lam : ℝ, 0 < lam →
        μ {x | ENNReal.ofReal lam < Weighted.measureMaximal μ G f x} ≤
          ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (|f x| / lam *
            Real.log (Real.exp 1 + |f x| / lam) ^ α) ∂μ :=
  Iff.rfl

/-! ## Boundary conventions for absolutely continuous measures -/

section Boundary

variable {μ : Measure (Point d)}

/-- For `μ ≪ dx` and a countable family, the maximal functions over the `[lower, upper)` and
the `(lower, upper]` rectangles agree `μ`-almost everywhere: off the countable union of the
null boundary differences, a point lies in `rectangleIco R` exactly when it lies in
`rectangle R`, and the two `μ`-averages over `R` coincide. -/
theorem setAverageMaximal_rectangleIco_ae_eq (hμ : μ ≪ volume) {G : Set (Rectangle d)}
    (hG : G.Countable) (f : Point d → ℝ) :
    setAverageMaximal μ rectangleIco G f =ᵐ[μ] setAverageMaximal μ rectangle G f := by
  have h : ∀ᵐ x ∂μ, ∀ R ∈ G, (x ∈ rectangleIco R ↔ x ∈ rectangle R) := by
    rw [ae_ball_iff hG]
    intro R _
    filter_upwards [Endpoint.rectangleIco_ae_eq_rectangle hμ R] with x hx
    exact hx
  filter_upwards [h] with x hx
  unfold setAverageMaximal
  refine iSup_congr fun R => iSup_congr fun hR => ?_
  rw [Endpoint.average_rectangleIco hμ R f]
  exact iSup_congr_Prop (hx R hR) fun _ => rfl

/-- The same identification with the maximal function `M_{G,μ}` for the density measure and the
label counts, defined with the `(lower, upper]` rectangles. -/
theorem setAverageMaximal_rectangleIco_ae_eq_measureMaximal (hμ : μ ≪ volume)
    {G : Set (Rectangle d)} (hG : G.Countable) (f : Point d → ℝ) :
    setAverageMaximal μ rectangleIco G f =ᵐ[μ] Weighted.measureMaximal μ G f :=
  setAverageMaximal_rectangleIco_ae_eq hμ hG f

/-- For `μ ≪ dx` and a countable family, the logarithmic endpoint inequality holds for the `[lower, upper)`
rectangles exactly when it holds for the `(lower, upper]` rectangles, with the same power and
constant: the two level sets differ by a `μ`-null set. -/
theorem endpointBound_rectangleIco_iff (hμ : μ ≪ volume) {G : Set (Rectangle d)}
    (hG : G.Countable) {α C : ℝ} :
    EndpointBound μ rectangleIco G α C ↔ EndpointBound μ rectangle G α C := by
  unfold EndpointBound
  simp only [measure_congr (Endpoint.setAverageMaximal_levelSet_Ico_ae_eq hμ hG _ _)]

/-- For `μ ≪ dx` and a countable family, the strong bound with power growth in p′ holds for the `[lower, upper)`
rectangles exactly when it holds for the `(lower, upper]` rectangles, with the same power and
constant: the two maximal functions agree `μ`-almost everywhere. -/
theorem strongBound_rectangleIco_iff (hμ : μ ≪ volume) {G : Set (Rectangle d)}
    (hG : G.Countable) {β C : ℝ} :
    StrongBound μ rectangleIco G β C ↔ StrongBound μ rectangle G β C := by
  have key : ∀ (f : Point d → ℝ) (p : ℝ≥0∞),
      eLpNorm (setAverageMaximal μ rectangleIco G f) p μ =
        eLpNorm (setAverageMaximal μ rectangle G f) p μ :=
    fun f p => eLpNorm_congr_ae (setAverageMaximal_rectangleIco_ae_eq hμ hG f)
  unfold StrongBound
  simp only [key]

end Boundary

/-- A weighted measure `dμ = ϱ dx` is absolutely continuous with respect to Lebesgue measure. -/
theorem weightedMeasure_absolutelyContinuous (w : Point d → ℝ) :
    Weighted.weightedMeasure w ≪ volume :=
  withDensity_absolutelyContinuous _ _

/-- For a weight `ϱ` and a family of a product of grids, the endpoint estimate with respect to
`dμ = ϱ dx` is the same for the `[lower, upper)` and the `(lower, upper]` rectangles. -/
theorem endpointBound_rectangleIco_iff_of_grid {D : ∀ i, CubeGrid (d i)} {G : Set (Rectangle d)}
    (hG : G ⊆ gridRectangles D) (w : Point d → ℝ) {α C : ℝ} :
    EndpointBound (Weighted.weightedMeasure w) rectangleIco G α C ↔
      EndpointBound (Weighted.weightedMeasure w) rectangle G α C :=
  endpointBound_rectangleIco_iff (weightedMeasure_absolutelyContinuous w)
    ((FixedFamily.gridRectangles_countable D).mono hG)

/-- For a weight `ϱ` and a family of a product of grids, the strong estimate with respect to
`dμ = ϱ dx` is the same for the `[lower, upper)` and the `(lower, upper]` rectangles. -/
theorem strongBound_rectangleIco_iff_of_grid {D : ∀ i, CubeGrid (d i)} {G : Set (Rectangle d)}
    (hG : G ⊆ gridRectangles D) (w : Point d → ℝ) {β C : ℝ} :
    StrongBound (Weighted.weightedMeasure w) rectangleIco G β C ↔
      StrongBound (Weighted.weightedMeasure w) rectangle G β C :=
  strongBound_rectangleIco_iff (weightedMeasure_absolutelyContinuous w)
    ((FixedFamily.gridRectangles_countable D).mono hG)

end Zygmund.DyadicFamilies.Continuous
