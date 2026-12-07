module

public import Zygmund.FixedFamily.HalfOpen.RectangleFamilies
public import Zygmund.Counting.FiniteFamilies.FixedFamily
public import Zygmund.Weights.Definitions
public import Zygmund.FixedFamily.Exhaustion.StrongRange

/-!
# Measurability and finite exhaustion of maximal operators

This module formalizes the measurability properties and finite-subfamily reduction
for maximal operators,
shadows, and overlap functions associated with countable measurable families or arbitrary
families of open sets on `Point d`:

* **Shadows and overlaps:** For an arbitrary (possibly uncountable) family of open sets,
  the shadow `setShadow S G` is open and every strict superlevel set `{x | t < setOverlap S G x}`
  is open (as a union of finite intersections of open members), so both are Borel measurable.
  Countable families of measurable sets likewise have measurable shadows and overlaps.
* **Maximal operators:** For an arbitrary family of open sets, every strict superlevel set
  `{x | t < setAverageMaximal μ S E f x}` is open, so `setAverageMaximal μ S E f` is Borel
  measurable for every `f : Point d → ℝ`. Countable families of measurable sets also give
  Borel-measurable maximal functions.
* **Finite exhaustion (the reduction to finite families):** For a countable family or an arbitrary
  family of open sets (via second countability at rational levels), every `f : Point d → ℝ`
  has increasing finite subfamilies `F_n ⊆ E` with `M_{F_n,μ} f ↑ M_{E,μ} f` pointwise.
  Monotone convergence transfers uniform finite-subfamily `L^p(μ)` bounds, full-range strong
  estimates (`1 < p < ∞`), and endpoint estimates to `E`.
* **Coordinate-box (`rectangle R`, lower-open and upper-closed) exhaustion:** Countable
  subfamilies have pointwise exhaustion by increasing `Finset` subfamilies, transferring
  uniform finite `MaximalBound` estimates to `E`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace Zygmund.DyadicFamilies.HalfOpen.Exhaustion.Measurability

open Zygmund.RectangleGeometry
open Zygmund.Endpoint.Specification
open Zygmund.Weighted
open Zygmund.DyadicFamilies.FixedFamily
open Zygmund.DyadicFamilies.HalfOpen.Exhaustion.StrongRange

/-! ## Subfamilies of source rectangle families -/

/-- Any subfamily of a dyadic or open rectangle family (`DyadicOrOpenFamily`, either half-open dyadic
rectangles from a product of grids or open rectangles with cube factors) remains a
`DyadicOrOpenFamily`. -/
public theorem dyadicOrOpenFamily_mono {m : ℕ} {d : Fin m → ℕ}
    {S : Rectangle d → Set (Point d)} {E G : Set (Rectangle d)}
    (h : DyadicOrOpenFamily S E) (hGE : G ⊆ E) :
    DyadicOrOpenFamily S G := by
  rcases h with ⟨rfl, D, hD, hED⟩ | ⟨rfl, hcube⟩
  · exact Or.inl ⟨rfl, D, hD, hGE.trans hED⟩
  · exact Or.inr ⟨rfl, fun R hR => hcube R (hGE hR)⟩

/-- Every dyadic or open rectangle family (`DyadicOrOpenFamily`) is either a countable family of
Borel-measurable sets or a family of open sets. -/
public theorem countable_or_isOpen_of_dyadicOrOpenFamily {m : ℕ} {d : Fin m → ℕ}
    {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)}
    (h : DyadicOrOpenFamily S E) :
    (E.Countable ∧ ∀ R ∈ E, MeasurableSet (S R)) ∨ (∀ R ∈ E, IsOpen (S R)) := by
  rcases h with ⟨rfl, D, -, hED⟩ | ⟨rfl, -⟩
  · exact Or.inl ⟨(FixedFamily.gridRectangles_countable D).mono hED,
      fun R _ => measurableSet_rectangleIco R⟩
  · exact Or.inr fun _ _ => isOpen_interior

/-! ## Openness and Borel measurability of shadows and overlaps -/

/-- The shadow `setShadow S G = ⋃_{R ∈ G} S R` of an arbitrary family of open sets is open. -/
public theorem isOpen_setShadow {m : ℕ} {d : Fin m → ℕ}
    {S : Rectangle d → Set (Point d)} {G : Set (Rectangle d)}
    (hS : ∀ R ∈ G, IsOpen (S R)) :
    IsOpen (setShadow S G) := by
  rw [setShadow_eq_biUnion]
  exact isOpen_biUnion hS

/-- The shadow of a countable family of measurable sets, or of an arbitrary family of open
sets, is Borel measurable. -/
public theorem measurableSet_setShadow_of_countable_or_isOpen {m : ℕ} {d : Fin m → ℕ}
    {S : Rectangle d → Set (Point d)} {G : Set (Rectangle d)}
    (hG : (G.Countable ∧ ∀ R ∈ G, MeasurableSet (S R)) ∨ (∀ R ∈ G, IsOpen (S R))) :
    MeasurableSet (setShadow S G) := by
  rcases hG with ⟨hc, hm⟩ | ho
  · exact measurableSet_setShadow hc hm
  · exact (isOpen_setShadow ho).measurableSet

/-- The shadow of a dyadic or open rectangle family (`DyadicOrOpenFamily`) is Borel measurable. -/
public theorem measurableSet_setShadow_of_dyadicOrOpenFamily {m : ℕ} {d : Fin m → ℕ}
    {S : Rectangle d → Set (Point d)} {G : Set (Rectangle d)}
    (h : DyadicOrOpenFamily S G) :
    MeasurableSet (setShadow S G) := by
  exact measurableSet_setShadow_of_countable_or_isOpen (countable_or_isOpen_of_dyadicOrOpenFamily h)

/-- The overlap function `setOverlap S G = ∑'_{R ∈ G} 1_{S R}` of a countable family of
measurable sets is Borel measurable. -/
public theorem measurable_setOverlap_of_countable {m : ℕ} {d : Fin m → ℕ}
    {S : Rectangle d → Set (Point d)} {G : Set (Rectangle d)}
    (hG : G.Countable) (hS : ∀ R ∈ G, MeasurableSet (S R)) :
    Measurable (setOverlap S G) := by
  have : Countable G := hG.to_subtype
  exact Measurable.tsum fun R => measurable_const.indicator (hS R.1 R.2)

/-- For an arbitrary (possibly uncountable) family of open sets, every strict superlevel set
`{x | t < setOverlap S G x}` is open (as a union of finite intersections of open members). -/
public theorem isOpen_lt_setOverlap {m : ℕ} {d : Fin m → ℕ}
    {S : Rectangle d → Set (Point d)} {G : Set (Rectangle d)}
    (hS : ∀ R ∈ G, IsOpen (S R)) (t : ℝ≥0∞) :
    IsOpen {x | t < setOverlap S G x} := by
  classical
  have heq : {x | t < setOverlap S G x} =
      ⋃ (F : Finset G) (_ : t < (F.card : ℝ≥0∞)), ⋂ R ∈ F, S R.1 := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, exists_prop]
    rw [setOverlap, tsum_eq_iSup_sum, lt_iSup_iff]
    constructor
    · rintro ⟨F, hF⟩
      let Fx : Finset G := F.filter fun R => x ∈ S R.1
      have hsum : ∑ R ∈ F, (S R.1).indicator (fun _ => (1 : ℝ≥0∞)) x = (Fx.card : ℝ≥0∞) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun R _ => ?_
        by_cases hx : x ∈ S R.1 <;> simp [hx]
      exact ⟨Fx, hsum ▸ hF, fun R hR => (Finset.mem_filter.1 hR).2⟩
    · rintro ⟨F, hF, hx⟩
      refine ⟨F, ?_⟩
      have hsum : ∑ R ∈ F, (S R.1).indicator (fun _ => (1 : ℝ≥0∞)) x = (F.card : ℝ≥0∞) := by
        calc ∑ R ∈ F, (S R.1).indicator (fun _ => (1 : ℝ≥0∞)) x
            = ∑ _R ∈ F, (1 : ℝ≥0∞) := Finset.sum_congr rfl fun R hR =>
                indicator_of_mem (hx R hR) _
          _ = (F.card : ℝ≥0∞) := by simp
      rwa [hsum]
  have hopen : ∀ F : Finset G, IsOpen (⋂ R ∈ F, S R.1) := fun F => by
    induction F using Finset.induction_on with
    | empty => simp
    | insert a s _ ih =>
      have : (⋂ R ∈ insert a s, S R.1) = S a.1 ∩ ⋂ R ∈ s, S R.1 := by
        ext y; simp
      rw [this]
      exact (hS a.1 a.2).inter ih
  rw [heq]
  exact isOpen_iUnion fun F => isOpen_iUnion fun _ => hopen F

/-- The overlap function `setOverlap S G` of an arbitrary family of open sets is Borel
measurable. -/
public theorem measurable_setOverlap_of_isOpen {m : ℕ} {d : Fin m → ℕ}
    {S : Rectangle d → Set (Point d)} {G : Set (Rectangle d)}
    (hS : ∀ R ∈ G, IsOpen (S R)) :
    Measurable (setOverlap S G) := by
  classical
  have hnat_lt : ∀ a b : ℕ, (a : ℝ≥0∞) < (b : ℝ≥0∞) ↔ a < b := fun a b => by
    constructor
    · intro h
      by_contra hle
      push Not at hle
      exact not_le_of_gt h (by exact_mod_cast hle)
    · intro h
      have hb : (0 : ℝ) < (b : ℝ) := by exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le a) h
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ENNReal.ofReal_lt_ofReal_iff hb]
      exact_mod_cast h
  have heq : setOverlap S G = fun x => ⨆ n : ℕ,
      {y | (n : ℝ≥0∞) < setOverlap S G y}.indicator (fun _ => ((n + 1 : ℕ) : ℝ≥0∞)) x := by
    funext x
    refine le_antisymm ?_ ?_
    · rw [setOverlap, tsum_eq_iSup_sum]
      refine iSup_le fun F => ?_
      let Fx : Finset G := F.filter fun R => x ∈ S R.1
      have hsum : ∑ R ∈ F, (S R.1).indicator (fun _ => (1 : ℝ≥0∞)) x = (Fx.card : ℝ≥0∞) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun R _ => ?_
        by_cases hx : x ∈ S R.1 <;> simp [hx]
      rw [hsum]
      cases hcard : Fx.card with
      | zero => simp
      | succ n =>
        refine le_iSup_of_le n ?_
        have hlt : (n : ℝ≥0∞) < setOverlap S G x := by
          have hle : ((n + 1 : ℕ) : ℝ≥0∞) ≤ setOverlap S G x := by
            rw [setOverlap, tsum_eq_iSup_sum]
            refine le_iSup_of_le F ?_
            rw [hsum, hcard]
          exact lt_of_lt_of_le ((hnat_lt n (n + 1)).2 (Nat.lt_succ_self n)) hle
        rw [indicator_of_mem (show x ∈ {y | (n : ℝ≥0∞) < setOverlap S G y} from hlt)]
    · refine iSup_le fun n => ?_
      by_cases hx : (n : ℝ≥0∞) < setOverlap S G x
      · rw [indicator_of_mem (show x ∈ {y | (n : ℝ≥0∞) < setOverlap S G y} from hx)]
        rw [setOverlap, tsum_eq_iSup_sum, lt_iSup_iff] at hx
        obtain ⟨F, hF⟩ := hx
        let Fx : Finset G := F.filter fun R => x ∈ S R.1
        have hsum : ∑ R ∈ F, (S R.1).indicator (fun _ => (1 : ℝ≥0∞)) x = (Fx.card : ℝ≥0∞) := by
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun R _ => ?_
          by_cases hR : x ∈ S R.1 <;> simp [hR]
        rw [hsum] at hF
        have hle : n + 1 ≤ Fx.card := Nat.succ_le_of_lt ((hnat_lt n Fx.card).1 hF)
        calc ((n + 1 : ℕ) : ℝ≥0∞) ≤ (Fx.card : ℝ≥0∞) := by exact_mod_cast hle
          _ = ∑ R ∈ F, (S R.1).indicator (fun _ => (1 : ℝ≥0∞)) x := hsum.symm
          _ ≤ setOverlap S G x := by
              rw [setOverlap, tsum_eq_iSup_sum]
              exact le_iSup (fun F : Finset G =>
                ∑ R ∈ F, (S R.1).indicator (fun _ => (1 : ℝ≥0∞)) x) F
      · rw [indicator_of_notMem (show x ∉ {y | (n : ℝ≥0∞) < setOverlap S G y} from hx)]
        exact bot_le
  rw [heq]
  exact Measurable.iSup fun n =>
    measurable_const.indicator (isOpen_lt_setOverlap hS (n : ℝ≥0∞)).measurableSet

/-- The overlap function of a countable family of measurable sets, or of an arbitrary family
of open sets, is Borel measurable. -/
public theorem measurable_setOverlap_of_countable_or_isOpen {m : ℕ} {d : Fin m → ℕ}
    {S : Rectangle d → Set (Point d)} {G : Set (Rectangle d)}
    (hG : (G.Countable ∧ ∀ R ∈ G, MeasurableSet (S R)) ∨ (∀ R ∈ G, IsOpen (S R))) :
    Measurable (setOverlap S G) := by
  rcases hG with ⟨hc, hm⟩ | ho
  · exact measurable_setOverlap_of_countable hc hm
  · exact measurable_setOverlap_of_isOpen ho

/-- The overlap function of a dyadic or open rectangle family (`DyadicOrOpenFamily`) is Borel
measurable. -/
public theorem measurable_setOverlap_of_dyadicOrOpenFamily {m : ℕ} {d : Fin m → ℕ}
    {S : Rectangle d → Set (Point d)} {G : Set (Rectangle d)}
    (h : DyadicOrOpenFamily S G) :
    Measurable (setOverlap S G) := by
  exact measurable_setOverlap_of_countable_or_isOpen (countable_or_isOpen_of_dyadicOrOpenFamily h)

/-! ## Openness and Borel measurability of maximal functions -/

/-- For an arbitrary family of open sets and any Borel measure `μ` and function `f`, every
strict superlevel set `{x | t < setAverageMaximal μ S E f x}` is open. -/
public theorem isOpen_lt_setAverageMaximal {m : ℕ} {d : Fin m → ℕ}
    (μ : Measure (Point d)) {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)}
    (hS : ∀ R ∈ E, IsOpen (S R)) (f : Point d → ℝ) (t : ℝ≥0∞) :
    IsOpen {x | t < setAverageMaximal μ S E f x} := by
  have heq : {x | t < setAverageMaximal μ S E f x} =
      ⋃ R ∈ E, ⋃ (_ : t < (∫⁻ y in S R, ENNReal.ofReal |f y| ∂μ) / μ (S R)), S R := by
    ext x
    simp only [mem_ofPred_eq, lt_setAverageMaximal_iff, mem_iUnion, exists_prop]
    exact ⟨fun ⟨R, hR, hx, hlt⟩ => ⟨R, hR, hlt, hx⟩, fun ⟨R, hR, hlt, hx⟩ => ⟨R, hR, hx, hlt⟩⟩
  rw [heq]
  exact isOpen_biUnion fun R hR => isOpen_iUnion fun _ => hS R hR

/-- For an arbitrary family of open sets and any Borel measure `μ` and function `f`,
`setAverageMaximal μ S E f` is Borel measurable. -/
public theorem measurable_setAverageMaximal_of_isOpen {m : ℕ} {d : Fin m → ℕ}
    (μ : Measure (Point d)) {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)}
    (hS : ∀ R ∈ E, IsOpen (S R)) (f : Point d → ℝ) :
    Measurable (setAverageMaximal μ S E f) := by
  obtain ⟨E₀, hE₀E, hE₀c, heq⟩ := exists_countable_setAverageMaximal_eq (μ := μ) hS f
  have hfun : setAverageMaximal μ S E f = setAverageMaximal μ S E₀ f :=
    funext fun x => (heq x).symm
  rw [hfun]
  exact measurable_setAverageMaximal hE₀c (fun R hR => (hS R (hE₀E hR)).measurableSet) f

/-- For a countable family of measurable sets, or an arbitrary family of open sets,
`setAverageMaximal μ S E f` is Borel measurable for every Borel measure `μ` and every `f`. -/
public theorem measurable_setAverageMaximal_of_countable_or_isOpen {m : ℕ} {d : Fin m → ℕ}
    (μ : Measure (Point d)) {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)}
    (hE : (E.Countable ∧ ∀ R ∈ E, MeasurableSet (S R)) ∨ (∀ R ∈ E, IsOpen (S R)))
    (f : Point d → ℝ) :
    Measurable (setAverageMaximal μ S E f) := by
  rcases hE with ⟨hc, hm⟩ | ho
  · exact measurable_setAverageMaximal hc hm f
  · exact measurable_setAverageMaximal_of_isOpen μ ho f

/-- For a dyadic or open rectangle family (`DyadicOrOpenFamily`), `setAverageMaximal μ S E f` is
Borel measurable. -/
public theorem measurable_setAverageMaximal_of_dyadicOrOpenFamily {m : ℕ} {d : Fin m → ℕ}
    (μ : Measure (Point d)) {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)}
    (h : DyadicOrOpenFamily S E) (f : Point d → ℝ) :
    Measurable (setAverageMaximal μ S E f) := by
  exact measurable_setAverageMaximal_of_countable_or_isOpen μ
    (countable_or_isOpen_of_dyadicOrOpenFamily h) f

/-- For a locally finite Borel measure `μ` and a family satisfying `CountableOrOpenRectangles`,
`setAverageMaximal μ S E f` is `μ`-almost everywhere measurable. -/
public theorem aemeasurable_setAverageMaximal_of_countableOrOpen {m : ℕ} {d : Fin m → ℕ}
    (μ : Measure (Point d)) [IsLocallyFiniteMeasure μ]
    {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)}
    (h : CountableOrOpenRectangles S E) (f : Point d → ℝ) :
    AEMeasurable (setAverageMaximal μ S E f) μ := by
  obtain ⟨hS, hexh⟩ := h.measureData μ
  exact aemeasurable_setAverageMaximal (fun R hR => (hS R hR).1) hexh f

/-! ## Finite exhaustion of operators (the reduction to finite families) -/

/-- Second-countability reduction for open families (the reduction to finite families): for an
arbitrary family of open sets, any Borel measure `μ`, and any `f : Point d → ℝ`, there exists
a countable subfamily `E₀ ⊆ E` with the same maximal function at every point. -/
public theorem exists_countable_subfamily_setAverageMaximal_eq {m : ℕ} {d : Fin m → ℕ}
    (μ : Measure (Point d)) {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)}
    (hS : ∀ R ∈ E, IsOpen (S R)) (f : Point d → ℝ) :
    ∃ E₀ ⊆ E, E₀.Countable ∧
      ∀ x, setAverageMaximal μ S E₀ f x = setAverageMaximal μ S E f x := by
  exact exists_countable_setAverageMaximal_eq (μ := μ) hS f

/-- Pointwise finite exhaustion (the reduction to finite families): for a countable family or an
arbitrary family of open sets, any Borel measure `μ`, and any `f : Point d → ℝ`, there are
increasing finite subfamilies `F_n ⊆ E` with `M_{F_n,μ} f ↑ M_{E,μ} f` at every point. -/
public theorem exists_finite_exhaustion_pointwise {m : ℕ} {d : Fin m → ℕ}
    (μ : Measure (Point d)) {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)}
    (hE : E.Countable ∨ ∀ R ∈ E, IsOpen (S R)) (f : Point d → ℝ) :
    ∃ F : ℕ → Set (Rectangle d), Monotone F ∧ (∀ N, F N ⊆ E ∧ (F N).Finite) ∧
      (∀ x, Monotone fun N => setAverageMaximal μ S (F N) f x) ∧
      ∀ x, setAverageMaximal μ S E f x = ⨆ N, setAverageMaximal μ S (F N) f x := by
  exact exists_monotone_finite_exhaustion_pointwise (μ := μ) hE f

/-- Any countable family or arbitrary family of open sets satisfies `FiniteExhaustion μ S E`. -/
public theorem finiteExhaustion_of_countable_or_isOpen {m : ℕ} {d : Fin m → ℕ}
    (μ : Measure (Point d)) {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)}
    (hE : E.Countable ∨ ∀ R ∈ E, IsOpen (S R)) :
    FiniteExhaustion μ S E := by
  intro f
  obtain ⟨F, hFm, hFE, -, hsup⟩ := exists_finite_exhaustion_pointwise μ hE f
  exact ⟨F, hFm, hFE, ae_of_all _ hsup⟩

/-- Uniform `L^p(μ)` bounds (`p > 0`) over finite subfamilies pass to `E` whenever `E` has
measurable members and satisfies `FiniteExhaustion μ S E`. -/
public theorem strongBound_of_finiteExhaustion {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)}
    (hS : ∀ R ∈ E, MeasurableSet (S R)) (hexh : FiniteExhaustion μ S E)
    {p B : ℝ} (hp : 0 < p) (hfin : ∀ F ⊆ E, F.Finite → StrongBound μ S F p B) :
    StrongBound μ S E p B := by
  intro f hf
  obtain ⟨F, hFm, hFE, hsup⟩ := hexh f
  have hmeas : ∀ N, Measurable (setAverageMaximal μ S (F N) f) := fun N =>
    measurable_setAverageMaximal (hFE N).2.countable (fun R hR => hS R ((hFE N).1 hR)) f
  have hmono : ∀ x, Monotone fun N => setAverageMaximal μ S (F N) f x :=
    fun x _ _ hab => setAverageMaximal_mono (hFm hab) f x
  rw [eLpNorm_congr_ae hsup, eLpNorm_iSup_nat_of_monotone hp hmeas hmono]
  exact iSup_le fun N => hfin (F N) (hFE N).1 (hFE N).2 f hf

/-- Uniform full-range (`1 < p < ∞`) strong estimates over finite subfamilies pass to `E`
whenever `E` has measurable members and satisfies `FiniteExhaustion μ S E`. -/
public theorem fullStrongEstimate_of_finiteExhaustion {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)}
    (hS : ∀ R ∈ E, MeasurableSet (S R)) (hexh : FiniteExhaustion μ S E)
    {β C : ℝ} (hfin : ∀ F ⊆ E, F.Finite → FullStrongEstimate μ S F β C) :
    FullStrongEstimate μ S E β C := by
  intro p hp
  exact strongBound_of_finiteExhaustion hS hexh (by linarith) fun F hFE hF => hfin F hFE hF p hp

/-- Uniform endpoint estimates over finite subfamilies pass to `E` whenever `E` satisfies
`FiniteExhaustion μ S E`. -/
public theorem endpointEstimate_of_finiteExhaustion {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)}
    (hexh : FiniteExhaustion μ S E)
    {α C : ℝ} (hfin : ∀ F ⊆ E, F.Finite → EndpointEstimate μ S F α C) :
    EndpointEstimate μ S E α C := by
  intro f hf lam hlam
  obtain ⟨F, hFm, hFE, hsup⟩ := hexh f
  have hae : {x | ENNReal.ofReal lam < setAverageMaximal μ S E f x} =ᵐ[μ]
      ⋃ N, {x | ENNReal.ofReal lam < setAverageMaximal μ S (F N) f x} := by
    filter_upwards [hsup] with x hx
    rw [hx, mem_iUnion, lt_iSup_iff]
    rfl
  have hmonoset : Monotone fun N =>
      {x | ENNReal.ofReal lam < setAverageMaximal μ S (F N) f x} :=
    fun _ _ hab x hx => lt_of_lt_of_le hx (setAverageMaximal_mono (hFm hab) f x)
  rw [measure_congr hae, hmonoset.measure_iUnion]
  exact iSup_le fun N => hfin (F N) (hFE N).1 (hFE N).2 f hf lam hlam

/-- Uniform `L^p(μ)` bounds (`p > 0`) over finite subfamilies pass to `E` for a countable
family of measurable sets or an arbitrary family of open sets (the reduction to finite families). -/
public theorem strongBound_of_finite {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)}
    (hE : (E.Countable ∧ ∀ R ∈ E, MeasurableSet (S R)) ∨ (∀ R ∈ E, IsOpen (S R)))
    {p B : ℝ} (hp : 0 < p) (hfin : ∀ F ⊆ E, F.Finite → StrongBound μ S F p B) :
    StrongBound μ S E p B := by
  rcases hE with ⟨hc, hm⟩ | ho
  · exact FixedFamily.strongBound_of_finite_subfamilies (Or.inl hc) hm hp hfin
  · exact FixedFamily.strongBound_of_finite_subfamilies (Or.inr ho)
      (fun R hR => (ho R hR).measurableSet) hp hfin

/-- Uniform full-range (`1 < p < ∞`) strong estimates over finite subfamilies pass to `E` for
a countable family of measurable sets or an arbitrary family of open sets
(the reduction to finite families). -/
public theorem fullStrongEstimate_of_finite {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)}
    (hE : (E.Countable ∧ ∀ R ∈ E, MeasurableSet (S R)) ∨ (∀ R ∈ E, IsOpen (S R)))
    {β C : ℝ} (hfin : ∀ F ⊆ E, F.Finite → FullStrongEstimate μ S F β C) :
    FullStrongEstimate μ S E β C := by
  intro p hp
  exact strongBound_of_finite hE (by linarith) fun F hFE hF => hfin F hFE hF p hp

/-- Uniform endpoint estimates over finite subfamilies pass to `E` for a countable family or
an arbitrary family of open sets (the reduction to finite families). -/
public theorem endpointEstimate_of_finite {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)}
    (hE : E.Countable ∨ ∀ R ∈ E, IsOpen (S R))
    {α C : ℝ} (hfin : ∀ F ⊆ E, F.Finite → EndpointEstimate μ S F α C) :
    EndpointEstimate μ S E α C := by
  exact FixedFamily.endpointEstimate_of_finite_subfamilies hE hfin

/-- Uniform full-range (`1 < p < ∞`) strong estimates over finite subfamilies pass to any
dyadic or open rectangle family (`DyadicOrOpenFamily`). -/
public theorem fullStrongEstimate_of_finite_dyadicOrOpenFamily {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)}
    (h : DyadicOrOpenFamily S E)
    {β C : ℝ} (hfin : ∀ F ⊆ E, F.Finite → FullStrongEstimate μ S F β C) :
    FullStrongEstimate μ S E β C := by
  exact fullStrongEstimate_of_finite (countable_or_isOpen_of_dyadicOrOpenFamily h) hfin

/-- Uniform endpoint estimates over finite subfamilies pass to any dyadic or open
rectangle family (`DyadicOrOpenFamily`). -/
public theorem endpointEstimate_of_finite_dyadicOrOpenFamily {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)}
    (h : DyadicOrOpenFamily S E)
    {α C : ℝ} (hfin : ∀ F ⊆ E, F.Finite → EndpointEstimate μ S F α C) :
    EndpointEstimate μ S E α C := by
  rcases countable_or_isOpen_of_dyadicOrOpenFamily h with ⟨hc, -⟩ | ho
  · exact endpointEstimate_of_finite (Or.inl hc) hfin
  · exact endpointEstimate_of_finite (Or.inr ho) hfin

/-- Uniform full-range (`1 < p < ∞`) strong estimates over finite subfamilies pass to any
family satisfying `CountableOrOpenRectangles` for a locally finite Borel measure `μ`. -/
public theorem fullStrongEstimate_of_finite_countableOrOpen {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} [IsLocallyFiniteMeasure μ]
    {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)}
    (h : CountableOrOpenRectangles S E)
    {β C : ℝ} (hfin : ∀ F ⊆ E, F.Finite → FullStrongEstimate μ S F β C) :
    FullStrongEstimate μ S E β C := by
  obtain ⟨hS, hexh⟩ := h.measureData μ
  exact fullStrongEstimate_of_finiteExhaustion (fun R hR => (hS R hR).1) hexh hfin

/-- Uniform endpoint estimates over finite subfamilies pass to any family satisfying
`CountableOrOpenRectangles` for a locally finite Borel measure `μ`. -/
public theorem endpointEstimate_of_finite_countableOrOpen {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} [IsLocallyFiniteMeasure μ]
    {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)}
    (h : CountableOrOpenRectangles S E)
    {α C : ℝ} (hfin : ∀ F ⊆ E, F.Finite → EndpointEstimate μ S F α C) :
    EndpointEstimate μ S E α C := by
  exact endpointEstimate_of_finiteExhaustion (h.measureData μ).2 hfin

/-! ## Coordinate-box (`rectangle R`, lower-open and upper-closed) exhaustion -/

/-- Pointwise exhaustion by increasing `Finset` subfamilies for `Weighted.measureMaximal`
over a countable family of coordinate boxes (`rectangle R`, lower-open and upper-closed). -/
public theorem exists_finset_exhaustion_measureMaximal {m : ℕ} {d : Fin m → ℕ}
    (μ : Measure (Point d)) {E : Set (Rectangle d)} (hE : E.Countable) (f : Point d → ℝ) :
    ∃ F : ℕ → Finset (Rectangle d), Monotone F ∧
      (∀ N, (F N : Set (Rectangle d)) ⊆ E) ∧
      (∀ x, Monotone fun N => measureMaximal μ (F N : Set (Rectangle d)) f x) ∧
      ∀ x, measureMaximal μ E f x = ⨆ N, measureMaximal μ (F N : Set (Rectangle d)) f x := by
  classical
  obtain ⟨G, hGm, hGE, hmono, hsup⟩ :=
    exists_finite_exhaustion_pointwise (S := rectangle) μ (Or.inl hE) f
  refine ⟨fun N => (hGE N).2.toFinset, ?_, ?_, ?_, ?_⟩
  · intro N M hNM R hR
    rw [Set.Finite.mem_toFinset] at hR ⊢
    exact hGm hNM hR
  · intro N
    rw [(hGE N).2.coe_toFinset]
    exact (hGE N).1
  · intro x N M hNM
    change setAverageMaximal μ rectangle ((hGE N).2.toFinset : Set (Rectangle d)) f x ≤
      setAverageMaximal μ rectangle ((hGE M).2.toFinset : Set (Rectangle d)) f x
    rw [(hGE N).2.coe_toFinset, (hGE M).2.coe_toFinset]
    exact hmono x hNM
  · intro x
    change setAverageMaximal μ rectangle E f x =
      ⨆ N, setAverageMaximal μ rectangle ((hGE N).2.toFinset : Set (Rectangle d)) f x
    rw [hsup x]
    exact iSup_congr fun N => by rw [(hGE N).2.coe_toFinset]

/-- Uniform finite-subfamily `MaximalBound` estimates (`p > 0`) pass to any countable family
of coordinate boxes (`rectangle R`, lower-open and upper-closed). -/
public theorem maximalBound_of_finset {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {E : Set (Rectangle d)} (hE : E.Countable)
    {p B : ℝ} (hp : 0 < p)
    (hfin : ∀ F : Finset (Rectangle d), (F : Set (Rectangle d)) ⊆ E →
      MaximalBound μ (F : Set (Rectangle d)) p B) :
    MaximalBound μ E p B := by
  intro f hf
  exact Zygmund.DyadicFamilies.LabelCounting.ZeroPower.eLpNorm_measureMaximal_le_of_finset hE hp
    fun F hF => hfin F hF f hf

end Zygmund.DyadicFamilies.HalfOpen.Exhaustion.Measurability
