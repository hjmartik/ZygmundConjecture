module

public import Zygmund.Continuous.PrescribedCover
public import Zygmund.Continuous.Comparison
public import Zygmund.Continuous.FreeScaleLower

/-!
# Signed exclusion for continuous Zygmund graphs

This file contains the monotonicity argument behind the dyadic Zygmund families
(the one monotone relation) and the proof of the maximal estimates for separately monotone maps, carried out on real
scales.

The proof of the maximal estimates for separately monotone maps takes `S = {(s, φ(s))}`, so that `𝓡(S) = 𝓡_φ`.
The graph tuples exclude the strict pattern with the prescribed input signs and a minus sign in
the last coordinate. By `roundedStrictOrder`, every strict sign pattern of an intersecting pair
of `𝓔^τ(S)` is realized by two tuples of `S`, so each rounded family is signed weakly
incomparable with the same groups. the dyadic estimate on each `𝓔^τ(S)` and the transfer after
the transfer of dyadic maximal estimates give the estimate for `𝓡_φ`. With a singleton group `{j}` the sign
groups are exchanged when needed, which interchanges `I` and `J`. The Lebesgue lower bound uses
the completions `(2^a, φ(2^a))` of the dyadic free scales.

Let `φ` be a scale function of `n` positive free scales which is nondecreasing in each
variable `i ∈ P` and nonincreasing in each variable `i ∉ P`. If every free scale moves
weakly in the direction allowed by its sign group, then `φ` moves weakly upward:
change one free coordinate at a time. Consequently the graph tuples
`(s, φ s)` exclude the strict pattern with `+` on `P`, `-` off `P`, and `-` on the
dependent coordinate.

For two tuples `x y`, coordinate `k` realizes `+` if `x k < y k` and `-` if
`y k < x k`.
-/

public section

namespace Zygmund.DyadicFamilies.Continuous

variable {n : ℕ}

/-- Changing one free coordinate at a time: if `φ` is nondecreasing in the variables
`i ∈ P` and nonincreasing in the variables `i ∉ P`, and the free scales satisfy
`s i ≤ t i` for `i ∈ P` and `t i ≤ s i` for `i ∉ P`, then `φ s ≤ φ t`. -/
theorem scale_function_le_of_signed_le
    {φ : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)} {P : Set (Fin n)}
    (hP : ∀ i ∈ P, ∀ s t : Fin n → Set.Ioi (0 : ℝ),
      (∀ j, j ≠ i → s j = t j) → s i ≤ t i → φ s ≤ φ t)
    (hN : ∀ i ∉ P, ∀ s t : Fin n → Set.Ioi (0 : ℝ),
      (∀ j, j ≠ i → s j = t j) → s i ≤ t i → φ t ≤ φ s)
    {s t : Fin n → Set.Ioi (0 : ℝ)}
    (hs : ∀ i ∈ P, s i ≤ t i) (ht : ∀ i ∉ P, t i ≤ s i) :
    φ s ≤ φ t := by
  classical
  -- The tuple agreeing with `t` on the coordinates in `A` and with `s` elsewhere.
  let u : Finset (Fin n) → Fin n → Set.Ioi (0 : ℝ) :=
    fun A i => if i ∈ A then t i else s i
  have key : ∀ A : Finset (Fin n), φ s ≤ φ (u A) := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp [u]
    | @insert a A ha ih =>
      refine ih.trans ?_
      -- `u A` and `u (insert a A)` differ only in the coordinate `a`.
      have hoff : ∀ j, j ≠ a → u A j = u (insert a A) j := by
        intro j hj
        simp [u, Finset.mem_insert, hj]
      have hA : u A a = s a := by simp [u, ha]
      have hI : u (insert a A) a = t a := by simp [u]
      by_cases haP : a ∈ P
      · exact hP a haP _ _ hoff (by rw [hA, hI]; exact hs a haP)
      · exact hN a haP _ _ (fun j hj => (hoff j hj).symm) (by rw [hA, hI]; exact ht a haP)
  have hu : u Finset.univ = t := by
    funext i
    simp [u]
  simpa [hu] using key Finset.univ

/-- Strict form: when the free scales realize `+` on `P` and `-` off `P`, the dependent
scale cannot strictly decrease. -/
theorem not_scale_function_lt_of_signed_lt
    {φ : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)} {P : Set (Fin n)}
    (hP : ∀ i ∈ P, ∀ s t : Fin n → Set.Ioi (0 : ℝ),
      (∀ j, j ≠ i → s j = t j) → s i ≤ t i → φ s ≤ φ t)
    (hN : ∀ i ∉ P, ∀ s t : Fin n → Set.Ioi (0 : ℝ),
      (∀ j, j ≠ i → s j = t j) → s i ≤ t i → φ t ≤ φ s)
    {s t : Fin n → Set.Ioi (0 : ℝ)}
    (hs : ∀ i ∈ P, s i < t i) (ht : ∀ i ∉ P, t i < s i) :
    ¬ φ t < φ s :=
  not_lt.mpr (scale_function_le_of_signed_le hP hN
    (fun i hi => (hs i hi).le) (fun i hi => (ht i hi).le))

/-- Signed exclusion for Zygmund graphs on real scales (the argument of
the one monotone relation and of the maximal estimates for separately monotone maps). No two graph tuples
`(s, φ s)`, `(t, φ t)` realize `+` on the coordinates of `P`, `-` on the remaining free
coordinates, and `-` on the dependent last coordinate. -/
theorem graph_not_signed
    {φ : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)} {P : Set (Fin n)}
    (hP : ∀ i ∈ P, ∀ s t : Fin n → Set.Ioi (0 : ℝ),
      (∀ j, j ≠ i → s j = t j) → s i ≤ t i → φ s ≤ φ t)
    (hN : ∀ i ∉ P, ∀ s t : Fin n → Set.Ioi (0 : ℝ),
      (∀ j, j ≠ i → s j = t j) → s i ≤ t i → φ t ≤ φ s)
    (s t : Fin n → Set.Ioi (0 : ℝ)) :
    ¬ ∀ k : Fin (n + 1),
      (k ∈ Fin.castSucc '' P → (Fin.snoc (fun i => (s i : ℝ)) (φ s : ℝ) : Fin (n + 1) → ℝ) k < (Fin.snoc (fun i => (t i : ℝ)) (φ t : ℝ) : Fin (n + 1) → ℝ) k) ∧
      (k ∉ Fin.castSucc '' P → (Fin.snoc (fun i => (t i : ℝ)) (φ t : ℝ) : Fin (n + 1) → ℝ) k < (Fin.snoc (fun i => (s i : ℝ)) (φ s : ℝ) : Fin (n + 1) → ℝ) k) := by
  intro h
  have hs : ∀ i ∈ P, s i < t i := by
    intro i hi
    have := (h i.castSucc).1 ⟨i, hi, rfl⟩
    simpa [Fin.snoc_castSucc] using this
  have ht : ∀ i ∉ P, t i < s i := by
    intro i hi
    have hn : i.castSucc ∉ Fin.castSucc '' P := by
      rintro ⟨j, hj, hji⟩
      exact hi (Fin.castSucc_injective n hji ▸ hj)
    have := (h i.castSucc).2 hn
    simpa [Fin.snoc_castSucc] using this
  have hlast : Fin.last n ∉ Fin.castSucc '' P := by
    rintro ⟨j, -, hj⟩
    exact Fin.castSucc_ne_last j hj
  have hφ : φ t < φ s := by
    have := (h (Fin.last n)).2 hlast
    simpa [Fin.snoc_last] using this
  exact not_scale_function_lt_of_signed_lt hP hN hs ht hφ

/-! ## The graph family and its rounded families -/

open Zygmund.RectangleGeometry Zygmund.Weighted

/-- The family `𝓡(S)` for the graph `S = {(s, φ(s))}` is the Zygmund family `𝓡_φ`. -/
theorem scaleRectangles_graphScales (d : Fin (n + 1) → ℕ)
    (phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)) :
    scaleRectangles (d := d) (graphScales phi) = zygmundRectangles d phi := by
  ext R
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, h⟩
    exact ⟨s, h⟩
  · rintro ⟨s, h⟩
    exact ⟨_, ⟨s, rfl⟩, h⟩

/-- The graph tuples are positive. -/
theorem graphScales_pos (phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)) :
    ∀ u ∈ graphScales phi, ∀ i, 0 < u i := by
  rintro _ ⟨s, rfl⟩ i
  dsimp only
  cases i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    exact (phi s).2
  | cast a =>
    rw [Fin.snoc_castSucc]
    exact (s a).2

/-- The rounded families consist of cubes of the shifted grids `𝒟_τ`. -/
theorem roundedFamily_subset_shiftedRectangles {m : ℕ} {d : Fin m → ℕ}
    (tau : ∀ i, Fin (d i) → Fin 3) (S : Set (Fin m → ℝ)) :
    roundedFamily tau S ⊆ shiftedRectangles tau := by
  rintro R ⟨s, -, hs⟩ i
  exact ⟨_, hs i⟩

/-- Interchanging `I` and `J` reverses every sign: a family excluding `σ` excludes the reversed
pattern. -/
theorem ExcludesPattern.not_swap {m : ℕ} {d : Fin m → ℕ} {T : Set (Fin m)} {σ : Fin m → Bool}
    {G : Set (Rectangle d)} (h : ExcludesPattern T σ G) :
    ExcludesPattern T (fun i => !σ i) G := by
  intro I hI J hJ hIJ hsign
  refine h J hJ I hI (by rwa [Set.inter_comm]) fun i hi => ?_
  have hs : RealizesSign I J i (!σ i) := hsign i hi
  revert hs
  unfold RealizesSign
  generalize σ i = b
  cases b <;> simp

/-- The rounded graph families inherit the exclusion of the graph tuples: if `φ` is
nondecreasing in the variables of `P` and nonincreasing in the others, and `σ` is `+` exactly on
the free coordinates in `P`, then no intersecting pair of `𝓔^τ(S)` realizes `σ`. A realizing
pair would give, by `roundedStrictOrder`, two graph tuples realizing the same strict pattern,
which `graph_not_signed` excludes. -/
theorem roundedFamily_graph_excludes {d : Fin (n + 1) → ℕ}
    {phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)} {P : Set (Fin n)}
    (hP : ∀ i ∈ P, MonotoneIn phi i) (hN : ∀ i ∉ P, AntitoneIn phi i)
    (tau : ∀ i, Fin (d i) → Fin 3) (σ : Fin (n + 1) → Bool)
    (hσ : ∀ k, σ k = true ↔ k ∈ Fin.castSucc '' P) :
    ExcludesPattern Set.univ σ (roundedFamily (d := d) tau (graphScales phi)) := by
  rintro I ⟨_, ⟨s, rfl⟩, hI⟩ J ⟨_, ⟨t, rfl⟩, hJ⟩ hIJ hsign
  have hspos := graphScales_pos phi _ ⟨s, rfl⟩
  have htpos := graphScales_pos phi _ ⟨t, rfl⟩
  refine graph_not_signed hP hN s t fun k => ⟨fun hk => ?_, fun hk => ?_⟩
  · have h := hsign k (Set.mem_univ k)
    simp only [RealizesSign, (hσ k).2 hk, ↓reduceIte] at h
    exact roundedStrictOrder (n + 1) d tau I J _ _ hspos htpos hI hJ hIJ k h
  · have h := hsign k (Set.mem_univ k)
    have hk' : σ k = false := Bool.eq_false_iff.2 fun h' => hk ((hσ k).1 h')
    simp only [RealizesSign, hk', Bool.false_eq_true, ↓reduceIte] at h
    exact roundedStrictOrder (n + 1) d tau J I _ _ htpos hspos hJ hI
      (by rwa [Set.inter_comm]) k h

/-! ## The maximal estimates for separately monotone maps -/

/-- The maximal estimates for separately monotone maps, rectangular `A_∞` case, from the dyadic endpoint under weak incomparability with mixed signs: the signed dyadic
estimate on every rounded family `𝓔^τ(S)` and the `A_s` transfer. -/
theorem continuousZygmundFromDyadicBounds : ContinuousZygmundFromDyadicBounds := by
  intro n hn d hd s A C₀ hs hsup
  have hα : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨C, hC⟩ := continuousTransferAp (n + 1) d hd s A ((n : ℝ) - 1) 0 C₀ hs hα
  refine ⟨C, fun phi hphi w hw hA => ?_⟩
  classical
  obtain ⟨P, ⟨i₀, hi₀⟩, hP, hN⟩ := hphi
  set σ : Fin (n + 1) → Bool := fun k => decide (k ∈ Fin.castSucc '' P) with hσdef
  have hσ : ∀ k, σ k = true ↔ k ∈ Fin.castSucc '' P := fun k => by simp [hσdef]
  have hsigned : ∀ tau : ∀ i, Fin (d i) → Fin 3,
      SignedWeaklyIncomparable σ (roundedFamily (d := d) tau (graphScales phi)) := by
    intro tau
    refine ⟨⟨i₀.castSucc, (hσ _).2 ⟨i₀, hi₀, rfl⟩⟩, ⟨Fin.last n, ?_⟩,
      roundedFamily_graph_excludes hP hN tau σ hσ⟩
    cases h : σ (Fin.last n)
    · rfl
    · exfalso
      obtain ⟨j, -, hj⟩ := (hσ _).1 h
      exact Fin.castSucc_ne_last j hj
  have hT := (hC w hw hA (graphScales phi) (graphScales_pos phi)).1 fun tau =>
    hsup tau σ _ (roundedFamily_subset_shiftedRectangles tau _) (hsigned tau) w hw hA
  rwa [scaleRectangles_graphScales] at hT

/-- With a singleton sign group `{j}`, the rounded graph families are signed weakly incomparable
with groups `({1, …, m} \ {j}, {j})`. If `j = m`, this is the exclusion of the graph tuples for
`P` the set of all free variables. If `j < m`, the graph tuples exclude the pattern with `+` only
at `j`, and the sign groups are exchanged. -/
theorem signedWeaklyIncomparable_roundedFamily_singleton (hn : 2 ≤ n)
    {d : Fin (n + 1) → ℕ} {phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)}
    {j : Fin (n + 1)} (hj : SingletonGroup phi j) (tau : ∀ i, Fin (d i) → Fin 3) :
    SignedWeaklyIncomparable (fun i => decide (i ≠ j))
      (roundedFamily (d := d) tau (graphScales phi)) := by
  have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨i, hi⟩ := exists_ne j
  refine ⟨⟨i, by simpa using hi⟩, ⟨j, by simp⟩, ?_⟩
  rcases hj with ⟨rfl, hmono⟩ | ⟨i₀, rfl, hmono, hanti⟩
  · -- `j = m`: the plus group consists of all free coordinates.
    refine roundedFamily_graph_excludes (P := Set.univ) (fun i _ => hmono i)
      (fun i hi => absurd (Set.mem_univ i) hi) tau _ fun k => ?_
    cases k using Fin.lastCases with
    | last =>
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, false_iff]
      rintro ⟨a, -, ha⟩
      exact Fin.castSucc_ne_last a ha
    | cast a =>
      simp only [ne_eq, Fin.castSucc_ne_last, not_false_eq_true, decide_true, true_iff]
      exact ⟨a, Set.mem_univ a, rfl⟩
  · -- `j = i₀ < m`: the graph tuples exclude `+` at `i₀` and `-` elsewhere; exchange groups.
    have hex := roundedFamily_graph_excludes (d := d) (P := {i₀})
      (fun i hi => by rw [Set.mem_singleton_iff.1 hi]; exact hmono)
      (fun i hi => hanti i fun h => hi (Set.mem_singleton_iff.2 h)) tau
      (fun k => !decide (k ≠ i₀.castSucc)) fun k => by
        simp only [ne_eq, decide_not, Bool.not_not, decide_eq_true_eq, Set.image_singleton,
          Set.mem_singleton_iff]
    simpa only [Bool.not_not] using hex.not_swap

/-- The maximal estimates for separately monotone maps, singleton case, from the weighted dyadic Zygmund endpoint: the dyadic singleton-sign endpoint on
every rounded family `𝓔^τ(S)` and the doubling transfer, with `ϱ dx` locally finite. -/
theorem continuousZygmundSingletonFromDyadicSlicing : ContinuousZygmundSingletonFromDyadicSlicing := by
  intro n hn d hd s A Dc C₀ hs hsup
  have hα : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨C, hC⟩ := continuousEndpointTransfer (n + 1) d hd Dc ((n : ℝ) - 1) C₀ hα
  refine ⟨C, fun phi j hj w hw hslice hD => ?_⟩
  have hD' : FamilyDoubling (weightedMeasure w) Dc (scaleRectangles (graphScales phi)) := by
    rwa [scaleRectangles_graphScales]
  have hT := hC (graphScales phi) (graphScales_pos phi) (weightedMeasure w)
    (isLocallyFiniteMeasure_weightedMeasure hw.2) hD' fun tau =>
      hsup tau j _ (roundedFamily_subset_shiftedRectangles tau _)
        (signedWeaklyIncomparable_roundedFamily_singleton hn hj tau) w hw hslice
  rwa [scaleRectangles_graphScales] at hT

/-- The Lebesgue lower bound after the maximal estimates for separately monotone maps, from the lower bound from the free sides with
`k = m - 1`: every dyadic tuple `2^a` of free scales has the completion `(2^a, φ(2^a))`. -/
theorem continuousZygmundStrongLower_of (h : FreeScaleLower) : ContinuousZygmundStrongLower := by
  intro n hn d hd
  obtain ⟨c, hc, hlow⟩ := h (n + 1) d hd n hn (Nat.lt_succ_self n)
  refine ⟨c, hc, fun phi p hp1 hp2 => ?_⟩
  have hcomp : ∀ a : Fin (n + 1) → ℤ, ∃ u ∈ graphScales phi,
      ∀ i : Fin (n + 1), (i : ℕ) < n → u i = (2 : ℝ) ^ a i := by
    intro a
    let t : Fin n → Set.Ioi (0 : ℝ) := fun i => ⟨(2 : ℝ) ^ a i.castSucc, zpow_pos two_pos _⟩
    refine ⟨_, ⟨t, rfl⟩, fun i hi => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k : Fin n, k.castSucc = i := ⟨⟨i, hi⟩, Fin.ext rfl⟩
    simp [t]
  have hL := hlow (graphScales phi) (graphScales_pos phi) hcomp p hp1 hp2
  rwa [scaleRectangles_graphScales] at hL

/-- The Lebesgue lower bound after the maximal estimates for separately monotone maps: the `m - 1` free scales force
strong power at least `m - 1` for each full graph `𝓡_φ`. -/
theorem continuousZygmundStrongLower : ContinuousZygmundStrongLower :=
  continuousZygmundStrongLower_of freeScaleLower

/-- The maximal estimates for separately monotone maps, rectangular `A_∞` case, given the dyadic endpoint under weak incomparability with mixed signs on the shifted
grids for every `s > 1` and `A`. -/
theorem continuousZygmund_of_dyadicBounds
    (hsup : ∀ n : ℕ, 2 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∀ s A : ℝ, 1 < s →
      ∃ C₀ : ℝ, SignedShiftedGridEstimates d s A C₀) :
    ContinuousZygmund := by
  intro n hn d hd s A hs
  obtain ⟨C₀, hC₀⟩ := hsup n hn d hd s A hs
  exact continuousZygmundFromDyadicBounds n hn d hd s A C₀ hs hC₀

/-- The maximal estimates for separately monotone maps, singleton case, given the weighted dyadic Zygmund endpoint on the shifted grids for
every `s > 1` and `A`. -/
theorem continuousZygmundSingleton_of_dyadicSlicing
    (hsup : ∀ n : ℕ, 2 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∀ s A : ℝ, 1 < s →
      ∃ C₀ : ℝ, SingletonShiftedGridEndpoint d s A C₀) :
    ContinuousZygmundSingleton := by
  intro n hn d hd s A Dc hs
  obtain ⟨C₀, hC₀⟩ := hsup n hn d hd s A hs
  exact continuousZygmundSingletonFromDyadicSlicing n hn d hd s A Dc C₀ hs hC₀

/-- For Lebesgue measure the `m - 1` free scales force strong power `m - 1`
(`continuousZygmundStrongLower`), so by the passage from the endpoint to strong L^p an endpoint estimate with
power `α` for a full graph `𝓡_φ` needs `α + 1 ≥ m - 1`, that is `α ≥ m - 2`. -/
theorem continuousZygmundEndpointLowerFromStrongGrowth :
    ContinuousZygmundEndpointLowerFromStrongGrowth := by
  intro n hn d hd hsup phi α C hα hE
  obtain ⟨C', hC'⟩ := hsup α C hα
  have hS := hC' MeasureTheory.volume inferInstance _ hE
  obtain ⟨c, hc, hlow⟩ := continuousZygmundStrongLower n (by omega) d hd
  have hk := le_of_strongBound_of_normLowerBound (k := (n : ℝ)) hc hS fun p hp1 hp2 => by
    have h := hlow phi p hp1 hp2
    rwa [← Real.rpow_natCast] at h
  linarith

/-! ## Identifications with the earlier Zygmund formulation -/

/-- The rounded families of the graph `{(s, φ(s))}` are the rounded Zygmund families
`E_φ^τ` of the common definitions. -/
theorem roundedFamily_graphScales {n : ℕ} {d : Fin (n + 1) → ℕ}
    (tau : ∀ i, Fin (d i) → Fin 3) (phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)) :
    roundedFamily tau (graphScales phi) = Zygmund.RectangleGeometry.roundedRectangles tau phi := by
  ext R
  constructor
  all_goals
    rintro ⟨_, ⟨s, rfl⟩, h⟩
    refine ⟨_, ⟨s, rfl⟩, fun i => ?_⟩
    have h' := h i
    dsimp only at h' ⊢
    rw [Zygmund.Endpoint.rounding_snoc] at *
    exact h'

/-- The singleton group `{m}` (the dependent coordinate) is exactly the case of a
coordinatewise nondecreasing `φ`, the hypothesis of the equivalent formulation. -/
theorem singletonGroup_last_iff {n : ℕ} (phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)) :
    SingletonGroup phi (Fin.last n) ↔ Monotone phi := by
  constructor
  · rintro (⟨-, hmono⟩ | ⟨i, hi, -⟩)
    · intro s t hst
      exact scale_function_le_of_signed_le (P := Set.univ)
        (fun i _ => hmono i) (fun i hi => absurd (Set.mem_univ i) hi)
        (fun i _ => hst i) (fun i hi => absurd (Set.mem_univ i) hi)
    · exact absurd hi.symm (Fin.castSucc_ne_last i)
  · intro hmono
    refine Or.inl ⟨rfl, fun i s t _ hst => hmono fun j => ?_⟩
    by_cases hj : j = i
    · subst hj; exact hst
    · rw [‹∀ j, j ≠ i → s j = t j› j hj]

/-- The maximal function over open rectangles is the one over the interiors of the
`(lower, upper]` rectangles used by the continuous estimates with right-closed rectangles. -/
theorem setAverageMaximal_openRectangle_eq_interior {m : ℕ} {d : Fin m → ℕ}
    (μ : MeasureTheory.Measure (Zygmund.RectangleGeometry.Point d))
    (G : Set (Zygmund.RectangleGeometry.Rectangle d)) :
    Zygmund.Endpoint.Specification.setAverageMaximal μ openRectangle G =
      Zygmund.Endpoint.Specification.setAverageMaximal μ
        (fun R => interior (Zygmund.RectangleGeometry.rectangle R)) G := by
  have h : (openRectangle : Zygmund.RectangleGeometry.Rectangle d → _) =
      fun R => interior (Zygmund.RectangleGeometry.rectangle R) :=
    funext openRectangle_eq_interior
  rw [h]

/-- The singleton case of the maximal estimates for separately monotone maps with `j = m` contains the earlier
formulation `Endpoint.Specification.ContinuousZygmund` (nondecreasing `φ`, slices in the
first `m - 1` factors, doubling on `𝓡_φ`, `L log^{m-2} L` over the interiors of the
rectangles), with the same constant. -/
theorem endpointContinuousZygmund_of_singleton (h : ContinuousZygmundSingleton) :
    Zygmund.Endpoint.Specification.ContinuousZygmund := by
  intro n hn d hd s A Dc hs
  obtain ⟨C, hC⟩ := h n hn d hd s A Dc hs
  refine ⟨C, fun phi hphi w hw hloc hslice μ hμ hD => ?_⟩
  subst hμ
  have hE := hC phi (Fin.last n) ((singletonGroup_last_iff phi).2 hphi) w ⟨hw, hloc⟩
    (sliceApBoundAt_last_iff.2 hslice) (familyDoubling_iff.2 hD)
  have hS : (openRectangle : Zygmund.RectangleGeometry.Rectangle d → _) =
      fun R => interior (Zygmund.RectangleGeometry.rectangle R) :=
    funext openRectangle_eq_interior
  rw [endpointBound_iff_logEndpointBound (by omega), hS] at hE
  exact hE

end Zygmund.DyadicFamilies.Continuous
