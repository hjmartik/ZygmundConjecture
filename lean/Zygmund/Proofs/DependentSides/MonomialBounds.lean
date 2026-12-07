module

import Zygmund.Proofs.GridConversions
public import Zygmund.Specification.DependentSideExamples
import Zygmund.Proofs.DependentSides.ProjectionExclusions
import Zygmund.Proofs.MainBounds
import Zygmund.Proofs.DependentSides.FreeSideLowerBounds
import Zygmund.Proofs.DependentSides.ContinuousTransfer
import Zygmund.Continuous.DependentSides.MonomialZero
import Zygmund.Continuous.FreeScaleLower
import Zygmund.FixedFamily.Exhaustion.StrongRange
import Zygmund.FixedFamily.Exhaustion.Measurability
import Zygmund.Continuous.Monomial
import Zygmund.Continuous.DependentSides.FreeSideSharpness
import Mathlib.Tactic

/-! # Linear relations among the logarithms of monomial sides -/

namespace Zygmund.Proofs
open Zygmund.Specification MeasureTheory
open scoped Classical ENNReal BigOperators

private theorem linearProjectionExclusions {k r : ℕ} (a : Fin r → Fin k → ℝ) :
    HasProjectionExclusions (linearSideLengths a) k := by
  intro T hT
  let M : Fin (k + r) → Fin k → ℝ := Fin.append (fun i j => if i = j then 1 else 0) a
  have hM (u : Fin k → ℝ) (i : Fin (k + r)) :
      Fin.append u (fun j => ∑ l, a j l * u l) i = ∑ l, M i l * u l := by
    induction i using Fin.addCases with
    | left i => simp [M, Fin.append_left]
    | right j => simp [M, Fin.append_right]
  obtain ⟨σ, hσ⟩ := Zygmund.DyadicFamilies.Continuous.linear_forms_not_realizes M hT
  let P : Set (Fin (k + r)) := {i ∈ (T : Set (Fin (k + r))) | σ i = true}
  let N : Set (Fin (k + r)) := {i ∈ (T : Set (Fin (k + r))) | σ i = false}
  refine ⟨P, N, ⟨Set.disjoint_left.2 (fun i hi hj => (by decide : true ≠ false) (hi.2.symm.trans hj.2)),
    by ext i; cases h : σ i <;> simp [P, N, h]⟩, ?_⟩
  rintro ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, hp, hn⟩
  exact hσ u v fun i hi => ⟨fun ht => by simpa only [hM] using hp i ⟨hi, ht⟩,
    fun hf => by simpa only [hM] using hn i ⟨hi, hf⟩⟩

private theorem linearTwoCoordinateExclusions {k : ℕ} (a : Fin 2 → Fin k → ℝ)
    (ha : ∀ j l, 0 ≤ a j l) :
    HasTwoCoordinateExclusions (linearSideLengths a) (Fin.natAdd k (0 : Fin 2)) (Fin.natAdd k (1 : Fin 2)) := by
  let i : Fin (k + 2) := Fin.natAdd k (0 : Fin 2)
  let j : Fin (k + 2) := Fin.natAdd k (1 : Fin 2)
  let F : Set (Fin (k + 2)) := {i,j}ᶜ
  let tuple (u : Fin k → ℝ) : Fin (k+2) → ℝ := Fin.append u (fun j => ∑ l, a j l * u l)
  have hfree (l : Fin k) : Fin.castAdd 2 l ∈ F := by
    have hli : Fin.castAdd 2 l ≠ i := by intro h; have := congrArg Fin.val h; simp [i] at this; omega
    have hlj : Fin.castAdd 2 l ≠ j := by intro h; have := congrArg Fin.val h; simp [j] at this; omega
    simp [F, hli, hlj]
  have hy (u : Fin k → ℝ) : tuple u i = ∑ l, a 0 l * u l := by simp [tuple, i, Fin.append_right]
  have hz (u : Fin k → ℝ) : tuple u j = ∑ l, a 1 l * u l := by simp [tuple, j, Fin.append_right]
  have hx (u : Fin k → ℝ) (l : Fin k) : tuple u (Fin.castAdd 2 l) = u l := by simp [tuple, Fin.append_left]
  have hpos (u v : Fin k → ℝ) (h : ∀ x ∈ F, tuple u x < tuple v x) (q : Fin 2) :
      ∑ l, a q l * u l ≤ ∑ l, a q l * v l := by
    refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (ha q l)
    simpa only [hx] using (h (Fin.castAdd 2 l) (hfree l)).le
  change TuplesExclude (Set.range tuple) F {i} ∧ TuplesExclude (Set.range tuple) F {j} ∧ _
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, hp, hn⟩
    exact (lt_of_lt_of_le (hn i rfl) (by simpa only [hy] using hpos u v hp 0)).false
  · rintro ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, hp, hn⟩
    exact (lt_of_lt_of_le (hn j rfl) (by simpa only [hz] using hpos u v hp 1)).false
  · intro b hb
    change b ∈ F at hb
    have hbi : b ≠ i := fun he => hb (by simp [he])
    have hbj : b ≠ j := fun he => hb (by simp [he])
    have hij : i ≠ j := by simp [i, j]
    obtain ⟨b', rfl⟩ : ∃ b', Fin.castAdd 2 b' = b := by
      induction b using Fin.addCases with
      | left b' => exact ⟨b', rfl⟩
      | right q => fin_cases q <;> contradiction
    let b := Fin.castAdd 2 b'
    let C := if a 0 b' = 0 ∧ a 1 b' = 0 then (1 : ℝ) else a 1 b'
    let D := if a 0 b' = 0 ∧ a 1 b' = 0 then (0 : ℝ) else a 0 b'
    have hC : 0 ≤ C := by
      unfold C
      split
      · norm_num
      · exact ha 1 b'
    have hD : 0 ≤ D := by
      unfold D
      split
      · norm_num
      · exact ha 0 b'
    have hCD : 0 < C ∨ 0 < D := by
      unfold C D
      split_ifs with h
      · norm_num
      · by_contra! hc
        exact h ⟨le_antisymm hc.2 (ha 0 b'), le_antisymm hc.1 (ha 1 b')⟩
    let g (l : Fin k) := D * a 1 l - C * a 0 l
    have hg : g b' = 0 := by
      unfold g C D
      split_ifs with h
      · rw [h.1, h.2]
        ring
      · ring
    let P : Set (Fin (k + 2)) := {x | x ≠ b ∧ x ≠ j ∧
      (x = i ∨ ∃ l : Fin k, x = Fin.castAdd 2 l ∧ 0 ≤ g l)}
    let N : Set (Fin (k + 2)) := {b}ᶜ \ P
    have hiP : i ∈ P := ⟨hbi.symm, hij, Or.inl rfl⟩
    have hjN : j ∈ N := ⟨hbj.symm, fun h => h.2.1 rfl⟩
    have hs : P ⊆ {b}ᶜ := fun _ h => h.1
    refine ⟨P, N, ⟨by exact Set.disjoint_left.2 (fun _ h hb => hb.2 h),
      Set.union_sdiff_cancel hs⟩, Or.inl ⟨hiP, hjN⟩, ?_⟩
    rintro ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, hp, hn⟩
    have hy' : (∑ l, a 0 l * u l) < ∑ l, a 0 l * v l := by simpa only [Fin.append_right, i] using hp i hiP
    have hz' : (∑ l, a 1 l * v l) < ∑ l, a 1 l * u l := by simpa only [Fin.append_right, j] using hn j hjN
    have hstrict : C * (∑ l, a 0 l * u l) - D * (∑ l, a 1 l * u l) <
        C * (∑ l, a 0 l * v l) - D * (∑ l, a 1 l * v l) := by
      rcases hCD with hc | hd
      · linarith [mul_lt_mul_of_pos_left hy' hc, mul_le_mul_of_nonneg_left hz'.le hD]
      · linarith [mul_le_mul_of_nonneg_left hy'.le hC, mul_lt_mul_of_pos_left hz' hd]
    have hsum (x : Fin k → ℝ) :
        C * (∑ l, a 0 l * x l) - D * (∑ l, a 1 l * x l) = -(∑ l, g l * x l) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro l _
      dsimp [g]
      ring
    rw [hsum u, hsum v] at hstrict
    apply hstrict.not_ge
    apply neg_le_neg
    refine Finset.sum_le_sum fun l _ => ?_
    by_cases hl : l = b'
    · simp [hl, hg]
    · have hlb : Fin.castAdd 2 l ≠ b := (Fin.castAdd_injective k 2).ne hl
      have hlJ : Fin.castAdd 2 l ≠ j := fun he => hfree l (by simp [he])
      by_cases hg' : 0 ≤ g l
      · exact mul_le_mul_of_nonneg_left
          (by simpa only [Fin.append_left] using (hp (Fin.castAdd 2 l) ⟨hlb, hlJ, Or.inr ⟨l, rfl, hg'⟩⟩).le) hg'
      · have hlI : Fin.castAdd 2 l ≠ i := fun he => hfree l (by simp [he])
        have hlN : Fin.castAdd 2 l ∈ N := ⟨hlb, fun h => by
          rcases h.2.2 with hEq | ⟨l', hEq, hnon⟩
          · exact hlI hEq
          · exact hg' ((Fin.castAdd_injective k 2 hEq) ▸ hnon)⟩
        exact mul_le_mul_of_nonpos_left
          (by simpa only [Fin.append_left] using (hn (Fin.castAdd 2 l) hlN).le) (le_of_not_ge hg')

public theorem monomialExclusions : MonomialExclusions :=
  ⟨fun _ _ _ _ a => linearProjectionExclusions a, fun _ _ a ha => linearTwoCoordinateExclusions a ha⟩

private noncomputable def padExp {k r : ℕ} (a : Fin r → Fin k → ℝ) : Fin (k + r) → Fin (k + r) → ℝ :=
    fun j i =>
      if hj : k ≤ (j : ℕ) then
        if hi : (i : ℕ) < k then a ⟨(j : ℕ) - k, by have := j.isLt; omega⟩ ⟨(i : ℕ), hi⟩ else 0
      else 0

private theorem paddedMonomialScales {k r : ℕ} (a : Fin r → Fin k → ℝ) :
    monomialSideLengths a = Zygmund.DyadicFamilies.Continuous.monomialScales k (padExp a) := by
  let e : Fin k ↪ Fin (k + r) :=
    ⟨Fin.castAdd r, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hfilt :
      Finset.univ.filter (fun i : Fin (k + r) => (i : ℕ) < k) = Finset.univ.map e := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
    constructor
    · intro hi
      exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩
      exact j.isLt
  have hprod : ∀ (s : Fin (k + r) → ℝ) (j : Fin r),
      ∏ i ∈ Finset.univ.filter (fun i : Fin (k + r) => (i : ℕ) < k),
          s i ^ padExp a (Fin.natAdd k j) i =
        ∏ i : Fin k, s (Fin.castAdd r i) ^ a j i := by
    intro s j
    rw [hfilt, Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ => ?_
    have he : e i = Fin.castAdd r i := rfl
    rw [he]
    have hj : k ≤ ((Fin.natAdd k j : Fin (k + r)) : ℕ) := by rw [Fin.val_natAdd]; omega
    have hi : ((Fin.castAdd r i : Fin (k + r)) : ℕ) < k := i.isLt
    have hsub : (⟨((Fin.natAdd k j : Fin (k + r)) : ℕ) - k, by omega⟩ : Fin r) = j :=
      Fin.ext (by dsimp; omega)
    have hidx : (⟨((Fin.castAdd r i : Fin (k + r)) : ℕ), hi⟩ : Fin k) = i :=
      Fin.ext rfl
    simp only [padExp, dite_eq_left hj, dite_eq_left hi, hsub, hidx]
  ext t
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨fun q => ?_, fun j hj => ?_⟩
    · refine Fin.addCases (m := k) (n := r)
        (motive := fun q =>
          0 < Fin.append (fun i => (s i : ℝ)) (fun j => ∏ i, (s i : ℝ) ^ a j i) q)
        (fun i => ?_) (fun j => ?_) q
      · rw [Fin.append, Fin.addCases_left]
        exact (s i).2
      · rw [Fin.append, Fin.addCases_right]
        exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (s i).2 (a j i)
    · let j' : Fin r := ⟨(j : ℕ) - k, by have := j.isLt; omega⟩
      have hjEq : j = Fin.natAdd k j' := Fin.ext (by dsimp [j']; omega)
      rw [hjEq, hprod]
      simp only [Fin.append, Fin.addCases_left, Fin.addCases_right]
  · rintro ⟨htpos, hteq⟩
    refine ⟨fun i => ⟨t (Fin.castAdd r i), htpos (Fin.castAdd r i)⟩, ?_⟩
    funext q
    refine Fin.addCases (m := k) (n := r)
      (motive := fun q =>
        Fin.append (fun i => t (Fin.castAdd r i))
          (fun j => ∏ i, t (Fin.castAdd r i) ^ a j i) q = t q)
      (fun i => ?_) (fun j => ?_) q
    · rw [Fin.append, Fin.addCases_left]
    · rw [Fin.append, Fin.addCases_right, ← hprod t j]
      exact (hteq (Fin.natAdd k j) (by rw [Fin.val_natAdd]; omega)).symm

private theorem logMonomial_mem {k r : ℕ} {a : Fin r → Fin k → ℝ}
    {u : Fin (k+r) → ℝ} (hu : u ∈ monomialSideLengths a) :
    (fun i => Real.log (u i)) ∈ linearSideLengths a := by
  obtain ⟨s, rfl⟩ := hu
  refine ⟨fun i => Real.log (s i), ?_⟩
  funext i
  induction i using Fin.addCases with
  | left i => simp only [Fin.append_left]
  | right j =>
    simp only [Fin.append_right]
    rw [Real.log_prod (fun i _ => (Real.rpow_pos_of_pos (s i).2 (a j i)).ne')]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (Real.log_rpow (s i).2 _).symm

private theorem monomialLogs_exclude {k r : ℕ} {a : Fin r → Fin k → ℝ}
    {P N : Set (Fin (k+r))}
    (hex : TuplesExclude (linearSideLengths a) P N) :
    TuplesExclude (monomialSideLengths a) P N := by
  rintro ⟨u, hu, v, hv, hp, hn⟩
  exact hex ⟨_, logMonomial_mem hu, _, logMonomial_mem hv,
    fun i hi => Real.log_lt_log (monomialLengths_positive a u hu i) (hp i hi),
    fun i hi => Real.log_lt_log (monomialLengths_positive a v hv i) (hn i hi)⟩

private theorem monomialTwoCoordinateExclusions {k : ℕ} (a : Fin 2 → Fin k → ℝ)
    (ha : ∀ j i, 0 ≤ a j i) :
    HasTwoCoordinateExclusions (monomialSideLengths a) (Fin.natAdd k (0 : Fin 2)) (Fin.natAdd k (1 : Fin 2)) := by
  have h := linearTwoCoordinateExclusions a ha
  refine ⟨monomialLogs_exclude h.1, monomialLogs_exclude h.2.1, fun b hb => ?_⟩
  obtain ⟨P, N, hPN, hsep, hex⟩ := h.2.2 b hb
  exact ⟨P, N, hPN, hsep, monomialLogs_exclude hex⟩

private theorem dyadicMonomial_subset_continuous {k r : ℕ} {d : Fin (k+r) → ℕ}
    (D : ∀ i, HalfOpenGrid (d i)) (a : Fin r → Fin k → ℤ) :
    dyadicScaleRectangles D (linearSideLengths a) ⊆
      scaleRectangles (monomialSideLengths (fun j i => (a j i : ℝ))) := by
  rintro R ⟨_, ⟨u, rfl⟩, hR⟩
  let s (i : Fin k) : PositiveSide := ⟨(2 : ℝ) ^ u i, zpow_pos two_pos _⟩
  refine ⟨_, ⟨s, rfl⟩, fun i q => ?_⟩
  refine ((D i).side_length _ _ (hR i) q).trans ?_
  induction i using Fin.addCases with
  | left i => simp only [Fin.append_left, s]
  | right j =>
    simp only [Fin.append_right, s]
    have hsum : ∀ S : Finset (Fin k), (2 : ℝ) ^ (∑ i ∈ S, a j i * u i) =
        ∏ i ∈ S, (2 : ℝ) ^ (a j i * u i) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert i S hi ih =>
        simp only [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), ih]
    rw [hsum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Real.rpow_intCast, ← zpow_mul]
    congr 1
    ring

private theorem dyadicMaximal_ae_le_open {m : ℕ} {d : Fin m → ℕ}
    {D : ∀ i, HalfOpenGrid (d i)} {E G : Set (Rectangle d)}
    (hE : E ⊆ halfOpenGridRectangles D) (hEG : E ⊆ G)
    (w f : Point d → ℝ) :
    setAverageMaximal (weightedMeasure w) rectangleIco E f ≤ᵐ[weightedMeasure w]
      setAverageMaximal (weightedMeasure w) openRectangle G f := by
  have hcount : E.Countable :=
    (Zygmund.DyadicFamilies.FixedFamily.gridRectangles_countable
      (fun i => (D i).toProofGrid.toCubeGrid)).mono hE
  have hμ := Zygmund.Weighted.weightedMeasure_absolutelyContinuous w
  have hae (R : Rectangle d) : openRectangle R =ᵐ[weightedMeasure w] rectangleIco R :=
    ((Zygmund.DyadicFamilies.Continuous.openRectangle_ae_eq R).trans
      (Zygmund.Endpoint.rectangleIco_ae_eq_rectangle Measure.AbsolutelyContinuous.rfl R).symm).filter_mono hμ.ae_le
  filter_upwards [(ae_ball_iff hcount).2 (fun R _ => hae R)] with x hx
  unfold setAverageMaximal setAverage
  refine iSup₂_le fun R hR => iSup_le fun hxR => ?_
  rw [← setLIntegral_congr (hae R), ← measure_congr (hae R)]
  exact le_iSup₂_of_le R (hEG hR) (le_iSup_of_le ((hx R hR).mpr hxR) le_rfl)

public theorem monomialMaximalBounds : MonomialMaximalBounds := by
  have hcont : ∀ k r totalDim : ℕ, 1 ≤ k → 1 ≤ r → ∀ s A : ℝ, 1 < s →
    ∃ C > (0 : ℝ), ∀ d : Fin (k + r) → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = totalDim →
    ∀ a : Fin r → Fin k → ℝ, ∀ w : Point d → ℝ, IsWeight w → ApBound s A w →
      let μ := weightedMeasure w
      let E := scaleRectangles (monomialSideLengths a)
      StrongEstimate μ openRectangle E k C ∧
      ((2 ≤ k ∧ r = 2 ∧ ∀ j i, 0 ≤ a j i) →
        EndpointEstimate μ openRectangle E ((k : ℝ) - 1 / 2) C) ∧
      ((2 ≤ k ∧ ∃ i, ∀ j, a j i = 0) → EndpointEstimate μ openRectangle E ((k : ℝ) - 1) C) := by
    intro k r N hk hr s A hs
    obtain ⟨Cs, hCs, hS⟩ := weightedMonomialStrongBounds k r N hk hr s A hs
    obtain ⟨Ce, hE⟩ : ∃ Ce : ℝ,
        ∀ d : Fin (k+r) → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = N →
        ∀ a : Fin r → Fin k → ℝ, ∀ w : Point d → ℝ, IsWeight w → ApBound s A w →
          (2 ≤ k ∧ r = 2 ∧ ∀ j i, 0 ≤ a j i) →
          EndpointEstimate (weightedMeasure w) openRectangle (scaleRectangles (monomialSideLengths a))
            ((k : ℝ) - 1 / 2) Ce := by
      by_cases hr' : r = 2
      · subst r
        by_cases hk' : 2 ≤ k
        · obtain ⟨B, _, h⟩ := continuousTwoCoordinateEndpoint (k+2) N (by omega) s A hs
          refine ⟨B, fun d hd hN a w hw hA hnonneg => ?_⟩
          have hip : (Fin.natAdd k (0 : Fin 2)) ≠ Fin.natAdd k (1 : Fin 2) :=
            (Fin.natAdd_injective 2 k).ne (by decide : (0 : Fin 2) ≠ 1)
          have he := h d hd hN (monomialSideLengths a) (monomialLengths_positive a)
            ⟨_, _, hip, monomialTwoCoordinateExclusions a hnonneg.2.2⟩ w hw hA
          rw [show (((k+2 : ℕ) : ℝ) - 5/2) = (k : ℝ) - 1/2 by push_cast; ring] at he
          exact he
        · exact ⟨1, fun _ _ _ _ _ _ _ h => (hk' h.1).elim⟩
      · exact ⟨1, fun _ _ _ _ _ _ _ h => (hr' h.2.1).elim⟩
    obtain ⟨Cz, hZ⟩ : ∃ Cz : ℝ, ∀ d : Fin (k+r) → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = N →
        2 ≤ k → ∀ a : Fin (k+r) → Fin (k+r) → ℝ,
          (∃ i : Fin (k+r), i.val < k ∧ ∀ j : Fin (k+r), k ≤ j.val → a j i = 0) →
          ∀ w : Point d → ℝ, Zygmund.Weighted.IsWeight w →
            Zygmund.Weighted.rectangularCharacteristic s w ≤ ENNReal.ofReal A →
            Zygmund.DyadicFamilies.Continuous.EndpointBound (Zygmund.Weighted.weightedMeasure w) openRectangle
              (scaleRectangles (Zygmund.DyadicFamilies.Continuous.monomialScales k a)) ((k : ℝ) - 1) Cz := by
      apply Zygmund.DyadicFamilies.Slicing.exists_uniform_of_dims
      · intro d C C' hle h hk2 a hz w hw hA
        exact (h hk2 a hz w hw hA).mono_const hle
      · intro d hd
        by_cases hk2 : 2 ≤ k
        · obtain ⟨C, h⟩ := Zygmund.WeightedFamilies.Applications.realMonomialZeroEndpoint_of_two_le
            (k+r) d hd k hk2 (by omega) s A hs
          exact ⟨C, fun _ => h⟩
        · exact ⟨0, fun h => (hk2 h).elim⟩
    let C := max Cs (max Ce Cz)
    refine ⟨C, hCs.trans_le (le_max_left _ _), fun d hd hN a w hw hA => ⟨?_, ?_, ?_⟩⟩
    · intro p hp
      exact Zygmund.DyadicFamilies.HalfOpen.Exhaustion.StrongRange.strongBound_const_mono
        (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _))
        (hS d hd hN a w hw hA p hp)
    · intro hnonneg f hf lam hlam
      exact (hE d hd hN a w hw hA hnonneg f hf lam hlam).trans
        (mul_le_mul' (ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (le_max_right _ _))) le_rfl)
    · rintro ⟨hk2, i, hi⟩
      rw [paddedMonomialScales a]
      let v := Zygmund.Weighted.positiveRepresentative w
      have hv := Zygmund.Weighted.isWeight_positiveRepresentative hw.2 hw.1
      have hae := Zygmund.Weighted.positiveRepresentative_ae_eq hw.2
      have hvA := (Zygmund.Weighted.rectangularCharacteristic_congr_ae s hae).le.trans
        ((rectangularCharacteristic_eq_library s w).ge.trans hA)
      have hzero : ∃ i : Fin (k+r), i.val < k ∧ ∀ j : Fin (k+r), k ≤ j.val → padExp a j i = 0 := by
        refine ⟨Fin.castAdd r i, i.isLt, fun j hj => ?_⟩
        simp only [padExp, dite_eq_left hj, Fin.val_castAdd, dite_eq_left i.isLt]
        change a _ i = 0
        exact hi _
      have h := hZ d hd hN hk2 (padExp a) hzero v hv hvA
      change EndpointEstimate (Zygmund.Weighted.weightedMeasure w) _ _ _ _
      rw [← Zygmund.Weighted.weightedMeasure_congr_ae hae]
      exact h.mono_const ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨hcont, ?_⟩
  intro k r N hk hr s A hs
  obtain ⟨C, hC, h⟩ := hcont k r N hk hr s A hs
  refine ⟨C, hC, fun d hd hN D a w hw hA => ?_⟩
  let E := dyadicScaleRectangles D (linearSideLengths a)
  let S := monomialSideLengths (fun j i => (a j i : ℝ))
  have hE : E ⊆ halfOpenGridRectangles D := by
    rintro R ⟨u, _, hu⟩ i
    exact ⟨u i, hu i⟩
  have hle := dyadicMaximal_ae_le_open hE (G := scaleRectangles S)
    (dyadicMonomial_subset_continuous D a) w
  have hend {α : ℝ} (he : EndpointEstimate (weightedMeasure w) openRectangle (scaleRectangles S) α C) :
      EndpointEstimate (weightedMeasure w) rectangleIco E α C := by
    intro f hf lam hlam
    refine (measure_mono_ae ?_).trans (he f hf lam hlam)
    filter_upwards [hle f] with x hx
    exact fun hm => hm.trans_le hx
  obtain ⟨hstrong, hnonneg, hzero⟩ := h d hd hN (fun j i => (a j i : ℝ)) w hw hA
  refine ⟨?_, ?_, ?_⟩
  · intro p hp f hf
    have hcount : E.Countable :=
      (Zygmund.DyadicFamilies.FixedFamily.gridRectangles_countable
        (fun i => (D i).toProofGrid.toCubeGrid)).mono hE
    have hmeas := Zygmund.DyadicFamilies.HalfOpen.Exhaustion.Measurability.measurable_setAverageMaximal_of_countable_or_isOpen
      (weightedMeasure w) (S := rectangleIco) (E := E)
      (Or.inl ⟨hcount, fun R _ => Zygmund.DyadicFamilies.FixedFamily.measurableSet_rectangleIco R⟩) f
    have hmeas' : AEStronglyMeasurable
        (setAverageMaximal (weightedMeasure w) rectangleIco E f) (weightedMeasure w) :=
      hmeas.aestronglyMeasurable
    refine (eLpNorm_mono_eNorm_ae
      (g := setAverageMaximal (weightedMeasure w) openRectangle (scaleRectangles S) f)
      hmeas' ?_).trans (hstrong p hp f hf)
    exact hle f
  · rintro ⟨hk', hr', ha⟩
    exact hend (hnonneg ⟨hk', hr', fun j i => by exact_mod_cast ha j i⟩)
  · rintro ⟨hk', i, hi⟩
    exact hend (hzero ⟨hk', i, fun j => by exact_mod_cast hi j⟩)

end Zygmund.Proofs
