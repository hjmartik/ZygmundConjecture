module

public import Zygmund.Endpoint.RoundedScales

/-!
# Exhaustion by finite families

The end of the proof of the weighted dyadic Zygmund endpoint: the grid families are countable, so the
rectangles with average above `λ` are the union of increasing finite families `F_N`,
`{M f > λ} = ⋃_N sh(F_N)` and `μ{M f > λ} = lim_N μ(sh(F_N))`. Hence a bound for every
finite testing family is a bound for the level set of the maximal function.
-/

open BoxIntegral MeasureTheory Set
open scoped ENNReal

public section

namespace Zygmund.Endpoint

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification

/-! ## Countability of the grid families -/

/-- The cubes of one scale in a dyadic grid form a countable family: each contains a rational
point, and distinct cubes of one scale are disjoint. -/
theorem cubes_countable {k : ℕ} (D : CubeGrid k) (a : ℤ) : (D.cubes a).Countable := by
  have hq : ∀ Q : Box (Fin k), ∃ q : Fin k → ℚ, (fun j => (q j : ℝ)) ∈ Q := fun Q => by
    choose q hq using fun j => exists_rat_btwn (Q.lower_lt_upper j)
    exact ⟨q, (Box.mem_def Q).2 fun j => ⟨(hq j).1, (hq j).2.le⟩⟩
  choose q hq using hq
  refine MapsTo.countable_of_injOn (mapsTo_univ q _) (fun Q hQ R hR hQR => ?_)
    (countable_univ)
  by_contra hne
  have hdisj := D.pairwise_disjoint a hQ hR hne
  have h1 := hq Q
  have h2 := hq R
  rw [show q R = q Q from hQR.symm] at h2
  exact Set.disjoint_left.1 hdisj ((Box.mem_coe Q).2 h1) ((Box.mem_coe R).2 h2)

/-- The products of grid cubes form a countable family. -/
theorem gridRectangles_countable {m : ℕ} {d : Fin m → ℕ} (D : ∀ i, CubeGrid (d i)) :
    (gridRectangles D).Countable := by
  have hsub : gridRectangles D ⊆
      ⋃ (k : Fin m → ℤ), {R : Rectangle d | ∀ i, R i ∈ (D i).cubes (k i)} := by
    intro R hR
    choose k hk using hR
    exact mem_iUnion.2 ⟨k, hk⟩
  exact (countable_iUnion fun k : Fin m → ℤ =>
    countable_pi fun i => cubes_countable (D i) (k i)).mono hsub

/-- The rounded family `E_φ^τ` is countable. -/
theorem roundedRectangles_countable {n : ℕ} {d : Fin (n + 1) → ℕ}
    (tau : ∀ i, Fin (d i) → Fin 3) (phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)) :
    (roundedRectangles tau phi).Countable :=
  (gridRectangles_countable _).mono (roundedRectangles_subset_gridRectangles tau phi)

/-- Each dyadic `Φ`-Zygmund rectangle is a product of grid cubes. -/
theorem dyadicZygmundRectangles_subset_gridRectangles {n : ℕ} {d : Fin (n + 1) → ℕ}
    (D : ∀ i, CubeGrid (d i)) (Phi : (Fin n → ℤ) → ℤ) :
    dyadicZygmundRectangles D Phi ⊆ gridRectangles D := by
  rintro R ⟨k, hk⟩
  exact fun i => ⟨_, hk i⟩

/-- The dyadic `Φ`-Zygmund family is countable. -/
theorem dyadicZygmundRectangles_countable {n : ℕ} {d : Fin (n + 1) → ℕ}
    (D : ∀ i, CubeGrid (d i)) (Phi : (Fin n → ℤ) → ℤ) :
    (dyadicZygmundRectangles D Phi).Countable :=
  (gridRectangles_countable D).mono (dyadicZygmundRectangles_subset_gridRectangles D Phi)

/-! ## Level sets of the maximal function -/

section Exhaustion

variable {m : ℕ} {d : Fin m → ℕ}

/-- The level set of the maximal function is the union of the sets `S R` with average above
the level: `{M_{G,μ} f > λ} = ⋃ {S R : R ∈ G, ⟨|f|⟩_{S R}^μ > λ}`. -/
theorem setAverageMaximal_levelSet (μ : Measure (Point d)) (S : Rectangle d → Set (Point d))
    (G : Set (Rectangle d)) (f : Point d → ℝ) (lam : ℝ) :
    {x | ENNReal.ofReal lam < setAverageMaximal μ S G f x} =
      ⋃ R ∈ {R | R ∈ G ∧
        ENNReal.ofReal lam < (∫⁻ y in S R, ENNReal.ofReal |f y| ∂μ) / μ (S R)}, S R := by
  ext x
  simp only [setAverageMaximal, mem_ofPred_eq, lt_iSup_iff, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨R, hR, hx, hlt⟩
    exact ⟨R, ⟨hR, hlt⟩, hx⟩
  · rintro ⟨R, ⟨hR, hlt⟩, hx⟩
    exact ⟨R, hR, hx, hlt⟩

/-- Exhaustion by finite families (end of the proof of the weighted dyadic Zygmund endpoint). For a
countable family `G`, if `μ(⋃_{R ∈ F} S R) ≤ B` for every finite family `F` of members of `G`
with average above `λ`, then `μ{M_{G,μ} f > λ} ≤ B`. The proof enumerates the rectangles
with average above `λ`, takes the increasing finite families `F_N` of the first `N` of them,
and uses `{M f > λ} = ⋃_N sh(F_N)` and continuity of `μ` from below. -/
theorem measure_levelSet_le_of_finite (μ : Measure (Point d))
    (S : Rectangle d → Set (Point d)) {G : Set (Rectangle d)} (hG : G.Countable)
    (f : Point d → ℝ) (lam : ℝ) (B : ℝ≥0∞)
    (hB : ∀ F : Set (Rectangle d), F.Finite → F ⊆ {R | R ∈ G ∧
        ENNReal.ofReal lam < (∫⁻ y in S R, ENNReal.ofReal |f y| ∂μ) / μ (S R)} →
      μ (⋃ R ∈ F, S R) ≤ B) :
    μ {x | ENNReal.ofReal lam < setAverageMaximal μ S G f x} ≤ B := by
  rw [setAverageMaximal_levelSet]
  set H := {R | R ∈ G ∧
    ENNReal.ofReal lam < (∫⁻ y in S R, ENNReal.ofReal |f y| ∂μ) / μ (S R)} with hH
  rcases H.eq_empty_or_nonempty with hempty | hne
  · rw [hempty]
    simp
  obtain ⟨e, he⟩ := (hG.mono (fun R hR => hR.1 : H ⊆ G)).exists_eq_range hne
  -- The increasing finite families `F_N = {e 0, …, e (N - 1)}`.
  have hunion : (⋃ R ∈ H, S R) = ⋃ N : ℕ, ⋃ R ∈ e '' Iio N, S R := by
    ext x
    simp only [mem_iUnion, exists_prop, mem_image, mem_Iio]
    constructor
    · rintro ⟨R, hR, hx⟩
      rw [he] at hR
      obtain ⟨k, rfl⟩ := hR
      exact ⟨k + 1, e k, ⟨k, Nat.lt_succ_self k, rfl⟩, hx⟩
    · rintro ⟨N, R, ⟨k, -, rfl⟩, hx⟩
      exact ⟨e k, he ▸ mem_range_self k, hx⟩
  have hmono : Monotone fun N : ℕ => ⋃ R ∈ e '' Iio N, S R := by
    intro N N' hNN'
    exact biUnion_subset_biUnion_left (image_mono (Iio_subset_Iio hNN'))
  rw [hunion, hmono.measure_iUnion]
  refine iSup_le fun N => hB _ ((finite_Iio N).image e) ?_
  rintro _ ⟨k, -, rfl⟩
  rw [he]
  exact mem_range_self k

end Exhaustion

end Zygmund.Endpoint
