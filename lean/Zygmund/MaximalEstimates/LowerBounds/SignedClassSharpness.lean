module

public import Zygmund.Continuous.DependentSides.FreeSideSharpness
public import Zygmund.DyadicFamilies.Containment
public import Zygmund.DyadicFamilies.Signed.VolumeOne
import Zygmund.Counting.WeakIncomparability.VolumeOne

open MeasureTheory
open scoped ENNReal
open Zygmund.RectangleGeometry Zygmund.DyadicFamilies
open Zygmund.DyadicFamilies.Continuous (EndpointBound NormLowerBound dyadicScaleRectangles)
open Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne (volumeOneDyadic)

namespace Zygmund.Sharpness

/-- The dyadic side tuples with the last side equal to one. -/
@[expose] public def fixedLastSideScales (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {s | ∃ a : Fin (n + 1) → ℤ, a (Fin.last n) = 0 ∧ s = fun i => (2 : ℝ) ^ a i}

/-- The family with fixed last side belongs to every sign class. It forces
the strong power and the mixed-sign endpoint power. -/
public theorem signedClassFixedSideSharpness {n : ℕ} (hn : 2 ≤ n) (N : ℕ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
        ∀ D : ∀ i, HalfOpenGrid (d i),
        let E := dyadicScaleRectangles (fun i => (D i).toCubeGrid) (fixedLastSideScales n)
        (∀ σ : Fin (n + 1) → SignType,
          (∀ i, σ i ≠ 0) → ExcludesPattern E Finset.univ σ) ∧
        (∀ p : ℝ, 1 < p →
          NormLowerBound volume rectangleIco E p (c * (p / (p - 1)) ^ n)) ∧
        (∀ α C : ℝ, 0 ≤ α → EndpointBound volume rectangleIco E α C → (n : ℝ) - 1 ≤ α) := by
  classical
  obtain ⟨c, hc, hlow⟩ := _root_.Zygmund.WeightedFamilies.Continuous.freeSideLower_uniform N
  refine ⟨c, hc, fun d hd hdN D => ?_⟩
  intro E
  have hn1 : 1 ≤ n := by omega
  -- The first `n` sides are free: every exponent tuple on them is completed by the
  -- last exponent `0`.
  have hfree : ∀ a : Fin (n + 1) → ℤ, ∃ b : Fin (n + 1) → ℤ,
      (∀ i : Fin (n + 1), (i : ℕ) < n → b i = a i) ∧
        (fun i => (2 : ℝ) ^ b i) ∈ fixedLastSideScales n := by
    intro a
    refine ⟨fun i => if (i : ℕ) < n then a i else 0, fun i hi => ite_eq_left hi, ?_⟩
    simp only [fixedLastSideScales, Set.mem_ofPred_eq]
    exact ⟨_, by simp, rfl⟩
  -- The last factor of every member is a grid cube of side one.
  have hlast : ∀ R ∈ E, R (Fin.last n) ∈ (D (Fin.last n)).toCubeGrid.cubes 0 := by
    rintro R ⟨hR, s, ⟨a, ha, rfl⟩, hside⟩
    obtain ⟨k, hk⟩ := hR (Fin.last n)
    have h1 := (D (Fin.last n)).toCubeGrid.side_length k _ hk ⟨0, hd _⟩
    have h2 := hside (Fin.last n) ⟨0, hd _⟩
    simp only [ha, zpow_zero] at h2
    have h3 : (2 : ℝ) ^ k = (2 : ℝ) ^ (0 : ℤ) := by rw [zpow_zero, ← h1, h2]
    have hk0 : k = 0 := le_antisymm ((zpow_le_zpow_iff_right₀ one_lt_two).1 h3.le)
      ((zpow_le_zpow_iff_right₀ one_lt_two).1 h3.ge)
    rw [hk0] at hk
    exact hk
  refine ⟨fun σ hσ I hI J hJ hIJ hall => ?_, fun p hp => ?_, fun α C hα hE => ?_⟩
  · -- Intersecting cubes of side one in one grid coincide, so the last comparison sign
    -- is zero and no strict pattern is realized.
    have hs := (factorSignScale (n + 1) d (fun i => (D i).toCubeGrid) I J (Fin.last n) 0 0
      (hd _) (hlast I hI) (hlast J hJ) (rectanglesIntersect_iff.1 hIJ _)).1
    have h := hall (Fin.last n) (Finset.mem_univ _)
    rw [hs] at h
    exact hσ (Fin.last n) (by rw [← h]; simp [cmpSign])
  · -- The lower bound from the free sides, dyadic case with `k = n` free sides.
    have hp' : 0 < c * (p / (p - 1)) ^ n :=
      mul_pos hc (pow_pos (div_pos (zero_lt_one.trans hp) (sub_pos.2 hp)) _)
    exact (_root_.Zygmund.DyadicFamilies.HalfOpen.Continuous.WeightNorm.ofReal_le_maximalOpNorm_iff_normLowerBound
      hp').1 ((hlow d hd hdN n hn1 (Nat.lt_succ_self n)).2 _ hfree D p hp)
  · -- The endpoint consequence of the lower bound from the free sides: power at least `n - 1`.
    exact _root_.Zygmund.WeightedFamilies.Applications.freeSide_endpointPower_dyadic d hd hn1 (Nat.lt_succ_self n)
      hfree D hα hE

/-- The dyadic side tuples whose sides after the first `k` coordinates equal one. -/
@[expose] public def fixedSideScales (m k : ℕ) : Set (Fin m → ℝ) :=
  {s | ∃ a : Fin m → ℤ, (∀ i : Fin m, k ≤ (i : ℕ) → a i = 0) ∧ s = fun i => (2 : ℝ) ^ a i}

/-- Uniform sharpness of the strong power `k` (the lower bounds from the free sides): with `k` free
dyadic sides and the remaining sides equal to one, the family excludes every strict
pattern on any `k + 1` coordinates, and its Lebesgue norm is at least a constant
times `(p')^k`. The constant depends only on the total dimension. -/
public theorem fixedSidesStrongSharpness (N : ℕ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (m : ℕ) (d : Fin m → ℕ), (∀ i, 0 < d i) → ∑ i, d i = N →
      ∀ k : ℕ, 1 ≤ k → k < m → ∀ D : ∀ i, HalfOpenGrid (d i),
        let E := dyadicScaleRectangles (fun i => (D i).toCubeGrid) (fixedSideScales m k)
        (∀ J : Finset (Fin m), J.card = k + 1 → ∀ σ : Fin m → SignType,
          (∀ i ∈ J, σ i ≠ 0) → ExcludesPattern E J σ) ∧
        ∀ p : ℝ, 1 < p → NormLowerBound volume rectangleIco E p (c * (p / (p - 1)) ^ k) := by
  classical
  obtain ⟨c, hc, hlow⟩ := _root_.Zygmund.WeightedFamilies.Continuous.freeSideLower_uniform N
  refine ⟨c, hc, fun m d hd hdN k hk hkm D => ?_⟩
  intro E
  -- Every factor after the first `k` is a grid cube of side one.
  have hfixed : ∀ R ∈ E, ∀ i : Fin m, k ≤ (i : ℕ) → R i ∈ (D i).toCubeGrid.cubes 0 := by
    rintro R ⟨hR, s, ⟨a, ha, rfl⟩, hside⟩ i hi
    obtain ⟨l, hl⟩ := hR i
    have h1 := (D i).toCubeGrid.side_length l _ hl ⟨0, hd i⟩
    have h2 := hside i ⟨0, hd i⟩
    simp only [ha i hi, zpow_zero] at h2
    have h3 : (2 : ℝ) ^ l = (2 : ℝ) ^ (0 : ℤ) := by rw [zpow_zero, ← h1, h2]
    have hl0 : l = 0 := le_antisymm ((zpow_le_zpow_iff_right₀ one_lt_two).1 h3.le)
      ((zpow_le_zpow_iff_right₀ one_lt_two).1 h3.ge)
    rw [hl0] at hl
    exact hl
  refine ⟨fun J hJ σ hσ I hI I' hI' hII' hall => ?_, fun p hp => ?_⟩
  · -- Two tuples differ in at most the first `k` entries, so a set of `k + 1` coordinates
    -- contains a coordinate where both sides equal one.
    have hfix : ∃ i ∈ J, k ≤ (i : ℕ) := by
      by_contra h'
      push Not at h'
      let K : Finset (Fin m) := Finset.univ.filter (fun i => (i : ℕ) < k)
      have hJK : J ⊆ K := fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, h' i hi⟩
      have hK : K.card = k := by
        have e : Fin k ≃ {i : Fin m // i ∈ K} :=
          { toFun := fun i => ⟨⟨i.val, i.isLt.trans hkm⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, i.isLt⟩⟩
            invFun := fun i => ⟨i.val.val, (Finset.mem_filter.mp i.property).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        simpa using (Fintype.card_congr e).symm
      have hle := Finset.card_le_card hJK
      omega
    obtain ⟨i, hi, hik⟩ := hfix
    -- There the intersecting cubes coincide and the comparison sign is zero.
    have hs := (factorSignScale m d (fun i => (D i).toCubeGrid) I I' i 0 0 (hd i)
      (hfixed I hI i hik) (hfixed I' hI' i hik) (rectanglesIntersect_iff.1 hII' i)).1
    have h := hall i hi
    rw [hs] at h
    exact hσ i hi (by rw [← h]; simp [cmpSign])
  · -- The lower bound from the free sides, dyadic case with the first `k` sides free.
    have hfree : ∀ a : Fin m → ℤ, ∃ b : Fin m → ℤ,
        (∀ i : Fin m, (i : ℕ) < k → b i = a i) ∧
          (fun i => (2 : ℝ) ^ b i) ∈ fixedSideScales m k := by
      intro a
      refine ⟨fun i => if (i : ℕ) < k then a i else 0, fun i hi => ite_eq_left hi, ?_⟩
      simp only [fixedSideScales, Set.mem_ofPred_eq]
      exact ⟨_, fun i hi => ite_eq_right (not_lt.2 hi), rfl⟩
    have hp' : 0 < c * (p / (p - 1)) ^ k :=
      mul_pos hc (pow_pos (div_pos (zero_lt_one.trans hp) (sub_pos.2 hp)) _)
    exact (_root_.Zygmund.DyadicFamilies.HalfOpen.Continuous.WeightNorm.ofReal_le_maximalOpNorm_iff_normLowerBound
      hp').1 ((hlow d hd hdN k hk hkm).2 _ hfree D p hp)

/-- Part (3) of the maximal estimates for signed dyadic families (with the volume-one rectangle example): the dyadic rectangles of
volume one in the standard grid are weakly incomparable, and every Lebesgue endpoint
power for them is at least `m - 1 = n`. -/
public theorem volumeOneDyadicEndpointSharpness {n : ℕ} (hn : 2 ≤ n)
    (d : Fin (n + 1) → ℕ) (hd : ∀ i, 0 < d i) :
    ExcludesPattern (volumeOneDyadic d) Finset.univ (fun _ => 1) ∧
      ∀ α C : ℝ, EndpointBound volume rectangleIco (volumeOneDyadic d) α C → (n : ℝ) ≤ α := by
  -- Strict containment increases volume, so `𝒱` is incomparable, hence weakly incomparable.
  refine ⟨(weaklyIncomparableIffExcludes (n + 1) d _).1
    (incomparableWeaklyIncomparable (n + 1) d _ (Nat.succ_pos n)
      (_root_.Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.incomparable_volumeOneDyadic d hd)), ?_⟩
  -- The volume-one rectangle example: for `a ∈ {0, …, J}^n` the volume-one rectangles with sides
  -- `2^{d_m a_i}` (`i < m`) and `2^{-∑ d_i a_i}` contain the common box
  -- `[0,1)^{d-d_m} × [0, 2^{-J(d-d_m)})^{d_m}` and have disjoint corners, so the
  -- `(J + 1)^n` rectangles force `α ≥ n`.
  intro α C h
  exact Zygmund.WeightedFamilies.volumeOneDyadic_endpointPower_ge (by omega) d hd α C h

end Zygmund.Sharpness
