module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Zygmund.DyadicFamilies.SignedEstimates.VolumeOne
public import Zygmund.Continuous.ZygmundEstimates

/-!
# Volume-one rectangles and mixed-sign realization in arbitrary block dimensions

The volume-one construction works for arbitrary positive block dimensions:

* the volume-one rectangle example: in arbitrary positive block dimensions `d : Fin (n + 1) → ℕ`
  (`m = n + 1 ≥ 2`), the standard dyadic volume-one family `𝒱 = {I ∈ 𝒟 : |I| = 1}` is
  incomparable, lies in `𝒵_Φ` for the all-nonincreasing function
  `Φ(k₁, …, k_{m-1}) = ⌊-d_m⁻¹ ∑_{i<m} d_i k_i⌋`, and forces endpoint power `α ≥ m - 1`
  for Lebesgue measure. The same lower bound holds for the continuous family `𝓡_φ` of all
  open volume-one products of cubes, where `φ(s) = (∏_{i<m} s_i^{d_i})^{-1/d_m}` is
  all-nonincreasing.
* Mixed-sign realization in arbitrary block dimensions: for every mixed partition `(P, Pᶜ)`,
  `𝒱` contains an intersecting pair — the unit rectangle and the rectangle with sides
  `2^{d_-}` on `P` and `2^{-d_+}` on `Pᶜ`, where `d_± = ∑_{i ∈ P_±} d_i` — realizing the
  strict sign pattern `(+ on P, - on Pᶜ)`. Hence `𝒱` is incomparable yet fails signed weak
  incomparability for every mixed partition.
-/

open MeasureTheory Zygmund.RectangleGeometry
open scoped ENNReal

namespace Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne

noncomputable section

/-! ## Volume-one dyadic and continuous families in arbitrary block dimensions -/

/-- The standard dyadic product grid in arbitrary block dimensions `d`, whose cubes at scale `k`
in factor `i` are `shiftedCubes 0 k = {2^k ([0, 1)^{d_i} + z) : z ∈ ℤ^{d_i}}`. -/
@[expose] public def standardProductGrid {m : ℕ} (d : Fin m → ℕ) : ∀ i, CubeGrid (d i) :=
  fun i => Endpoint.shiftedGrid (d := d i) (fun _ => 0)

/-- The standard dyadic family `𝒱 = {I ∈ 𝒟 : |I| = 1}` of volume-one rectangles in arbitrary
block dimensions (the volume-one rectangle example). -/
@[expose] public def volumeOneDyadic {m : ℕ} (d : Fin m → ℕ) : Set (Rectangle d) :=
  {I | I ∈ gridRectangles (standardProductGrid d) ∧ volume (rectangleIco I) = 1}

/-- The integer graph function `Φ(k₁, …, k_{m-1}) = ⌊-d_m⁻¹ ∑_{i<m} d_i k_i⌋` of
the volume-one rectangle example. -/
@[expose] public def volumeOnePhiInt {n : ℕ} (d : Fin (n + 1) → ℕ) (k : Fin n → ℤ) : ℤ :=
  Int.floor (-(∑ i : Fin n, (d i.castSucc : ℝ) * (k i : ℝ)) / (d (Fin.last n) : ℝ))

/-- The continuous scale function `φ(s) = (∏_{i<m} s_i^{d_i})^{-1/d_m}` describing all
products of cubes of volume one (the volume-one rectangle example, the Zygmund estimates for separately monotone maps). -/
@[expose] public def volumeOnePhiReal {n : ℕ} (d : Fin (n + 1) → ℕ)
    (s : Fin n → Set.Ioi (0 : ℝ)) : Set.Ioi (0 : ℝ) :=
  ⟨(∏ i : Fin n, (s i : ℝ) ^ d i.castSucc) ^ (-(1 : ℝ) / (d (Fin.last n) : ℝ)),
    Real.rpow_pos_of_pos (Finset.prod_pos fun i _ => pow_pos (s i).2 _) _⟩

/-- Characterization of `𝒱 = {I ∈ 𝒟 : |I| = 1}` by side-length exponents: `I ∈ 𝒱` iff each
factor `I^i` belongs to `shiftedCubes 0 (k_i)` with `∑_i d_i k_i = 0`. -/
public theorem mem_volumeOneDyadic_iff {m : ℕ} (d : Fin m → ℕ) (hd : ∀ i, 0 < d i)
    (I : Rectangle d) :
    I ∈ volumeOneDyadic d ↔
      ∃ k : Fin m → ℤ, (∀ i, I i ∈ shiftedCubes (fun _ => 0) (k i)) ∧
        ∑ i, (d i : ℤ) * k i = 0 := by
  have _ := hd
  have hvol : ∀ k : Fin m → ℤ, (∀ i, I i ∈ shiftedCubes (fun _ => 0) (k i)) →
      volume (rectangleIco I) = ENNReal.ofReal ((2 : ℝ) ^ ∑ i, (d i : ℤ) * k i) := by
    intro k hk
    rw [_root_.Zygmund.DyadicFamilies.Signed.rectangleIco_eq_univ_pi, Real.volume_pi_Ico]
    have hlen : ∀ t : Fin (∑ i, d i),
        (I (finSigmaFinEquiv.symm t).1).upper (finSigmaFinEquiv.symm t).2 -
          (I (finSigmaFinEquiv.symm t).1).lower (finSigmaFinEquiv.symm t).2 =
        (2 : ℝ) ^ k (finSigmaFinEquiv.symm t).1 := by
      intro t
      rw [Endpoint.shiftedCubes_upper (hk (finSigmaFinEquiv.symm t).1) (finSigmaFinEquiv.symm t).2]
      ring
    simp_rw [hlen]
    calc ∏ t : Fin (∑ i, d i), ENNReal.ofReal ((2 : ℝ) ^ k (finSigmaFinEquiv.symm t).1)
        = ∏ p : (i : Fin m) × Fin (d i), ENNReal.ofReal ((2 : ℝ) ^ k p.1) :=
          Equiv.prod_comp finSigmaFinEquiv.symm (fun p => ENNReal.ofReal ((2 : ℝ) ^ k p.1))
      _ = ∏ i : Fin m, ∏ _ : Fin (d i), ENNReal.ofReal ((2 : ℝ) ^ k i) := Fintype.prod_sigma _
      _ = ∏ i : Fin m, ENNReal.ofReal ((2 : ℝ) ^ ((d i : ℤ) * k i)) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← ENNReal.ofReal_pow (by positivity), ← zpow_natCast, ← zpow_mul, mul_comm]
      _ = ENNReal.ofReal (∏ i : Fin m, (2 : ℝ) ^ ((d i : ℤ) * k i)) :=
          (ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity).symm
      _ = ENNReal.ofReal ((2 : ℝ) ^ ∑ i, (d i : ℤ) * k i) := by
          rw [_root_.Zygmund.DyadicFamilies.Signed.prod_two_zpow]
  constructor
  · rintro ⟨hgrid, hvol1⟩
    choose k hk using hgrid
    refine ⟨k, hk, ?_⟩
    rw [hvol k hk, ← ENNReal.ofReal_one,
      ENNReal.ofReal_eq_ofReal_iff (by positivity) zero_le_one] at hvol1
    have h0 : (2 : ℝ) ^ ∑ i, (d i : ℤ) * k i = (2 : ℝ) ^ (0 : ℤ) := by
      simpa using hvol1
    exact le_antisymm
      ((zpow_le_zpow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).1 h0.le)
      ((zpow_le_zpow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).1 h0.ge)
  · rintro ⟨k, hk, hsum⟩
    refine ⟨fun i => ⟨k i, hk i⟩, ?_⟩
    rw [hvol k hk, hsum, zpow_zero, ENNReal.ofReal_one]

/-- The dyadic volume-one family `𝒱` is incomparable (the volume-one rectangle example): strict
containment strictly increases volume. -/
public theorem incomparable_volumeOneDyadic {m : ℕ} (d : Fin m → ℕ) (hd : ∀ i, 0 < d i) :
    Incomparable (volumeOneDyadic d) := by
  intro R hR S hS hRS
  obtain ⟨K, hK, hK0⟩ := (mem_volumeOneDyadic_iff d hd R).1 hR
  obtain ⟨L, hL, hL0⟩ := (mem_volumeOneDyadic_iff d hd S).1 hS
  have hb := _root_.Zygmund.DyadicFamilies.Signed.bounds_of_rectangle_subset hRS
  have hKL : ∀ i, K i ≤ L i := fun i => by
    let j₀ : Fin (d i) := ⟨0, hd i⟩
    obtain ⟨h1, h2⟩ := hb i j₀
    have h3 := Endpoint.shiftedCubes_upper (hK i) j₀
    have h4 := Endpoint.shiftedCubes_upper (hL i) j₀
    rw [← zpow_le_zpow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)]
    linarith
  have hdKL : ∀ i, (d i : ℤ) * K i ≤ (d i : ℤ) * L i := fun i =>
    mul_le_mul_of_nonneg_left (hKL i) (Nat.cast_nonneg _)
  have hEq : ∀ i, K i = L i := fun i => by
    have hmul : (d i : ℤ) * K i = (d i : ℤ) * L i :=
      (Finset.sum_eq_sum_iff_of_le fun j _ => hdKL j).1 (hK0.trans hL0.symm) i (Finset.mem_univ i)
    have hdi : (d i : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (hd i).ne'
    exact mul_left_cancel₀ hdi hmul
  funext i
  apply _root_.Zygmund.DyadicFamilies.Signed.box_eq_of_corners <;> funext j
  · obtain ⟨h1, h2⟩ := hb i j
    have h3 := Endpoint.shiftedCubes_upper (hK i) j
    have h4 := Endpoint.shiftedCubes_upper (hL i) j
    rw [hEq i] at h3
    linarith
  · obtain ⟨h1, h2⟩ := hb i j
    have h3 := Endpoint.shiftedCubes_upper (hK i) j
    have h4 := Endpoint.shiftedCubes_upper (hL i) j
    rw [hEq i] at h3
    linarith

/-- The dyadic volume-one family `𝒱` is incomparable also for the `[lower, upper)`
boundary convention. -/
public theorem incomparableIco_volumeOneDyadic {m : ℕ} (d : Fin m → ℕ) (hd : ∀ i, 0 < d i) :
    ∀ R ∈ volumeOneDyadic d, ∀ S ∈ volumeOneDyadic d,
      rectangleIco R ⊆ rectangleIco S → R = S := by
  exact fun R hR S hS h => incomparable_volumeOneDyadic d hd R hR S hS
    ((_root_.Zygmund.DyadicFamilies.Signed.rectangle_subset_iff_rectangleIco_subset R S).2 h)

/-- The integer graph function `Φ(k) = ⌊-d_m⁻¹ ∑_{i<m} d_i k_i⌋` is nonincreasing in every
variable. -/
public theorem antitoneIn_volumeOnePhiInt {n : ℕ} (d : Fin (n + 1) → ℕ) (hd : ∀ i, 0 < d i) :
    ∀ i : Fin n, _root_.Zygmund.DyadicFamilies.AntitoneIn (volumeOnePhiInt d) i := by
  have _ := hd
  intro i a x y hxy
  unfold volumeOnePhiInt
  refine Int.floor_mono (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  refine neg_le_neg (Finset.sum_le_sum fun j _ => ?_)
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self]
    exact mul_le_mul_of_nonneg_left (Int.cast_le.2 hxy) (Nat.cast_nonneg _)
  · simp only [Function.update_of_ne hj, le_rfl]

/-- Inclusion `𝒱 ⊆ 𝒵_Φ` (the volume-one rectangle example) in arbitrary positive block dimensions. -/
public theorem volumeOneDyadic_subset_dyadicZygmund {n : ℕ} (d : Fin (n + 1) → ℕ)
    (hd : ∀ i, 0 < d i) :
    volumeOneDyadic d ⊆ dyadicZygmundRectangles (standardProductGrid d) (volumeOnePhiInt d) := by
  intro I hI
  obtain ⟨k, hk, hsum⟩ := (mem_volumeOneDyadic_iff d hd I).1 hI
  let k' : Fin n → ℤ := fun j => k j.castSucc
  have hphi : volumeOnePhiInt d k' = k (Fin.last n) := by
    rw [Fin.sum_univ_castSucc] at hsum
    have hsumR : (∑ j : Fin n, (d j.castSucc : ℝ) * (k' j : ℝ)) +
        (d (Fin.last n) : ℝ) * (k (Fin.last n) : ℝ) = 0 := by
      have hcast : (((∑ j : Fin n, (d j.castSucc : ℤ) * k j.castSucc) +
          (d (Fin.last n) : ℤ) * k (Fin.last n) : ℤ) : ℝ) = 0 := by
        exact_mod_cast hsum
      push_cast at hcast
      exact hcast
    have hdm : (d (Fin.last n) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hd (Fin.last n)).ne'
    have hdiv : -(∑ j : Fin n, (d j.castSucc : ℝ) * (k' j : ℝ)) / (d (Fin.last n) : ℝ) =
        (k (Fin.last n) : ℝ) := by
      rw [div_eq_iff hdm]
      linarith [mul_comm (d (Fin.last n) : ℝ) (k (Fin.last n) : ℝ)]
    unfold volumeOnePhiInt
    rw [hdiv, Int.floor_intCast]
  refine ⟨k', fun i => ?_⟩
  rw [standardProductGrid, Endpoint.shiftedGrid_cubes]
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · simpa only [Fin.snoc_castSucc] using hk j.castSucc
  · simpa only [Fin.snoc_last, hphi] using hk (Fin.last n)

/-- The continuous volume-one scale function `φ(s) = (∏_{i<m} s_i^{d_i})^{-1/d_m}` is
nonincreasing in every variable (the Zygmund estimates for separately monotone maps). -/
public theorem antitoneIn_volumeOnePhiReal {n : ℕ} (d : Fin (n + 1) → ℕ) (hd : ∀ i, 0 < d i) :
    ∀ i : Fin n, _root_.Zygmund.DyadicFamilies.Continuous.AntitoneIn (volumeOnePhiReal d) i := by
  have _ := hd
  intro i s t hneq hle
  change (∏ j : Fin n, (t j : ℝ) ^ d j.castSucc) ^ (-(1 : ℝ) / (d (Fin.last n) : ℝ)) ≤
    (∏ j : Fin n, (s j : ℝ) ^ d j.castSucc) ^ (-(1 : ℝ) / (d (Fin.last n) : ℝ))
  have hA : 0 < ∏ j : Fin n, (s j : ℝ) ^ d j.castSucc :=
    Finset.prod_pos fun j _ => pow_pos (s j).2 _
  have hB : 0 < ∏ j : Fin n, (t j : ℝ) ^ d j.castSucc :=
    Finset.prod_pos fun j _ => pow_pos (t j).2 _
  have hterm : ∀ j : Fin n, (s j : ℝ) ^ d j.castSucc ≤ (t j : ℝ) ^ d j.castSucc := fun j => by
    by_cases hj : j = i
    · subst hj
      have hst : (s j : ℝ) ≤ (t j : ℝ) := hle
      exact pow_le_pow_left₀ (s j).2.le hst _
    · rw [hneq j hj]
  have hAB : ∏ j : Fin n, (s j : ℝ) ^ d j.castSucc ≤ ∏ j : Fin n, (t j : ℝ) ^ d j.castSucc := by
    have hprod : ∀ S : Finset (Fin n),
        ∏ j ∈ S, (s j : ℝ) ^ d j.castSucc ≤ ∏ j ∈ S, (t j : ℝ) ^ d j.castSucc := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hterm a) ih
          (Finset.prod_nonneg fun j _ => (pow_pos (s j).2 _).le)
          (pow_pos (t a).2 _).le
    exact hprod Finset.univ
  have hexp : -(1 : ℝ) / (d (Fin.last n) : ℝ) = -((1 : ℝ) / (d (Fin.last n) : ℝ)) := by ring
  rw [hexp, Real.rpow_neg hB.le, Real.rpow_neg hA.le]
  exact (inv_le_inv₀ (Real.rpow_pos_of_pos hB _) (Real.rpow_pos_of_pos hA _)).2
    (Real.rpow_le_rpow hA.le hAB (by positivity))

/-- The continuous graph family `𝓡_φ` for `φ(s) = (∏_{i<m} s_i^{d_i})^{-1/d_m}` consists
precisely of all products of axis-parallel cubes of volume one. -/
public theorem mem_zygmundRectangles_volumeOnePhiReal_iff {n : ℕ}
    (d : Fin (n + 1) → ℕ) (hd : ∀ i, 0 < d i) (R : Rectangle d) :
    R ∈ zygmundRectangles d (volumeOnePhiReal d) ↔
      Endpoint.Specification.IsCubeProduct R ∧ volume (_root_.Zygmund.DyadicFamilies.Continuous.openRectangle R) = 1 := by
  have hvol_sides : ∀ ℓ : Fin (n + 1) → ℝ, (∀ i, 0 ≤ ℓ i) →
      (∀ i j, (R i).upper j - (R i).lower j = ℓ i) →
      volume (_root_.Zygmund.DyadicFamilies.Continuous.openRectangle R) = ENNReal.ofReal (∏ i, ℓ i ^ d i) := by
    intro ℓ hℓ0 hℓ
    change volume (_root_.Zygmund.DyadicFamilies.Signed.openRectangle R) = _
    rw [_root_.Zygmund.DyadicFamilies.Signed.openRectangle_eq_univ_pi, Real.volume_pi_Ioo]
    simp_rw [hℓ]
    calc ∏ t : Fin (∑ i, d i), ENNReal.ofReal (ℓ (finSigmaFinEquiv.symm t).1)
        = ∏ p : (i : Fin (n + 1)) × Fin (d i), ENNReal.ofReal (ℓ p.1) :=
          Equiv.prod_comp finSigmaFinEquiv.symm (fun p => ENNReal.ofReal (ℓ p.1))
      _ = ∏ i : Fin (n + 1), ∏ _ : Fin (d i), ENNReal.ofReal (ℓ i) := Fintype.prod_sigma _
      _ = ∏ i : Fin (n + 1), ENNReal.ofReal (ℓ i ^ d i) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (hℓ0 i)]
      _ = ENNReal.ofReal (∏ i, ℓ i ^ d i) :=
          (ENNReal.ofReal_prod_of_nonneg fun i _ => pow_nonneg (hℓ0 i) _).symm
  have hdm : (d (Fin.last n) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hd (Fin.last n)).ne'
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨fun i j j' => (hs i j).trans (hs i j').symm, ?_⟩
    let ℓ : Fin (n + 1) → ℝ := Fin.snoc (fun a => (s a : ℝ)) (volumeOnePhiReal d s : ℝ)
    have hℓ0 : ∀ i, 0 ≤ ℓ i := fun i => by
      rcases Fin.eq_castSucc_or_eq_last i with ⟨a, rfl⟩ | rfl
      · simpa [ℓ] using (s a).2.le
      · simpa [ℓ] using (volumeOnePhiReal d s).2.le
    rw [hvol_sides ℓ hℓ0 hs, Fin.prod_univ_castSucc]
    simp only [ℓ, Fin.snoc_castSucc, Fin.snoc_last]
    dsimp only [volumeOnePhiReal]
    set P : ℝ := ∏ a : Fin n, (s a : ℝ) ^ d a.castSucc
    have hP : 0 < P := Finset.prod_pos fun a _ => pow_pos (s a).2 _
    have hpow : (P ^ (-(1 : ℝ) / (d (Fin.last n) : ℝ))) ^ d (Fin.last n) = P⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hP.le, div_mul_cancel₀ _ hdm, Real.rpow_neg_one]
    rw [hpow, mul_inv_cancel₀ hP.ne', ENNReal.ofReal_one]
  · rintro ⟨hcube, hvol1⟩
    let ℓ : Fin (n + 1) → ℝ := fun i => (R i).upper ⟨0, hd i⟩ - (R i).lower ⟨0, hd i⟩
    have hℓpos : ∀ i, 0 < ℓ i := fun i => sub_pos.2 ((R i).lower_lt_upper ⟨0, hd i⟩)
    have hℓ : ∀ i j, (R i).upper j - (R i).lower j = ℓ i := fun i j => hcube i j ⟨0, hd i⟩
    rw [hvol_sides ℓ (fun i => (hℓpos i).le) hℓ, ← ENNReal.ofReal_one,
      ENNReal.ofReal_eq_ofReal_iff (Finset.prod_nonneg fun i _ => pow_nonneg (hℓpos i).le _)
        zero_le_one, Fin.prod_univ_castSucc] at hvol1
    let s : Fin n → Set.Ioi (0 : ℝ) := fun a => ⟨ℓ a.castSucc, hℓpos a.castSucc⟩
    set P : ℝ := ∏ a : Fin n, (s a : ℝ) ^ d a.castSucc
    have hP : 0 < P := Finset.prod_pos fun a _ => pow_pos (s a).2 _
    have hlast_pow : (ℓ (Fin.last n)) ^ d (Fin.last n) = P ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one]
      exact eq_inv_of_mul_eq_one_right hvol1
    have hlast : ℓ (Fin.last n) = (volumeOnePhiReal d s : ℝ) := by
      calc ℓ (Fin.last n)
          = (ℓ (Fin.last n)) ^ ((d (Fin.last n) : ℝ) * ((1 : ℝ) / (d (Fin.last n) : ℝ))) := by
            rw [mul_one_div_cancel hdm, Real.rpow_one]
        _ = ((ℓ (Fin.last n)) ^ d (Fin.last n)) ^ ((1 : ℝ) / (d (Fin.last n) : ℝ)) := by
            rw [Real.rpow_mul (hℓpos _).le, Real.rpow_natCast]
        _ = (P ^ (-1 : ℝ)) ^ ((1 : ℝ) / (d (Fin.last n) : ℝ)) := by rw [hlast_pow]
        _ = P ^ ((-1 : ℝ) * ((1 : ℝ) / (d (Fin.last n) : ℝ))) := (Real.rpow_mul hP.le _ _).symm
        _ = (volumeOnePhiReal d s : ℝ) := by
            dsimp only [volumeOnePhiReal]
            rw [neg_one_mul, neg_div]
    refine ⟨s, fun i j => ?_⟩
    rw [hℓ i j]
    rcases Fin.eq_castSucc_or_eq_last i with ⟨a, rfl⟩ | rfl
    · simp only [Fin.snoc_castSucc, s]
    · simpa only [Fin.snoc_last] using hlast

/-! ## Mixed-sign realization in arbitrary block dimensions -/

/-- The standard unit rectangle `∏_i [0, 1)^{d_i}` anchored at the origin. -/
@[expose] public def unitBlockBox {m : ℕ} (d : Fin m → ℕ) : Rectangle d :=
  fun _ => ⟨fun _ => 0, fun _ => 1, fun _ => zero_lt_one⟩

/-- The side-length exponents realizing the mixed pattern `(+ on P, - on Pᶜ)` against the
unit rectangle: `d_- = ∑_{j ∈ Pᶜ} d_j` on `P` and `-d_+ = -∑_{j ∈ P} d_j` on `Pᶜ`. -/
@[expose] public def mixedVolumeOneExp {m : ℕ} (d : Fin m → ℕ) (P : Finset (Fin m)) (i : Fin m) :
    ℤ :=
  if i ∈ P then ((∑ j ∈ Pᶜ, d j : ℕ) : ℤ) else -((∑ j ∈ P, d j : ℕ) : ℤ)

/-- The volume-one dyadic rectangle anchored at the origin with sides `2^{d_-}` on `P` and
`2^{-d_+}` on `Pᶜ`. -/
@[expose] public def mixedVolumeOneBox {m : ℕ} (d : Fin m → ℕ) (P : Finset (Fin m)) :
    Rectangle d :=
  fun i => ⟨fun _ => 0, fun _ => (2 : ℝ) ^ mixedVolumeOneExp d P i,
    fun _ => zpow_pos zero_lt_two _⟩

/-- In arbitrary positive block dimensions, `𝒱` realizes every mixed pattern `(P, Pᶜ)`:
the unit rectangle and `mixedVolumeOneBox d P` both belong to `𝒱`, intersect at the origin,
and satisfy `I^i ⊊ J^i` on `P` and `J^i ⊊ I^i` on `Pᶜ`. -/
public theorem volumeOneDyadic_realizes_mixed_pattern {m : ℕ} (d : Fin m → ℕ)
    (hd : ∀ i, 0 < d i) (P : Finset (Fin m)) (hP : P.Nonempty) (hPc : Pᶜ.Nonempty) :
    unitBlockBox d ∈ volumeOneDyadic d ∧
    mixedVolumeOneBox d P ∈ volumeOneDyadic d ∧
    _root_.Zygmund.DyadicFamilies.RectanglesIntersect (unitBlockBox d) (mixedVolumeOneBox d P) ∧
    (∀ i ∈ P, _root_.Zygmund.DyadicFamilies.FactorSSubset (unitBlockBox d) (mixedVolumeOneBox d P) i) ∧
    (∀ i ∉ P, _root_.Zygmund.DyadicFamilies.FactorSSubset (mixedVolumeOneBox d P) (unitBlockBox d) i) := by
  have hI : unitBlockBox d ∈ volumeOneDyadic d := by
    refine (mem_volumeOneDyadic_iff d hd _).2 ⟨fun _ => 0, fun i => ?_, by simp⟩
    exact ⟨fun _ => 0, fun j => ⟨by simp [unitBlockBox], by simp [unitBlockBox]⟩⟩
  have hJ : mixedVolumeOneBox d P ∈ volumeOneDyadic d := by
    refine (mem_volumeOneDyadic_iff d hd _).2 ⟨mixedVolumeOneExp d P, fun i => ?_, ?_⟩
    · exact ⟨fun _ => 0, fun j => ⟨by simp [mixedVolumeOneBox], by simp [mixedVolumeOneBox]⟩⟩
    · rw [← Finset.sum_add_sum_compl P]
      have h1 : ∑ i ∈ P, (d i : ℤ) * mixedVolumeOneExp d P i =
          (∑ i ∈ P, (d i : ℤ)) * ((∑ j ∈ Pᶜ, d j : ℕ) : ℤ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        simp [mixedVolumeOneExp, hi]
      have h2 : ∑ i ∈ Pᶜ, (d i : ℤ) * mixedVolumeOneExp d P i =
          -(∑ i ∈ Pᶜ, (d i : ℤ)) * ((∑ j ∈ P, d j : ℕ) : ℤ) := by
        rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hni : i ∉ P := Finset.mem_compl.1 hi
        simp [mixedVolumeOneExp, hni, mul_neg]
      rw [h1, h2]
      push_cast
      ring
  have hinter : _root_.Zygmund.DyadicFamilies.RectanglesIntersect (unitBlockBox d) (mixedVolumeOneBox d P) := by
    refine ⟨fun _ => 0, ⟨fun i j => ?_, fun i j => ?_⟩⟩
    · exact ⟨le_rfl, zero_lt_one⟩
    · exact ⟨le_rfl, zpow_pos zero_lt_two _⟩
  have hdm_pos : 0 < ∑ j ∈ Pᶜ, d j := by
    obtain ⟨j₀, hj₀⟩ := hPc
    exact lt_of_lt_of_le (hd j₀) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj₀)
  have hdp_pos : 0 < ∑ j ∈ P, d j := by
    obtain ⟨j₀, hj₀⟩ := hP
    exact lt_of_lt_of_le (hd j₀) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj₀)
  have h1lt : ∀ i ∈ P, (1 : ℝ) < (2 : ℝ) ^ mixedVolumeOneExp d P i := by
    intro i hi
    simp only [mixedVolumeOneExp, hi, ↓reduceIte]
    have hpos : (0 : ℤ) < ((∑ j ∈ Pᶜ, d j : ℕ) : ℤ) := Nat.cast_pos.2 hdm_pos
    simpa only [zpow_zero] using (zpow_lt_zpow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).2 hpos
  have hlt1 : ∀ i ∉ P, (2 : ℝ) ^ mixedVolumeOneExp d P i < (1 : ℝ) := by
    intro i hi
    simp only [mixedVolumeOneExp, hi, ↓reduceIte]
    have hneg : -((∑ j ∈ P, d j : ℕ) : ℤ) < 0 := neg_lt_zero.2 (Nat.cast_pos.2 hdp_pos)
    simpa only [zpow_zero] using (zpow_lt_zpow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).2 hneg
  refine ⟨hI, hJ, hinter, fun i hi => ?_, fun i hi => ?_⟩
  · refine Set.ssubset_iff_subset_ne.2 ⟨fun y hy j => ?_, fun heq => ?_⟩
    · exact ⟨(hy j).1, (hy j).2.trans (h1lt i hi)⟩
    · have hmem : (fun _ : Fin (d i) => (1 : ℝ)) ∈ cubeIco (mixedVolumeOneBox d P i) :=
        fun _ => ⟨zero_le_one, h1lt i hi⟩
      rw [← heq] at hmem
      exact lt_irrefl (1 : ℝ) (hmem ⟨0, hd i⟩).2
  · refine Set.ssubset_iff_subset_ne.2 ⟨fun y hy j => ?_, fun heq => ?_⟩
    · exact ⟨(hy j).1, (hy j).2.trans (hlt1 i hi)⟩
    · have hmem : (fun _ : Fin (d i) => (2 : ℝ) ^ mixedVolumeOneExp d P i) ∈
          cubeIco (unitBlockBox d i) :=
        fun _ => ⟨(zpow_pos zero_lt_two _).le, hlt1 i hi⟩
      rw [← heq] at hmem
      exact lt_irrefl _ (hmem ⟨0, hd i⟩).2

/-- Consequently, `𝒱` fails weak incomparability with mixed signs for every partition
`(P, Pᶜ)`. -/
public theorem not_signedWeaklyIncomparable_volumeOneDyadic {m : ℕ} (d : Fin m → ℕ)
    (hd : ∀ i, 0 < d i) (P : Finset (Fin m)) :
    ¬ _root_.Zygmund.DyadicFamilies.SignedWeaklyIncomparable (volumeOneDyadic d) P := by
  rintro ⟨hP, hPc, hexcl⟩
  obtain ⟨hI, hJ, -, h1, h2⟩ := volumeOneDyadic_realizes_mixed_pattern d hd P hP hPc
  exact hexcl _ hI _ hJ ⟨h1, h2⟩

/-! ## Lower construction for the volume-one rectangle example in arbitrary block dimensions -/

/-- The least common multiple `D = lcm(d₁, …, d_m)` of the block dimensions. -/
@[expose] public def lcmDims {m : ℕ} (d : Fin m → ℕ) : ℕ :=
  Finset.univ.lcm d

/-- The integer step `D / d_i` in factor `i`. -/
@[expose] public def blockStep {m : ℕ} (d : Fin m → ℕ) (i : Fin m) : ℕ :=
  lcmDims d / d i

/-- The dyadic exponent `D (a_i - J) / d_i` of the side length `ℓ_i(a)` of `I_a`. -/
@[expose] public def blockSideExp {n : ℕ} (d : Fin (n + 1) → ℕ) (J : ℕ)
    (a : Fin (n + 1) → ℕ) (i : Fin (n + 1)) : ℤ :=
  (blockStep d i : ℤ) * ((a i : ℤ) - J)

/-- The testing box `B_J = ∏_{i=1}^m [0, 2^{-D J / d_i})^{d_i}` of measure `2^{-m D J}`. -/
@[expose] public def smallBlock {n : ℕ} (d : Fin (n + 1) → ℕ) (J : ℕ) : Set (Point d) :=
  Set.univ.pi fun k =>
    Set.Ico (0 : ℝ) ((2 : ℝ) ^ (-((blockStep d (finSigmaFinEquiv.symm k).1 * J : ℕ) : ℤ)))

/-- The indicator function `f = 1_{B_J}` of the volume-one rectangle example. -/
@[expose] public def smallBlockIndicator {n : ℕ} (d : Fin (n + 1) → ℕ) (J : ℕ) :
    Point d → ℝ :=
  (smallBlock d J).indicator (fun _ => 1)

/-- The level `λ = |B_J| / 2 = 2^{-m D J - 1}`. -/
@[expose] public def volumeOneBlockLevel {n : ℕ} (d : Fin (n + 1) → ℕ) (J : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(((n + 1) * lcmDims d * J : ℕ) : ℤ) - 1)

/-- The volume-one rectangle `I_a = ∏_{i=1}^m [0, ℓ_i(a))^{d_i}` with
`ℓ_i(a) = 2^{D (a_i - J) / d_i}`. -/
@[expose] public def volumeOneBlockBox {n : ℕ} (d : Fin (n + 1) → ℕ) (J : ℕ)
    (a : Fin (n + 1) → ℕ) : Rectangle d :=
  fun i => ⟨fun _ => 0, fun _ => (2 : ℝ) ^ blockSideExp d J a i,
    fun _ => zpow_pos zero_lt_two _⟩

/-- The half-open upper corner `C_a = ∏_{i=1}^m [ℓ_i(a) / 2, ℓ_i(a))^{d_i}` of measure `2^{-d}`. -/
@[expose] public def blockCorner {n : ℕ} (d : Fin (n + 1) → ℕ) (J : ℕ)
    (a : Fin (n + 1) → ℕ) : Set (Point d) :=
  Set.univ.pi fun k =>
    Set.Ico ((2 : ℝ) ^ (blockSideExp d J a (finSigmaFinEquiv.symm k).1 - 1))
      ((2 : ℝ) ^ blockSideExp d J a (finSigmaFinEquiv.symm k).1)

/-- The open upper corner `∏_{i=1}^m (ℓ_i(a) / 2, ℓ_i(a))^{d_i}` of measure `2^{-d}`. -/
@[expose] public def openBlockCorner {n : ℕ} (d : Fin (n + 1) → ℕ) (J : ℕ)
    (a : Fin (n + 1) → ℕ) : Set (Point d) :=
  Set.univ.pi fun k =>
    Set.Ioo ((2 : ℝ) ^ (blockSideExp d J a (finSigmaFinEquiv.symm k).1 - 1))
      ((2 : ℝ) ^ blockSideExp d J a (finSigmaFinEquiv.symm k).1)

/-- For `∑_i a_i = m J`, the rectangle `I_a` belongs to the dyadic volume-one family `𝒱`. -/
public theorem volumeOneBlockBox_mem_volumeOneDyadic {n : ℕ} (d : Fin (n + 1) → ℕ)
    (hd : ∀ i, 0 < d i) {J : ℕ} {a : Fin (n + 1) → ℕ} (ha : ∑ i, a i = (n + 1) * J) :
    volumeOneBlockBox d J a ∈ volumeOneDyadic d := by
  refine (mem_volumeOneDyadic_iff d hd _).2 ⟨blockSideExp d J a, fun i => ?_, ?_⟩
  · exact ⟨fun _ => 0, fun j => ⟨by simp [volumeOneBlockBox], by simp [volumeOneBlockBox]⟩⟩
  · have hterm : ∀ i : Fin (n + 1),
        (d i : ℤ) * blockSideExp d J a i = (lcmDims d : ℤ) * ((a i : ℤ) - J) := by
      intro i
      have hmul : d i * blockStep d i = lcmDims d :=
        Nat.mul_div_cancel' (Finset.dvd_lcm (Finset.mem_univ i))
      have hmulZ : (d i : ℤ) * (blockStep d i : ℤ) = (lcmDims d : ℤ) := by exact_mod_cast hmul
      rw [blockSideExp, ← mul_assoc, hmulZ]
    simp_rw [hterm]
    rw [← Finset.mul_sum, _root_.Zygmund.DyadicFamilies.Signed.sum_exponents_eq_zero ha, mul_zero]

/-- For `∑_i a_i = m J`, the rectangle `I_a` belongs to the continuous volume-one family `𝓡_φ`. -/
public theorem volumeOneBlockBox_mem_zygmundRectangles {n : ℕ} (d : Fin (n + 1) → ℕ)
    (hd : ∀ i, 0 < d i) {J : ℕ} {a : Fin (n + 1) → ℕ} (ha : ∑ i, a i = (n + 1) * J) :
    volumeOneBlockBox d J a ∈ zygmundRectangles d (volumeOnePhiReal d) := by
  refine (mem_zygmundRectangles_volumeOnePhiReal_iff d hd _).2 ⟨fun _ _ _ => rfl, ?_⟩
  have hvol : volume (rectangleIco (volumeOneBlockBox d J a)) = 1 :=
    (volumeOneBlockBox_mem_volumeOneDyadic d hd ha).2
  have heq : volume (_root_.Zygmund.DyadicFamilies.Continuous.openRectangle (volumeOneBlockBox d J a)) =
      volume (rectangleIco (volumeOneBlockBox d J a)) := by
    change volume (_root_.Zygmund.DyadicFamilies.Signed.openRectangle _) = _
    rw [_root_.Zygmund.DyadicFamilies.Signed.openRectangle_eq_univ_pi, _root_.Zygmund.DyadicFamilies.Signed.rectangleIco_eq_univ_pi,
      Real.volume_pi_Ioo, Real.volume_pi_Ico]
  exact heq.trans hvol

/-- The logarithmic Orlicz integral of `1_{B_J}` at level `λ = |B_J| / 2` equals
`2 [log(e + 2^{m D J + 1})]^α`. -/
public theorem volumeOneBlock_logIntegral {n : ℕ} (d : Fin (n + 1) → ℕ) (hd : ∀ i, 0 < d i)
    (J : ℕ) (α : ℝ) :
    _root_.Zygmund.DyadicFamilies.Signed.logIntegral α (volumeOneBlockLevel d J) (smallBlockIndicator d J) =
      ENNReal.ofReal
        (2 * Real.log (Real.exp 1 + (2 : ℝ) ^ ((n + 1) * lcmDims d * J + 1)) ^ α) := by
  have _ := hd
  have hvolB : volume (smallBlock d J) =
      ENNReal.ofReal ((2 : ℝ) ^ (-(((n + 1) * lcmDims d * J : ℕ) : ℤ))) := by
    rw [smallBlock, Real.volume_pi_Ico]
    simp only [sub_zero]
    calc ∏ k : Fin (∑ i, d i),
            ENNReal.ofReal ((2 : ℝ) ^ (-((blockStep d (finSigmaFinEquiv.symm k).1 * J : ℕ) : ℤ)))
        = ∏ p : (i : Fin (n + 1)) × Fin (d i),
            ENNReal.ofReal ((2 : ℝ) ^ (-((blockStep d p.1 * J : ℕ) : ℤ))) :=
          Equiv.prod_comp finSigmaFinEquiv.symm
            (fun p => ENNReal.ofReal ((2 : ℝ) ^ (-((blockStep d p.1 * J : ℕ) : ℤ))))
      _ = ∏ i : Fin (n + 1), ∏ _ : Fin (d i),
            ENNReal.ofReal ((2 : ℝ) ^ (-((blockStep d i * J : ℕ) : ℤ))) := Fintype.prod_sigma _
      _ = ∏ i : Fin (n + 1), ENNReal.ofReal ((2 : ℝ) ^ (-((lcmDims d * J : ℕ) : ℤ))) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← ENNReal.ofReal_pow (by positivity), ← zpow_natCast, ← zpow_mul]
          congr 2
          have hmul : d i * blockStep d i = lcmDims d :=
            Nat.mul_div_cancel' (Finset.dvd_lcm (Finset.mem_univ i))
          have hmulZ : (d i : ℤ) * (blockStep d i : ℤ) = (lcmDims d : ℤ) := by exact_mod_cast hmul
          push_cast
          rw [← hmulZ]
          ring
      _ = ENNReal.ofReal (∏ _ : Fin (n + 1), (2 : ℝ) ^ (-((lcmDims d * J : ℕ) : ℤ))) :=
          (ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity).symm
      _ = ENNReal.ofReal ((2 : ℝ) ^ (-(((n + 1) * lcmDims d * J : ℕ) : ℤ))) := by
          rw [_root_.Zygmund.DyadicFamilies.Signed.prod_two_zpow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          congr 2
          push_cast
          ring
  have hinv : (volumeOneBlockLevel d J)⁻¹ = (2 : ℝ) ^ ((n + 1) * lcmDims d * J + 1) := by
    rw [volumeOneBlockLevel, ← zpow_neg, ← zpow_natCast]
    congr 1
    push_cast
    ring
  have hP : MeasurableSet (smallBlock d J) := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have h : (fun x => ENNReal.ofReal (|smallBlockIndicator d J x| / volumeOneBlockLevel d J *
        Real.log (Real.exp 1 + |smallBlockIndicator d J x| / volumeOneBlockLevel d J) ^ α)) =
      (smallBlock d J).indicator (fun _ => ENNReal.ofReal
        ((2 : ℝ) ^ ((n + 1) * lcmDims d * J + 1) *
          Real.log (Real.exp 1 + (2 : ℝ) ^ ((n + 1) * lcmDims d * J + 1)) ^ α)) := by
    funext x
    by_cases hx : x ∈ smallBlock d J
    · rw [smallBlockIndicator, Set.indicator_of_mem hx, Set.indicator_of_mem hx, abs_one,
        one_div, hinv]
    · rw [smallBlockIndicator, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
      simp
  unfold _root_.Zygmund.DyadicFamilies.Signed.logIntegral
  rw [h, lintegral_indicator_const hP, hvolB,
    ← ENNReal.ofReal_mul (mul_nonneg (by positivity)
      (Real.rpow_nonneg (zero_le_one.trans (_root_.Zygmund.DyadicFamilies.Signed.one_le_log_exp_add (by positivity))) _))]
  congr 1
  rw [zpow_neg, zpow_natCast, pow_succ]
  field_simp

/-- Level-set lower bound for the dyadic volume-one maximal operator in arbitrary block
dimensions: `|{M_𝒱 1_{B_J} > λ}| ≥ 2^{-d} C(m J + m - 1, m - 1)`. -/
public theorem volumeOneDyadic_levelSet_lower {n : ℕ} (d : Fin (n + 1) → ℕ)
    (hd : ∀ i, 0 < d i) (J : ℕ) (hJ : 1 ≤ J) :
    ENNReal.ofReal ((2 : ℝ) ^ (-((∑ i, d i : ℕ) : ℤ)) * (((n + 1) * J + n).choose n : ℝ)) ≤
      volume {x | ENNReal.ofReal (volumeOneBlockLevel d J) <
        maximalIco (volumeOneDyadic d) (smallBlockIndicator d J) x} := by
  have _ := hJ
  classical
  have hDpos : 0 < lcmDims d := by
    have hne : ∀ s : Finset (Fin (n + 1)), s.lcm d ≠ 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.lcm_insert]
        intro h0
        rcases (lcm_eq_zero_iff _ _).1 h0 with h0 | h0
        · exact (hd a).ne' h0
        · exact ih h0
    exact Nat.pos_of_ne_zero (hne Finset.univ)
  have hstep : ∀ i, 1 ≤ blockStep d i := fun i => by
    have hmul : d i * blockStep d i = lcmDims d :=
      Nat.mul_div_cancel' (Finset.dvd_lcm (Finset.mem_univ i))
    by_contra h
    have h0 : blockStep d i = 0 := by omega
    rw [h0, mul_zero] at hmul
    omega
  have hvolB : volume (smallBlock d J) =
      ENNReal.ofReal ((2 : ℝ) ^ (-(((n + 1) * lcmDims d * J : ℕ) : ℤ))) := by
    rw [smallBlock, Real.volume_pi_Ico]
    simp only [sub_zero]
    calc ∏ k : Fin (∑ i, d i),
            ENNReal.ofReal ((2 : ℝ) ^ (-((blockStep d (finSigmaFinEquiv.symm k).1 * J : ℕ) : ℤ)))
        = ∏ p : (i : Fin (n + 1)) × Fin (d i),
            ENNReal.ofReal ((2 : ℝ) ^ (-((blockStep d p.1 * J : ℕ) : ℤ))) :=
          Equiv.prod_comp finSigmaFinEquiv.symm
            (fun p => ENNReal.ofReal ((2 : ℝ) ^ (-((blockStep d p.1 * J : ℕ) : ℤ))))
      _ = ∏ i : Fin (n + 1), ∏ _ : Fin (d i),
            ENNReal.ofReal ((2 : ℝ) ^ (-((blockStep d i * J : ℕ) : ℤ))) := Fintype.prod_sigma _
      _ = ∏ i : Fin (n + 1), ENNReal.ofReal ((2 : ℝ) ^ (-((lcmDims d * J : ℕ) : ℤ))) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← ENNReal.ofReal_pow (by positivity), ← zpow_natCast, ← zpow_mul]
          congr 2
          have hmul : d i * blockStep d i = lcmDims d :=
            Nat.mul_div_cancel' (Finset.dvd_lcm (Finset.mem_univ i))
          have hmulZ : (d i : ℤ) * (blockStep d i : ℤ) = (lcmDims d : ℤ) := by exact_mod_cast hmul
          push_cast
          rw [← hmulZ]
          ring
      _ = ENNReal.ofReal (∏ _ : Fin (n + 1), (2 : ℝ) ^ (-((lcmDims d * J : ℕ) : ℤ))) :=
          (ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity).symm
      _ = ENNReal.ofReal ((2 : ℝ) ^ (-(((n + 1) * lcmDims d * J : ℕ) : ℤ))) := by
          rw [_root_.Zygmund.DyadicFamilies.Signed.prod_two_zpow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          congr 2
          push_cast
          ring
  have hlt_lev : ENNReal.ofReal (volumeOneBlockLevel d J) <
      ENNReal.ofReal ((2 : ℝ) ^ (-(((n + 1) * lcmDims d * J : ℕ) : ℤ))) := by
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity), volumeOneBlockLevel,
      zpow_lt_zpow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)]
    exact sub_one_lt _
  have hvolC : ∀ a : Fin (n + 1) → ℕ, ∑ i, a i = (n + 1) * J →
      volume (blockCorner d J a) = ENNReal.ofReal ((2 : ℝ) ^ (-((∑ i, d i : ℕ) : ℤ))) := by
    intro a ha
    rw [blockCorner, Real.volume_pi_Ico]
    have hdiff : ∀ i : Fin (n + 1),
        (2 : ℝ) ^ blockSideExp d J a i - (2 : ℝ) ^ (blockSideExp d J a i - 1) =
        (2 : ℝ) ^ (blockSideExp d J a i - 1) := fun i => by
      rw [zpow_sub_one₀ two_ne_zero]
      ring
    simp_rw [hdiff]
    have hsum0 : ∑ i, (d i : ℤ) * blockSideExp d J a i = 0 := by
      have hterm : ∀ i : Fin (n + 1),
          (d i : ℤ) * blockSideExp d J a i = (lcmDims d : ℤ) * ((a i : ℤ) - J) := by
        intro i
        have hmul : d i * blockStep d i = lcmDims d :=
          Nat.mul_div_cancel' (Finset.dvd_lcm (Finset.mem_univ i))
        have hmulZ : (d i : ℤ) * (blockStep d i : ℤ) = (lcmDims d : ℤ) := by exact_mod_cast hmul
        rw [blockSideExp, ← mul_assoc, hmulZ]
      simp_rw [hterm]
      rw [← Finset.mul_sum, _root_.Zygmund.DyadicFamilies.Signed.sum_exponents_eq_zero ha, mul_zero]
    calc ∏ k : Fin (∑ i, d i),
            ENNReal.ofReal ((2 : ℝ) ^ (blockSideExp d J a (finSigmaFinEquiv.symm k).1 - 1))
        = ∏ p : (i : Fin (n + 1)) × Fin (d i),
            ENNReal.ofReal ((2 : ℝ) ^ (blockSideExp d J a p.1 - 1)) :=
          Equiv.prod_comp finSigmaFinEquiv.symm
            (fun p => ENNReal.ofReal ((2 : ℝ) ^ (blockSideExp d J a p.1 - 1)))
      _ = ∏ i : Fin (n + 1), ∏ _ : Fin (d i),
            ENNReal.ofReal ((2 : ℝ) ^ (blockSideExp d J a i - 1)) := Fintype.prod_sigma _
      _ = ∏ i : Fin (n + 1),
            ENNReal.ofReal ((2 : ℝ) ^ ((d i : ℤ) * blockSideExp d J a i - (d i : ℤ))) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← ENNReal.ofReal_pow (by positivity), ← zpow_natCast, ← zpow_mul]
          congr 2
          ring
      _ = ENNReal.ofReal (∏ i : Fin (n + 1),
            (2 : ℝ) ^ ((d i : ℤ) * blockSideExp d J a i - (d i : ℤ))) :=
          (ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity).symm
      _ = ENNReal.ofReal ((2 : ℝ) ^ (-((∑ i, d i : ℕ) : ℤ))) := by
          rw [_root_.Zygmund.DyadicFamilies.Signed.prod_two_zpow, Finset.sum_sub_distrib, hsum0, zero_sub, Nat.cast_sum]
  have hdisjC : ∀ a b : Fin (n + 1) → ℕ, a ≠ b → Disjoint (blockCorner d J a) (blockCorner d J b) := by
    intro a b hab
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hab
    rw [Set.disjoint_left]
    intro x hxa hxb
    let k := finSigmaFinEquiv (n := d) ⟨i, ⟨0, hd i⟩⟩
    have ha := Set.mem_univ_pi.1 hxa k
    have hb := Set.mem_univ_pi.1 hxb k
    simp only [k, Equiv.symm_apply_apply] at ha hb
    have hsi : (1 : ℤ) ≤ blockStep d i := by exact_mod_cast hstep i
    rcases lt_or_gt_of_ne hi with h | h
    · have hle : blockSideExp d J a i ≤ blockSideExp d J b i - 1 := by
        unfold blockSideExp
        have : (a i : ℤ) + 1 ≤ (b i : ℤ) := by omega
        nlinarith
      have h' : (2 : ℝ) ^ blockSideExp d J a i ≤ (2 : ℝ) ^ (blockSideExp d J b i - 1) :=
        (zpow_le_zpow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).2 hle
      exact lt_irrefl _ (ha.2.trans_le (h'.trans hb.1))
    · have hle : blockSideExp d J b i ≤ blockSideExp d J a i - 1 := by
        unfold blockSideExp
        have : (b i : ℤ) + 1 ≤ (a i : ℤ) := by omega
        nlinarith
      have h' : (2 : ℝ) ^ blockSideExp d J b i ≤ (2 : ℝ) ^ (blockSideExp d J a i - 1) :=
        (zpow_le_zpow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).2 hle
      exact lt_irrefl _ (hb.2.trans_le (h'.trans ha.1))
  have hsubE : ∀ a : Fin (n + 1) → ℕ, ∑ i, a i = (n + 1) * J →
      blockCorner d J a ⊆ {x | ENNReal.ofReal (volumeOneBlockLevel d J) <
        maximalIco (volumeOneDyadic d) (smallBlockIndicator d J) x} := by
    intro a ha x hx
    have hmem : volumeOneBlockBox d J a ∈ volumeOneDyadic d :=
      volumeOneBlockBox_mem_volumeOneDyadic d hd ha
    have hxI : x ∈ rectangleIco (volumeOneBlockBox d J a) := by
      rw [_root_.Zygmund.DyadicFamilies.Signed.rectangleIco_eq_univ_pi]
      exact Set.pi_mono (fun k _ => Set.Ico_subset_Ico_left (zpow_pos zero_lt_two _).le) hx
    have hBI : smallBlock d J ⊆ rectangleIco (volumeOneBlockBox d J a) := by
      rw [_root_.Zygmund.DyadicFamilies.Signed.rectangleIco_eq_univ_pi]
      refine Set.pi_mono fun k _ => Set.Ico_subset_Ico_right ?_
      refine (zpow_le_zpow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).2 ?_
      unfold blockSideExp
      push_cast
      have h0 : (0 : ℤ) ≤ (blockStep d (finSigmaFinEquiv.symm k).1 : ℤ) *
          (a (finSigmaFinEquiv.symm k).1 : ℤ) :=
        mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      linarith
    have havg : ENNReal.ofReal (volumeOneBlockLevel d J) <
        (∫⁻ y in rectangleIco (volumeOneBlockBox d J a),
          ENNReal.ofReal |smallBlockIndicator d J y|) /
          volume (rectangleIco (volumeOneBlockBox d J a)) := by
      rw [hmem.2, div_one]
      refine hlt_lev.trans_le ?_
      have hmB : MeasurableSet (smallBlock d J) :=
        MeasurableSet.univ_pi fun _ => measurableSet_Ico
      rw [← hvolB, ← Set.inter_eq_left.2 hBI, ← Measure.restrict_apply hmB,
        ← lintegral_indicator_one hmB]
      refine lintegral_mono fun y => ?_
      by_cases hy : y ∈ smallBlock d J
      · rw [Set.indicator_of_mem hy, smallBlockIndicator, Set.indicator_of_mem hy]
        simp
      · rw [Set.indicator_of_notMem hy]
        exact zero_le
    exact havg.trans_le (le_iSup₂_of_le (volumeOneBlockBox d J a) hmem (le_iSup_of_le hxI le_rfl))
  let A := {a : Fin (n + 1) → ℕ // ∑ i, a i = (n + 1) * J}
  let _ : Fintype A := Fintype.ofEquiv _ (Sym.equivNatSumOfFintype (Fin (n + 1)) ((n + 1) * J))
  have hcard : Fintype.card A = ((n + 1) * J + n).choose n := by
    rw [Fintype.card_eq_nat_card]
    exact _root_.Zygmund.DyadicFamilies.Signed.natCard_sum_eq n ((n + 1) * J)
  have hdisj : Pairwise (Function.onFun Disjoint fun a : A => blockCorner d J a.1) :=
    fun a b hab => hdisjC a.1 b.1 fun h => hab (Subtype.ext h)
  have hsub : (⋃ a : A, blockCorner d J a.1) ⊆
      {x | ENNReal.ofReal (volumeOneBlockLevel d J) <
        maximalIco (volumeOneDyadic d) (smallBlockIndicator d J) x} :=
    Set.iUnion_subset fun a => hsubE a.1 a.2
  calc ENNReal.ofReal ((2 : ℝ) ^ (-((∑ i, d i : ℕ) : ℤ)) * (((n + 1) * J + n).choose n : ℝ))
      = ENNReal.ofReal ((2 : ℝ) ^ (-((∑ i, d i : ℕ) : ℤ))) *
          (((n + 1) * J + n).choose n : ℝ≥0∞) := by
        rw [ENNReal.ofReal_mul (zpow_nonneg zero_le_two _), ENNReal.ofReal_natCast]
    _ = ∑ _ : A, ENNReal.ofReal ((2 : ℝ) ^ (-((∑ i, d i : ℕ) : ℤ))) := by
        rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_comm]
    _ = ∑ a : A, volume (blockCorner d J a.1) :=
        Finset.sum_congr rfl fun a _ => (hvolC a.1 a.2).symm
    _ = volume (⋃ a : A, blockCorner d J a.1) :=
        ((measure_iUnion hdisj fun _ =>
          MeasurableSet.univ_pi fun _ => measurableSet_Ico).trans (tsum_fintype _)).symm
    _ ≤ _ := measure_mono hsub

/-- Level-set lower bound for the continuous open volume-one maximal operator in arbitrary
block dimensions: `|{M_{𝓡_φ} 1_{B_J} > λ}| ≥ 2^{-d} C(m J + m - 1, m - 1)`. -/
public theorem volumeOneContinuous_levelSet_lower {n : ℕ} (d : Fin (n + 1) → ℕ)
    (hd : ∀ i, 0 < d i) (J : ℕ) (hJ : 1 ≤ J) :
    ENNReal.ofReal ((2 : ℝ) ^ (-((∑ i, d i : ℕ) : ℤ)) * (((n + 1) * J + n).choose n : ℝ)) ≤
      volume {x | ENNReal.ofReal (volumeOneBlockLevel d J) <
        Endpoint.Specification.setAverageMaximal volume _root_.Zygmund.DyadicFamilies.Continuous.openRectangle
          (zygmundRectangles d (volumeOnePhiReal d)) (smallBlockIndicator d J) x} := by
  have _ := hJ
  classical
  have hDpos : 0 < lcmDims d := by
    have hne : ∀ s : Finset (Fin (n + 1)), s.lcm d ≠ 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.lcm_insert]
        intro h0
        rcases (lcm_eq_zero_iff _ _).1 h0 with h0 | h0
        · exact (hd a).ne' h0
        · exact ih h0
    exact Nat.pos_of_ne_zero (hne Finset.univ)
  have hstep : ∀ i, 1 ≤ blockStep d i := fun i => by
    have hmul : d i * blockStep d i = lcmDims d :=
      Nat.mul_div_cancel' (Finset.dvd_lcm (Finset.mem_univ i))
    by_contra h
    have h0 : blockStep d i = 0 := by omega
    rw [h0, mul_zero] at hmul
    omega
  let openSmallBlock : Set (Point d) := Set.univ.pi fun k =>
    Set.Ioo (0 : ℝ) ((2 : ℝ) ^ (-((blockStep d (finSigmaFinEquiv.symm k).1 * J : ℕ) : ℤ)))
  have hvolB : volume openSmallBlock =
      ENNReal.ofReal ((2 : ℝ) ^ (-(((n + 1) * lcmDims d * J : ℕ) : ℤ))) := by
    rw [Real.volume_pi_Ioo]
    simp only [sub_zero]
    calc ∏ k : Fin (∑ i, d i),
            ENNReal.ofReal ((2 : ℝ) ^ (-((blockStep d (finSigmaFinEquiv.symm k).1 * J : ℕ) : ℤ)))
        = ∏ p : (i : Fin (n + 1)) × Fin (d i),
            ENNReal.ofReal ((2 : ℝ) ^ (-((blockStep d p.1 * J : ℕ) : ℤ))) :=
          Equiv.prod_comp finSigmaFinEquiv.symm
            (fun p => ENNReal.ofReal ((2 : ℝ) ^ (-((blockStep d p.1 * J : ℕ) : ℤ))))
      _ = ∏ i : Fin (n + 1), ∏ _ : Fin (d i),
            ENNReal.ofReal ((2 : ℝ) ^ (-((blockStep d i * J : ℕ) : ℤ))) := Fintype.prod_sigma _
      _ = ∏ i : Fin (n + 1), ENNReal.ofReal ((2 : ℝ) ^ (-((lcmDims d * J : ℕ) : ℤ))) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← ENNReal.ofReal_pow (by positivity), ← zpow_natCast, ← zpow_mul]
          congr 2
          have hmul : d i * blockStep d i = lcmDims d :=
            Nat.mul_div_cancel' (Finset.dvd_lcm (Finset.mem_univ i))
          have hmulZ : (d i : ℤ) * (blockStep d i : ℤ) = (lcmDims d : ℤ) := by exact_mod_cast hmul
          push_cast
          rw [← hmulZ]
          ring
      _ = ENNReal.ofReal (∏ _ : Fin (n + 1), (2 : ℝ) ^ (-((lcmDims d * J : ℕ) : ℤ))) :=
          (ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity).symm
      _ = ENNReal.ofReal ((2 : ℝ) ^ (-(((n + 1) * lcmDims d * J : ℕ) : ℤ))) := by
          rw [_root_.Zygmund.DyadicFamilies.Signed.prod_two_zpow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          congr 2
          push_cast
          ring
  have hlt_lev : ENNReal.ofReal (volumeOneBlockLevel d J) <
      ENNReal.ofReal ((2 : ℝ) ^ (-(((n + 1) * lcmDims d * J : ℕ) : ℤ))) := by
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity), volumeOneBlockLevel,
      zpow_lt_zpow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)]
    exact sub_one_lt _
  have hvolC : ∀ a : Fin (n + 1) → ℕ, ∑ i, a i = (n + 1) * J →
      volume (openBlockCorner d J a) = ENNReal.ofReal ((2 : ℝ) ^ (-((∑ i, d i : ℕ) : ℤ))) := by
    intro a ha
    rw [openBlockCorner, Real.volume_pi_Ioo]
    have hdiff : ∀ i : Fin (n + 1),
        (2 : ℝ) ^ blockSideExp d J a i - (2 : ℝ) ^ (blockSideExp d J a i - 1) =
        (2 : ℝ) ^ (blockSideExp d J a i - 1) := fun i => by
      rw [zpow_sub_one₀ two_ne_zero]
      ring
    simp_rw [hdiff]
    have hsum0 : ∑ i, (d i : ℤ) * blockSideExp d J a i = 0 := by
      have hterm : ∀ i : Fin (n + 1),
          (d i : ℤ) * blockSideExp d J a i = (lcmDims d : ℤ) * ((a i : ℤ) - J) := by
        intro i
        have hmul : d i * blockStep d i = lcmDims d :=
          Nat.mul_div_cancel' (Finset.dvd_lcm (Finset.mem_univ i))
        have hmulZ : (d i : ℤ) * (blockStep d i : ℤ) = (lcmDims d : ℤ) := by exact_mod_cast hmul
        rw [blockSideExp, ← mul_assoc, hmulZ]
      simp_rw [hterm]
      rw [← Finset.mul_sum, _root_.Zygmund.DyadicFamilies.Signed.sum_exponents_eq_zero ha, mul_zero]
    calc ∏ k : Fin (∑ i, d i),
            ENNReal.ofReal ((2 : ℝ) ^ (blockSideExp d J a (finSigmaFinEquiv.symm k).1 - 1))
        = ∏ p : (i : Fin (n + 1)) × Fin (d i),
            ENNReal.ofReal ((2 : ℝ) ^ (blockSideExp d J a p.1 - 1)) :=
          Equiv.prod_comp finSigmaFinEquiv.symm
            (fun p => ENNReal.ofReal ((2 : ℝ) ^ (blockSideExp d J a p.1 - 1)))
      _ = ∏ i : Fin (n + 1), ∏ _ : Fin (d i),
            ENNReal.ofReal ((2 : ℝ) ^ (blockSideExp d J a i - 1)) := Fintype.prod_sigma _
      _ = ∏ i : Fin (n + 1),
            ENNReal.ofReal ((2 : ℝ) ^ ((d i : ℤ) * blockSideExp d J a i - (d i : ℤ))) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← ENNReal.ofReal_pow (by positivity), ← zpow_natCast, ← zpow_mul]
          congr 2
          ring
      _ = ENNReal.ofReal (∏ i : Fin (n + 1),
            (2 : ℝ) ^ ((d i : ℤ) * blockSideExp d J a i - (d i : ℤ))) :=
          (ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity).symm
      _ = ENNReal.ofReal ((2 : ℝ) ^ (-((∑ i, d i : ℕ) : ℤ))) := by
          rw [_root_.Zygmund.DyadicFamilies.Signed.prod_two_zpow, Finset.sum_sub_distrib, hsum0, zero_sub, Nat.cast_sum]
  have hdisjC : ∀ a b : Fin (n + 1) → ℕ, a ≠ b →
      Disjoint (openBlockCorner d J a) (openBlockCorner d J b) := by
    intro a b hab
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hab
    rw [Set.disjoint_left]
    intro x hxa hxb
    let k := finSigmaFinEquiv (n := d) ⟨i, ⟨0, hd i⟩⟩
    have ha := Set.mem_univ_pi.1 hxa k
    have hb := Set.mem_univ_pi.1 hxb k
    simp only [k, Equiv.symm_apply_apply] at ha hb
    have hsi : (1 : ℤ) ≤ blockStep d i := by exact_mod_cast hstep i
    rcases lt_or_gt_of_ne hi with h | h
    · have hle : blockSideExp d J a i ≤ blockSideExp d J b i - 1 := by
        unfold blockSideExp
        have : (a i : ℤ) + 1 ≤ (b i : ℤ) := by omega
        nlinarith
      have h' : (2 : ℝ) ^ blockSideExp d J a i ≤ (2 : ℝ) ^ (blockSideExp d J b i - 1) :=
        (zpow_le_zpow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).2 hle
      exact lt_irrefl _ (ha.2.trans (h'.trans_lt hb.1))
    · have hle : blockSideExp d J b i ≤ blockSideExp d J a i - 1 := by
        unfold blockSideExp
        have : (b i : ℤ) + 1 ≤ (a i : ℤ) := by omega
        nlinarith
      have h' : (2 : ℝ) ^ blockSideExp d J b i ≤ (2 : ℝ) ^ (blockSideExp d J a i - 1) :=
        (zpow_le_zpow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).2 hle
      exact lt_irrefl _ (hb.2.trans (h'.trans_lt ha.1))
  have hsubE : ∀ a : Fin (n + 1) → ℕ, ∑ i, a i = (n + 1) * J →
      openBlockCorner d J a ⊆ {x | ENNReal.ofReal (volumeOneBlockLevel d J) <
        Endpoint.Specification.setAverageMaximal volume _root_.Zygmund.DyadicFamilies.Continuous.openRectangle
          (zygmundRectangles d (volumeOnePhiReal d)) (smallBlockIndicator d J) x} := by
    intro a ha x hx
    have hmem : volumeOneBlockBox d J a ∈ zygmundRectangles d (volumeOnePhiReal d) :=
      volumeOneBlockBox_mem_zygmundRectangles d hd ha
    have hvolI : volume (_root_.Zygmund.DyadicFamilies.Continuous.openRectangle (volumeOneBlockBox d J a)) = 1 :=
      ((mem_zygmundRectangles_volumeOnePhiReal_iff d hd _).1 hmem).2
    have hxI : x ∈ _root_.Zygmund.DyadicFamilies.Continuous.openRectangle (volumeOneBlockBox d J a) := by
      change x ∈ _root_.Zygmund.DyadicFamilies.Signed.openRectangle (volumeOneBlockBox d J a)
      rw [_root_.Zygmund.DyadicFamilies.Signed.openRectangle_eq_univ_pi]
      exact Set.pi_mono (fun k _ => Set.Ioo_subset_Ioo_left (zpow_pos zero_lt_two _).le) hx
    have hBI : openSmallBlock ⊆ _root_.Zygmund.DyadicFamilies.Continuous.openRectangle (volumeOneBlockBox d J a) := by
      change openSmallBlock ⊆ _root_.Zygmund.DyadicFamilies.Signed.openRectangle (volumeOneBlockBox d J a)
      rw [_root_.Zygmund.DyadicFamilies.Signed.openRectangle_eq_univ_pi]
      refine Set.pi_mono fun k _ => Set.Ioo_subset_Ioo_right ?_
      refine (zpow_le_zpow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).2 ?_
      unfold blockSideExp
      push_cast
      have h0 : (0 : ℤ) ≤ (blockStep d (finSigmaFinEquiv.symm k).1 : ℤ) *
          (a (finSigmaFinEquiv.symm k).1 : ℤ) :=
        mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      linarith
    have havg : ENNReal.ofReal (volumeOneBlockLevel d J) <
        (∫⁻ y in _root_.Zygmund.DyadicFamilies.Continuous.openRectangle (volumeOneBlockBox d J a),
          ENNReal.ofReal |smallBlockIndicator d J y|) /
          volume (_root_.Zygmund.DyadicFamilies.Continuous.openRectangle (volumeOneBlockBox d J a)) := by
      rw [hvolI, div_one]
      refine hlt_lev.trans_le ?_
      have hmB : MeasurableSet openSmallBlock :=
        MeasurableSet.univ_pi fun _ => measurableSet_Ioo
      rw [← hvolB, ← Set.inter_eq_left.2 hBI, ← Measure.restrict_apply hmB,
        ← lintegral_indicator_one hmB]
      refine lintegral_mono fun y => ?_
      by_cases hy : y ∈ openSmallBlock
      · have hy' : y ∈ smallBlock d J := Set.pi_mono (fun _ _ => Set.Ioo_subset_Ico_self) hy
        rw [Set.indicator_of_mem hy, smallBlockIndicator, Set.indicator_of_mem hy']
        simp
      · rw [Set.indicator_of_notMem hy]
        exact zero_le
    exact havg.trans_le (le_iSup₂_of_le (volumeOneBlockBox d J a) hmem (le_iSup_of_le hxI le_rfl))
  let A := {a : Fin (n + 1) → ℕ // ∑ i, a i = (n + 1) * J}
  let _ : Fintype A := Fintype.ofEquiv _ (Sym.equivNatSumOfFintype (Fin (n + 1)) ((n + 1) * J))
  have hcard : Fintype.card A = ((n + 1) * J + n).choose n := by
    rw [Fintype.card_eq_nat_card]
    exact _root_.Zygmund.DyadicFamilies.Signed.natCard_sum_eq n ((n + 1) * J)
  have hdisj : Pairwise (Function.onFun Disjoint fun a : A => openBlockCorner d J a.1) :=
    fun a b hab => hdisjC a.1 b.1 fun h => hab (Subtype.ext h)
  have hsub : (⋃ a : A, openBlockCorner d J a.1) ⊆
      {x | ENNReal.ofReal (volumeOneBlockLevel d J) <
        Endpoint.Specification.setAverageMaximal volume _root_.Zygmund.DyadicFamilies.Continuous.openRectangle
          (zygmundRectangles d (volumeOnePhiReal d)) (smallBlockIndicator d J) x} :=
    Set.iUnion_subset fun a => hsubE a.1 a.2
  calc ENNReal.ofReal ((2 : ℝ) ^ (-((∑ i, d i : ℕ) : ℤ)) * (((n + 1) * J + n).choose n : ℝ))
      = ENNReal.ofReal ((2 : ℝ) ^ (-((∑ i, d i : ℕ) : ℤ))) *
          (((n + 1) * J + n).choose n : ℝ≥0∞) := by
        rw [ENNReal.ofReal_mul (zpow_nonneg zero_le_two _), ENNReal.ofReal_natCast]
    _ = ∑ _ : A, ENNReal.ofReal ((2 : ℝ) ^ (-((∑ i, d i : ℕ) : ℤ))) := by
        rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_comm]
    _ = ∑ a : A, volume (openBlockCorner d J a.1) :=
        Finset.sum_congr rfl fun a _ => (hvolC a.1 a.2).symm
    _ = volume (⋃ a : A, openBlockCorner d J a.1) :=
        ((measure_iUnion hdisj fun _ =>
          MeasurableSet.univ_pi fun _ => measurableSet_Ioo).trans (tsum_fintype _)).symm
    _ ≤ _ := measure_mono hsub

/-- Asymptotic comparison of the volume-one rectangle example with block-dimension LCM factor `D ≥ 1`:
if `c C(m J + m - 1, m - 1) ≤ K [log(e + 2^{m D J + 1})]^α` for all `J ≥ 1` with `c > 0`,
then `α ≥ m - 1 = n`. -/
public theorem le_of_choose_le_log_rpow_scaled {n D : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ D)
    {c K α : ℝ} (hc : 0 < c)
    (h : ∀ J : ℕ, 1 ≤ J → c * (((n + 1) * J + n).choose n : ℝ) ≤
      K * Real.log (Real.exp 1 + (2 : ℝ) ^ ((n + 1) * D * J + 1)) ^ α) :
    (n : ℝ) ≤ α := by
  by_contra hα
  replace hα := not_le.1 hα
  set β := max α 0 with hβ
  have hβ0 : 0 ≤ β := le_max_right _ _
  have hαβ : α ≤ β := le_max_left _ _
  have hβn : β < n := max_lt hα (by exact_mod_cast hn)
  have hfact : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hK : 0 < K := by
    by_contra hK
    replace hK := not_lt.1 hK
    have h1 := h 1 le_rfl
    have hpos : 0 < c * (((n + 1) * 1 + n).choose n : ℝ) :=
      mul_pos hc (by exact_mod_cast Nat.choose_pos (by omega))
    have hnn : 0 ≤ Real.log (Real.exp 1 + (2 : ℝ) ^ ((n + 1) * D * 1 + 1)) ^ α :=
      Real.rpow_nonneg (zero_le_one.trans (_root_.Zygmund.DyadicFamilies.Signed.one_le_log_exp_add (by positivity))) _
    nlinarith
  set M : ℝ := ((n : ℝ) + 1) * (D : ℝ) + 3 with hMdef
  have hM0 : 0 < M := by positivity
  have hlog : ∀ J : ℕ, 1 ≤ J →
      Real.log (Real.exp 1 + (2 : ℝ) ^ ((n + 1) * D * J + 1)) ≤ M * J := by
    intro J hJ
    have he : Real.exp 1 < 3 := Real.exp_one_lt_three
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n + 1) * D * J + 1) := one_le_pow₀ one_le_two
    have h4 : (2 : ℝ) ^ ((n + 1) * D * J + 1 + 2) = 4 * (2 : ℝ) ^ ((n + 1) * D * J + 1) := by
      rw [pow_add]
      ring
    have h2 : Real.exp 1 + (2 : ℝ) ^ ((n + 1) * D * J + 1) ≤
        (2 : ℝ) ^ ((n + 1) * D * J + 1 + 2) := by
      rw [h4]
      linarith
    have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
    calc Real.log (Real.exp 1 + (2 : ℝ) ^ ((n + 1) * D * J + 1))
        ≤ Real.log ((2 : ℝ) ^ ((n + 1) * D * J + 1 + 2)) := Real.log_le_log (by positivity) h2
      _ = (((n + 1) * D * J + 1 + 2 : ℕ) : ℝ) * Real.log 2 := Real.log_pow _ _
      _ ≤ (((n + 1) * D * J + 1 + 2 : ℕ) : ℝ) * 1 := by
          gcongr
          have := Real.log_le_sub_one_of_pos (zero_lt_two : (0 : ℝ) < 2)
          linarith
      _ ≤ M * J := by
          rw [hMdef]
          push_cast
          nlinarith
  have key : ∀ J : ℕ, 1 ≤ J →
      (J : ℝ) ^ ((n : ℝ) - β) ≤ K * M ^ β * n.factorial / c := by
    intro J hJ
    have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
    have hJ0 : (0 : ℝ) < J := by linarith
    have hL1 : 1 ≤ Real.log (Real.exp 1 + (2 : ℝ) ^ ((n + 1) * D * J + 1)) :=
      _root_.Zygmund.DyadicFamilies.Signed.one_le_log_exp_add (by positivity)
    have hL2 := hlog J hJ
    have hch : (J : ℝ) ^ n / n.factorial ≤ (((n + 1) * J + n).choose n : ℝ) := by
      have hc' := Nat.pow_le_choose (α := ℝ) n ((n + 1) * J + n)
      have hsub : (n + 1) * J + n + 1 - n = (n + 1) * J + 1 :=
        Nat.sub_eq_of_eq_add (by ring)
      rw [hsub] at hc'
      refine le_trans ?_ hc'
      gcongr
      nlinarith
    have hLpow : Real.log (Real.exp 1 + (2 : ℝ) ^ ((n + 1) * D * J + 1)) ^ α ≤
        M ^ β * (J : ℝ) ^ β :=
      calc Real.log (Real.exp 1 + (2 : ℝ) ^ ((n + 1) * D * J + 1)) ^ α
          ≤ Real.log (Real.exp 1 + (2 : ℝ) ^ ((n + 1) * D * J + 1)) ^ β :=
            Real.rpow_le_rpow_of_exponent_le hL1 hαβ
        _ ≤ (M * J) ^ β := Real.rpow_le_rpow (by linarith) hL2 hβ0
        _ = M ^ β * (J : ℝ) ^ β := Real.mul_rpow hM0.le hJ0.le
    have h2 : c * ((J : ℝ) ^ n / n.factorial) ≤ K * (M ^ β * (J : ℝ) ^ β) :=
      (mul_le_mul_of_nonneg_left hch hc.le).trans
        ((h J hJ).trans (mul_le_mul_of_nonneg_left hLpow hK.le))
    rw [← mul_div_assoc, div_le_iff₀ hfact] at h2
    rw [Real.rpow_sub hJ0, Real.rpow_natCast,
      div_le_div_iff₀ (Real.rpow_pos_of_pos hJ0 _) hc]
    calc (J : ℝ) ^ n * c = c * (J : ℝ) ^ n := mul_comm _ _
      _ ≤ K * (M ^ β * (J : ℝ) ^ β) * n.factorial := h2
      _ = K * M ^ β * n.factorial * (J : ℝ) ^ β := by ring
  have hT := (tendsto_rpow_atTop (sub_pos.2 hβn)).comp tendsto_natCast_atTop_atTop
  obtain ⟨J, hJ1, hJ2⟩ := ((hT.eventually_gt_atTop
    (K * M ^ β * n.factorial / c)).and (Filter.eventually_ge_atTop 1)).exists
  exact absurd (key J hJ2) (not_le.2 hJ1)

/-- **Volume-one dyadic endpoint lower bound** (the volume-one rectangle example), half-open convention,
in arbitrary positive block dimensions: any Lebesgue logarithmic endpoint estimate
with power `α` for `M_𝒱` requires `α ≥ m - 1 = n`. -/
public theorem endpointPower_ge_of_volumeOneDyadic {n : ℕ} (hn : 1 ≤ n)
    (d : Fin (n + 1) → ℕ) (hd : ∀ i, 0 < d i) (α C : ℝ)
    (h : _root_.Zygmund.DyadicFamilies.FixedFamily.EndpointEstimate volume rectangleIco (volumeOneDyadic d) α C) :
    (n : ℝ) ≤ α := by
  have hD : 1 ≤ lcmDims d := by
    have hne : ∀ s : Finset (Fin (n + 1)), s.lcm d ≠ 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.lcm_insert]
        intro h0
        rcases (lcm_eq_zero_iff _ _).1 h0 with h0 | h0
        · exact (hd a).ne' h0
        · exact ih h0
    exact Nat.pos_of_ne_zero (hne Finset.univ)
  refine le_of_choose_le_log_rpow_scaled hn hD (c := (2 : ℝ) ^ (-((∑ i, d i : ℕ) : ℤ)))
    (K := max C 0 * 2) (by positivity) fun J hJ => ?_
  have hloc : LocallyIntegrable (smallBlockIndicator d J) volume :=
    (locallyIntegrable_const 1).indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
  have hlev : 0 < volumeOneBlockLevel d J := by
    unfold volumeOneBlockLevel
    positivity
  have h1 := (volumeOneDyadic_levelSet_lower d hd J hJ).trans
    (h (smallBlockIndicator d J) hloc (volumeOneBlockLevel d J) hlev)
  change ENNReal.ofReal ((2 : ℝ) ^ (-((∑ i, d i : ℕ) : ℤ)) * (((n + 1) * J + n).choose n : ℝ)) ≤
    ENNReal.ofReal C * _root_.Zygmund.DyadicFamilies.Signed.logIntegral α (volumeOneBlockLevel d J)
      (smallBlockIndicator d J) at h1
  rw [volumeOneBlock_logIntegral d hd J α] at h1
  have h2 := _root_.Zygmund.DyadicFamilies.Signed.le_max_mul_of_ofReal_le (mul_nonneg zero_le_two (Real.rpow_nonneg
    (zero_le_one.trans (_root_.Zygmund.DyadicFamilies.Signed.one_le_log_exp_add (by positivity))) _)) h1
  exact h2.trans_eq (by ring)

/-- **Volume-one dyadic endpoint lower bound** (the volume-one rectangle example), `(lower, upper]`
convention, in arbitrary positive block dimensions. -/
public theorem endpointPower_ge_of_volumeOneDyadic_rectangle {n : ℕ} (hn : 1 ≤ n)
    (d : Fin (n + 1) → ℕ) (hd : ∀ i, 0 < d i) (α C : ℝ)
    (h : _root_.Zygmund.DyadicFamilies.FixedFamily.EndpointEstimate volume rectangle (volumeOneDyadic d) α C) :
    (n : ℝ) ≤ α := by
  have hcount : (volumeOneDyadic d).Countable :=
    (_root_.Zygmund.DyadicFamilies.FixedFamily.gridRectangles_countable (standardProductGrid d)).mono fun _ hI => hI.1
  have hico : _root_.Zygmund.DyadicFamilies.FixedFamily.EndpointEstimate volume rectangleIco (volumeOneDyadic d) α C :=
    (_root_.Zygmund.DyadicFamilies.Continuous.endpointBound_rectangleIco_iff Measure.AbsolutelyContinuous.rfl hcount).2 h
  exact endpointPower_ge_of_volumeOneDyadic hn d hd α C hico

/-- **Volume-one continuous endpoint lower bound** (the volume-one rectangle example,
the Zygmund estimates for separately monotone maps, the strong estimate for separately monotone maps), in arbitrary positive block
dimensions: any Lebesgue logarithmic endpoint estimate with power `α` for the open
volume-one family `𝓡_φ` (`φ(s) = (∏_{i<m} s_i^{d_i})^{-1/d_m}`) requires `α ≥ m - 1 = n`. -/
public theorem endpointPower_ge_of_volumeOneContinuous {n : ℕ} (hn : 1 ≤ n)
    (d : Fin (n + 1) → ℕ) (hd : ∀ i, 0 < d i) (α C : ℝ)
    (h : _root_.Zygmund.DyadicFamilies.Continuous.EndpointBound volume _root_.Zygmund.DyadicFamilies.Continuous.openRectangle
      (zygmundRectangles d (volumeOnePhiReal d)) α C) :
    (n : ℝ) ≤ α := by
  have hD : 1 ≤ lcmDims d := by
    have hne : ∀ s : Finset (Fin (n + 1)), s.lcm d ≠ 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.lcm_insert]
        intro h0
        rcases (lcm_eq_zero_iff _ _).1 h0 with h0 | h0
        · exact (hd a).ne' h0
        · exact ih h0
    exact Nat.pos_of_ne_zero (hne Finset.univ)
  refine le_of_choose_le_log_rpow_scaled hn hD (c := (2 : ℝ) ^ (-((∑ i, d i : ℕ) : ℤ)))
    (K := max C 0 * 2) (by positivity) fun J hJ => ?_
  have hloc : LocallyIntegrable (smallBlockIndicator d J) volume :=
    (locallyIntegrable_const 1).indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
  have hlev : 0 < volumeOneBlockLevel d J := by
    unfold volumeOneBlockLevel
    positivity
  have h1 := (volumeOneContinuous_levelSet_lower d hd J hJ).trans
    (h (smallBlockIndicator d J) hloc (volumeOneBlockLevel d J) hlev)
  change ENNReal.ofReal ((2 : ℝ) ^ (-((∑ i, d i : ℕ) : ℤ)) * (((n + 1) * J + n).choose n : ℝ)) ≤
    ENNReal.ofReal C * _root_.Zygmund.DyadicFamilies.Signed.logIntegral α (volumeOneBlockLevel d J)
      (smallBlockIndicator d J) at h1
  rw [volumeOneBlock_logIntegral d hd J α] at h1
  have h2 := _root_.Zygmund.DyadicFamilies.Signed.le_max_mul_of_ofReal_le (mul_nonneg zero_le_two (Real.rpow_nonneg
    (zero_le_one.trans (_root_.Zygmund.DyadicFamilies.Signed.one_le_log_exp_add (by positivity))) _)) h1
  exact h2.trans_eq (by ring)

end

end Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne
