module

public import Zygmund.DependentSides.LowerBounds.MonomialAndCoupledStatements
import Zygmund.Continuous.FreeSides.Lower
import Zygmund.Continuous.Monomial

public section

namespace Zygmund.DyadicFamilies.HalfOpen.DependentSideLowerBounds

/-- Apply the dyadic free-side estimate to the grid family defined by integer exponents. -/
theorem integerMonomialLower :
    IntegerMonomialLower := by
  intro N
  obtain ⟨c, hc, hlow⟩ := freeScaleLowerAllExponents N
  refine ⟨c, hc, fun m d hd hsum k hk1 hkm a D p hp => ?_⟩
  let aR : Fin m → Fin m → ℝ := fun j i => (a j i : ℝ)
  have hdyadic :=
    (hlow m d hd hsum k hk1 hkm (Continuous.monomialScales k aR)
      (Continuous.monomialScales_pos aR)).2
      (Continuous.monomialScales_dyadic_completion a) D p hp
  have hpow_prod : ∀ (u : Fin m → ℤ) (j : Fin m),
      (2 : ℝ) ^ (Finset.sum (Finset.univ.filter fun i : Fin m => (i : ℕ) < k)
          fun i => a j i * u i) =
        Finset.prod (Finset.univ.filter fun i : Fin m => (i : ℕ) < k)
          fun i => ((2 : ℝ) ^ (u i)) ^ aR j i := by
    intro u j
    rw [← Real.rpow_intCast, Int.cast_sum, Real.rpow_sum_of_pos two_pos]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_intCast 2 (u i), ← Real.rpow_mul zero_le_two]
    congr 1
    simp only [aR]
    push_cast
    ring
  have hEq :
      Continuous.dyadicScaleRectangles D (Continuous.monomialScales k aR) =
        _root_.Zygmund.DyadicFamilies.scaleRectangles D {u | ∀ j : Fin m, k ≤ (j : ℕ) →
          u j = Finset.sum (Finset.univ.filter fun i : Fin m => (i : ℕ) < k)
            fun i => a j i * u i} := by
    ext R
    constructor
    · rintro ⟨hRgrid, s, ⟨_, hsmon⟩, hsides⟩
      choose u hu using hRgrid
      have hs_eq : ∀ i, s i = (2 : ℝ) ^ (u i) := fun i => by
        have h1 := hsides i ⟨0, hd i⟩
        have h2 := (D i).side_length (u i) (R i) (hu i) ⟨0, hd i⟩
        exact h1.symm.trans h2
      refine ⟨u, fun j hj => ?_, hu⟩
      have hpow : (2 : ℝ) ^ (u j) =
          (2 : ℝ) ^ (Finset.sum (Finset.univ.filter fun i : Fin m => (i : ℕ) < k)
            fun i => a j i * u i) := by
        calc (2 : ℝ) ^ (u j)
            = s j := (hs_eq j).symm
          _ = Finset.prod (Finset.univ.filter fun i : Fin m => (i : ℕ) < k)
                fun i => s i ^ aR j i := hsmon j hj
          _ = Finset.prod (Finset.univ.filter fun i : Fin m => (i : ℕ) < k)
                fun i => ((2 : ℝ) ^ (u i)) ^ aR j i :=
              Finset.prod_congr rfl fun i _ => by rw [hs_eq i]
          _ = (2 : ℝ) ^ (Finset.sum (Finset.univ.filter fun i : Fin m => (i : ℕ) < k)
                fun i => a j i * u i) := (hpow_prod u j).symm
      exact le_antisymm ((zpow_le_zpow_iff_right₀ one_lt_two).1 hpow.le)
        ((zpow_le_zpow_iff_right₀ one_lt_two).1 hpow.ge)
    · rintro ⟨u, huΓ, hRu⟩
      refine ⟨fun i => ⟨u i, hRu i⟩, fun i => (2 : ℝ) ^ (u i),
        ⟨fun i => zpow_pos two_pos (u i), fun j hj => ?_⟩,
        fun i l => (D i).side_length (u i) (R i) (hRu i) l⟩
      exact (congrArg (fun v : ℤ => (2 : ℝ) ^ v) (huΓ j hj)).trans (hpow_prod u j)
  rwa [hEq] at hdyadic

end Zygmund.DyadicFamilies.HalfOpen.DependentSideLowerBounds
