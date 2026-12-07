module

public import Zygmund.MaximalEstimates.Dyadic.Statements
public import Zygmund.MartingaleEstimates.MaximalSquare
public import Zygmund.MartingaleEstimates.SquareFunctions
public import Zygmund.MaximalEstimates.GlobalCoordinateEstimate
public import Zygmund.DyadicGeometry.ProductStepFunctions

/-!
# Square-function estimates

* `ordinaryMaximal`: the composite bound `‖M_𝒟 g‖_p ≤ (p')^m ‖g‖_p` of
  the product of one-parameter dyadic maximal bounds.
* `squareEstimate`: the product maximal square-function estimate.
* `scalar`: the scalar estimate for `Ψ_p(a, b) = a² / b^(2-p)`.
* `weightedSquareEstimate`: the weighted square-function estimate
  for `u, v ∈ L¹(I₀)` with `v > 0` almost everywhere, summed over all dyadic `Q ⊂ I₀`.
* `productSquareEstimate`: the product square-function estimate.

For a parent `Q` and a child
`J`, the scalar estimate applied to `(⟨u⟩_Q, ⟨v⟩_Q)` and `(⟨u⟩_J, ⟨v⟩_J)`, together with
`⟨v⟩_J ≤ 2^d ⟨v⟩_Q`, gives the increment in the weighted square-function argument. Multiplying by `|J|` and summing over the
children cancels the linear terms, since `∑_J |J| (⟨u⟩_J - ⟨u⟩_Q) = 0`, and leaves
`2^{-d(2-p)} (p-1)/(3-p) ∫_Q |Δ_Q u|² / ⟨v⟩_Q^{2-p} ≤ ∑_J |J| Ψ_p(⟨u⟩_J, ⟨v⟩_J) - |Q| Ψ_p(⟨u⟩_Q, ⟨v⟩_Q)`.
Summing over the cubes of the first `N` generations below `I₀` telescopes to the cubes `J`
of generation `N`, where Hölder's inequality gives `|J| Ψ_p(⟨u⟩_J, ⟨v⟩_J) ≤ ∫_J Ψ_p(u, v)`.
Monotone convergence in `N` gives the sum over all scales.

The cubes of the first `N` generations below a cube `I` are `interior I N`, obtained by
repeatedly bisecting every side (`Zygmund.Dyadic.Geometry.level`); the cubes of
generation `N` are `leaves I N`. For a grid cube `I₀`, the grid cubes contained in `I₀`
are exactly these descendants.

The product square-function estimate applies the weighted square-function estimate successively in the blocks of `A`, using
Fubini. In one block `j` (`weightedSquare_block`), almost every slice `y ↦ u(z, y)`,
`y ↦ v(z, y)` of `u, v ∈ L¹(I₀)` is integrable on `I₀^j` with `v(z, ·) > 0` almost
everywhere; the weighted square-function estimate applies on these slices and Tonelli integrates the slice
estimates over the other blocks `z`. Since `Δ_{K^A}` and `E_{K^A}` compose the one-block
operators with the largest block innermost, the blocks are added in increasing order
(`productSquare_all`): for `A = B ∪ {j}` with `j > B`, the estimate for `B`, applied on
`I₀` with `I₀^j` replaced by `K^j` to `Δ^j_{K^j} u` and `E^j_{K^j} v`, is followed by the
one-block estimate in block `j`.
-/

open BoxIntegral MeasureTheory
open scoped BigOperators ENNReal Classical

@[expose] public section

namespace Zygmund.DyadicFamilies.Maximal

open Zygmund.RectangleGeometry Zygmund.Dyadic.Specification Zygmund.Dyadic.Geometry

noncomputable section

/-! ## The ordinary product maximal bound, the maximal square-function estimate and the
scalar estimate -/

/-- **The ordinary product maximal inequality** (the product of one-parameter dyadic maximal bounds, composite bound):
`‖M_𝒟 g‖_p ≤ (p')^m ‖g‖_p` for `1 < p < ∞`. Every rectangular average is dominated by the
ordered composition `M_{𝒟¹} ⋯ M_{𝒟^m}` of the one-coordinate dyadic maximal operators,
each of which has the one-parameter dyadic bound with constant `p'`. -/
theorem ordinaryMaximal : OrdinaryMaximal :=
  Zygmund.Dyadic.Specification.ordinary_product_maximal_estimate

/-- **Product maximal square-function estimate**:
`‖𝓜_𝒟 g‖_p ≤ 2^(6d+10) ‖S_𝒟 g‖_p` for `1 ≤ p ≤ 3/2` and finite expansions
`g = ∑_{I ∈ ℋ} Δ_I g`. -/
theorem squareEstimate : SquareEstimate :=
  Zygmund.Dyadic.Specification.maximal_square_function_estimate

/-- **The scalar estimate**, from the lower bound
`q'' ≥ 2(p-1)/(3-p) h² / max{b, b+η}^(2-p)` for `q(s) = Ψ_p(a + s h, b + s η)` and the
fundamental theorem of calculus applied twice. -/
theorem scalar : Scalar :=
  Zygmund.Dyadic.Specification.scalar_estimate

/-! ## One parent cube -/

variable {d : ℕ}

/-- `|Q| ⟨g⟩_Q = ∫_Q g`. -/
theorem volume_mul_cubeMean (Q : Box (Fin d)) (g : (Fin d → ℝ) → ℝ) :
    volume.real (Q : Set (Fin d → ℝ)) * cubeMean Q g =
      ∫ x in (Q : Set (Fin d → ℝ)), g x := by
  unfold cubeMean
  field_simp [ne_of_gt (box_volume_pos Q)]

/-- Integrals over the boxes of a partition add up to the integral over the top box. -/
theorem sum_integral_partition {I : Box (Fin d)} (π : Prepartition I)
    (hπ : π.IsPartition) (g : (Fin d → ℝ) → ℝ)
    (hg : IntegrableOn g (I : Set (Fin d → ℝ)) volume) :
    (∑ Q ∈ π.boxes, ∫ x in (Q : Set (Fin d → ℝ)), g x) =
      ∫ x in (I : Set (Fin d → ℝ)), g x := by
  rw [← hπ.iUnion_eq, Prepartition.iUnion_def]
  exact (integral_biUnion_finset π.boxes
    (fun Q _ => Q.measurableSet_coe) π.pairwiseDisjoint
    (fun Q hQ => hg.mono_set (π.le_of_mem hQ))).symm

theorem sum_volume_partition {I : Box (Fin d)} (π : Prepartition I)
    (hπ : π.IsPartition) :
    (∑ Q ∈ π.boxes, volume.real (Q : Set (Fin d → ℝ))) =
      volume.real (I : Set (Fin d → ℝ)) := by
  simpa only [hπ.iUnion_eq] using (π.measure_iUnion_toReal volume).symm

/-- `∑_J |J| (⟨g⟩_J - ⟨g⟩_I) = ∫_I g - |I| ⟨g⟩_I = 0` over a partition of `I`. -/
theorem sum_volume_mul_mean_sub {I : Box (Fin d)} (π : Prepartition I)
    (hπ : π.IsPartition) (g : (Fin d → ℝ) → ℝ)
    (hg : IntegrableOn g (I : Set (Fin d → ℝ)) volume) :
    (∑ Q ∈ π.boxes, volume.real (Q : Set (Fin d → ℝ)) *
      (cubeMean Q g - cubeMean I g)) = 0 := by
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  simp_rw [volume_mul_cubeMean]
  rw [sum_integral_partition π hπ g hg, ← Finset.sum_mul, sum_volume_partition π hπ,
    volume_mul_cubeMean, sub_self]

theorem child_volume {Q R : Box (Fin d)} (hR : R ∈ Prepartition.splitCenter Q) :
    volume.real (R : Set (Fin d → ℝ)) =
      volume.real (Q : Set (Fin d → ℝ)) / (2 : ℝ) ^ d := by
  simp only [measureReal_def, Box.volume_apply']
  simp_rw [Prepartition.upper_sub_lower_of_mem_splitCenter hR]
  rw [Finset.prod_div_distrib]
  simp

theorem integral_eq_volume_mul {Q : Box (Fin d)}
    {g : (Fin d → ℝ) → ℝ} {c : ℝ} (hg : ∀ x ∈ Q, g x = c) :
    (∫ x in (Q : Set (Fin d → ℝ)), g x) =
      volume.real (Q : Set (Fin d → ℝ)) * c := by
  calc
    _ = ∫ _ in (Q : Set (Fin d → ℝ)), c :=
      setIntegral_congr_fun Q.measurableSet_coe hg
    _ = _ := by rw [setIntegral_const, smul_eq_mul]

/-- A function positive almost everywhere on `Q` has a positive average over `Q`. -/
theorem cubeMean_pos_of_ae (Q : Box (Fin d)) (g : (Fin d → ℝ) → ℝ)
    (hg : IntegrableOn g (Q : Set (Fin d → ℝ)) volume)
    (hpos : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin d → ℝ))), 0 < g x) :
    0 < cubeMean Q g := by
  have hnonneg : 0 ≤ᵐ[volume.restrict (Q : Set (Fin d → ℝ))] g :=
    hpos.mono fun x hx => hx.le
  have hall : ∀ᵐ x ∂volume, x ∈ (Q : Set (Fin d → ℝ)) → 0 < g x :=
    (ae_restrict_iff' Q.measurableSet_coe).mp hpos
  have hsupp : volume (Q : Set (Fin d → ℝ)) ≤
      volume (Function.support g ∩ (Q : Set (Fin d → ℝ))) := by
    refine measure_mono_ae ?_
    filter_upwards [hall] with x hx hxQ
    exact ⟨(hx hxQ).ne', hxQ⟩
  unfold cubeMean
  apply div_pos ?_ (box_volume_pos Q)
  apply (setIntegral_pos_iff_support_of_nonneg_ae hnonneg hg).mpr
  exact lt_of_lt_of_le (ENNReal.toReal_pos_iff.mp (box_volume_pos Q)).1 hsupp

/-- A child average of a function nonnegative almost everywhere is at most `2^d` times
the parent average: `⟨v⟩_J ≤ |J|⁻¹ ∫_Q v = 2^d ⟨v⟩_Q`. -/
theorem cubeMean_child_le {Q R : Box (Fin d)}
    (hR : R ∈ Prepartition.splitCenter Q) (g : (Fin d → ℝ) → ℝ)
    (hg : IntegrableOn g (Q : Set (Fin d → ℝ)) volume)
    (hnonneg : 0 ≤ᵐ[volume.restrict (Q : Set (Fin d → ℝ))] g) :
    cubeMean R g ≤ (2 : ℝ) ^ d * cubeMean Q g := by
  have hle : (R : Set (Fin d → ℝ)) ⊆ Q := (Prepartition.splitCenter Q).le_of_mem hR
  have hi := setIntegral_mono_set hg hnonneg (Filter.Eventually.of_forall hle)
  unfold cubeMean
  rw [child_volume hR]
  apply (div_le_iff₀ (div_pos (box_volume_pos Q) (pow_pos (by norm_num) d))).mpr
  calc
    _ ≤ ∫ x in (Q : Set (Fin d → ℝ)), g x := hi
    _ = (2 : ℝ) ^ d *
        ((∫ x in (Q : Set (Fin d → ℝ)), g x) / volume.real (Q : Set (Fin d → ℝ))) *
        (volume.real (Q : Set (Fin d → ℝ)) / (2 : ℝ) ^ d) := by
      field_simp [ne_of_gt (box_volume_pos Q), ne_of_gt (pow_pos (by norm_num : (0 : ℝ) < 2) d)]

/-- `Δ_Q u = ⟨u⟩_J - ⟨u⟩_Q` on each child `J`, so disjointness of the children turns the
integral over `Q` into a sum over the children. -/
theorem integral_difference_square (Q : Box (Fin d))
    (u : (Fin d → ℝ) → ℝ) (b r : ℝ) :
    (∫ x in (Q : Set (Fin d → ℝ)), (cubeDifference Q u x) ^ 2 / Real.rpow b r) =
      ∑ R ∈ (Prepartition.splitCenter Q).boxes,
        volume.real (R : Set (Fin d → ℝ)) * (cubeMean R u - cubeMean Q u) ^ 2 /
          Real.rpow b r := by
  rw [← sum_integral_partition (Prepartition.splitCenter Q)
    (Prepartition.isPartition_splitCenter Q)
    (fun x => (cubeDifference Q u x) ^ 2 / Real.rpow b r)
    (integrableOn_comp_cubeDifference Q u (fun a => a ^ 2 / Real.rpow b r))]
  apply Finset.sum_congr rfl
  intro R hR
  calc
    _ = volume.real (R : Set (Fin d → ℝ)) *
        ((cubeMean R u - cubeMean Q u) ^ 2 / Real.rpow b r) :=
      integral_eq_volume_mul (fun x hx => by rw [cubeDifference_apply_child hR u hx])
    _ = _ := by ring

/-- The scalar estimate with the dyadic child-to-parent factor (the increment in the weighted square-function argument):
if `b₁ ≤ 2^d b₀`, then
`(a₁ - a₀)² / b₀^(2-p) ≤ 2^{d(2-p)} (3-p)/(p-1) [Ψ_p(a₁,b₁) - Ψ_p(a₀,b₀)
  - 2a₀(a₁-a₀)/b₀^(2-p) + (2-p)a₀²(b₁-b₀)/b₀^(3-p)]`. -/
theorem scalar_pair_estimate (d : ℕ) (p a₀ a₁ b₀ b₁ : ℝ)
    (hp : 1 < p) (hp2 : p ≤ 2) (hb₀ : 0 < b₀) (hb₁ : 0 < b₁)
    (hratio : b₁ ≤ (2 : ℝ) ^ d * b₀) :
    (a₁ - a₀) ^ 2 / Real.rpow b₀ (2 - p) ≤
      (Real.rpow 2 ((d : ℝ) * (2 - p)) * ((3 - p) / (p - 1))) *
        (_root_.Zygmund.Dyadic.scalarPsi p a₁ b₁ - _root_.Zygmund.Dyadic.scalarPsi p a₀ b₀ -
          2 * a₀ * (a₁ - a₀) / Real.rpow b₀ (2 - p) +
          (2 - p) * a₀ ^ 2 * (b₁ - b₀) / Real.rpow b₀ (3 - p)) := by
  have hp1 : 0 < p - 1 := by linarith
  have h3p : 0 < 3 - p := by linarith
  have htwo : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have hmax : max b₀ b₁ ≤ (2 : ℝ) ^ d * b₀ := by
    apply max_le _ hratio
    calc
      b₀ = 1 * b₀ := by ring
      _ ≤ (2 : ℝ) ^ d * b₀ := mul_le_mul_of_nonneg_right htwo hb₀.le
  have hmaxpos : 0 < max b₀ b₁ := lt_of_lt_of_le hb₀ (le_max_left _ _)
  have hD : 0 < Real.rpow 2 ((d : ℝ) * (2 - p)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hmaxpow : 0 < Real.rpow (max b₀ b₁) (2 - p) :=
    Real.rpow_pos_of_pos hmaxpos _
  have hpow : Real.rpow (max b₀ b₁) (2 - p) ≤
      Real.rpow 2 ((d : ℝ) * (2 - p)) * Real.rpow b₀ (2 - p) := by
    calc
      _ ≤ Real.rpow ((2 : ℝ) ^ d * b₀) (2 - p) :=
        Real.rpow_le_rpow hmaxpos.le hmax (sub_nonneg.mpr hp2)
      _ = Real.rpow ((2 : ℝ) ^ d) (2 - p) * Real.rpow b₀ (2 - p) :=
        Real.mul_rpow (x := (2 : ℝ) ^ d) (y := b₀) (z := 2 - p)
          (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d) hb₀.le
      _ = _ := congrArg (fun t : ℝ => t * Real.rpow b₀ (2 - p))
        (Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2) d (2 - p)).symm
  have hdiv := div_le_div_of_nonneg_left (sq_nonneg (a₁ - a₀)) hmaxpow hpow
  have hcompare : (a₁ - a₀) ^ 2 / Real.rpow b₀ (2 - p) ≤
      Real.rpow 2 ((d : ℝ) * (2 - p)) *
        ((a₁ - a₀) ^ 2 / Real.rpow (max b₀ b₁) (2 - p)) := by
    calc
      _ = Real.rpow 2 ((d : ℝ) * (2 - p)) *
          ((a₁ - a₀) ^ 2 /
            (Real.rpow 2 ((d : ℝ) * (2 - p)) * Real.rpow b₀ (2 - p))) := by
        rw [← mul_div_assoc, mul_div_mul_left _ _ (ne_of_gt hD)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hdiv hD.le
  have hs := _root_.Zygmund.Dyadic.scalar_estimate p a₀ (a₁ - a₀) b₀ (b₁ - b₀) hp hp2 hb₀ (by linarith)
  have haeq : a₀ + (a₁ - a₀) = a₁ := by ring
  have hbeq : b₀ + (b₁ - b₀) = b₁ := by ring
  rw [haeq, hbeq] at hs
  have hK : 0 ≤ Real.rpow 2 ((d : ℝ) * (2 - p)) * ((3 - p) / (p - 1)) :=
    mul_nonneg hD.le (div_nonneg h3p.le hp1.le)
  calc
    _ ≤ Real.rpow 2 ((d : ℝ) * (2 - p)) *
        ((a₁ - a₀) ^ 2 / Real.rpow (max b₀ b₁) (2 - p)) := hcompare
    _ = (Real.rpow 2 ((d : ℝ) * (2 - p)) * ((3 - p) / (p - 1))) *
        ((p - 1) / (3 - p) *
          ((a₁ - a₀) ^ 2 / Real.rpow (max b₀ b₁) (2 - p))) := by
      field_simp [ne_of_gt hp1, ne_of_gt h3p, ne_of_gt hmaxpow]
    _ ≤ _ := mul_le_mul_of_nonneg_left hs hK

/-- **One parent cube.** Summing the increment in the weighted square-function argument over the children of `Q`, weighted by
`|J|`, cancels both linear terms:
`∫_Q |Δ_Q u|² / ⟨v⟩_Q^{2-p} ≤ 2^{d(2-p)} (3-p)/(p-1)
  [∑_J |J| Ψ_p(⟨u⟩_J, ⟨v⟩_J) - |Q| Ψ_p(⟨u⟩_Q, ⟨v⟩_Q)]`. -/
theorem weighted_parent_step (Q : Box (Fin d))
    (u v : (Fin d → ℝ) → ℝ) (p : ℝ) (hp : 1 < p) (hp2 : p ≤ 2)
    (hu : IntegrableOn u (Q : Set (Fin d → ℝ)) volume)
    (hv : IntegrableOn v (Q : Set (Fin d → ℝ)) volume)
    (hvpos : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin d → ℝ))), 0 < v x) :
    (∫ x in (Q : Set (Fin d → ℝ)),
        (cubeDifference Q u x) ^ 2 / Real.rpow (cubeMean Q v) (2 - p)) ≤
      (Real.rpow 2 ((d : ℝ) * (2 - p)) * ((3 - p) / (p - 1))) *
        ((∑ R ∈ (Prepartition.splitCenter Q).boxes,
            volume.real (R : Set (Fin d → ℝ)) *
              _root_.Zygmund.Dyadic.scalarPsi p (cubeMean R u) (cubeMean R v)) -
          volume.real (Q : Set (Fin d → ℝ)) *
            _root_.Zygmund.Dyadic.scalarPsi p (cubeMean Q u) (cubeMean Q v)) := by
  have hpair (R : Box (Fin d)) (hR : R ∈ (Prepartition.splitCenter Q).boxes) :=
    scalar_pair_estimate d p (cubeMean Q u) (cubeMean R u) (cubeMean Q v) (cubeMean R v)
      hp hp2 (cubeMean_pos_of_ae Q v hv hvpos)
      (cubeMean_pos_of_ae R v (hv.mono_set ((Prepartition.splitCenter Q).le_of_mem hR))
        (ae_restrict_of_ae_restrict_of_subset ((Prepartition.splitCenter Q).le_of_mem hR)
          hvpos))
      (cubeMean_child_le hR v hv (hvpos.mono fun x hx => hx.le))
  have hcancel :
      (∑ R ∈ (Prepartition.splitCenter Q).boxes,
        volume.real (R : Set (Fin d → ℝ)) *
          (_root_.Zygmund.Dyadic.scalarPsi p (cubeMean R u) (cubeMean R v) -
            _root_.Zygmund.Dyadic.scalarPsi p (cubeMean Q u) (cubeMean Q v) -
            2 * cubeMean Q u * (cubeMean R u - cubeMean Q u) /
              Real.rpow (cubeMean Q v) (2 - p) +
            (2 - p) * (cubeMean Q u) ^ 2 * (cubeMean R v - cubeMean Q v) /
              Real.rpow (cubeMean Q v) (3 - p))) =
        (∑ R ∈ (Prepartition.splitCenter Q).boxes,
          volume.real (R : Set (Fin d → ℝ)) *
            _root_.Zygmund.Dyadic.scalarPsi p (cubeMean R u) (cubeMean R v)) -
        volume.real (Q : Set (Fin d → ℝ)) *
          _root_.Zygmund.Dyadic.scalarPsi p (cubeMean Q u) (cubeMean Q v) := by
    calc
      _ = (∑ R ∈ (Prepartition.splitCenter Q).boxes,
            volume.real (R : Set (Fin d → ℝ)) *
              _root_.Zygmund.Dyadic.scalarPsi p (cubeMean R u) (cubeMean R v)) -
          (∑ R ∈ (Prepartition.splitCenter Q).boxes, volume.real (R : Set (Fin d → ℝ))) *
            _root_.Zygmund.Dyadic.scalarPsi p (cubeMean Q u) (cubeMean Q v) -
          (2 * cubeMean Q u / Real.rpow (cubeMean Q v) (2 - p)) *
            (∑ R ∈ (Prepartition.splitCenter Q).boxes,
              volume.real (R : Set (Fin d → ℝ)) * (cubeMean R u - cubeMean Q u)) +
          ((2 - p) * (cubeMean Q u) ^ 2 / Real.rpow (cubeMean Q v) (3 - p)) *
            (∑ R ∈ (Prepartition.splitCenter Q).boxes,
              volume.real (R : Set (Fin d → ℝ)) * (cubeMean R v - cubeMean Q v)) := by
        simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro R _
        ring
      _ = _ := by
        simp only [sum_volume_partition (Prepartition.splitCenter Q)
            (Prepartition.isPartition_splitCenter Q),
          sum_volume_mul_mean_sub (Prepartition.splitCenter Q)
            (Prepartition.isPartition_splitCenter Q) u hu,
          sum_volume_mul_mean_sub (Prepartition.splitCenter Q)
            (Prepartition.isPartition_splitCenter Q) v hv,
          mul_zero, sub_zero, add_zero]
  rw [integral_difference_square]
  calc
    _ ≤ ∑ R ∈ (Prepartition.splitCenter Q).boxes,
        (Real.rpow 2 ((d : ℝ) * (2 - p)) * ((3 - p) / (p - 1))) *
          (volume.real (R : Set (Fin d → ℝ)) *
            (_root_.Zygmund.Dyadic.scalarPsi p (cubeMean R u) (cubeMean R v) -
              _root_.Zygmund.Dyadic.scalarPsi p (cubeMean Q u) (cubeMean Q v) -
              2 * cubeMean Q u * (cubeMean R u - cubeMean Q u) /
                Real.rpow (cubeMean Q v) (2 - p) +
              (2 - p) * (cubeMean Q u) ^ 2 * (cubeMean R v - cubeMean Q v) /
                Real.rpow (cubeMean Q v) (3 - p))) := by
      apply Finset.sum_le_sum
      intro R hR
      convert mul_le_mul_of_nonneg_left (hpair R hR) (box_volume_pos R).le using 1 <;> ring
    _ = _ := by rw [← Finset.mul_sum, hcancel]

/-- Telescoping a scalar quantity over the first `N` generations below `I`:
`∑_{Q ∈ interior I N} (∑_{J ∈ ch(Q)} f(J) - f(Q)) = ∑_{J ∈ leaves I N} f(J) - f(I)`. -/
theorem sum_interior_child_sub [Nonempty (Fin d)]
    (I : Box (Fin d)) (N : ℕ) (f : Box (Fin d) → ℝ) :
    (∑ Q ∈ interior I N,
      ((∑ R ∈ (Prepartition.splitCenter Q).boxes, f R) - f Q)) =
      (∑ Q ∈ leaves I N, f Q) - f I := by
  rw [sum_interior]
  have hstep (n : ℕ) :
      (∑ Q ∈ (level I n).boxes,
        ((∑ R ∈ (Prepartition.splitCenter Q).boxes, f R) - f Q)) =
      (∑ Q ∈ (level I (n + 1)).boxes, f Q) - ∑ Q ∈ (level I n).boxes, f Q := by
    simp only [Finset.sum_sub_distrib, level_succ, Prepartition.biUnion,
      Prepartition.sum_biUnion_boxes]
  simp_rw [hstep]
  convert Finset.sum_range_sub (fun n : ℕ => ∑ Q ∈ (level I n).boxes, f Q) N using 1
  simp [leaves]

/-! ## The cubes of the last generation: Hölder's inequality -/

/-- Hölder's inequality on a cube `J`, for `0 ≤ r ≤ 1` and `v > 0` almost everywhere on `J`:
`(∫_J |u|)² ≤ ∫_J |u|²/v^r · ∫_J v^r ≤ ∫_J |u|²/v^r · (∫_J v)^r |J|^{1-r}`. -/
theorem lintegral_abs_sq_le (J : Box (Fin d)) (u v : (Fin d → ℝ) → ℝ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hum : AEMeasurable u (volume.restrict (J : Set (Fin d → ℝ))))
    (hvm : AEMeasurable v (volume.restrict (J : Set (Fin d → ℝ))))
    (hvpos : ∀ᵐ x ∂(volume.restrict (J : Set (Fin d → ℝ))), 0 < v x) :
    (∫⁻ x in (J : Set (Fin d → ℝ)), ENNReal.ofReal |u x|) ^ 2 ≤
      (∫⁻ x in (J : Set (Fin d → ℝ)), ENNReal.ofReal (u x ^ 2 / v x ^ r)) *
        ((∫⁻ x in (J : Set (Fin d → ℝ)), ENNReal.ofReal (v x)) ^ r *
          volume (J : Set (Fin d → ℝ)) ^ (1 - r)) := by
  set μ := volume.restrict (J : Set (Fin d → ℝ))
  set F : (Fin d → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal (u x ^ 2 / v x ^ r)
  set G : (Fin d → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal (v x ^ r)
  have hF : AEMeasurable F μ := ((hum.pow_const 2).div (hvm.pow_const r)).ennreal_ofReal
  have hG : AEMeasurable G μ := (hvm.pow_const r).ennreal_ofReal
  -- Cauchy–Schwarz: `|u| = (|u|²/v^r)^{1/2} (v^r)^{1/2}` where `v > 0`.
  have hCS := ENNReal.lintegral_mul_norm_pow_le (μ := μ) hF hG (p := 1 / 2) (q := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hpt : ∀ᵐ x ∂μ, ENNReal.ofReal |u x| = F x ^ (1 / 2 : ℝ) * G x ^ (1 / 2 : ℝ) := by
    filter_upwards [hvpos] with x hx
    have hvr : 0 < v x ^ r := Real.rpow_pos_of_pos hx r
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    simp only [F, G]
    rw [← ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) hvr.le), div_mul_cancel₀ _ hvr.ne',
      ← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul]
    norm_num
  have hU : ∫⁻ x, ENNReal.ofReal |u x| ∂μ ≤
      (∫⁻ x, F x ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, G x ∂μ) ^ (1 / 2 : ℝ) := by
    rw [lintegral_congr_ae hpt]
    exact hCS
  -- Hölder with exponents `1/r` and `1/(1-r)`: `∫_J v^r ≤ (∫_J v)^r |J|^{1-r}`.
  have hH := ENNReal.lintegral_mul_norm_pow_le (μ := μ) hvm.ennreal_ofReal
    (aemeasurable_const (b := (1 : ℝ≥0∞))) (p := r) (q := 1 - r) hr0 (by linarith) (by ring)
  have hμ : μ Set.univ = volume (J : Set (Fin d → ℝ)) := Measure.restrict_apply_univ _
  simp only [ENNReal.one_rpow, mul_one, lintegral_one, hμ] at hH
  have hGv : ∫⁻ x, G x ∂μ = ∫⁻ x, ENNReal.ofReal (v x) ^ r ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hvpos] with x hx
    simp only [G]
    rw [ENNReal.ofReal_rpow_of_nonneg hx.le hr0]
  have hW : ∫⁻ x, G x ∂μ ≤
      (∫⁻ x, ENNReal.ofReal (v x) ∂μ) ^ r * volume (J : Set (Fin d → ℝ)) ^ (1 - r) := by
    rw [hGv]
    exact hH
  calc (∫⁻ x, ENNReal.ofReal |u x| ∂μ) ^ 2
      ≤ ((∫⁻ x, F x ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, G x ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = (∫⁻ x, F x ∂μ) * ∫⁻ x, G x ∂μ := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num
    _ ≤ _ := by gcongr

/-- **The cubes of the last generation.** For `1 < p ≤ 2`, Hölder's inequality
`|⟨u⟩_J|² ≤ ⟨|u|²/v^{2-p}⟩_J ⟨v^{2-p}⟩_J ≤ ⟨|u|²/v^{2-p}⟩_J ⟨v⟩_J^{2-p}` gives
`|J| Ψ_p(⟨u⟩_J, ⟨v⟩_J) ≤ ∫_J Ψ_p(u, v)`. -/
theorem volume_mul_scalarPsi_le (J : Box (Fin d)) (u v : (Fin d → ℝ) → ℝ) (p : ℝ)
    (hp : 1 < p) (hp2 : p ≤ 2)
    (hu : IntegrableOn u (J : Set (Fin d → ℝ)) volume)
    (hv : IntegrableOn v (J : Set (Fin d → ℝ)) volume)
    (hvpos : ∀ᵐ x ∂(volume.restrict (J : Set (Fin d → ℝ))), 0 < v x)
    (hΨ : IntegrableOn (fun x => u x ^ 2 / v x ^ (2 - p)) (J : Set (Fin d → ℝ)) volume) :
    volume.real (J : Set (Fin d → ℝ)) * _root_.Zygmund.Dyadic.scalarPsi p (cubeMean J u) (cubeMean J v) ≤
      ∫ x in (J : Set (Fin d → ℝ)), u x ^ 2 / v x ^ (2 - p) := by
  set r := 2 - p with hr
  have hr0 : 0 ≤ r := by linarith
  have hr1 : r ≤ 1 := by linarith
  set L := volume.real (J : Set (Fin d → ℝ))
  have hL : 0 < L := box_volume_pos J
  have hLt : volume (J : Set (Fin d → ℝ)) ≠ ⊤ := J.measure_coe_lt_top volume |>.ne
  have hvnn : 0 ≤ᵐ[volume.restrict (J : Set (Fin d → ℝ))] v := hvpos.mono fun x hx => hx.le
  have hΨnn : 0 ≤ᵐ[volume.restrict (J : Set (Fin d → ℝ))] fun x => u x ^ 2 / v x ^ r :=
    hvpos.mono fun x hx => div_nonneg (sq_nonneg _) (Real.rpow_pos_of_pos hx r).le
  have key := lintegral_abs_sq_le J u v hr0 hr1 hu.aestronglyMeasurable.aemeasurable
    hv.aestronglyMeasurable.aemeasurable hvpos
  -- The three integrals as real numbers.
  rw [← ofReal_integral_eq_lintegral_ofReal hΨ hΨnn,
    ← ofReal_integral_eq_lintegral_ofReal hv hvnn,
    ← ofReal_integral_eq_lintegral_ofReal hu.abs (Filter.Eventually.of_forall fun x => abs_nonneg _)] at key
  set Iu := ∫ x in (J : Set (Fin d → ℝ)), u x
  set Iabs := ∫ x in (J : Set (Fin d → ℝ)), |u x|
  set Iv := ∫ x in (J : Set (Fin d → ℝ)), v x
  set P := ∫ x in (J : Set (Fin d → ℝ)), u x ^ 2 / v x ^ r
  have hIv : 0 < Iv := by
    have h := cubeMean_pos_of_ae J v hv hvpos
    unfold cubeMean at h
    exact (div_pos_iff_of_pos_right hL).mp h
  have hP : 0 ≤ P := integral_nonneg_of_ae hΨnn
  have hIabs : 0 ≤ Iabs := integral_nonneg fun x => abs_nonneg _
  have hvolJ : volume (J : Set (Fin d → ℝ)) = ENNReal.ofReal L :=
    (ENNReal.ofReal_toReal hLt).symm
  rw [hvolJ, ENNReal.ofReal_rpow_of_nonneg hIv.le hr0,
    ENNReal.ofReal_rpow_of_nonneg hL.le (by linarith),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hIv.le _),
    ← ENNReal.ofReal_mul hP, ← ENNReal.ofReal_pow hIabs,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hP (mul_nonneg (Real.rpow_nonneg hIv.le _)
      (Real.rpow_nonneg hL.le _)))] at key
  -- `|∫_J u| ≤ ∫_J |u|`.
  have habs : Iu ^ 2 ≤ Iabs ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_integral_le_integral_abs) 2
  have hkey : Iu ^ 2 ≤ P * (Iv ^ r * L ^ (1 - r)) := habs.trans key
  -- Divide by `|J|^{1-r} ⟨v⟩_J^r |J|^r = |J| ⟨v⟩_J^r`.
  have hLr : L ^ (1 - r) * L ^ r = L := by
    rw [← Real.rpow_add hL, sub_add_cancel, Real.rpow_one]
  have hIvr : 0 < Iv ^ r := Real.rpow_pos_of_pos hIv r
  have hLpow : 0 < L ^ r := Real.rpow_pos_of_pos hL r
  unfold _root_.Zygmund.Dyadic.scalarPsi cubeMean
  change L * ((Iu / L) ^ 2 / Real.rpow (Iv / L) r) ≤ P
  rw [show Real.rpow (Iv / L) r = (Iv / L) ^ r from rfl, Real.div_rpow hIv.le hL.le]
  have hLHS : L * ((Iu / L) ^ 2 / (Iv ^ r / L ^ r)) = Iu ^ 2 * L ^ r / (L * Iv ^ r) := by
    field_simp
  rw [hLHS, div_le_iff₀ (mul_pos hL hIvr)]
  calc Iu ^ 2 * L ^ r ≤ P * (Iv ^ r * L ^ (1 - r)) * L ^ r := by gcongr
    _ = P * (L * Iv ^ r) := by
        rw [show P * (Iv ^ r * L ^ (1 - r)) * L ^ r =
          P * Iv ^ r * (L ^ (1 - r) * L ^ r) by ring, hLr]
        ring

/-! ## The weighted square-function estimate -/

/-- **Finitely many generations.** For `u, v` integrable on a cube `I` with `v > 0` almost
everywhere and `Ψ_p(u, v)` integrable on `I`, the sum over the cubes of the first `N`
generations below `I` satisfies
`∑_Q ∫_Q |Δ_Q u|²/⟨v⟩_Q^{2-p} ≤ 2^{d(2-p)} (3-p)/(p-1) ∫_I |u|²/v^{2-p}`: the parent steps
telescope to the last generation, where Hölder's inequality applies. -/
theorem weightedSquare_interior (hd : 0 < d) (I : Box (Fin d)) (N : ℕ)
    (u v : (Fin d → ℝ) → ℝ) (p : ℝ) (hp : 1 < p) (hp2 : p ≤ 2)
    (hu : IntegrableOn u (I : Set (Fin d → ℝ)) volume)
    (hv : IntegrableOn v (I : Set (Fin d → ℝ)) volume)
    (hvpos : ∀ᵐ x ∂(volume.restrict (I : Set (Fin d → ℝ))), 0 < v x)
    (hΨ : IntegrableOn (fun x => u x ^ 2 / v x ^ (2 - p)) (I : Set (Fin d → ℝ)) volume) :
    (∑ Q ∈ interior I N, ∫ x in (Q : Set (Fin d → ℝ)),
        (cubeDifference Q u x) ^ 2 / (cubeMean Q v) ^ (2 - p)) ≤
      (2 : ℝ) ^ ((d : ℝ) * (2 - p)) * ((3 - p) / (p - 1)) *
        ∫ x in (I : Set (Fin d → ℝ)), u x ^ 2 / v x ^ (2 - p) := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hK : 0 ≤ Real.rpow 2 ((d : ℝ) * (2 - p)) * ((3 - p) / (p - 1)) :=
    mul_nonneg (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le
      (div_nonneg (by linarith) (by linarith))
  have hsub : ∀ Q ∈ interior I N, (Q : Set (Fin d → ℝ)) ⊆ I := fun Q hQ =>
    le_of_mem_descendants (interior_subset_descendants I N hQ)
  have hleaf : ∀ J ∈ leaves I N, (J : Set (Fin d → ℝ)) ⊆ I := fun J hJ =>
    (level I N).le_of_mem hJ
  have htop : 0 ≤ volume.real (I : Set (Fin d → ℝ)) *
      _root_.Zygmund.Dyadic.scalarPsi p (cubeMean I u) (cubeMean I v) := by
    apply mul_nonneg (box_volume_pos I).le
    unfold _root_.Zygmund.Dyadic.scalarPsi
    exact div_nonneg (sq_nonneg _)
      (Real.rpow_pos_of_pos (cubeMean_pos_of_ae I v hv hvpos) _).le
  calc (∑ Q ∈ interior I N, ∫ x in (Q : Set (Fin d → ℝ)),
        (cubeDifference Q u x) ^ 2 / (cubeMean Q v) ^ (2 - p))
      ≤ ∑ Q ∈ interior I N,
        (Real.rpow 2 ((d : ℝ) * (2 - p)) * ((3 - p) / (p - 1))) *
          ((∑ R ∈ (Prepartition.splitCenter Q).boxes,
              volume.real (R : Set (Fin d → ℝ)) *
                _root_.Zygmund.Dyadic.scalarPsi p (cubeMean R u) (cubeMean R v)) -
            volume.real (Q : Set (Fin d → ℝ)) *
              _root_.Zygmund.Dyadic.scalarPsi p (cubeMean Q u) (cubeMean Q v)) := by
        apply Finset.sum_le_sum
        intro Q hQ
        exact weighted_parent_step Q u v p hp hp2 (hu.mono_set (hsub Q hQ))
          (hv.mono_set (hsub Q hQ)) (ae_restrict_of_ae_restrict_of_subset (hsub Q hQ) hvpos)
    _ = (Real.rpow 2 ((d : ℝ) * (2 - p)) * ((3 - p) / (p - 1))) *
        ((∑ J ∈ leaves I N, volume.real (J : Set (Fin d → ℝ)) *
            _root_.Zygmund.Dyadic.scalarPsi p (cubeMean J u) (cubeMean J v)) -
          volume.real (I : Set (Fin d → ℝ)) *
            _root_.Zygmund.Dyadic.scalarPsi p (cubeMean I u) (cubeMean I v)) := by
      rw [← Finset.mul_sum, sum_interior_child_sub]
    _ ≤ (Real.rpow 2 ((d : ℝ) * (2 - p)) * ((3 - p) / (p - 1))) *
        ((∑ J ∈ leaves I N, ∫ x in (J : Set (Fin d → ℝ)), u x ^ 2 / v x ^ (2 - p)) -
          volume.real (I : Set (Fin d → ℝ)) *
            _root_.Zygmund.Dyadic.scalarPsi p (cubeMean I u) (cubeMean I v)) := by
      gcongr with J hJ
      exact volume_mul_scalarPsi_le J u v p hp hp2 (hu.mono_set (hleaf J hJ))
        (hv.mono_set (hleaf J hJ)) (ae_restrict_of_ae_restrict_of_subset (hleaf J hJ) hvpos)
        (hΨ.mono_set (hleaf J hJ))
    _ = (Real.rpow 2 ((d : ℝ) * (2 - p)) * ((3 - p) / (p - 1))) *
        ((∫ x in (I : Set (Fin d → ℝ)), u x ^ 2 / v x ^ (2 - p)) -
          volume.real (I : Set (Fin d → ℝ)) *
            _root_.Zygmund.Dyadic.scalarPsi p (cubeMean I u) (cubeMean I v)) := by
      rw [show leaves I N = (level I N).boxes from rfl,
        sum_integral_partition (level I N) (level_isPartition I N) _ hΨ]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_self _ htop) hK

/-- **A weighted square-function estimate**: for a grid cube `I₀`,
`u, v ∈ L¹(I₀)` with `v > 0` almost everywhere and `1 < p ≤ 2`,
`∑_{Q ∈ 𝒟, Q ⊂ I₀} ∫_Q |Δ_Q u|²/⟨v⟩_Q^{2-p} ≤ 2^{d(2-p)} (3-p)/(p-1) ∫_{I₀} |u|²/v^{2-p}`.
If the right side is infinite there is nothing to prove. Otherwise every finite set of
dyadic subcubes lies in the first `N` generations below `I₀` for some `N`, where
`weightedSquare_interior` applies; the sum over all scales is the supremum of these finite
sums (monotone convergence). -/
theorem weightedSquareEstimate : WeightedSquareEstimate := by
  intro d hd D Q₀ hQ₀ u v hu hv hvpos p hp hp2
  obtain ⟨l₀, hl₀⟩ := hQ₀
  have hc : 0 < (2 : ℝ) ^ ((d : ℝ) * (2 - p)) * ((3 - p) / (p - 1)) :=
    mul_pos (Real.rpow_pos_of_pos two_pos _) (div_pos (by linarith) (by linarith))
  have hΨm : AEMeasurable (fun x => u x ^ 2 / v x ^ (2 - p))
      (volume.restrict (Q₀ : Set (Fin d → ℝ))) :=
    (hu.aestronglyMeasurable.aemeasurable.pow_const 2).div
      (hv.aestronglyMeasurable.aemeasurable.pow_const _)
  by_cases hinf : ∫⁻ x in (Q₀ : Set (Fin d → ℝ)), ENNReal.ofReal (u x ^ 2 / v x ^ (2 - p)) = ⊤
  · rw [hinf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']
    exact le_top
  have hΨnn : ∀ᵐ x ∂(volume.restrict (Q₀ : Set (Fin d → ℝ))), 0 ≤ u x ^ 2 / v x ^ (2 - p) :=
    hvpos.mono fun x hx => div_nonneg (sq_nonneg _) (Real.rpow_pos_of_pos hx _).le
  have hΨ : IntegrableOn (fun x => u x ^ 2 / v x ^ (2 - p)) (Q₀ : Set (Fin d → ℝ)) volume := by
    refine (integrable_toReal_of_lintegral_ne_top hΨm.ennreal_ofReal hinf).congr ?_
    filter_upwards [hΨnn] with x hx
    exact ENNReal.toReal_ofReal hx
  -- The bound for the first `N` generations, in `[0, ∞]`.
  have hfin : ∀ N : ℕ, (∑ Q ∈ interior Q₀ N, ∫⁻ x in (Q : Set (Fin d → ℝ)),
      ENNReal.ofReal ((cubeDifference Q u x) ^ 2 / (cubeMean Q v) ^ (2 - p))) ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) * (2 - p)) * ((3 - p) / (p - 1))) *
        ∫⁻ x in (Q₀ : Set (Fin d → ℝ)), ENNReal.ofReal (u x ^ 2 / v x ^ (2 - p)) := by
    intro N
    have hQsub : ∀ Q ∈ interior Q₀ N, (Q : Set (Fin d → ℝ)) ⊆ Q₀ := fun Q hQ =>
      le_of_mem_descendants (interior_subset_descendants Q₀ N hQ)
    have hnn : ∀ Q ∈ interior Q₀ N, ∀ x,
        0 ≤ (cubeDifference Q u x) ^ 2 / (cubeMean Q v) ^ (2 - p) := fun Q hQ x =>
      div_nonneg (sq_nonneg _) (Real.rpow_pos_of_pos (cubeMean_pos_of_ae Q v
        (hv.mono_set (hQsub Q hQ)) (ae_restrict_of_ae_restrict_of_subset (hQsub Q hQ) hvpos))
        _).le
    have hterm : ∀ Q ∈ interior Q₀ N, ∫⁻ x in (Q : Set (Fin d → ℝ)),
        ENNReal.ofReal ((cubeDifference Q u x) ^ 2 / (cubeMean Q v) ^ (2 - p)) =
        ENNReal.ofReal (∫ x in (Q : Set (Fin d → ℝ)),
          (cubeDifference Q u x) ^ 2 / (cubeMean Q v) ^ (2 - p)) := fun Q hQ =>
      (ofReal_integral_eq_lintegral_ofReal
        (integrableOn_comp_cubeDifference Q u (fun a => a ^ 2 / (cubeMean Q v) ^ (2 - p)))
        (Filter.Eventually.of_forall (hnn Q hQ))).symm
    rw [Finset.sum_congr rfl hterm,
      ← ENNReal.ofReal_sum_of_nonneg (fun Q hQ => integral_nonneg (hnn Q hQ)),
      ← ofReal_integral_eq_lintegral_ofReal hΨ hΨnn, ← ENNReal.ofReal_mul hc.le]
    exact ENNReal.ofReal_le_ofReal (weightedSquare_interior hd Q₀ N u v p hp hp2 hu hv hvpos hΨ)
  -- All scales: each finite set of subcubes lies in finitely many generations.
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have hlev : ∀ Q : subcubes D Q₀, ∃ l : ℤ, Q.1 ∈ D.cubes l := fun Q => Q.2.1
  choose lev hlev using hlev
  set K : ℤ := ∑ Q ∈ s, |lev Q| + |l₀| + 1 with hKdef
  have hS : 0 ≤ ∑ Q ∈ s, |lev Q| := Finset.sum_nonneg fun Q _ => abs_nonneg (lev Q)
  have hK1 : ∀ Q ∈ s, -K < lev Q := by
    intro Q hQ
    have h1 : |lev Q| ≤ ∑ Q ∈ s, |lev Q| :=
      Finset.single_le_sum (f := fun Q => |lev Q|) (fun Q _ => abs_nonneg (lev Q)) hQ
    have h2 := neg_abs_le (lev Q)
    have h3 := abs_nonneg l₀
    linarith
  have hK0 : -K ≤ l₀ := by
    have h2 := neg_abs_le l₀
    linarith
  have hsub : ∀ Q ∈ s, Q.1 ∈ interior Q₀ (l₀ + K).toNat := by
    intro Q hQ
    have hmem : Q.1 ∈ interiorCubes D Q₀ K :=
      ⟨⟨lev Q, hK1 Q hQ, hlev Q⟩, Q.2.2⟩
    rw [interiorCubes_eq_interior D hd hl₀ hK0] at hmem
    exact Finset.mem_coe.mp hmem
  calc (∑ Q ∈ s, ∫⁻ x in (Q.1 : Set (Fin d → ℝ)),
        ENNReal.ofReal ((cubeDifference Q.1 u x) ^ 2 / (cubeMean Q.1 v) ^ (2 - p)))
      = ∑ Q ∈ s.map (Function.Embedding.subtype (· ∈ subcubes D Q₀)),
          ∫⁻ x in (Q : Set (Fin d → ℝ)),
            ENNReal.ofReal ((cubeDifference Q u x) ^ 2 / (cubeMean Q v) ^ (2 - p)) := by
        rw [Finset.sum_map]
        rfl
    _ ≤ ∑ Q ∈ interior Q₀ (l₀ + K).toNat, ∫⁻ x in (Q : Set (Fin d → ℝ)),
          ENNReal.ofReal ((cubeDifference Q u x) ^ 2 / (cubeMean Q v) ^ (2 - p)) := by
        apply Finset.sum_le_sum_of_subset
        intro Q hQ
        obtain ⟨Q', hQ', rfl⟩ := Finset.mem_map.mp hQ
        exact hsub Q' hQ'
    _ ≤ _ := hfin _

/-! ## Superadditivity of the lower integral over sums -/

/-- `∑_{i ∈ s} ∫ f_i ≤ ∫ ∑_{i ∈ s} f_i` for arbitrary nonnegative functions. -/
theorem sum_lintegral_le_lintegral_sum {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    ∑ i ∈ s, ∫⁻ x, f i x ∂μ ≤ ∫⁻ x, ∑ i ∈ s, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

/-- `∑'_i ∫ f_i ≤ ∫ ∑'_i f_i` for arbitrary nonnegative functions. -/
theorem tsum_lintegral_le_lintegral_tsum {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : ι → α → ℝ≥0∞) :
    ∑' i, ∫⁻ x, f i x ∂μ ≤ ∫⁻ x, ∑' i, f i x ∂μ := by
  rw [tsum_eq_iSup_sum]
  exact iSup_le fun s => (sum_lintegral_le_lintegral_sum μ s f).trans
    (lintegral_mono fun x => sum_le_tsum s)

/-! ## Slices in one coordinate block

For a block `j` of `x ∈ ∏_i ℝ^{d_i}`, write `x = (z, y)` with `y = x_j` and `z` the other
blocks; `Fin.insertNth j y z` is the point with these blocks. Lebesgue measure is the product
of Lebesgue measure in `z` and in `y`, so Fubini–Tonelli applies to the slices
`y ↦ f (Fin.insertNth j y z)`. -/

/-- The product of the factors `R_i`, `i ≠ j`, of a rectangle `R`, in the coordinates `z`. -/
def otherBlocks {n : ℕ} {d : Fin (n + 1) → ℕ} (R : Rectangle d) (j : Fin (n + 1)) :
    Set (∀ k : Fin n, Fin (d (j.succAbove k)) → ℝ) :=
  {z | ∀ k, z k ∈ (R (j.succAbove k) : Set (Fin (d (j.succAbove k)) → ℝ))}

/-- Splitting off block `j`: `(z, y) ↦ x` with `x_j = y` and the other blocks given by `z`. -/
def insertBlock {n : ℕ} {d : Fin (n + 1) → ℕ} (j : Fin (n + 1)) :
    ((∀ k : Fin n, Fin (d (j.succAbove k)) → ℝ) × (Fin (d j) → ℝ)) ≃ᵐ ProductPoint d :=
  MeasurableEquiv.prodComm.trans
    (MeasurableEquiv.piFinSuccAbove (fun i => Fin (d i) → ℝ) j).symm

theorem insertBlock_apply {n : ℕ} {d : Fin (n + 1) → ℕ} (j : Fin (n + 1))
    (p : (∀ k : Fin n, Fin (d (j.succAbove k)) → ℝ) × (Fin (d j) → ℝ)) :
    insertBlock j p = Fin.insertNth j p.2 p.1 := rfl

theorem measurePreserving_insertBlock {n : ℕ} {d : Fin (n + 1) → ℕ} (j : Fin (n + 1)) :
    MeasurePreserving (insertBlock (d := d) j) volume volume :=
  (MeasurePreserving.symm _ (measurePreserving_piFinSuccAbove
    (fun i => (volume : Measure (Fin (d i) → ℝ))) j)).comp Measure.measurePreserving_swap

theorem insertBlock_preimage {n : ℕ} {d : Fin (n + 1) → ℕ} (j : Fin (n + 1))
    (R : Rectangle d) :
    insertBlock j ⁻¹' productRectangle R =
      otherBlocks R j ×ˢ (R j : Set (Fin (d j) → ℝ)) := by
  ext ⟨z, y⟩
  simp only [Set.mem_preimage, insertBlock_apply, productRectangle, otherBlocks, Set.mem_prod,
    Set.mem_ofPred_eq]
  rw [Fin.forall_iff_succAbove j]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  exact and_comm

/-- Lebesgue measure on a rectangle `R` is the product of Lebesgue measure on the other
blocks and on `R_j`. -/
theorem measurePreserving_insertBlock_restrict {n : ℕ} {d : Fin (n + 1) → ℕ}
    (j : Fin (n + 1)) (R : Rectangle d) :
    MeasurePreserving (insertBlock j)
      ((volume.restrict (otherBlocks R j)).prod
        (volume.restrict (R j : Set (Fin (d j) → ℝ))))
      (volume.restrict (productRectangle R)) := by
  have h := (measurePreserving_insertBlock j).restrict_preimage_emb
    (insertBlock j).measurableEmbedding (productRectangle R)
  rwa [insertBlock_preimage, Measure.volume_eq_prod, ← Measure.prod_restrict] at h

/-- Tonelli in block `j`, as an inequality valid for every nonnegative function. -/
theorem lintegral_le_slices {n : ℕ} {d : Fin (n + 1) → ℕ} (j : Fin (n + 1))
    (R : Rectangle d) (F : ProductPoint d → ℝ≥0∞) :
    ∫⁻ x in productRectangle R, F x ≤
      ∫⁻ z in otherBlocks R j, ∫⁻ y in (R j : Set (Fin (d j) → ℝ)),
        F (Fin.insertNth j y z) := by
  rw [← (measurePreserving_insertBlock_restrict j R).lintegral_comp_emb
    (insertBlock j).measurableEmbedding F]
  exact lintegral_prod_le _

/-- Tonelli in block `j`. -/
theorem lintegral_eq_slices {n : ℕ} {d : Fin (n + 1) → ℕ} (j : Fin (n + 1))
    (R : Rectangle d) (F : ProductPoint d → ℝ≥0∞)
    (hF : AEMeasurable F (volume.restrict (productRectangle R))) :
    ∫⁻ x in productRectangle R, F x =
      ∫⁻ z in otherBlocks R j, ∫⁻ y in (R j : Set (Fin (d j) → ℝ)),
        F (Fin.insertNth j y z) := by
  have hm := measurePreserving_insertBlock_restrict j R
  rw [← hm.lintegral_comp_emb (insertBlock j).measurableEmbedding F]
  exact lintegral_prod _ (hF.comp_quasiMeasurePreserving hm.quasiMeasurePreserving)

/-- A property holding almost everywhere on `R` holds on almost every slice in block `j`. -/
theorem ae_slices {n : ℕ} {d : Fin (n + 1) → ℕ} (j : Fin (n + 1)) (R : Rectangle d)
    {P : ProductPoint d → Prop}
    (h : ∀ᵐ x ∂(volume.restrict (productRectangle R)), P x) :
    ∀ᵐ z ∂(volume.restrict (otherBlocks R j)),
      ∀ᵐ y ∂(volume.restrict (R j : Set (Fin (d j) → ℝ))), P (Fin.insertNth j y z) :=
  Measure.ae_ae_of_ae_prod
    ((measurePreserving_insertBlock_restrict j R).quasiMeasurePreserving.ae h)

/-- Almost every slice in block `j` of a function integrable on `R` is integrable on `R_j`. -/
theorem integrableOn_slices {n : ℕ} {d : Fin (n + 1) → ℕ} (j : Fin (n + 1))
    (R : Rectangle d) {f : ProductPoint d → ℝ}
    (hf : IntegrableOn f (productRectangle R) volume) :
    ∀ᵐ z ∂(volume.restrict (otherBlocks R j)),
      IntegrableOn (fun y => f (Fin.insertNth j y z)) (R j : Set (Fin (d j) → ℝ)) volume :=
  ((measurePreserving_insertBlock_restrict j R).integrable_comp_emb
    (insertBlock j).measurableEmbedding |>.2 hf).prod_right_ae

theorem otherBlocks_update {n : ℕ} {d : Fin (n + 1) → ℕ} (R : Rectangle d)
    (j : Fin (n + 1)) (Q : Box (Fin (d j))) :
    otherBlocks (Function.update R j Q) j = otherBlocks R j := by
  ext z
  simp only [otherBlocks, Set.mem_ofPred_eq]
  exact forall_congr' fun k => by rw [Function.update_of_ne (Fin.succAbove_ne j k)]

/-- Replacing the factor `R_j` by a smaller cube gives a smaller rectangle. -/
theorem productRectangle_update_subset {m : ℕ} {d : Fin m → ℕ} (R : Rectangle d)
    (j : Fin m) {Q : Box (Fin (d j))} (hQ : (Q : Set (Fin (d j) → ℝ)) ⊆ R j) :
    productRectangle (Function.update R j Q) ⊆ productRectangle R := by
  intro x hx
  refine (mem_productRectangle R x).2 fun i => ?_
  have h := (mem_productRectangle _ x).1 hx i
  by_cases hij : i = j
  · subst hij
    rw [Function.update_self] at h
    exact hQ h
  · rwa [Function.update_of_ne hij] at h

/-- On the slice through `z`, the operators in block `j` are the one-cube operators. -/
theorem coordinateAverage_insertNth {n : ℕ} {d : Fin (n + 1) → ℕ} (j : Fin (n + 1))
    (Q : Box (Fin (d j))) (f : ProductPoint d → ℝ) (y : Fin (d j) → ℝ)
    (z : ∀ k : Fin n, Fin (d (j.succAbove k)) → ℝ) :
    coordinateAverage j Q f (Fin.insertNth j y z) =
      cubeAverage Q (fun y' => f (Fin.insertNth j y' z)) y := by
  simp only [coordinateAverage, Fin.update_insertNth, Fin.insertNth_apply_same]

theorem coordinateDifference_insertNth {n : ℕ} {d : Fin (n + 1) → ℕ} (j : Fin (n + 1))
    (Q : Box (Fin (d j))) (f : ProductPoint d → ℝ) (y : Fin (d j) → ℝ)
    (z : ∀ k : Fin n, Fin (d (j.succAbove k)) → ℝ) :
    coordinateDifference j Q f (Fin.insertNth j y z) =
      cubeDifference Q (fun y' => f (Fin.insertNth j y' z)) y := by
  simp only [coordinateDifference, Fin.update_insertNth, Fin.insertNth_apply_same]

/-- `E^j_Q f` is integrable on `R` when `f` is and `Q ⊂ R_j`: it is the average of `f` over the
slice, `z ↦ |Q|⁻¹ ∫_Q f(z, ·)`, on `{x_j ∈ Q}` and zero elsewhere. -/
theorem integrableOn_coordinateAverage {n : ℕ} {d : Fin (n + 1) → ℕ} (j : Fin (n + 1))
    (R : Rectangle d) {Q : Box (Fin (d j))} (hQ : (Q : Set (Fin (d j) → ℝ)) ⊆ R j)
    {f : ProductPoint d → ℝ} (hf : IntegrableOn f (productRectangle R) volume) :
    IntegrableOn (coordinateAverage j Q f) (productRectangle R) volume := by
  have hsub := productRectangle_update_subset R j hQ
  have hm := measurePreserving_insertBlock_restrict j (Function.update R j Q)
  rw [otherBlocks_update, Function.update_self] at hm
  have hcomp : Integrable (f ∘ insertBlock j)
      ((volume.restrict (otherBlocks R j)).prod
        (volume.restrict (Q : Set (Fin (d j) → ℝ)))) :=
    (hm.integrable_comp_emb (insertBlock j).measurableEmbedding).2 (hf.mono_set hsub)
  have : IsFiniteMeasure (volume.restrict (Q : Set (Fin (d j) → ℝ))) :=
    isFiniteMeasure_restrict.2 (Q.measure_coe_lt_top volume).ne
  have hQint : IntegrableOn (coordinateAverage j Q f)
      (productRectangle (Function.update R j Q)) volume := by
    rw [IntegrableOn, ← hm.integrable_comp_emb (insertBlock j).measurableEmbedding]
    refine (hcomp.integral_prod_left.mul_prod
      (integrable_const ((volume.real (Q : Set (Fin (d j) → ℝ)))⁻¹))).congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem Q.measurableSet_coe)] with p hp
    simp only [Function.comp_apply, insertBlock_apply, coordinateAverage_insertNth, cubeAverage,
      Set.indicator_of_mem hp, cubeMean, div_eq_mul_inv]
  refine hQint.of_forall_sdiff_eq_zero (measurableSet_productRectangle R) fun x hx => ?_
  apply coordinateAverage_of_notMem
  intro hxj
  apply hx.2
  refine (mem_productRectangle _ x).2 fun i => ?_
  by_cases hij : i = j
  · subst hij
    rw [Function.update_self]
    exact hxj
  · rw [Function.update_of_ne hij]
    exact (mem_productRectangle R x).1 hx.1 i

/-- `Δ^j_Q f = ∑_{J ∈ ch(Q)} E^j_J f - E^j_Q f` is integrable on `R` when `f` is and
`Q ⊂ R_j`. -/
theorem integrableOn_coordinateDifference {n : ℕ} {d : Fin (n + 1) → ℕ} (j : Fin (n + 1))
    (R : Rectangle d) {Q : Box (Fin (d j))} (hQ : (Q : Set (Fin (d j) → ℝ)) ⊆ R j)
    {f : ProductPoint d → ℝ} (hf : IntegrableOn f (productRectangle R) volume) :
    IntegrableOn (coordinateDifference j Q f) (productRectangle R) volume := by
  rw [coordinateDifference_eq_sum]
  exact (integrable_finsetSum' _ fun J hJ => integrableOn_coordinateAverage j R
    (((Prepartition.splitCenter Q).le_of_mem hJ).trans hQ) hf).sub
    (integrableOn_coordinateAverage j R hQ hf)

/-- If `v > 0` almost everywhere on `R` and `Q ⊂ R_j`, then `E^j_Q v > 0` almost everywhere on
`R` with `R_j` replaced by `Q`: almost every slice average `⟨v(z, ·)⟩_Q` is positive. -/
theorem coordinateAverage_pos_ae {n : ℕ} {d : Fin (n + 1) → ℕ} (j : Fin (n + 1))
    (R : Rectangle d) {Q : Box (Fin (d j))} (hQ : (Q : Set (Fin (d j) → ℝ)) ⊆ R j)
    {v : ProductPoint d → ℝ} (hv : IntegrableOn v (productRectangle R) volume)
    (hvpos : ∀ᵐ x ∂(volume.restrict (productRectangle R)), 0 < v x) :
    ∀ᵐ x ∂(volume.restrict (productRectangle (Function.update R j Q))),
      0 < coordinateAverage j Q v x := by
  have hm := measurePreserving_insertBlock_restrict j (Function.update R j Q)
  rw [otherBlocks_update, Function.update_self] at hm
  have hgood : ∀ᵐ z ∂(volume.restrict (otherBlocks R j)), ∀ y ∈ (Q : Set (Fin (d j) → ℝ)),
      0 < coordinateAverage j Q v (Fin.insertNth j y z) := by
    filter_upwards [integrableOn_slices j R hv, ae_slices j R hvpos] with z h1 h2 y hy
    rw [coordinateAverage_insertNth, cubeAverage, Set.indicator_of_mem hy]
    exact cubeMean_pos_of_ae Q _ (h1.mono_set hQ) (ae_restrict_of_ae_restrict_of_subset hQ h2)
  have hprod : ∀ᵐ p ∂((volume.restrict (otherBlocks R j)).prod
      (volume.restrict (Q : Set (Fin (d j) → ℝ)))),
      0 < coordinateAverage j Q v (insertBlock j p) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hgood,
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem Q.measurableSet_coe)] with p h1 h2
    exact h1 p.2 h2
  rw [← hm.map_eq]
  exact (insertBlock j).measurableEmbedding.ae_map_iff.2 hprod

/-! ## One coordinate block of the product estimate -/

/-- **One block of the product square-function estimate.** For a product of grid cubes `R`, functions `u, v`
integrable on `R` with `v > 0` almost everywhere, and a block `j`,
`∑_{Q ∈ 𝒟^j, Q ⊂ R_j} ∫_{R, x_j ∈ Q} |Δ^j_Q u|² / (E^j_Q v)^{2-p}
  ≤ 2^{d_j(2-p)} (3-p)/(p-1) ∫_R |u|²/v^{2-p}`.
On almost every slice in block `j` this is the weighted square-function estimate; the slices are then
integrated over the other blocks (Fubini–Tonelli). -/
theorem weightedSquare_block {n : ℕ} {d : Fin (n + 1) → ℕ} (D : ∀ i, CubeGrid (d i))
    (j : Fin (n + 1)) (hdj : 0 < d j) (R : Rectangle d) (hRj : ∃ l : ℤ, R j ∈ (D j).cubes l)
    (u v : ProductPoint d → ℝ)
    (hu : IntegrableOn u (productRectangle R) volume)
    (hv : IntegrableOn v (productRectangle R) volume)
    (hvpos : ∀ᵐ x ∂(volume.restrict (productRectangle R)), 0 < v x)
    (p : ℝ) (hp : 1 < p) (hp2 : p ≤ 2) :
    (∑' Q : subcubes (D j) (R j),
      ∫⁻ x in productRectangle (Function.update R j Q.1),
        ENNReal.ofReal ((coordinateDifference j Q.1 u x) ^ 2 /
          (coordinateAverage j Q.1 v x) ^ (2 - p))) ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((d j : ℝ) * (2 - p)) * ((3 - p) / (p - 1))) *
        ∫⁻ x in productRectangle R, ENNReal.ofReal ((u x) ^ 2 / (v x) ^ (2 - p)) := by
  have hΨm : AEMeasurable (fun x => ENNReal.ofReal ((u x) ^ 2 / (v x) ^ (2 - p)))
      (volume.restrict (productRectangle R)) :=
    ((hu.aestronglyMeasurable.aemeasurable.pow_const 2).div
      (hv.aestronglyMeasurable.aemeasurable.pow_const _)).ennreal_ofReal
  have hslice : ∀ᵐ z ∂(volume.restrict (otherBlocks R j)),
      IntegrableOn (fun y => u (Fin.insertNth j y z)) (R j : Set (Fin (d j) → ℝ)) volume ∧
      IntegrableOn (fun y => v (Fin.insertNth j y z)) (R j : Set (Fin (d j) → ℝ)) volume ∧
      ∀ᵐ y ∂(volume.restrict (R j : Set (Fin (d j) → ℝ))), 0 < v (Fin.insertNth j y z) := by
    filter_upwards [integrableOn_slices j R hu, integrableOn_slices j R hv,
      ae_slices j R hvpos] with z h1 h2 h3
    exact ⟨h1, h2, h3⟩
  rw [lintegral_eq_slices j R _ hΨm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc (∑' Q : subcubes (D j) (R j),
        ∫⁻ x in productRectangle (Function.update R j Q.1),
          ENNReal.ofReal ((coordinateDifference j Q.1 u x) ^ 2 /
            (coordinateAverage j Q.1 v x) ^ (2 - p)))
      ≤ ∑' Q : subcubes (D j) (R j), ∫⁻ z in otherBlocks R j,
          ∫⁻ y in (Q.1 : Set (Fin (d j) → ℝ)),
            ENNReal.ofReal ((cubeDifference Q.1 (fun y => u (Fin.insertNth j y z)) y) ^ 2 /
              (cubeMean Q.1 (fun y => v (Fin.insertNth j y z))) ^ (2 - p)) := by
        refine tsum_le_tsum fun Q => ?_
        refine (lintegral_le_slices j _ _).trans (le_of_eq ?_)
        rw [otherBlocks_update]
        refine lintegral_congr fun z => ?_
        rw [Function.update_self]
        refine setLIntegral_congr_fun Q.1.measurableSet_coe fun y hy => ?_
        rw [coordinateDifference_insertNth, coordinateAverage_insertNth, cubeAverage,
          Set.indicator_of_mem hy]
    _ ≤ ∫⁻ z in otherBlocks R j, ∑' Q : subcubes (D j) (R j),
          ∫⁻ y in (Q.1 : Set (Fin (d j) → ℝ)),
            ENNReal.ofReal ((cubeDifference Q.1 (fun y => u (Fin.insertNth j y z)) y) ^ 2 /
              (cubeMean Q.1 (fun y => v (Fin.insertNth j y z))) ^ (2 - p)) :=
        tsum_lintegral_le_lintegral_tsum _ _
    _ ≤ _ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hslice] with z hz
        exact weightedSquareEstimate (d j) hdj (D j) (R j) hRj _ _ hz.1 hz.2.1 hz.2.2 p hp hp2

/-! ## Splitting off the largest block

`Δ_{K^A}` and `E_{K^A}` compose the one-block operators in increasing block order, the largest
block innermost. For `A = B ∪ {j}` with `j > B`, therefore
`Δ_{K^A} u = Δ_{K^B} (Δ^j_{K^j} u)` and `E_{K^A} v = E_{K^B} (E^j_{K^j} v)`, and
`K^A × I^{Aᶜ} = K^B × I'^{Bᶜ}` for `I'` equal to `I` with `I_j` replaced by `K^j`. -/

/-- `sort (B ∪ {j}) = sort B ++ [j]` when `j` exceeds every element of `B`. -/
theorem sort_insert_of_lt {m : ℕ} (B : Finset (Fin m)) (j : Fin m) (hj : ∀ i ∈ B, i < j) :
    (insert j B).sort (· ≤ ·) = B.sort (· ≤ ·) ++ [j] := by
  induction B using Finset.induction_on_min with
  | empty => simp
  | @insert a s ha ih =>
    have hja : a < j := hj a (Finset.mem_insert_self a s)
    have ih' := ih fun i hi => hj i (Finset.mem_insert_of_mem hi)
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    have h1 : (insert a (insert j s)).sort (· ≤ ·) = a :: (insert j s).sort (· ≤ ·) :=
      Finset.sort_insert (· ≤ ·) (fun b hb => by
        rcases Finset.mem_insert.1 hb with rfl | hb
        · exact hja.le
        · exact (ha b hb).le) (by simp [hja.ne, has])
    have h2 : (insert a s).sort (· ≤ ·) = a :: s.sort (· ≤ ·) :=
      Finset.sort_insert (· ≤ ·) (fun b hb => (ha b hb).le) has
    rw [Finset.insert_comm, h1, ih', h2, List.cons_append]

/-- `Δ_{K^A} f` as a composition along the sorted blocks of `A`, with the cubes read from any
rectangle `Q` agreeing with `K` on `A`. -/
theorem partialDifference_eq_foldr_of_eq {m : ℕ} {d : Fin m → ℕ} (A : Finset (Fin m))
    (K : PartialRectangle d A) (Q : Rectangle d) (hQ : ∀ i (h : i ∈ A), Q i = K ⟨i, h⟩)
    (f : ProductPoint d → ℝ) :
    partialDifference A K f =
      (A.sort (· ≤ ·)).foldr (fun i g => coordinateDifference i (Q i) g) f := by
  let e : A ↪ Fin m := ⟨Subtype.val, Subtype.val_injective⟩
  have he : (Finset.univ : Finset A).map e = A := by
    ext i
    simp [e]
  have hs := Finset.map_sort e (Finset.univ : Finset A) (· ≤ ·) (· ≤ ·)
    (fun _ _ _ _ => Iff.rfl)
  rw [he] at hs
  rw [← hs, List.foldr_map]
  unfold partialDifference
  congr 1
  funext i g
  change coordinateDifference i.1 (K i) g = coordinateDifference i.1 (Q i.1) g
  rw [hQ i.1 i.2]

/-- `E_{K^A} f` as a composition along the sorted blocks of `A`. -/
theorem partialAverage_eq_foldr_of_eq {m : ℕ} {d : Fin m → ℕ} (A : Finset (Fin m))
    (K : PartialRectangle d A) (Q : Rectangle d) (hQ : ∀ i (h : i ∈ A), Q i = K ⟨i, h⟩)
    (f : ProductPoint d → ℝ) :
    partialAverage A K f =
      (A.sort (· ≤ ·)).foldr (fun i g => coordinateAverage i (Q i) g) f := by
  let e : A ↪ Fin m := ⟨Subtype.val, Subtype.val_injective⟩
  have he : (Finset.univ : Finset A).map e = A := by
    ext i
    simp [e]
  have hs := Finset.map_sort e (Finset.univ : Finset A) (· ≤ ·) (· ≤ ·)
    (fun _ _ _ _ => Iff.rfl)
  rw [he] at hs
  rw [← hs, List.foldr_map]
  unfold partialAverage
  congr 1
  funext i g
  change coordinateAverage i.1 (K i) g = coordinateAverage i.1 (Q i.1) g
  rw [hQ i.1 i.2]

/-- The restriction of `K^{B ∪ {j}}` to the blocks of `B`. -/
def restrictInsert {m : ℕ} {d : Fin m → ℕ} {B : Finset (Fin m)} {j : Fin m}
    (K : PartialRectangle d (insert j B)) : PartialRectangle d B :=
  fun i => K ⟨i.1, Finset.mem_insert_of_mem i.2⟩

/-- `Δ_{K^{B ∪ {j}}} f = Δ_{K^B} (Δ^j_{K^j} f)` when `j` exceeds every block of `B`. -/
theorem partialDifference_insert {m : ℕ} {d : Fin m → ℕ} (I : Rectangle d)
    (B : Finset (Fin m)) (j : Fin m) (hj : ∀ i ∈ B, i < j)
    (K : PartialRectangle d (insert j B)) (f : ProductPoint d → ℝ) :
    partialDifference (insert j B) K f =
      partialDifference B (restrictInsert K)
        (coordinateDifference j (K ⟨j, Finset.mem_insert_self j B⟩) f) := by
  let Q : Rectangle d := fun i => if h : i ∈ insert j B then K ⟨i, h⟩ else I i
  have hQ : ∀ i (h : i ∈ insert j B), Q i = K ⟨i, h⟩ := fun i h => by simp only [Q, dite_eq_left h]
  rw [partialDifference_eq_foldr_of_eq _ K Q hQ, sort_insert_of_lt B j hj, List.foldr_append,
    partialDifference_eq_foldr_of_eq B (restrictInsert K) Q
      (fun i h => hQ i (Finset.mem_insert_of_mem h))]
  simp only [List.foldr_cons, List.foldr_nil]
  rw [hQ j (Finset.mem_insert_self j B)]

/-- `E_{K^{B ∪ {j}}} f = E_{K^B} (E^j_{K^j} f)` when `j` exceeds every block of `B`. -/
theorem partialAverage_insert {m : ℕ} {d : Fin m → ℕ} (I : Rectangle d)
    (B : Finset (Fin m)) (j : Fin m) (hj : ∀ i ∈ B, i < j)
    (K : PartialRectangle d (insert j B)) (f : ProductPoint d → ℝ) :
    partialAverage (insert j B) K f =
      partialAverage B (restrictInsert K)
        (coordinateAverage j (K ⟨j, Finset.mem_insert_self j B⟩) f) := by
  let Q : Rectangle d := fun i => if h : i ∈ insert j B then K ⟨i, h⟩ else I i
  have hQ : ∀ i (h : i ∈ insert j B), Q i = K ⟨i, h⟩ := fun i h => by simp only [Q, dite_eq_left h]
  rw [partialAverage_eq_foldr_of_eq _ K Q hQ, sort_insert_of_lt B j hj, List.foldr_append,
    partialAverage_eq_foldr_of_eq B (restrictInsert K) Q
      (fun i h => hQ i (Finset.mem_insert_of_mem h))]
  simp only [List.foldr_cons, List.foldr_nil]
  rw [hQ j (Finset.mem_insert_self j B)]

/-- `K^{B ∪ {j}} × I^{(B ∪ {j})ᶜ} = K^B × I'^{Bᶜ}`, where `I'` is `I` with `I_j` replaced by
`K^j`. -/
theorem partialRectangleRegion_insert {m : ℕ} {d : Fin m → ℕ} (I : Rectangle d)
    (B : Finset (Fin m)) (j : Fin m) (hjB : j ∉ B) (K : PartialRectangle d (insert j B)) :
    partialRectangleRegion I (insert j B) K =
      partialRectangleRegion (Function.update I j (K ⟨j, Finset.mem_insert_self j B⟩)) B
        (restrictInsert K) := by
  ext x
  simp only [partialRectangleRegion, Set.mem_ofPred_eq]
  refine forall_congr' fun i => ?_
  by_cases hij : i = j
  · subst hij
    rw [dite_eq_left (Finset.mem_insert_self i B), dite_eq_right hjB, Function.update_self]
  · by_cases hiB : i ∈ B
    · rw [dite_eq_left (Finset.mem_insert_of_mem hiB), dite_eq_left hiB]
      rfl
    · rw [dite_eq_right (by simp [hij, hiB]), dite_eq_right hiB, Function.update_of_ne hij]

/-- The tuples `K^B ⊂ I^B` do not depend on the factor `I_j` for `j ∉ B`. -/
theorem partialSubrectangles_update {m : ℕ} {d : Fin m → ℕ} (D : ∀ i, CubeGrid (d i))
    (I : Rectangle d) (B : Finset (Fin m)) (j : Fin m) (hjB : j ∉ B) (Q : Box (Fin (d j))) :
    partialSubrectangles D (Function.update I j Q) B = partialSubrectangles D I B := by
  ext K
  simp only [partialSubrectangles, Set.mem_ofPred_eq]
  refine forall_congr' fun i => ?_
  have hij : i.1 ≠ j := fun h => hjB (h ▸ i.2)
  rw [Function.update_of_ne hij]

/-! ## The product estimate -/

/-- The one-block constant `2^{d_i(2-p)} (3-p)/(p-1)` of the weighted square-function estimate. -/
def blockConstant {m : ℕ} (d : Fin m → ℕ) (p : ℝ) (i : Fin m) : ℝ :=
  (2 : ℝ) ^ ((d i : ℝ) * (2 - p)) * ((3 - p) / (p - 1))

/-- `∏_{i ∈ A} 2^{d_i(2-p)} (3-p)/(p-1) = 2^{(2-p) ∑_{i ∈ A} d_i} ((3-p)/(p-1))^{|A|}`. -/
theorem prod_blockConstant {m : ℕ} (d : Fin m → ℕ) (p : ℝ) (A : Finset (Fin m)) :
    (∏ i ∈ A, blockConstant d p i) =
      (2 : ℝ) ^ ((2 - p) * ∑ i ∈ A, (d i : ℝ)) * ((3 - p) / (p - 1)) ^ A.card := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert j A hj ih =>
    rw [Finset.prod_insert hj, ih, Finset.sum_insert hj, Finset.card_insert_of_notMem hj,
      pow_succ, mul_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2), blockConstant,
      mul_comm (d j : ℝ) (2 - p)]
    ring

/-- The product square-function estimate for every block set `A`, including `A = ∅` (where it is an
equality with constant `1`), by induction on `A`, adding the largest block last. For
`A = B ∪ {j}` with `j > B`, fix `K^j`: the estimate for `B` on the rectangle with `I_j`
replaced by `K^j`, applied to `Δ^j_{K^j} u` and `E^j_{K^j} v`, bounds the sum over `K^B` by
`∫ |Δ^j_{K^j} u|²/(E^j_{K^j} v)^{2-p}`; summing over `K^j` and applying the one-block estimate
`weightedSquare_block` in block `j` gives the estimate for `A`. -/
theorem productSquare_all {n : ℕ} {d : Fin (n + 1) → ℕ} (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i)) (p : ℝ) (hp : 1 < p) (hp2 : p ≤ 2) (A : Finset (Fin (n + 1))) :
    ∀ (I : Rectangle d), (∀ i, ∃ l : ℤ, I i ∈ (D i).cubes l) →
    ∀ (u v : ProductPoint d → ℝ),
      IntegrableOn u (productRectangle I) volume →
      IntegrableOn v (productRectangle I) volume →
      (∀ᵐ x ∂(volume.restrict (productRectangle I)), 0 < v x) →
        (∑' K : partialSubrectangles D I A,
          ∫⁻ x in partialRectangleRegion I A K.1,
            ENNReal.ofReal ((partialDifference A K.1 u x) ^ 2 /
              (partialAverage A K.1 v x) ^ (2 - p))) ≤
          ENNReal.ofReal (∏ i ∈ A, blockConstant d p i) *
            ∫⁻ x in productRectangle I, ENNReal.ofReal ((u x) ^ 2 / (v x) ^ (2 - p)) := by
  have hc0 : ∀ i, 0 ≤ blockConstant d p i := fun i =>
    mul_nonneg (Real.rpow_pos_of_pos two_pos _).le (div_nonneg (by linarith) (by linarith))
  induction A using Finset.induction_on_max with
  | empty =>
    intro I _ u v _ _ _
    let K₀ : partialSubrectangles D I ∅ :=
      ⟨fun i => absurd i.2 (Finset.notMem_empty _), fun i => absurd i.2 (Finset.notMem_empty _)⟩
    rw [tsum_eq_single K₀ fun K hK => absurd (Subtype.ext (funext fun i =>
      absurd i.2 (Finset.notMem_empty _))) hK]
    have hreg : partialRectangleRegion I ∅ K₀.1 = productRectangle I := by
      ext x
      simp [partialRectangleRegion, productRectangle]
    have hdiff : partialDifference ∅ K₀.1 u = u := by
      rw [partialDifference_eq_foldr_of_eq ∅ K₀.1 I fun i h => absurd h (Finset.notMem_empty i)]
      simp
    have havg : partialAverage ∅ K₀.1 v = v := by
      rw [partialAverage_eq_foldr_of_eq ∅ K₀.1 I fun i h => absurd h (Finset.notMem_empty i)]
      simp
    rw [hreg, hdiff, havg, Finset.prod_empty, ENNReal.ofReal_one, one_mul]
  | @insert j B hj ih =>
    intro I hI u v hu hv hvpos
    have hjB : j ∉ B := fun h => lt_irrefl j (hj j h)
    -- `K ↦ (K^j, K^B)` is injective.
    let φ : partialSubrectangles D I (insert j B) →
        subcubes (D j) (I j) × partialSubrectangles D I B := fun K =>
      (⟨K.1 ⟨j, Finset.mem_insert_self j B⟩, K.2 ⟨j, Finset.mem_insert_self j B⟩⟩,
        ⟨restrictInsert K.1, fun i => K.2 ⟨i.1, Finset.mem_insert_of_mem i.2⟩⟩)
    have hφ : Function.Injective φ := by
      intro K L hKL
      simp only [φ, Prod.mk.injEq, Subtype.mk.injEq] at hKL
      obtain ⟨h1, h2⟩ := hKL
      apply Subtype.ext
      funext ⟨i, hi⟩
      rcases Finset.mem_insert.1 hi with rfl | hiB
      · exact h1
      · exact congrFun (congrArg Subtype.val h2) ⟨i, hiB⟩
    let G : subcubes (D j) (I j) × partialSubrectangles D I B → ℝ≥0∞ := fun q =>
      ∫⁻ x in partialRectangleRegion (Function.update I j q.1.1) B q.2.1,
        ENNReal.ofReal ((partialDifference B q.2.1 (coordinateDifference j q.1.1 u) x) ^ 2 /
          (partialAverage B q.2.1 (coordinateAverage j q.1.1 v) x) ^ (2 - p))
    have hFG : ∀ K : partialSubrectangles D I (insert j B),
        (∫⁻ x in partialRectangleRegion I (insert j B) K.1,
          ENNReal.ofReal ((partialDifference (insert j B) K.1 u x) ^ 2 /
            (partialAverage (insert j B) K.1 v x) ^ (2 - p))) = G (φ K) := by
      intro K
      simp only [G, φ]
      rw [partialRectangleRegion_insert I B j hjB, partialDifference_insert I B j hj,
        partialAverage_insert I B j hj]
    -- The estimate for `B` on `I` with `I_j` replaced by `K^j`.
    have hB : ∀ Q : subcubes (D j) (I j), (∑' K : partialSubrectangles D I B, G (Q, K)) ≤
        ENNReal.ofReal (∏ i ∈ B, blockConstant d p i) *
          ∫⁻ x in productRectangle (Function.update I j Q.1),
            ENNReal.ofReal ((coordinateDifference j Q.1 u x) ^ 2 /
              (coordinateAverage j Q.1 v x) ^ (2 - p)) := by
      intro Q
      have hQI : (Q.1 : Set (Fin (d j) → ℝ)) ⊆ I j := Q.2.2
      have hsub := productRectangle_update_subset I j hQI
      have hgrid : ∀ i, ∃ l : ℤ, Function.update I j Q.1 i ∈ (D i).cubes l := by
        intro i
        by_cases hij : i = j
        · subst hij
          rw [Function.update_self]
          exact Q.2.1
        · rw [Function.update_of_ne hij]
          exact hI i
      have h := ih (Function.update I j Q.1) hgrid
        (coordinateDifference j Q.1 u) (coordinateAverage j Q.1 v)
        ((integrableOn_coordinateDifference j I hQI hu).mono_set hsub)
        ((integrableOn_coordinateAverage j I hQI hv).mono_set hsub)
        (coordinateAverage_pos_ae j I hQI hv hvpos)
      rw [partialSubrectangles_update D I B j hjB] at h
      exact h
    calc (∑' K : partialSubrectangles D I (insert j B),
          ∫⁻ x in partialRectangleRegion I (insert j B) K.1,
            ENNReal.ofReal ((partialDifference (insert j B) K.1 u x) ^ 2 /
              (partialAverage (insert j B) K.1 v x) ^ (2 - p)))
        = ∑' K, G (φ K) := tsum_congr hFG
      _ ≤ ∑' q, G q := tsum_comp_le_tsum_of_injective hφ G
      _ = ∑' Q : subcubes (D j) (I j), ∑' K : partialSubrectangles D I B, G (Q, K) :=
          tsum_prod (f := fun Q K => G (Q, K))
      _ ≤ ∑' Q : subcubes (D j) (I j), ENNReal.ofReal (∏ i ∈ B, blockConstant d p i) *
            ∫⁻ x in productRectangle (Function.update I j Q.1),
              ENNReal.ofReal ((coordinateDifference j Q.1 u x) ^ 2 /
                (coordinateAverage j Q.1 v x) ^ (2 - p)) := tsum_le_tsum hB
      _ = ENNReal.ofReal (∏ i ∈ B, blockConstant d p i) *
            ∑' Q : subcubes (D j) (I j),
              ∫⁻ x in productRectangle (Function.update I j Q.1),
                ENNReal.ofReal ((coordinateDifference j Q.1 u x) ^ 2 /
                  (coordinateAverage j Q.1 v x) ^ (2 - p)) := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (∏ i ∈ B, blockConstant d p i) *
            (ENNReal.ofReal (blockConstant d p j) *
              ∫⁻ x in productRectangle I, ENNReal.ofReal ((u x) ^ 2 / (v x) ^ (2 - p))) := by
          gcongr
          exact weightedSquare_block D j (hd j) I (hI j) u v hu hv hvpos p hp hp2
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => hc0 i),
            Finset.prod_insert hjB, mul_comm (∏ i ∈ B, blockConstant d p i)]

/-- **A product square-function estimate**: for `I₀ ∈ 𝒟`,
`u, v ∈ L¹(I₀)` with `v > 0` almost everywhere, nonempty `A` and `1 < p ≤ 2`,
`∑_{K^A ⊂ I₀^A} ∫_{K^A × I₀^{Aᶜ}} |Δ_{K^A} u|² / (E_{K^A} v)^{2-p}
  ≤ 2^{(2-p) ∑_{i ∈ A} d_i} ((3-p)/(p-1))^{|A|} ∫_{I₀} |u|²/v^{2-p}`.
The weighted square-function estimate is applied successively in the blocks of `A`, using Fubini
(`productSquare_all`). -/
theorem productSquareEstimate : ProductSquareEstimate := by
  intro m hm d hd D I hI u v hu hv hvpos A _ p hp hp2
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have h := productSquare_all hd D p hp hp2 A I hI u v hu hv hvpos
  rw [prod_blockConstant] at h
  exact h

end

end Zygmund.DyadicFamilies.Maximal
