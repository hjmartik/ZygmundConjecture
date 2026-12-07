module

public import Zygmund.Weights.GoodPieces
public import Zygmund.Weights.OrderedSelection

/-!
# The distribution inequality for the same-family comparison

The proof of the weighted distribution inequality in the comparison of weighted and Lebesgue maximal operators, for
`dμ = w dx`, a finite family `G ⊆ 𝒟` and `t > 0`. Put
`F = {R ∈ G : ⟨|f|⟩^μ_R > t}`.

1. `{M_{G,μ} f > t} = sh(F)`.
2. Córdoba–Fefferman selection gives a `1/2`-sparse `S ⊆ F` with
   `sh(F) ⊆ {M_𝒟 1_{sh(S)} ≥ 1/2}`.
3. Weighted cover (the weighted covering inequality): Chebyshev's inequality and the weighted strong
   maximal estimate on `L^s(μ)` give `μ(sh F) ≤ 2^s ‖M_𝒟 1_{sh(S)}‖^s_{L^s(μ)} ≤ 2^s C^s μ(sh S)`.
4. The good pieces `E*_R ⊆ R`, `R ∈ S`, of `Zygmund.Weights.GoodPieces` are pairwise
   disjoint, satisfy `μ(R) ≤ (2 / η) μ(E*_R)` and lie in `{w⁻¹ M_G(w f) > t / K}`.

Hence `μ{M_{G,μ} f > t} ≤ 2^s C^s (2 / η) μ{w⁻¹ M_G(w f) > t / K}`.

The weight enters through three hypotheses on the fixed `w` and grids `D`: the weighted
strong maximal bound on `L^s(μ)`, the retained pieces for the weighted measure, and the bound
`μ(B) ≤ η μ(R) / 2` for measurable `B ⊆ R` with `K |B| ≤ |R|`.
-/

open MeasureTheory
open scoped ENNReal

public section

namespace Zygmund.Weighted

open Zygmund.RectangleGeometry

noncomputable section

/-- **Level sets of the maximal function.** `{M_{G,μ} f > t} = sh(F)` with
`F = {R ∈ G : ⟨|f|⟩^μ_R > t}`. -/
theorem setOf_lt_measureMaximal_eq_shadow {m : ℕ} {d : Fin m → ℕ} (μ : Measure (Point d))
    (G : Set (Rectangle d)) (f : Point d → ℝ) (t : ℝ≥0∞) :
    {x | t < measureMaximal μ G f x} =
      shadow {R | R ∈ G ∧ t < measureAverage μ R (fun y => ENNReal.ofReal |f y|)} := by
  ext x
  constructor
  · intro hx
    obtain ⟨R, hR⟩ := lt_iSup_iff.1 (show t < measureMaximal μ G f x from hx)
    obtain ⟨hRG, hR⟩ := lt_iSup_iff.1 hR
    obtain ⟨hxR, hR⟩ := lt_iSup_iff.1 hR
    exact mem_shadow_iff.2 ⟨R, ⟨hRG, hR⟩, hxR⟩
  · intro hx
    obtain ⟨R, ⟨hRG, hR⟩, hxR⟩ := mem_shadow_iff.1 hx
    exact lt_of_lt_of_le hR (measureAverage_le_measureMaximal hRG hxR f)

/-- **Weighted cover** (the weighted covering inequality). If `sh(F) ⊆ {M_𝒟 1_{sh(S)} ≥ 1/2}` and
`‖M_𝒟 1_{sh(S)}‖_{L^s(μ)} ≤ C ‖1_{sh(S)}‖_{L^s(μ)}`, then
`μ(sh F) ≤ 2^s ‖M_𝒟 1_{sh(S)}‖^s_{L^s(μ)} ≤ 2^s C^s μ(sh S)`. -/
theorem measure_shadow_le_of_halo {m : ℕ} {d : Fin m → ℕ} {μ : Measure (Point d)}
    {𝒟 F S : Set (Rectangle d)} {s C : ℝ} (hs : 0 < s) (hC : 0 ≤ C) (hS : S.Countable)
    (hM : eLpNorm (maximal 𝒟 ((shadow S).indicator fun _ => (1 : ℝ))) (ENNReal.ofReal s) μ ≤
      ENNReal.ofReal C * eLpNorm ((shadow S).indicator fun _ => (1 : ℝ)) (ENNReal.ofReal s) μ)
    (hhalo : shadow F ⊆ {x | 1 / 2 ≤ maximal 𝒟 ((shadow S).indicator fun _ => 1) x}) :
    μ (shadow F) ≤ ENNReal.ofReal (2 ^ s * C ^ s) * μ (shadow S) := by
  have hp0 : ENNReal.ofReal s ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact hs
  have hcheb := meas_ge_le_mul_pow_eLpNorm_eNorm μ hp0 ENNReal.ofReal_ne_top
    (f := maximal 𝒟 ((shadow S).indicator fun _ => (1 : ℝ))) (ε := 1 / 2) (by norm_num)
    (fun h => absurd h (by norm_num))
  simp only [eNorm_eq_self, ENNReal.toReal_ofReal hs.le] at hcheb
  rw [eLpNorm_indicator_const (measurableSet_shadow hS).nullMeasurableSet hp0
    ENNReal.ofReal_ne_top, eNorm_one, one_mul, ENNReal.toReal_ofReal hs.le] at hM
  calc μ (shadow F)
      ≤ μ {x | 1 / 2 ≤ maximal 𝒟 ((shadow S).indicator fun _ => 1) x} := measure_mono hhalo
    _ ≤ (1 / 2)⁻¹ ^ s * eLpNorm (maximal 𝒟 ((shadow S).indicator fun _ => (1 : ℝ)))
          (ENNReal.ofReal s) μ ^ s := hcheb
    _ ≤ (1 / 2)⁻¹ ^ s * (ENNReal.ofReal C * μ (shadow S) ^ (1 / s)) ^ s := by
        gcongr
    _ = ENNReal.ofReal (2 ^ s * C ^ s) * μ (shadow S) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hs.ne', ENNReal.rpow_one,
          ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
          ← ENNReal.ofReal_rpow_of_nonneg hC hs.le,
          ← ENNReal.ofReal_rpow_of_nonneg (by norm_num) hs.le, one_div, inv_inv,
          ENNReal.ofReal_ofNat, mul_assoc]

/-- **The distribution inequality** (the weighted distribution inequality). Let `m = n + 1 ≥ 2`,
`dμ = w dx`, and `G ⊆ 𝒟` finite. Assume, for the grids `D`:

* `‖M_𝒟 g‖_{L^s(μ)} ≤ C ‖g‖_{L^s(μ)}` (the weighted strong maximal estimate);
* `μ(E) ≥ η μ(R)` for measurable `E ⊆ R ∈ 𝒟` with `|E| ≥ |R| / 2` (the selected pieces for the density measure);
* `μ(B) ≤ η μ(R) / 2` for measurable `B ⊆ R ∈ 𝒟` with `K |B| ≤ |R|`.

Then for every level `t`,
`μ{M_{G,μ} f > t} ≤ 2^s C^s (η / 2)⁻¹ μ{w⁻¹ M_G(w f) > t / K}`. -/
theorem weightedMeasure_lt_measureMaximal_le {n : ℕ} (hn : 1 ≤ n) {d : Fin (n + 1) → ℕ}
    (hd : ∀ i, 0 < d i) (D : ∀ i, CubeGrid (d i)) {w : Point d → ℝ} (hw : IsWeight w)
    {s C η K : ℝ} (hs : 1 < s) (hC : 0 ≤ C) (hη : 0 < η) (hK : 0 < K)
    (hSM : ∀ g : Point d → ℝ, AEMeasurable g volume →
      eLpNorm (maximal (gridRectangles D) g) (ENNReal.ofReal s) (weightedMeasure w) ≤
        ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal s) (weightedMeasure w))
    (hpieces : ∀ R ∈ gridRectangles D, ∀ E : Set (Point d), MeasurableSet E →
      E ⊆ rectangle R → ENNReal.ofReal (1 / 2) * volume (rectangle R) ≤ volume E →
        ENNReal.ofReal η * weightedMeasure w (rectangle R) ≤ weightedMeasure w E)
    (hbad : ∀ R ∈ gridRectangles D, ∀ B : Set (Point d), MeasurableSet B → B ⊆ rectangle R →
      ENNReal.ofReal K * volume B ≤ volume (rectangle R) →
        weightedMeasure w B ≤ ENNReal.ofReal (η / 2) * weightedMeasure w (rectangle R))
    {G : Set (Rectangle d)} (hGD : G ⊆ gridRectangles D) (hG : G.Finite) (f : Point d → ℝ)
    (t : ℝ) :
    weightedMeasure w {x | ENNReal.ofReal t < measureMaximal (weightedMeasure w) G f x} ≤
      ENNReal.ofReal (2 ^ s * C ^ s * (η / 2)⁻¹) *
        weightedMeasure w {x | ENNReal.ofReal (t / K) <
          (ENNReal.ofReal (w x))⁻¹ * maximal G (fun y => w y * f y) x} := by
  set μ := weightedMeasure w with hμ
  set T := {x | ENNReal.ofReal (t / K) <
    (ENNReal.ofReal (w x))⁻¹ * maximal G (fun y => w y * f y) x} with hT
  set F := {R | R ∈ G ∧ ENNReal.ofReal t < measureAverage μ R (fun y => ENNReal.ofReal |f y|)}
    with hFdef
  have hFG : F ⊆ G := fun R hR => hR.1
  have hF : F.Finite := hG.subset hFG
  -- Step 2: the selection.
  obtain ⟨S, hSF, -, hSsp, -, -, hhalo⟩ :=
    cordobaFeffermanSelection hn d hd D F (hFG.trans hGD) hF
  have hSfin : S.Finite := hF.subset hSF
  obtain ⟨E, hE, hEdisj⟩ := hSsp
  -- Step 4: the good pieces.
  have hgood : ∀ R ∈ S, ∃ E' ⊆ E R, MeasurableSet E' ∧
      ENNReal.ofReal (η / 2) * μ (rectangle R) ≤ μ E' ∧
      ∀ x ∈ E', ENNReal.ofReal (w x) ≤
        ENNReal.ofReal K * (μ (rectangle R) / volume (rectangle R)) := by
    intro R hR
    obtain ⟨hEn, hER, hEvol⟩ := hE R hR
    -- A measurable part of `E_R` with the same Lebesgue measure.
    obtain ⟨E₀, hE₀E, hE₀m, hE₀ae⟩ := hEn.exists_measurable_subset_ae_eq
    have hRD : R ∈ gridRectangles D := hGD (hFG (hSF hR))
    have hvol : volume E₀ = volume (E R) := measure_congr hE₀ae
    obtain ⟨E', hE'E₀, hE'm, hE'μ, hE'w⟩ := exists_goodPiece hw hη.le hE₀m (hE₀E.trans hER)
      (hpieces R hRD E₀ hE₀m (hE₀E.trans hER) (hvol ▸ hEvol)) (hbad R hRD)
    exact ⟨E', hE'E₀.trans hE₀E, hE'm, hE'μ, hE'w⟩
  choose! E' hE'E hE'm hE'μ hE'w using hgood
  -- On `E*_R`: `w⁻¹ M_G(w f) ≥ ⟨|f|⟩^μ_R / K > t / K`.
  have hlevel : ∀ R ∈ S, E' R ⊆ T := by
    intro R hR x hx
    have hRF := hSF hR
    have hxR : x ∈ rectangle R := (hE R hR).2.1 (hE'E R hR hx)
    refine lt_of_lt_of_le ?_
      (measureAverage_div_le_inv_mul_maximal hw hK hRF.1 hxR (hE'w R hR x hx) f)
    rw [ENNReal.ofReal_div_of_pos hK]
    exact ENNReal.div_lt_div_right (ENNReal.ofReal_pos.2 hK).ne' ENNReal.ofReal_ne_top hRF.2
  have hdisj : (↑hSfin.toFinset : Set (Rectangle d)).PairwiseDisjoint E' := by
    intro R hR R' hR' hne
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hR hR'
    exact (hEdisj hR hR' hne).mono (hE'E R hR) (hE'E R' hR')
  have hsh : shadow S = ⋃ R ∈ hSfin.toFinset, rectangle R := by
    rw [shadow_eq_biUnion]
    simp only [Set.Finite.mem_toFinset]
  -- Step 3: the weighted cover.
  have hcover : μ (shadow F) ≤ ENNReal.ofReal (2 ^ s * C ^ s) * μ (shadow S) :=
    measure_shadow_le_of_halo (by linarith) hC hSfin.countable
      (hSM _ (measurable_const.indicator (measurableSet_shadow hSfin.countable)).aemeasurable)
      hhalo
  have hη2 : 0 < η / 2 := by linarith
  calc μ {x | ENNReal.ofReal t < measureMaximal μ G f x}
      = μ (shadow F) := by rw [setOf_lt_measureMaximal_eq_shadow]
    _ ≤ ENNReal.ofReal (2 ^ s * C ^ s) * μ (shadow S) := hcover
    _ ≤ ENNReal.ofReal (2 ^ s * C ^ s) * ∑ R ∈ hSfin.toFinset, μ (rectangle R) := by
        rw [hsh]
        gcongr
        exact measure_biUnion_finset_le _ _
    _ ≤ ENNReal.ofReal (2 ^ s * C ^ s) *
          ∑ R ∈ hSfin.toFinset, ENNReal.ofReal (η / 2)⁻¹ * μ (E' R) := by
        gcongr with R hR
        exact le_ofReal_inv_mul_of_ofReal_mul_le hη2
          (hE'μ R ((Set.Finite.mem_toFinset hSfin).1 hR))
    _ = ENNReal.ofReal (2 ^ s * C ^ s) *
          (ENNReal.ofReal (η / 2)⁻¹ * μ (⋃ R ∈ hSfin.toFinset, E' R)) := by
        rw [← Finset.mul_sum, measure_biUnion_finset hdisj fun R hR =>
          hE'm R ((Set.Finite.mem_toFinset hSfin).1 hR)]
    _ ≤ ENNReal.ofReal (2 ^ s * C ^ s) * (ENNReal.ofReal (η / 2)⁻¹ * μ T) := by
        gcongr
        exact Set.iUnion₂_subset fun R hR => hlevel R ((Set.Finite.mem_toFinset hSfin).1 hR)
    _ = ENNReal.ofReal (2 ^ s * C ^ s * (η / 2)⁻¹) * μ T := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

end

end Zygmund.Weighted
