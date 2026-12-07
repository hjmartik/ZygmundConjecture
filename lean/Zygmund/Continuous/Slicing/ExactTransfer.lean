module

public import Zygmund.Continuous.Comparison
public import Zygmund.Continuous.GridTransport
public import Zygmund.Continuous.SliceTransport
public import Zygmund.Continuous.BoundsFromDyadicCounts
public import Zygmund.DependentSides.Soria.Rectangles.GraphEstimates
public import Zygmund.Continuous.Slicing.WeightNorm

/-!
# Exact finite-grid transfer and continuous level-set openness (the transfer of dyadic maximal estimates)

The comparison with dyadic families gives the following finite-grid constants
and openness properties:

* For any measure `μ`, family `G` and `λ`, the maximal level set `{M_{G,μ} f > λ}` for open
  rectangles is a union of members of `G` and hence open (`levelSet_openRectangle_eq_biUnion`,
  `isOpen_levelSet_openRectangle`).
* Under almost-everywhere (in particular pointwise) domination by finitely many operators
  `M ≤ K ⨆_τ N_τ`:
  - Integrating the `p`th power gives `‖M‖_p^p ≤ K^p ∑_τ ‖N_τ‖_p^p` and hence the exact
    finite-grid norm factor `(card ι)^{1/p} K`, yielding the `3^{d/p} K` bound of
    the transfer of dyadic maximal estimates for all `1 < p < ∞`.
  - Taking the union of the level sets at `λ / K` gives the endpoint constant
    `3^d C₀ K (1 + log K)^α` for `K ≥ 1`, `α ≥ 0`, `C₀ ≥ 0`.
* Both exact transfers are instantiated for rectangular `A_s` weights with
  `K = apComparisonConst s w = 8^{ds} [w]_{A_s}` and for measures doubling on `𝓡(S)`.
* Also includes the reverse a.e. domination norm inequality `c ‖M₁‖_{p → p} ≤ ‖M₂‖_{p → p}`
  used for lower directions.
-/

open BoxIntegral MeasureTheory Set
open scoped ENNReal BigOperators

namespace Zygmund.DyadicFamilies.HalfOpen.Continuous.ExactTransfer

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification Zygmund.Weighted
  Zygmund.DyadicFamilies.Continuous Zygmund.DyadicFamilies.HalfOpen.Continuous.WeightNorm

/-! ## Openness of continuous maximal level sets and shift-grid count -/

/-- The level set `{M_{G,μ} f > λ}` over open rectangles is the union of those open rectangles
in `G` whose `μ`-average of `|f|` exceeds `λ`. -/
public theorem levelSet_openRectangle_eq_biUnion {m : ℕ} {d : Fin m → ℕ}
    (μ : Measure (Point d)) (G : Set (Rectangle d)) (f : Point d → ℝ) (lam : ℝ) :
    {x | ENNReal.ofReal lam < setAverageMaximal μ openRectangle G f x} =
      ⋃ R ∈ G, ⋃ (_ : ENNReal.ofReal lam <
        (∫⁻ y in openRectangle R, ENNReal.ofReal |f y| ∂μ) / μ (openRectangle R)),
        openRectangle R := by
  ext x
  simp only [Set.mem_ofPred_eq, setAverageMaximal, lt_iSup_iff, Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨R, hR, hx, hlt⟩ => ⟨R, hR, hlt, hx⟩, fun ⟨R, hR, hlt, hx⟩ => ⟨R, hR, hx, hlt⟩⟩

/-- Every maximal level set `{M_{G,μ} f > λ}` of a family of open rectangles is open. -/
public theorem isOpen_levelSet_openRectangle {m : ℕ} {d : Fin m → ℕ}
    (μ : Measure (Point d)) (G : Set (Rectangle d)) (f : Point d → ℝ) (lam : ℝ) :
    IsOpen {x | ENNReal.ofReal lam < setAverageMaximal μ openRectangle G f x} := by
  rw [levelSet_openRectangle_eq_biUnion]
  refine isOpen_biUnion fun R _ => isOpen_iUnion fun _ => ?_
  rw [openRectangle_eq_interior]
  exact isOpen_interior

/-- The number of shifted product grids `𝒟_τ` is `3^d`, where `d = d₁ + ⋯ + d_m`. -/
public theorem card_shiftIndex {m : ℕ} (d : Fin m → ℕ) :
    Fintype.card (∀ i, Fin (d i) → Fin 3) = 3 ^ ∑ i, d i := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fun, Fintype.card_fin]
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, pow_add]

/-- The `p`th root of the number of shifted product grids is `3^{d/p}`. -/
public theorem card_shiftIndex_rpow {m : ℕ} (d : Fin m → ℕ) (p : ℝ) :
    (Fintype.card (∀ i, Fin (d i) → Fin 3) : ℝ) ^ (1 / p) =
      (3 : ℝ) ^ (((∑ i, d i : ℕ) : ℝ) / p) := by
  rw [card_shiftIndex, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num), mul_one_div]

/-! ## Exact finite-grid `L^p` norm transfer (the transfer of dyadic maximal estimates) -/

/-- Integrating `M ≤ K ⨆_τ N_τ` (`μ`-a.e.) gives `‖M‖_p^p ≤ K^p ∑_τ ‖N_τ‖_p^p` for `p > 0`
and `K ≥ 0`. -/
public theorem eLpNorm_rpow_le_sum_of_ae_domination {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {ι : Type*} [Fintype ι] {M : X → ℝ≥0∞} {N : ι → X → ℝ≥0∞}
    {p K : ℝ} (hp : 0 < p) (hK : 0 ≤ K) (hM : AEStronglyMeasurable M μ)
    (hdom : ∀ᵐ x ∂μ, M x ≤ ENNReal.ofReal K * ⨆ τ : ι, N τ x) :
    eLpNorm M (ENNReal.ofReal p) μ ^ p ≤
      ENNReal.ofReal K ^ p * ∑ τ : ι, eLpNorm (N τ) (ENNReal.ofReal p) μ ^ p := by
  rcases hK.eq_or_lt with rfl | hKpos
  · have hMz : M =ᵐ[μ] 0 := by
      filter_upwards [hdom] with x hx
      simpa using hx
    rw [eLpNorm_congr_ae hMz, eLpNorm_zero, ENNReal.zero_rpow_of_pos hp]
    exact zero_le
  by_cases hN : ∀ τ : ι, AEStronglyMeasurable (N τ) μ
  · have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
    have hnorm_pow : ∀ {f : X → ℝ≥0∞}, AEStronglyMeasurable f μ →
        eLpNorm f (ENNReal.ofReal p) μ ^ p = ∫⁻ x, f x ^ p ∂μ := by
      intro f hf
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hf,
        ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
      simp only [eNorm_eq_self]
    rw [hnorm_pow hM, Finset.sum_congr rfl fun τ _ => hnorm_pow (hN τ)]
    have hpt : ∀ᵐ x ∂μ, M x ^ p ≤ ENNReal.ofReal K ^ p * ∑ τ : ι, N τ x ^ p := by
      filter_upwards [hdom] with x hx
      calc M x ^ p
          ≤ (ENNReal.ofReal K * ⨆ τ : ι, N τ x) ^ p := ENNReal.rpow_le_rpow hx hp.le
        _ = ENNReal.ofReal K ^ p * (⨆ τ : ι, N τ x) ^ p :=
            ENNReal.mul_rpow_of_nonneg _ _ hp.le
        _ ≤ ENNReal.ofReal K ^ p * ∑ τ : ι, N τ x ^ p := by
            gcongr
            rcases isEmpty_or_nonempty ι with hι | hι
            · simp [ENNReal.zero_rpow_of_pos hp]
            · obtain ⟨τ₀, -, hτ₀⟩ :=
                Finset.exists_max_image Finset.univ (fun τ => N τ x) Finset.univ_nonempty
              exact (ENNReal.rpow_le_rpow (iSup_le fun τ => hτ₀ τ (Finset.mem_univ τ)) hp.le).trans
                (Finset.single_le_sum (f := fun τ => N τ x ^ p) (fun _ _ => zero_le)
                  (Finset.mem_univ τ₀))
    calc ∫⁻ x, M x ^ p ∂μ
        ≤ ∫⁻ x, ENNReal.ofReal K ^ p * ∑ τ : ι, N τ x ^ p ∂μ := lintegral_mono_ae hpt
      _ = ENNReal.ofReal K ^ p * ∫⁻ x, ∑ τ : ι, N τ x ^ p ∂μ :=
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top)
      _ = ENNReal.ofReal K ^ p * ∑ τ : ι, ∫⁻ x, N τ x ^ p ∂μ := by
          rw [lintegral_finsetSum' (f := fun τ x => N τ x ^ p) Finset.univ
            fun τ _ => (hN τ).aemeasurable.pow_const p]
  · push Not at hN
    obtain ⟨τ₀, hτ₀⟩ := hN
    have hsum_top : ∑ τ : ι, eLpNorm (N τ) (ENNReal.ofReal p) μ ^ p = ⊤ := by
      refine eq_top_iff.2 ?_
      calc ⊤ = eLpNorm (N τ₀) (ENNReal.ofReal p) μ ^ p := by
            rw [eLpNorm_of_not_aestronglyMeasurable hτ₀, ENNReal.top_rpow_of_pos hp]
        _ ≤ ∑ τ : ι, eLpNorm (N τ) (ENNReal.ofReal p) μ ^ p :=
            Finset.single_le_sum (f := fun τ => eLpNorm (N τ) (ENNReal.ofReal p) μ ^ p)
              (fun _ _ => zero_le) (Finset.mem_univ τ₀)
    have hKp0 : ENNReal.ofReal K ^ p ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hKpos) ENNReal.ofReal_ne_top).ne'
    rw [hsum_top, ENNReal.mul_top hKp0]
    exact le_top

/-- Taking `p`th roots in `eLpNorm_rpow_le_sum_of_ae_domination` yields the exact finite-grid
constant `(card ι)^{1/p} K`: `‖M‖_p ≤ (card ι)^{1/p} K max_τ ‖N_τ‖_p`. -/
public theorem eLpNorm_le_card_rpow_mul_of_ae_domination {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {ι : Type*} [Fintype ι] {M : X → ℝ≥0∞} {N : ι → X → ℝ≥0∞}
    {p K : ℝ} (hp : 0 < p) (hK : 0 ≤ K) (hM : AEStronglyMeasurable M μ)
    (hdom : ∀ᵐ x ∂μ, M x ≤ ENNReal.ofReal K * ⨆ τ : ι, N τ x) :
    eLpNorm M (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal ((Fintype.card ι : ℝ) ^ (1 / p) * K) *
        ⨆ τ : ι, eLpNorm (N τ) (ENNReal.ofReal p) μ := by
  have h1p : 0 < 1 / p := one_div_pos.2 hp
  have hpow : eLpNorm M (ENNReal.ofReal p) μ ^ p ≤
      ENNReal.ofReal K ^ p *
        ((Fintype.card ι : ℝ≥0∞) * (⨆ τ : ι, eLpNorm (N τ) (ENNReal.ofReal p) μ) ^ p) := by
    refine (eLpNorm_rpow_le_sum_of_ae_domination hp hK hM hdom).trans ?_
    gcongr
    calc ∑ τ : ι, eLpNorm (N τ) (ENNReal.ofReal p) μ ^ p
        ≤ ∑ _τ : ι, (⨆ τ : ι, eLpNorm (N τ) (ENNReal.ofReal p) μ) ^ p :=
          Finset.sum_le_sum fun τ _ =>
            ENNReal.rpow_le_rpow (le_iSup (fun τ => eLpNorm (N τ) (ENNReal.ofReal p) μ) τ) hp.le
      _ = (Fintype.card ι : ℝ≥0∞) * (⨆ τ : ι, eLpNorm (N τ) (ENNReal.ofReal p) μ) ^ p := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc eLpNorm M (ENNReal.ofReal p) μ
      = (eLpNorm M (ENNReal.ofReal p) μ ^ p) ^ (1 / p) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
    _ ≤ (ENNReal.ofReal K ^ p *
          ((Fintype.card ι : ℝ≥0∞) * (⨆ τ : ι, eLpNorm (N τ) (ENNReal.ofReal p) μ) ^ p)) ^
          (1 / p) := ENNReal.rpow_le_rpow hpow h1p.le
    _ = ENNReal.ofReal ((Fintype.card ι : ℝ) ^ (1 / p) * K) *
          ⨆ τ : ι, eLpNorm (N τ) (ENNReal.ofReal p) μ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ h1p.le, ENNReal.mul_rpow_of_nonneg _ _ h1p.le,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one,
          ENNReal.rpow_one, ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _),
          ← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) h1p.le, ENNReal.ofReal_natCast]
        ring

/-- Exact finite-grid operator-norm transfer under `μ`-a.e. domination:
`‖M_{G,μ}‖_{p → p} ≤ (card ι)^{1/p} K max_τ ‖M_{F_τ,μ}‖_{p → p}` for every `p > 0`. -/
public theorem maximalOpNorm_le_card_rpow_mul_of_ae_domination {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {S S' : Rectangle d → Set (Point d)} {G : Set (Rectangle d)}
    {ι : Type*} [Fintype ι] {F : ι → Set (Rectangle d)} {p K : ℝ} (hp : 0 < p) (hK : 0 ≤ K)
    (hmeas : ∀ f : Point d → ℝ, MemLp f (ENNReal.ofReal p) μ →
      AEStronglyMeasurable (setAverageMaximal μ S G f) μ)
    (hdom : ∀ f : Point d → ℝ, MemLp f (ENNReal.ofReal p) μ →
      ∀ᵐ x ∂μ, setAverageMaximal μ S G f x ≤
        ENNReal.ofReal K * ⨆ τ : ι, setAverageMaximal μ S' (F τ) f x) :
    maximalOpNorm μ S G p ≤
      ENNReal.ofReal ((Fintype.card ι : ℝ) ^ (1 / p) * K) *
        ⨆ τ : ι, maximalOpNorm μ S' (F τ) p := by
  refine sInf_le fun f hf => ?_
  calc eLpNorm (setAverageMaximal μ S G f) (ENNReal.ofReal p) μ
      ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) ^ (1 / p) * K) *
          ⨆ τ : ι, eLpNorm (setAverageMaximal μ S' (F τ) f) (ENNReal.ofReal p) μ :=
        eLpNorm_le_card_rpow_mul_of_ae_domination hp hK (hmeas f hf) (hdom f hf)
    _ ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) ^ (1 / p) * K) *
          ⨆ τ : ι, maximalOpNorm μ S' (F τ) p * eLpNorm f (ENNReal.ofReal p) μ := by
        gcongr with τ
        exact eLpNorm_le_maximalOpNorm_mul hp hf
    _ ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) ^ (1 / p) * K) *
          ((⨆ τ : ι, maximalOpNorm μ S' (F τ) p) * eLpNorm f (ENNReal.ofReal p) μ) := by
        gcongr
        exact iSup_le fun τ => mul_le_mul' (le_iSup (fun τ => maximalOpNorm μ S' (F τ) p) τ) le_rfl
    _ = (ENNReal.ofReal ((Fintype.card ι : ℝ) ^ (1 / p) * K) *
          ⨆ τ : ι, maximalOpNorm μ S' (F τ) p) * eLpNorm f (ENNReal.ofReal p) μ := by
        ring

/-- **Exact `3^{d/p} K` operator-norm transfer** (the transfer of dyadic maximal estimates): for `p > 0` and
`K ≥ 0`, `μ`-a.e. domination by the `3^d` rounded maximal operators gives
`‖M_{𝓡(S),μ}‖_{p → p} ≤ 3^{d/p} K max_τ ‖M_{𝓔^τ(S),μ}‖_{p → p}`. -/
public theorem maximalOpNorm_scaleRectangles_le_of_ae_domination {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {S : Set (Fin m → ℝ)} {p K : ℝ} (hp : 0 < p) (hK : 0 ≤ K)
    (hdom : ∀ f : Point d → ℝ, MemLp f (ENNReal.ofReal p) μ →
      ∀ᵐ x ∂μ, setAverageMaximal μ openRectangle
          (Zygmund.DyadicFamilies.Continuous.scaleRectangles S) f x ≤
        ENNReal.ofReal K * ⨆ tau : ∀ i, Fin (d i) → Fin 3,
          setAverageMaximal μ rectangleIco (roundedFamily tau S) f x) :
    maximalOpNorm μ openRectangle (Zygmund.DyadicFamilies.Continuous.scaleRectangles S) p ≤
      ENNReal.ofReal ((3 : ℝ) ^ (((∑ i, d i : ℕ) : ℝ) / p) * K) *
        ⨆ tau : ∀ i, Fin (d i) → Fin 3,
          maximalOpNorm μ rectangleIco (roundedFamily tau S) p := by
  rw [← card_shiftIndex_rpow d p]
  exact maximalOpNorm_le_card_rpow_mul_of_ae_domination hp hK
    (fun f _ => aestronglyMeasurable_setAverageMaximal_openRectangle μ _ f) hdom

/-- Exact `3^{d/p} K B` strong bound for `M_{𝓡(S),μ}` at any `p > 0` from uniform bounds `B ≥ 0`
on the `3^d` rounded families `𝓔^τ(S)`. -/
public theorem strongBound_scaleRectangles_of_ae_domination {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {S : Set (Fin m → ℝ)} {p K B : ℝ}
    (hp : 0 < p) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hdom : ∀ f : Point d → ℝ, AEMeasurable f μ →
      ∀ᵐ x ∂μ, setAverageMaximal μ openRectangle
          (Zygmund.DyadicFamilies.Continuous.scaleRectangles S) f x ≤
        ENNReal.ofReal K * ⨆ tau : ∀ i, Fin (d i) → Fin 3,
          setAverageMaximal μ rectangleIco (roundedFamily tau S) f x)
    (hF : ∀ tau : ∀ i, Fin (d i) → Fin 3,
      Zygmund.DyadicFamilies.FixedFamily.StrongBound μ rectangleIco (roundedFamily tau S) p B) :
    Zygmund.DyadicFamilies.FixedFamily.StrongBound μ openRectangle
      (Zygmund.DyadicFamilies.Continuous.scaleRectangles S) p
      ((3 : ℝ) ^ (((∑ i, d i : ℕ) : ℝ) / p) * K * B) := by
  have _ := hB
  intro f hf
  rw [← card_shiftIndex_rpow d p]
  calc eLpNorm (setAverageMaximal μ openRectangle
          (Zygmund.DyadicFamilies.Continuous.scaleRectangles S) f) (ENNReal.ofReal p) μ
      ≤ ENNReal.ofReal ((Fintype.card (∀ i, Fin (d i) → Fin 3) : ℝ) ^ (1 / p) * K) *
          ⨆ tau : ∀ i, Fin (d i) → Fin 3,
            eLpNorm (setAverageMaximal μ rectangleIco (roundedFamily tau S) f)
              (ENNReal.ofReal p) μ :=
        eLpNorm_le_card_rpow_mul_of_ae_domination hp hK
          (aestronglyMeasurable_setAverageMaximal_openRectangle μ _ f) (hdom f hf)
    _ ≤ ENNReal.ofReal ((Fintype.card (∀ i, Fin (d i) → Fin 3) : ℝ) ^ (1 / p) * K) *
          (ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal p) μ) := by
        gcongr
        exact iSup_le fun tau => hF tau f hf
    _ = ENNReal.ofReal ((Fintype.card (∀ i, Fin (d i) → Fin 3) : ℝ) ^ (1 / p) * K * B) *
          eLpNorm f (ENNReal.ofReal p) μ := by
        rw [← mul_assoc,
          ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hK)]

/-- All-`p` (`1 < p < ∞`) strong transfer from uniform `StrongEstimateAllP` bounds on the `3^d`
rounded families `𝓔^τ(S)`, using `3^{d/p} ≤ 3^d`. -/
public theorem strongEstimateAllP_scaleRectangles_of_ae_domination {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {S : Set (Fin m → ℝ)} {β K C : ℝ}
    (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hdom : ∀ f : Point d → ℝ, AEMeasurable f μ →
      ∀ᵐ x ∂μ, setAverageMaximal μ openRectangle
          (Zygmund.DyadicFamilies.Continuous.scaleRectangles S) f x ≤
        ENNReal.ofReal K * ⨆ tau : ∀ i, Fin (d i) → Fin 3,
          setAverageMaximal μ rectangleIco (roundedFamily tau S) f x)
    (hF : ∀ tau : ∀ i, Fin (d i) → Fin 3,
      StrongEstimateAllP μ rectangleIco (roundedFamily tau S) β C) :
    StrongEstimateAllP μ openRectangle (Zygmund.DyadicFamilies.Continuous.scaleRectangles S) β
      ((3 : ℝ) ^ (∑ i, d i) * K * C) := by
  intro p hp1
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 ≤ (p / (p - 1)) ^ β := Real.rpow_nonneg (div_nonneg hp0.le (sub_pos.2 hp1).le) _
  have hB : 0 ≤ C * (p / (p - 1)) ^ β := mul_nonneg hC hq0
  have hsb := strongBound_scaleRectangles_of_ae_domination hp0 hK hB hdom (fun tau => hF tau p hp1)
  intro f hf
  refine (hsb f hf).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  have h3 : (3 : ℝ) ^ (((∑ i, d i : ℕ) : ℝ) / p) ≤ (3 : ℝ) ^ (∑ i, d i) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (div_le_self (Nat.cast_nonneg _) hp1.le)
  have h1 : (3 : ℝ) ^ (((∑ i, d i : ℕ) : ℝ) / p) * K * (C * (p / (p - 1)) ^ β) ≤
      (3 : ℝ) ^ (∑ i, d i) * K * (C * (p / (p - 1)) ^ β) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hK) hB
  simpa only [mul_assoc] using h1

/-! ## Exact endpoint union estimate (the transfer of dyadic maximal estimates) -/

/-- Exact finite-grid endpoint union estimate under `μ`-a.e. domination: for `K ≥ 1`, `α ≥ 0`
and `C₀ ≥ 0`, uniform endpoint bounds with constant `C₀` on `F_τ` yield the constant
`(card ι) C₀ K (1 + log K)^α` for `G`. -/
public theorem endpointBound_of_ae_domination {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {S S' : Rectangle d → Set (Point d)} {G : Set (Rectangle d)}
    {ι : Type*} [Fintype ι] {F : ι → Set (Rectangle d)} {K α C₀ : ℝ}
    (hK : 1 ≤ K) (hα : 0 ≤ α) (hC₀ : 0 ≤ C₀)
    (hdom : ∀ f : Point d → ℝ, LocallyIntegrable f μ →
      ∀ᵐ x ∂μ, setAverageMaximal μ S G f x ≤
        ENNReal.ofReal K * ⨆ τ : ι, setAverageMaximal μ S' (F τ) f x)
    (hF : ∀ τ : ι, EndpointBound μ S' (F τ) α C₀) :
    EndpointBound μ S G α
      ((Fintype.card ι : ℝ) * C₀ * K * (1 + Real.log K) ^ α) := by
  intro f hf lam hlam
  have hK0 : 0 < K := by linarith
  have hlogK : 0 ≤ (1 + Real.log K) ^ α :=
    Real.rpow_nonneg (by linarith [Real.log_nonneg hK]) _
  have hL0 : 0 ≤ K * (1 + Real.log K) ^ α := mul_nonneg hK0.le hlogK
  have hpt : ∀ x, ENNReal.ofReal (logOrliczReal α (|f x| / (lam / K))) ≤
      ENNReal.ofReal (K * (1 + Real.log K) ^ α) *
        ENNReal.ofReal (logOrliczReal α (|f x| / lam)) := by
    intro x
    rw [← ENNReal.ofReal_mul hL0]
    apply ENNReal.ofReal_le_ofReal
    have e : |f x| / (lam / K) = K * (|f x| / lam) := by field_simp
    rw [e]
    exact logOrliczReal_mul_le hα hK (div_nonneg (abs_nonneg _) hlam.le)
  have hint : ∫⁻ x, ENNReal.ofReal (logOrliczReal α (|f x| / (lam / K))) ∂μ ≤
      ENNReal.ofReal (K * (1 + Real.log K) ^ α) *
        ∫⁻ x, ENNReal.ofReal (logOrliczReal α (|f x| / lam)) ∂μ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono hpt
  have hsub : {x | ENNReal.ofReal lam < setAverageMaximal μ S G f x} ≤ᵐ[μ]
      ⋃ τ, {x | ENNReal.ofReal (lam / K) < setAverageMaximal μ S' (F τ) f x} := by
    filter_upwards [hdom f hf] with x hxdom hx
    have h1 := (show ENNReal.ofReal lam < setAverageMaximal μ S G f x from hx).trans_le hxdom
    have h2 : ENNReal.ofReal (lam / K) < ⨆ τ, setAverageMaximal μ S' (F τ) f x := by
      rw [ENNReal.ofReal_div_of_pos hK0, ENNReal.div_lt_iff
        (Or.inl (ENNReal.ofReal_pos.2 hK0).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      exact h1
    obtain ⟨τ, hτ⟩ := lt_iSup_iff.1 h2
    exact Set.mem_iUnion.2 ⟨τ, hτ⟩
  calc μ {x | ENNReal.ofReal lam < setAverageMaximal μ S G f x}
      ≤ μ (⋃ τ, {x | ENNReal.ofReal (lam / K) < setAverageMaximal μ S' (F τ) f x}) :=
        measure_mono_ae hsub
    _ ≤ ∑ τ, μ {x | ENNReal.ofReal (lam / K) < setAverageMaximal μ S' (F τ) f x} :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _τ : ι, ENNReal.ofReal C₀ *
          (ENNReal.ofReal (K * (1 + Real.log K) ^ α) *
            ∫⁻ x, ENNReal.ofReal (logOrliczReal α (|f x| / lam)) ∂μ) := by
        refine Finset.sum_le_sum fun τ _ => ?_
        calc _ ≤ ENNReal.ofReal C₀ *
              ∫⁻ x, ENNReal.ofReal (logOrliczReal α (|f x| / (lam / K))) ∂μ :=
              hF τ f hf (lam / K) (div_pos hlam hK0)
          _ ≤ _ := mul_le_mul' le_rfl hint
    _ = ENNReal.ofReal ((Fintype.card ι : ℝ) * C₀ * K * (1 + Real.log K) ^ α) *
          ∫⁻ x, ENNReal.ofReal (logOrliczReal α (|f x| / lam)) ∂μ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          show (Fintype.card ι : ℝ) * C₀ * K * (1 + Real.log K) ^ α =
            (Fintype.card ι : ℝ) * C₀ * (K * (1 + Real.log K) ^ α) by ring,
          ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) hC₀),
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        ring

/-- **Exact `3^d C₀ K (1 + log K)^α` endpoint transfer** (the transfer of dyadic maximal estimates): for
`K ≥ 1`, `α ≥ 0` and `C₀ ≥ 0`, uniform endpoint bounds on the `3^d` rounded families `𝓔^τ(S)`
yield the exact constant `3^d C₀ K (1 + log K)^α` for `𝓡(S)`. -/
public theorem endpointBound_scaleRectangles_of_ae_domination {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {S : Set (Fin m → ℝ)} {K α C₀ : ℝ}
    (hK : 1 ≤ K) (hα : 0 ≤ α) (hC₀ : 0 ≤ C₀)
    (hdom : ∀ f : Point d → ℝ, LocallyIntegrable f μ →
      ∀ᵐ x ∂μ, setAverageMaximal μ openRectangle
          (Zygmund.DyadicFamilies.Continuous.scaleRectangles S) f x ≤
        ENNReal.ofReal K * ⨆ tau : ∀ i, Fin (d i) → Fin 3,
          setAverageMaximal μ rectangleIco (roundedFamily tau S) f x)
    (hF : ∀ tau : ∀ i, Fin (d i) → Fin 3,
      EndpointBound μ rectangleIco (roundedFamily tau S) α C₀) :
    EndpointBound μ openRectangle (Zygmund.DyadicFamilies.Continuous.scaleRectangles S) α
      ((3 : ℝ) ^ (∑ i, d i) * C₀ * K * (1 + Real.log K) ^ α) := by
  have h := endpointBound_of_ae_domination hK hα hC₀ hdom hF
  rwa [card_shiftIndex, Nat.cast_pow, Nat.cast_ofNat] at h

/-! ## Exact transfers for rectangular `A_s` weights and doubling measures -/

/-- The transfer of dyadic maximal estimates for a rectangular `A_s` weight `w` written with the real constant
`K = apComparisonConst s w = 8^{ds} [w]_{A_s} ≥ 1`. -/
public theorem continuousComparison_ap_exact {m : ℕ} {d : Fin m → ℕ} (hd : ∀ i, 0 < d i)
    {s : ℝ} {w : Point d → ℝ} (hw : RectangularAp s w)
    {S : Set (Fin m → ℝ)} (hS : ∀ t ∈ S, ∀ i, 0 < t i)
    (f : Point d → ℝ) (x : Point d) :
    setAverageMaximal (weightedMeasure w) openRectangle
        (Zygmund.DyadicFamilies.Continuous.scaleRectangles S) f x ≤
      ENNReal.ofReal (apComparisonConst s w) *
        ⨆ tau : ∀ i, Fin (d i) → Fin 3,
          setAverageMaximal (weightedMeasure w) rectangleIco (roundedFamily tau S) f x := by
  rw [ofReal_apComparisonConst_eq hw]
  exact continuousComparisonAp m d hd s w hw S hS f x

/-- The transfer of dyadic maximal estimates for a rectangular `A_s` weight `w` with exact comparison constant
`K = apComparisonConst s w = 8^{ds} [w]_{A_s}`: both the `3^d C₀ K (1 + log K)^α` endpoint bound
and the `3^{d/p} K` operator-norm bound for all `1 < p < ∞`. -/
public theorem continuousTransfer_ap_exact {m : ℕ} {d : Fin m → ℕ} (hd : ∀ i, 0 < d i)
    {s : ℝ} {w : Point d → ℝ} (hw : RectangularAp s w)
    {S : Set (Fin m → ℝ)} (hS : ∀ t ∈ S, ∀ i, 0 < t i) :
    (∀ {α C₀ : ℝ}, 0 ≤ α → 0 ≤ C₀ →
      (∀ tau : ∀ i, Fin (d i) → Fin 3,
        EndpointBound (weightedMeasure w) rectangleIco (roundedFamily tau S) α C₀) →
      EndpointBound (weightedMeasure w) openRectangle
        (Zygmund.DyadicFamilies.Continuous.scaleRectangles S) α
        ((3 : ℝ) ^ (∑ i, d i) * C₀ * apComparisonConst s w *
          (1 + Real.log (apComparisonConst s w)) ^ α)) ∧
    (∀ {p : ℝ}, 1 < p →
      maximalOpNorm (weightedMeasure w) openRectangle
          (Zygmund.DyadicFamilies.Continuous.scaleRectangles S) p ≤
        ENNReal.ofReal ((3 : ℝ) ^ (((∑ i, d i : ℕ) : ℝ) / p) * apComparisonConst s w) *
          ⨆ tau : ∀ i, Fin (d i) → Fin 3,
            maximalOpNorm (weightedMeasure w) rectangleIco (roundedFamily tau S) p) := by
  have hK1 : 1 ≤ apComparisonConst s w := one_le_apComparisonConst hw
  have hdom : ∀ f : Point d → ℝ, ∀ᵐ x ∂weightedMeasure w,
      setAverageMaximal (weightedMeasure w) openRectangle
          (Zygmund.DyadicFamilies.Continuous.scaleRectangles S) f x ≤
        ENNReal.ofReal (apComparisonConst s w) *
          ⨆ tau : ∀ i, Fin (d i) → Fin 3,
            setAverageMaximal (weightedMeasure w) rectangleIco (roundedFamily tau S) f x :=
    fun f => ae_of_all _ (continuousComparison_ap_exact hd hw hS f)
  exact ⟨fun hα hC₀ hF => endpointBound_scaleRectangles_of_ae_domination hK1 hα hC₀
      (fun f _ => hdom f) hF,
    fun hp => maximalOpNorm_scaleRectangles_le_of_ae_domination (zero_lt_one.trans hp)
      (zero_le_one.trans hK1) (fun f _ => hdom f)⟩

/-- The transfer of dyadic maximal estimates for a measure doubling on `𝓡(S)` with constant `Dc`: there exists
`K ≥ 1` depending only on `d` and `Dc` giving pointwise domination, the exact
`3^d C₀ K (1 + log K)^α` endpoint transfer, and the exact `3^{d/p} K` operator-norm transfer for
every `1 < p < ∞`. -/
public theorem continuousTransfer_doubling_exact {m : ℕ} (d : Fin m → ℕ) (Dc : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (S : Set (Fin m → ℝ)), (∀ s ∈ S, ∀ i, 0 < s i) →
      ∀ (μ : Measure (Point d)),
        FamilyDoubling μ Dc (Zygmund.DyadicFamilies.Continuous.scaleRectangles S) →
      (∀ (f : Point d → ℝ) (x : Point d),
        setAverageMaximal μ openRectangle
            (Zygmund.DyadicFamilies.Continuous.scaleRectangles S) f x ≤
          ENNReal.ofReal K * ⨆ tau : ∀ i, Fin (d i) → Fin 3,
            setAverageMaximal μ rectangleIco (roundedFamily tau S) f x) ∧
      (∀ {α C₀ : ℝ}, 0 ≤ α → 0 ≤ C₀ →
        (∀ tau : ∀ i, Fin (d i) → Fin 3,
          EndpointBound μ rectangleIco (roundedFamily tau S) α C₀) →
        EndpointBound μ openRectangle (Zygmund.DyadicFamilies.Continuous.scaleRectangles S) α
          ((3 : ℝ) ^ (∑ i, d i) * C₀ * K * (1 + Real.log K) ^ α)) ∧
      (∀ {p : ℝ}, 1 < p →
        maximalOpNorm μ openRectangle (Zygmund.DyadicFamilies.Continuous.scaleRectangles S) p ≤
          ENNReal.ofReal ((3 : ℝ) ^ (((∑ i, d i : ℕ) : ℝ) / p) * K) *
            ⨆ tau : ∀ i, Fin (d i) → Fin 3,
              maximalOpNorm μ rectangleIco (roundedFamily tau S) p) := by
  obtain ⟨K, hK1, hK⟩ := exists_continuousDomination_constant d Dc
  refine ⟨K, hK1, fun S hS μ hD => ?_⟩
  have hdom := hK S hS μ hD
  exact ⟨hdom,
    fun hα hC₀ hF => endpointBound_scaleRectangles_of_ae_domination hK1 hα hC₀
      (fun f _ => ae_of_all _ (hdom f)) hF,
    fun hp => maximalOpNorm_scaleRectangles_le_of_ae_domination (zero_lt_one.trans hp)
      (zero_le_one.trans hK1) (fun f _ => ae_of_all _ (hdom f))⟩

/-! ## Lower-direction norm transfer under a.e. domination -/

/-- If `c · M_{G₁,μ} f ≤ M_{G₂,μ} f` holds `μ`-almost everywhere for all `f ∈ L^p(μ)` (with
`M_{G₁,μ} f` a.e. strongly measurable), then `c ‖M_{G₁,μ}‖_{p → p} ≤ ‖M_{G₂,μ}‖_{p → p}`. -/
public theorem le_maximalOpNorm_of_ae_domination_mul {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {S₁ S₂ : Rectangle d → Set (Point d)}
    {G₁ G₂ : Set (Rectangle d)} {p c : ℝ} (hp : 0 < p) (hc : 0 ≤ c)
    (hmeas : ∀ f : Point d → ℝ, MemLp f (ENNReal.ofReal p) μ →
      AEStronglyMeasurable (setAverageMaximal μ S₁ G₁ f) μ)
    (hdom : ∀ f : Point d → ℝ, MemLp f (ENNReal.ofReal p) μ →
      ∀ᵐ x ∂μ, ENNReal.ofReal c * setAverageMaximal μ S₁ G₁ f x ≤
        setAverageMaximal μ S₂ G₂ f x) :
    ENNReal.ofReal c * maximalOpNorm μ S₁ G₁ p ≤ maximalOpNorm μ S₂ G₂ p := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hcpos).ne'
  refine le_sInf fun B hB => ?_
  have hle : maximalOpNorm μ S₁ G₁ p ≤ (ENNReal.ofReal c)⁻¹ * B := by
    refine sInf_le fun f hf => ?_
    have hce : ENNReal.ofReal c * eLpNorm (setAverageMaximal μ S₁ G₁ f) (ENNReal.ofReal p) μ ≤
        eLpNorm (setAverageMaximal μ S₂ G₂ f) (ENNReal.ofReal p) μ := by
      by_cases hM₂ : AEStronglyMeasurable (setAverageMaximal μ S₂ G₂ f) μ
      · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top (hmeas f hf),
          eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hM₂]
        simp only [eNorm_eq_self, ENNReal.toReal_ofReal hp.le]
        calc ENNReal.ofReal c * (∫⁻ x, setAverageMaximal μ S₁ G₁ f x ^ p ∂μ) ^ (1 / p)
            = (ENNReal.ofReal c ^ p * ∫⁻ x, setAverageMaximal μ S₁ G₁ f x ^ p ∂μ) ^ (1 / p) := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
                mul_one_div_cancel hp.ne', ENNReal.rpow_one]
          _ = (∫⁻ x, (ENNReal.ofReal c * setAverageMaximal μ S₁ G₁ f x) ^ p ∂μ) ^ (1 / p) := by
              rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top)]
              congr 1
              refine lintegral_congr fun x => ?_
              rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
          _ ≤ (∫⁻ x, setAverageMaximal μ S₂ G₂ f x ^ p ∂μ) ^ (1 / p) := by
              refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by positivity)
              filter_upwards [hdom f hf] with x hx
              exact ENNReal.rpow_le_rpow hx hp.le
      · rw [eLpNorm_of_not_aestronglyMeasurable hM₂]
        exact le_top
    have hceB : ENNReal.ofReal c * eLpNorm (setAverageMaximal μ S₁ G₁ f) (ENNReal.ofReal p) μ ≤
        B * eLpNorm f (ENNReal.ofReal p) μ := hce.trans (hB f hf)
    calc eLpNorm (setAverageMaximal μ S₁ G₁ f) (ENNReal.ofReal p) μ
        = (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal c *
            eLpNorm (setAverageMaximal μ S₁ G₁ f) (ENNReal.ofReal p) μ) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal c)⁻¹ * (B * eLpNorm f (ENNReal.ofReal p) μ) := by gcongr
      _ = (ENNReal.ofReal c)⁻¹ * B * eLpNorm f (ENNReal.ofReal p) μ := by ring
  calc ENNReal.ofReal c * maximalOpNorm μ S₁ G₁ p
      ≤ ENNReal.ofReal c * ((ENNReal.ofReal c)⁻¹ * B) := by gcongr
    _ = B := by rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 ENNReal.ofReal_ne_top, one_mul]

end Zygmund.DyadicFamilies.HalfOpen.Continuous.ExactTransfer
