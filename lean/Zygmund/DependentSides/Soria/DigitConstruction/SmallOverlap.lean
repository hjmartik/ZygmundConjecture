module

public import Zygmund.Counting.FiniteFamilies.RectangleTransport
public import Zygmund.Counting.FiniteFamilies.LocalOverlap
public import Zygmund.DependentSides.Soria.Estimates
public import Zygmund.Weights.ExponentialIntegral

/-!
# Small mutual overlap for coupled families (the endpoint with two distinguished coordinates)

For a coupled weakly incomparable family `ℰ` in four parameters, the incomparable vectors with two distinguished coordinates gives
`W_ℰ(T) ≲ (T + 1)^{3/2}`. Under the small mutual overlap condition,
the local width bound therefore holds with power
`σ = 3/2`, and the label tail bound gives exponential integrability of `h_𝒢^{2/3}`. The same
estimates, together with those of `DyadicSoria`, apply to the dyadic graph families of
the common exclusion for successive monotone dependence.

The smallness condition `|I ∩ sh(𝒢 ∖ {I})| ≤ ρ |I|` uses Lebesgue measure, while the
exponential integral and the shadow are measured by `dμ = w dx`. As in
`Zygmund.Weights.Specification.Statements`, rectangular `A_∞` is expressed by
fixing `s > 1` and an upper bound `A` for `[w]_{A_s}`; the threshold `ρ` and the constants
depend only on `d, s, A`.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.Soria

open Zygmund.RectangleGeometry Zygmund.Weighted LabelCounting

noncomputable section

/-- The dyadic graph family of the common exclusion for successive monotone dependence: the rectangles of the product grid `D`
with scale tuples `(a, b, Φ(a, b), Ψ(Φ(a, b), b))`, `a, b ∈ ℤ`. -/
def soriaGraphFamily {d : Fin 4 → ℕ} (D : ∀ i, CubeGrid (d i)) (Phi Psi : ℤ → ℤ → ℤ) :
    Set (Rectangle d) :=
  _root_.Zygmund.DyadicFamilies.scaleRectangles D (Set.range fun ab : ℤ × ℤ =>
    ![ab.1, ab.2, Phi ab.1 ab.2, Psi (Phi ab.1 ab.2) ab.2])

/-- **Small mutual overlap** (the endpoint with two distinguished coordinates, last estimate). Let `d` have positive
block dimensions, `s > 1` and `A` be given. There are `0 < ρ < 1/2` (the threshold
`ρ_μ` of the signed small-overlap condition) and constants `c > 0`, `C`, depending on `d, s, A`, such that for
every weight `w` with `[w]_{A_s} ≤ A`, every coupled weakly incomparable `ℰ ⊆ 𝒟` and every
finite `𝒢 ⊆ ℰ` with `|I ∩ sh(𝒢 ∖ {I})| ≤ ρ |I|` for `I ∈ 𝒢`,
`∫_{sh 𝒢} exp(c h_𝒢^{2/3}) dμ ≤ C μ(sh 𝒢)`. -/
def DyadicSoriaSmallOverlap : Prop :=
  ∀ d : Fin 4 → ℕ, (∀ i, 0 < d i) → ∀ s : ℝ, 1 < s → ∀ A : ℝ,
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 2 ∧ ∃ c C : ℝ, 0 < c ∧
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)), E ⊆ gridRectangles D →
    CoupledWeaklyIncomparable E →
    ∀ G : Finset (Rectangle d), (G : Set (Rectangle d)) ⊆ E →
      SmallOverlap ρ (G : Set (Rectangle d)) →
      ∫⁻ x in shadow (G : Set (Rectangle d)),
          exp (ENNReal.ofReal c * overlap (G : Set (Rectangle d)) x ^ (2 / 3 : ℝ))
          ∂(weightedMeasure w) ≤
        ENNReal.ofReal C * weightedMeasure w (shadow (G : Set (Rectangle d)))

/-- The four estimates of the endpoint with two distinguished coordinates for a family `ℰ`, a weight `w`, a threshold `ρ`
and constants `c, C`: the endpoint estimate with power `3/2`, the strong estimate with power
`2` for `1 < p ≤ 2`, the sparse exponential estimate with power `1/2` for every finite
`η`-sparse `𝒢 ⊆ ℰ`, and the exponential estimate with power `2/3` for every finite `𝒢 ⊆ ℰ`
satisfying the small mutual overlap condition with `ρ`. -/
def SoriaConclusions {d : Fin 4 → ℕ} (w : Point d → ℝ) (E : Set (Rectangle d))
    (ρ c C : ℝ) : Prop :=
  (∀ f : Point d → ℝ, LocallyIntegrable f (weightedMeasure w) → ∀ lam : ℝ, 0 < lam →
    weightedMeasure w {x | ENNReal.ofReal lam < measureMaximal (weightedMeasure w) E f x} ≤
      ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (|f x| / lam *
        Real.log (Real.exp 1 + |f x| / lam) ^ (3 / 2 : ℝ)) ∂(weightedMeasure w)) ∧
  (∀ p : ℝ, 1 < p → p ≤ 2 →
    MaximalBound (weightedMeasure w) E p (C * (p / (p - 1)) ^ (2 : ℝ))) ∧
  (∀ (eta : ℝ) (G : Finset (Rectangle d)), (G : Set (Rectangle d)) ⊆ E → 0 < eta →
    MeasureSparse (weightedMeasure w) eta (G : Set (Rectangle d)) →
    ∫⁻ x in shadow (G : Set (Rectangle d)),
        exp (ENNReal.ofReal c *
          (ENNReal.ofReal eta * overlap (G : Set (Rectangle d)) x) ^ (1 / 2 : ℝ))
        ∂(weightedMeasure w) ≤
      ENNReal.ofReal C * weightedMeasure w (shadow (G : Set (Rectangle d)))) ∧
  (∀ G : Finset (Rectangle d), (G : Set (Rectangle d)) ⊆ E →
    SmallOverlap ρ (G : Set (Rectangle d)) →
    ∫⁻ x in shadow (G : Set (Rectangle d)),
        exp (ENNReal.ofReal c * overlap (G : Set (Rectangle d)) x ^ (2 / 3 : ℝ))
        ∂(weightedMeasure w) ≤
      ENNReal.ofReal C * weightedMeasure w (shadow (G : Set (Rectangle d))))

/-- **The graph families** (the endpoint with two distinguished coordinates, last sentence). For `Φ, Ψ : ℤ² → ℤ`
nondecreasing in each variable, the four estimates of `SoriaConclusions` hold for the dyadic
graph family `soriaGraphFamily D Φ Ψ`, with `ρ, c, C` depending only on `d, s, A`. In
particular they hold for Soria's side lengths `(s, t, st, st²)`, `Φ(a, b) = a + b`,
`Ψ(c, b) = c + b`. -/
def DyadicSoriaGraphs : Prop :=
  ∀ d : Fin 4 → ℕ, (∀ i, 0 < d i) → ∀ s : ℝ, 1 < s → ∀ A : ℝ,
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 2 ∧ ∃ c C : ℝ, 0 < c ∧
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, CubeGrid (d i)) (Phi Psi : ℤ → ℤ → ℤ),
    (∀ a a' b b', a ≤ a' → b ≤ b' → Phi a b ≤ Phi a' b') →
    (∀ c c' b b', c ≤ c' → b ≤ b' → Psi c b ≤ Psi c' b') →
      SoriaConclusions w (soriaGraphFamily D Phi Psi) ρ c C

/-! ## Small mutual overlap -/

/-- With `T = ⌊c (K + 1)⌋`, `(T + 1)^{3/2} ≤ (max(c, 0) + 1)^{3/2} (K + 1)^{3/2}` for
`K ≥ 0`. -/
theorem floor_add_one_rpow_le {c K : ℝ} (hK : 0 ≤ K) :
    ((⌊c * (K + 1)⌋₊ : ℝ) + 1) ^ (3 / 2 : ℝ) ≤
      (max c 0 + 1) ^ (3 / 2 : ℝ) * (K + 1) ^ (3 / 2 : ℝ) := by
  have hK1 : (1 : ℝ) ≤ K + 1 := by linarith
  have hT : (⌊c * (K + 1)⌋₊ : ℝ) ≤ max c 0 * (K + 1) := by
    rcases le_or_gt 0 (c * (K + 1)) with hx | hx
    · exact (Nat.floor_le hx).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
    · rw [Nat.floor_of_nonpos hx.le, Nat.cast_zero]
      exact mul_nonneg (le_max_right _ _) (by linarith)
  rw [← Real.mul_rpow (by positivity) (by linarith)]
  refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
  nlinarith [le_max_right c 0]

/-- **Small mutual overlap** (the endpoint with two distinguished coordinates, last estimate). Take `ρ_μ` from the width
case of the local overlap estimate (`localOverlapWidth`). With `T = ⌊C_μ(K + 1)⌋`, the incomparable vectors with two distinguished coordinates
bounds `W_ℰ(T) ≤ 4 (T + 1)^{3/2} ≲ (K + 1)^{3/2}`, so the local overlap bound holds with power
`σ = 3/2`, and the label tail bound (`labelTail`) gives exponential integrability with power
`1/σ = 2/3`. The weight `w` is the everywhere-positive representative required by
`IsWeight`. -/
theorem dyadicSoriaSmallOverlap : DyadicSoriaSmallOverlap := by
  intro d hd s hs A
  obtain ⟨ρ, hρ0, hρ12, Cμ, C₁, hloc⟩ := localOverlapWidth d (by norm_num) hd s hs A
  set B₁ : ℝ := max C₁ 0 * 4 * (max Cμ 0 + 1) ^ (3 / 2 : ℝ) with hB₁
  obtain ⟨a, c, C, _ha, hc, hT⟩ :=
    labelTail d (by norm_num) hd s hs A ρ B₁ (3 / 2) hρ0 (by linarith) (by norm_num)
  refine ⟨ρ, hρ0, hρ12, c, C, hc, fun w hw hchar D E hE hcoup G hGE hov => ?_⟩
  -- The first case of the local overlap bound, with `W_ℰ(T)` bounded by the incomparable vectors with two distinguished coordinates.
  have hlocal : ∀ S : Set (Point d), MeasurableSet S → weightedMeasure w S < ⊤ →
      ∀ K : ℝ, 0 ≤ K →
        ∑ I ∈ densityFamily (weightedMeasure w) S K G, weightedMeasure w (S ∩ rectangle I) ≤
          ENNReal.ofReal (B₁ * (K + 1) ^ (3 / 2 : ℝ)) * weightedMeasure w S := by
    intro S hS hSf K hK
    refine (hloc w hw hchar D E hE G hGE S hS hSf K hK hov).trans (mul_le_mul' ?_ le_rfl)
    have hW : (widthCount E ⌊Cμ * (K + 1)⌋₊ : ℝ) ≤
        4 * ((⌊Cμ * (K + 1)⌋₊ : ℝ) + 1) ^ (3 / 2 : ℝ) :=
      (soriaCount d D E hE hcoup _).trans (soria_width_le _)
    calc ENNReal.ofReal C₁ * (widthCount E ⌊Cμ * (K + 1)⌋₊ : ℝ≥0∞)
        ≤ ENNReal.ofReal (max C₁ 0) *
            ENNReal.ofReal (widthCount E ⌊Cμ * (K + 1)⌋₊ : ℝ) := by
          rw [ENNReal.ofReal_natCast]
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl
      _ = ENNReal.ofReal (max C₁ 0 * (widthCount E ⌊Cμ * (K + 1)⌋₊ : ℝ)) :=
          (ENNReal.ofReal_mul (le_max_right _ _)).symm
      _ ≤ ENNReal.ofReal (B₁ * (K + 1) ^ (3 / 2 : ℝ)) := by
          apply ENNReal.ofReal_le_ofReal
          calc max C₁ 0 * (widthCount E ⌊Cμ * (K + 1)⌋₊ : ℝ)
              ≤ max C₁ 0 * (4 * ((⌊Cμ * (K + 1)⌋₊ : ℝ) + 1) ^ (3 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hW (le_max_right _ _)
            _ ≤ max C₁ 0 * (4 * ((max Cμ 0 + 1) ^ (3 / 2 : ℝ) * (K + 1) ^ (3 / 2 : ℝ))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (floor_add_one_rpow_le hK) (by norm_num))
                  (le_max_right _ _)
            _ = B₁ * (K + 1) ^ (3 / 2 : ℝ) := by rw [hB₁]; ring
  -- Apply the label tail bound with `σ = 3/2`.
  have hint := ((hT w hw hchar D G (hGE.trans hE) (Or.inl hov) hlocal).1 (by norm_num)).2
  rwa [show (1 / (3 / 2) : ℝ) = 2 / 3 by norm_num] at hint

/-! ## The graph families -/

/-- The graph family consists of rectangles of the product grid `D`. -/
theorem soriaGraphFamily_subset {d : Fin 4 → ℕ} (D : ∀ i, CubeGrid (d i))
    (Phi Psi : ℤ → ℤ → ℤ) : soriaGraphFamily D Phi Psi ⊆ gridRectangles D := by
  rintro R ⟨κ, -, hκ⟩ i
  exact ⟨κ i, hκ i⟩

/-- The graph family is coupled weakly incomparable (the common exclusion for successive monotone dependence). -/
theorem soriaGraphFamily_coupled {d : Fin 4 → ℕ} (D : ∀ i, CubeGrid (d i))
    {Phi Psi : ℤ → ℤ → ℤ} (hd : ∀ i, 0 < d i)
    (hPhi : ∀ a a' b b', a ≤ a' → b ≤ b' → Phi a b ≤ Phi a' b')
    (hPsi : ∀ c c' b b', c ≤ c' → b ≤ b' → Psi c b ≤ Psi c' b') :
    CoupledWeaklyIncomparable (soriaGraphFamily D Phi Psi) :=
  coupledGraph d D Phi Psi hd hPhi hPsi

/-- **The graph families** (the endpoint with two distinguished coordinates, last sentence). By the common exclusion for successive monotone dependence
(`coupledGraph`) the graph family is a coupled weakly incomparable family of rectangles of
`D`. The dyadic Soria estimate (`dyadicSoria`) gives the endpoint, strong and sparse
estimates and `dyadicSoriaSmallOverlap` gives the small-overlap estimate; one pair of
constants serves for all four, since the estimates persist when `c` decreases and `C`
increases. -/
theorem dyadicSoriaGraphs : DyadicSoriaGraphs := by
  intro d hd s hs A
  obtain ⟨c₁, C₁, hc₁, h₁⟩ := dyadicSoria d hd s hs A
  obtain ⟨ρ, hρ0, hρ12, c₂, C₂, hc₂, h₂⟩ := dyadicSoriaSmallOverlap d hd s hs A
  refine ⟨ρ, hρ0, hρ12, min c₁ c₂, max C₁ C₂, lt_min hc₁ hc₂,
    fun w hw hchar D Phi Psi hPhi hPsi => ?_⟩
  have hsub := soriaGraphFamily_subset D Phi Psi
  have hcoup := soriaGraphFamily_coupled D hd hPhi hPsi
  obtain ⟨hend, hstr, hsp⟩ := h₁ w hw hchar D _ hsub hcoup
  have hC₁ : ENNReal.ofReal C₁ ≤ ENNReal.ofReal (max C₁ C₂) :=
    ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hC₂ : ENNReal.ofReal C₂ ≤ ENNReal.ofReal (max C₁ C₂) :=
    ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have hc₁' : ENNReal.ofReal (min c₁ c₂) ≤ ENNReal.ofReal c₁ :=
    ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have hc₂' : ENNReal.ofReal (min c₁ c₂) ≤ ENNReal.ofReal c₂ :=
    ENNReal.ofReal_le_ofReal (min_le_right _ _)
  refine ⟨fun f hf lam hlam => (hend f hf lam hlam).trans (mul_le_mul' hC₁ le_rfl),
    fun p hp1 hp2 f hf => ?_, fun eta G hGE heta hsp' => ?_, fun G hGE hov => ?_⟩
  · refine (hstr p hp1 hp2 f hf).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (div_pos (by linarith) (by linarith)).le _)
  · refine le_trans ?_ ((hsp eta G hGE heta hsp').trans (mul_le_mul' hC₁ le_rfl))
    exact lintegral_mono fun x => exp_monotone_ennreal (mul_le_mul' hc₁' le_rfl)
  · refine le_trans ?_ ((h₂ w hw hchar D _ hsub hcoup G hGE hov).trans (mul_le_mul' hC₂ le_rfl))
    exact lintegral_mono fun x => exp_monotone_ennreal (mul_le_mul' hc₂' le_rfl)

/-- **Soria's family** (the common exclusion for successive monotone dependence, last sentence): the four estimates of
the endpoint with two distinguished coordinates hold for the rectangles with side lengths `(s, t, st, st²)`, that is,
scale tuples `(a, b, a + b, (a + b) + b)`. -/
theorem dyadicSoriaFamily (d : Fin 4 → ℕ) (hd : ∀ i, 0 < d i) (s : ℝ) (hs : 1 < s) (A : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 2 ∧ ∃ c C : ℝ, 0 < c ∧
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ D : ∀ i, CubeGrid (d i),
      SoriaConclusions w (soriaGraphFamily D (fun a b => a + b) (fun c b => c + b)) ρ c C := by
  obtain ⟨ρ, hρ0, hρ12, c, C, hc, h⟩ := dyadicSoriaGraphs d hd s hs A
  exact ⟨ρ, hρ0, hρ12, c, C, hc, fun w hw hchar D => h w hw hchar D _ _
    (fun _ _ _ _ ha hb => add_le_add ha hb) (fun _ _ _ _ hc hb => add_le_add hc hb)⟩

end

end Zygmund.DyadicFamilies.Soria
