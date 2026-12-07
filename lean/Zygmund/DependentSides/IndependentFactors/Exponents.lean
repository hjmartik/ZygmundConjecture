module

public import Zygmund.DependentSides.IndependentFactors.Realization
public import Zygmund.DependentSides.IndependentFactors.TensorLowerBounds
public import Zygmund.DependentSides.IndependentFactors.Dilations
public import Zygmund.Continuous.BoundsFromDyadicCounts
public import Zygmund.Continuous.SoriaEstimates
public import Zygmund.Continuous.Comparison

/-!
# The four powers for two uncoupled dependent sides (the example with two dependent sides sharing one free side)

These estimates concern two dependent sides sharing one free side.

* **Upper bounds**. Freeing the fourth side gives
  `S ⊂ {(s, t, φ(s,t), v)}` and `S × (0, ∞) ⊂ {(s, t, φ(s,t), v, u)}`. Moving the third factor
  last (`sigmaUpperFour`, `sigmaUpperFive`) turns these into Zygmund families
  `𝓡_{φ'}` with the prescribed last side `φ'(s, t, v[, u]) = φ(s, t)` (`freedSide`), which is
  nondecreasing in every free variable. The maximal estimate for separately monotone maps
  (`continuousZygmund`) in four and five factors gives the endpoint powers `2` and `3` for the weight `ϱ ∘ σ⁻¹`, and the
  block permutation carries them back (`endpointBound_of_zygmund_perm`). The passage from the endpoint to strong L^p
  (`openEndpointImpliesStrong`) gives the strong powers `3` and `4` for `1 < p ≤ 2`, and
  the strong estimate with power growth in p′ (`FixedFamily.fixedPower`) applied to the bound at `p = 2` gives `p > 2`.
* **Strong lower bounds**. For a pair with the completion of Soria's
  Proposition 6 (`UncoupledRealization`), the tensor tests `normLower_four_of_completion` and
  `normLower_five_of_completion` (and their versions for all `1 < p < ∞`) apply to the real
  extensions of `φ, ψ` (`realExtension`).
* **Endpoint lower bounds**. An endpoint estimate with power `α` gives strong
  power `α + 1` (the passage from the endpoint to strong L^p), and the strong lower bounds force `α + 1 ≥ 3`
  for `𝓡(S)` and `α + 1 ≥ 4` for `𝓡⁺` (`le_of_strongBound_of_normLowerBound`).
* Soria's pair is coordinatewise nondecreasing (`monotone_soriaPhi`, `monotone_soriaPsi`) and
  has the completion (`soria_realization`), which gives `uncoupledSoria`.
-/

open MeasureTheory Set

@[expose] public section

namespace Zygmund.DyadicFamilies.HalfOpen.Uncoupled

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification Zygmund.Weighted
  Zygmund.DyadicFamilies.Continuous Zygmund.DyadicFamilies.Slicing

noncomputable section

/-! ## Elementary properties of the estimates -/

section Estimates

variable {m : ℕ} {d : Fin m → ℕ}

/-- An endpoint estimate for a family holds for every subfamily, with the same power and
constant, since the maximal function increases with the family. -/
theorem endpointBound_mono_family {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)}
    {G G' : Set (Rectangle d)} (h : G ⊆ G') {α C : ℝ} (hE : EndpointBound μ S G' α C) :
    EndpointBound μ S G α C := fun f hf lam hlam =>
  le_trans (measure_mono fun x hx => lt_of_lt_of_le hx (setAverageMaximal_mono h f x))
    (hE f hf lam hlam)

/-- An endpoint estimate persists when its constant increases. -/
theorem endpointBound_mono_const {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)}
    {G : Set (Rectangle d)} {α C C' : ℝ} (hE : EndpointBound μ S G α C) (hC : C ≤ C') :
    EndpointBound μ S G α C' := fun f hf lam hlam =>
  (hE f hf lam hlam).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hC) le_rfl)

/-- **The passage from the endpoint to strong L^p on the whole range `1 < p < ∞`**, for open rectangle families.
An endpoint estimate with power `α ≥ 0` and constant `C₀` gives
`‖M_{G,μ} f‖_{L^p(μ)} ≤ C (p')^{α+1} ‖f‖_{L^p(μ)}` for every `1 < p < ∞`, with `C ≥ C₀`
depending only on `α, C₀`. For `1 < p ≤ 2` this is `openEndpointImpliesStrong`; for `p > 2`,
the strong estimate with power growth in p′ turns the bound `B 2^{α+1}` at `p = 2` into `(B 2^{α+1})^{2/p} ≤ B 2^{α+1}`. -/
theorem strongBoundAllExponents_of_endpointBound (d : Fin m → ℕ) (α C₀ : ℝ) (hα : 0 ≤ α) :
    ∃ C : ℝ, C₀ ≤ C ∧ ∀ (μ : Measure (Point d)), IsLocallyFiniteMeasure μ →
      ∀ G : Set (Rectangle d), EndpointBound μ openRectangle G α C₀ →
        StrongBoundAllExponents μ openRectangle G (α + 1) C := by
  obtain ⟨C₁, hC₁⟩ := openEndpointImpliesStrong d α C₀ hα
  have hβ : (0 : ℝ) ≤ α + 1 := by linarith
  have hB1 : (1 : ℝ) ≤ max C₁ 1 := le_max_right _ _
  have h2β : (1 : ℝ) ≤ (2 : ℝ) ^ (α + 1) := Real.one_le_rpow (by norm_num) hβ
  have hA1 : (1 : ℝ) ≤ max C₁ 1 * 2 ^ (α + 1) := one_le_mul_of_one_le_of_one_le hB1 h2β
  refine ⟨max (max C₁ 1 * 2 ^ (α + 1)) C₀, le_max_right _ _, fun μ hμ G hE p hp => ?_⟩
  have hBC : max C₁ 1 * 2 ^ (α + 1) ≤ max (max C₁ 1 * 2 ^ (α + 1)) C₀ := le_max_left _ _
  have hC0 : (0 : ℝ) ≤ max (max C₁ 1 * 2 ^ (α + 1)) C₀ := by linarith
  have hBC' : C₁ ≤ max (max C₁ 1 * 2 ^ (α + 1)) C₀ :=
    (le_max_left C₁ 1).trans ((le_mul_of_one_le_right (by linarith) h2β).trans hBC)
  have hp' : 1 ≤ p / (p - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hpβ : 1 ≤ (p / (p - 1)) ^ (α + 1) := Real.one_le_rpow hp' hβ
  have hstrong := hC₁ μ hμ G hE
  show FixedFamily.StrongBound μ openRectangle G p
    (max (max C₁ 1 * 2 ^ (α + 1)) C₀ * (p / (p - 1)) ^ (α + 1))
  rcases le_or_gt p 2 with hp2 | hp2
  · have h1 : FixedFamily.StrongBound μ openRectangle G p (C₁ * (p / (p - 1)) ^ (α + 1)) :=
      hstrong p hp hp2
    exact Signed.strongBound_mono h1 (mul_le_mul_of_nonneg_right hBC' (by linarith))
  · have h2 : FixedFamily.StrongBound μ openRectangle G 2 (C₁ * (2 / (2 - 1)) ^ (α + 1)) :=
      hstrong 2 one_lt_two le_rfl
    have h22 : (2 : ℝ) / (2 - 1) = 2 := by norm_num
    rw [h22] at h2
    have h2' : FixedFamily.StrongBound μ openRectangle G 2 (max C₁ 1 * 2 ^ (α + 1)) :=
      Signed.strongBound_mono h2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
    have hpow := (FixedFamily.fixedPower m d μ openRectangle G p (max C₁ 1 * 2 ^ (α + 1))
      hp2 (by linarith)).2 h2'
    refine Signed.strongBound_mono hpow ?_
    calc (max C₁ 1 * 2 ^ (α + 1)) ^ (2 / p) ≤ (max C₁ 1 * 2 ^ (α + 1)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hA1 (by rw [div_le_one (by linarith)]; linarith)
      _ = max C₁ 1 * 2 ^ (α + 1) := Real.rpow_one _
      _ ≤ max (max C₁ 1 * 2 ^ (α + 1)) C₀ := hBC
      _ ≤ max (max C₁ 1 * 2 ^ (α + 1)) C₀ * (p / (p - 1)) ^ (α + 1) :=
          le_mul_of_one_le_right hC0 hpβ

end Estimates

/-! ## The upper bounds: one prescribed side after freeing the fourth -/

/-- The prescribed side `φ(s, t)` regarded as a function of all the free sides
`(s, t, v₁, …, vₙ)`: it depends only on the first two. -/
def freedSide {n : ℕ} (phi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ))
    (v : Fin (n + 2) → Set.Ioi (0 : ℝ)) : Set.Ioi (0 : ℝ) :=
  phi (v 0, v 1)

/-- If `φ` is nondecreasing in each variable, then `(s, t, v) ↦ φ(s, t)` is nondecreasing in
every variable; in particular it is separately monotone with `P` the set of all variables. -/
theorem separatelyMonotone_freedSide {n : ℕ}
    {phi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)} (hphi : Monotone phi) :
    SeparatelyMonotone (freedSide (n := n) phi) := by
  refine ⟨Set.univ, Set.univ_nonempty, fun i _ s t hst hi => ?_,
    fun i hi => absurd (Set.mem_univ i) hi⟩
  have hle : ∀ j, s j ≤ t j := by
    intro j
    by_cases hj : j = i
    · subst hj
      exact hi
    · exact le_of_eq (hst j hj)
  exact hphi (Prod.mk_le_mk.2 ⟨hle 0, hle 1⟩)

/-- The block permutation listing the four factors in the order `1, 2, 4, 3`:
`(s ∘ σ) = (s₁, s₂, s₄, s₃)`, which moves the third factor last. -/
def sigmaUpperFour : Equiv.Perm (Fin (3 + 1)) where
  toFun := ![0, 1, 3, 2]
  invFun := ![0, 1, 3, 2]
  left_inv := by
    intro i
    fin_cases i <;> rfl
  right_inv := by
    intro i
    fin_cases i <;> rfl

/-- The block permutation listing the five factors in the order `1, 2, 4, 5, 3`:
`(s ∘ σ) = (s₁, s₂, s₄, s₅, s₃)`, which moves the third factor last. -/
def sigmaUpperFive : Equiv.Perm (Fin (4 + 1)) where
  toFun := ![0, 1, 3, 4, 2]
  invFun := ![0, 1, 4, 2, 3]
  left_inv := by
    intro i
    fin_cases i <;> rfl
  right_inv := by
    intro i
    fin_cases i <;> rfl

/-- **The maximal estimates for separately monotone maps after a block permutation.** Let `σ` reorder the `n + 1 ≥ 3`
factors. If the permuted family `σ(E)` lies in the Zygmund family `𝓡_φ` of a separately monotone
`φ`, then `E` satisfies the weighted endpoint estimate with power `n - 1` for every `ϱ` with
`[ϱ]_{A_s} ≤ A`: the maximal estimates for separately monotone maps applies to `ϱ ∘ σ⁻¹`, whose characteristic is that of
`ϱ`, and `endpointBound_of_perm` carries the estimate back. The constant depends only on
`d, σ, s, A`. -/
theorem endpointBound_of_zygmund_perm {n : ℕ} (hn : 2 ≤ n) {d : Fin (n + 1) → ℕ}
    (hd : ∀ i, 0 < d i) (σ : Equiv.Perm (Fin (n + 1))) (s A : ℝ) (hs : 1 < s) :
    ∃ C : ℝ, ∀ phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ), SeparatelyMonotone phi →
      ∀ E : Set (Rectangle d), permRect σ '' E ⊆ zygmundRectangles (fun i => d (σ i)) phi →
      ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        EndpointBound (weightedMeasure w) openRectangle E ((n : ℝ) - 1) C := by
  obtain ⟨C, hC⟩ := continuousZygmund n hn (fun i => d (σ i)) (fun i => hd _) s A hs
  refine ⟨C, fun phi hphi E hE w hw hchar => endpointBound_of_perm σ ?_⟩
  exact endpointBound_mono_family hE (hC phi hphi _ (isWeight_comp_permPoint_symm σ hw)
    ((rectangularCharacteristic_comp_permPoint_symm σ s w).trans_le hchar))

/-- Freeing the fourth side, four factors: in the order `1, 2, 4, 3` the tuple
`(s, t, φ(s,t), ψ(s,t))` is `(s, t, ψ(s,t), φ(s,t))`, whose last side is `φ'(s, t, v) = φ(s, t)`
at `v = ψ(s,t)`. Hence the permuted `𝓡(S)` lies in the Zygmund family `𝓡_{φ'}`. -/
theorem scaleRectangles_permFour_subset
    (phi psi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)) (d : Fin (3 + 1) → ℕ) :
    Continuous.scaleRectangles (d := fun i => d (sigmaUpperFour i))
        ((fun v => v ∘ sigmaUpperFour) '' uncoupledScales phi psi) ⊆
      zygmundRectangles (fun i => d (sigmaUpperFour i)) (freedSide (n := 1) phi) := by
  rintro R ⟨_, ⟨_, ⟨st, rfl⟩, rfl⟩, hR⟩
  refine ⟨![st.1, st.2, psi st], fun i j => ?_⟩
  rw [hR i j]
  clear j
  fin_cases i <;> rfl

/-- Freeing the fourth side, five factors: in the order `1, 2, 4, 5, 3` the tuple
`(s, t, φ(s,t), ψ(s,t), u)` is `(s, t, ψ(s,t), u, φ(s,t))`, whose last side is
`φ'(s, t, v, u) = φ(s, t)` at `v = ψ(s,t)`. Hence the permuted `𝓡⁺` lies in `𝓡_{φ'}`. -/
theorem scaleRectangles_permFive_subset
    (phi psi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)) (d : Fin (4 + 1) → ℕ) :
    Continuous.scaleRectangles (d := fun i => d (sigmaUpperFive i))
        ((fun v => v ∘ sigmaUpperFive) '' uncoupledFreeScales phi psi) ⊆
      zygmundRectangles (fun i => d (sigmaUpperFive i)) (freedSide (n := 2) phi) := by
  rintro R ⟨_, ⟨v, ⟨⟨st, hst⟩, hv4⟩, rfl⟩, hR⟩
  have hv : ∀ k : Fin 4, v (Fin.castSucc k) = ![(st.1 : ℝ), st.2, phi st, psi st] k :=
    fun k => (congrFun hst k).symm
  refine ⟨![st.1, st.2, psi st, ⟨v (Fin.last 4), hv4⟩], fun i j => ?_⟩
  rw [hR i j]
  clear j
  fin_cases i
  · exact hv 0
  · exact hv 1
  · exact hv 3
  · rfl
  · exact hv 2

/-- **The example with two dependent sides sharing one free side, upper bounds for `𝓡(S)`** (`r = 2`).
The permuted `𝓡(S)` lies in the four-factor Zygmund family of `φ'(s, t, v) = φ(s, t)`, so
the maximal estimate for separately monotone maps gives the endpoint power `2` for the weight `ϱ ∘ σ⁻¹`, and the block
permutation carries it back. The passage from the endpoint to strong L^p and the strong estimate with power growth in p′ give the strong
power `3` on `1 < p < ∞`. The constant depends only on `d, s, A`. -/
theorem uncoupledSoriaUpper : UncoupledSoriaUpper := by
  intro d hd s A hs
  obtain ⟨C₀, hC₀⟩ := endpointBound_of_zygmund_perm (by norm_num) hd sigmaUpperFour s A hs
  obtain ⟨C, hC₀C, hC⟩ := strongBoundAllExponents_of_endpointBound d 2 C₀ (by norm_num)
  refine ⟨C, fun phi psi hphi _ w hw hchar => ?_⟩
  have hE : EndpointBound (weightedMeasure w) openRectangle
      (Continuous.scaleRectangles (uncoupledScales phi psi)) 2 C₀ := by
    have hsub : permRect sigmaUpperFour ''
          Continuous.scaleRectangles (uncoupledScales phi psi) ⊆
        zygmundRectangles (fun i => d (sigmaUpperFour i)) (freedSide (n := 1) phi) := by
      rw [image_permRect_scaleRectangles]
      exact scaleRectangles_permFour_subset phi psi d
    have h := hC₀ (freedSide (n := 1) phi) (separatelyMonotone_freedSide hphi) _ hsub w hw hchar
    rw [show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num] at h
    exact h
  have hloc := Signed.isLocallyFiniteMeasure_weightedMeasure_of hw.2
  have hS := hC _ hloc _ hE
  rw [show (2 : ℝ) + 1 = 3 by norm_num] at hS
  exact ⟨endpointBound_mono_const hE hC₀C, hS⟩

/-- **The example with two dependent sides sharing one free side, upper bounds for `𝓡⁺`** (`r = 3`). The
permuted `𝓡⁺` lies in the five-factor Zygmund family of `φ'(s, t, v, u) = φ(s, t)`, so
the maximal estimates for separately monotone maps gives the endpoint power `3`; the passage from the endpoint to strong L^p and
the strong estimate with power growth in p′ give the strong power `4` on `1 < p < ∞`. -/
theorem uncoupledSoriaFreeUpper : UncoupledSoriaFreeUpper := by
  intro d hd s A hs
  obtain ⟨C₀, hC₀⟩ := endpointBound_of_zygmund_perm (by norm_num) hd sigmaUpperFive s A hs
  obtain ⟨C, hC₀C, hC⟩ := strongBoundAllExponents_of_endpointBound d 3 C₀ (by norm_num)
  refine ⟨C, fun phi psi hphi _ w hw hchar => ?_⟩
  have hE : EndpointBound (weightedMeasure w) openRectangle
      (Continuous.scaleRectangles (uncoupledFreeScales phi psi)) 3 C₀ := by
    have hsub : permRect sigmaUpperFive ''
          Continuous.scaleRectangles (uncoupledFreeScales phi psi) ⊆
        zygmundRectangles (fun i => d (sigmaUpperFive i)) (freedSide (n := 2) phi) := by
      rw [image_permRect_scaleRectangles]
      exact scaleRectangles_permFive_subset phi psi d
    have h := hC₀ (freedSide (n := 2) phi) (separatelyMonotone_freedSide hphi) _ hsub w hw hchar
    rw [show ((4 : ℕ) : ℝ) - 1 = 3 by norm_num] at h
    exact h
  have hloc := Signed.isLocallyFiniteMeasure_weightedMeasure_of hw.2
  have hS := hC _ hloc _ hE
  rw [show (3 : ℝ) + 1 = 4 by norm_num] at hS
  exact ⟨endpointBound_mono_const hE hC₀C, hS⟩

/-! ## The lower bounds for a pair with the completion -/

/-- The extension of a map `(0, ∞)² → (0, ∞)` to a real function of two real variables, by `0`
off `(0, ∞)²`. -/
def realExtension (phi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)) (s t : ℝ) : ℝ :=
  if h : 0 < s ∧ 0 < t then (phi (⟨s, h.1⟩, ⟨t, h.2⟩) : ℝ) else 0

/-- On `(0, ∞)²` the real extension is the map itself. -/
theorem realExtension_of_pos (phi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ))
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    realExtension phi s t = (phi (⟨s, hs⟩, ⟨t, ht⟩) : ℝ) := by
  unfold realExtension
  exact dite_eq_left_of_eq_true (eq_true ⟨hs, ht⟩)

/-- `φ(s, t)` is the real extension evaluated at the coordinates of `(s, t) ∈ (0, ∞)²`. -/
theorem realExtension_coe (phi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ))
    (st : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ)) : realExtension phi st.1 st.2 = (phi st : ℝ) :=
  realExtension_of_pos phi st.1.2 st.2.2

/-- The completion of Soria's Proposition 6 for the real extensions of `φ, ψ`. -/
theorem realExtension_scales {phi psi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)}
    (h : UncoupledRealization phi psi) :
    ∀ {x y z : ℝ}, 0 < x → x < z → z < y → y < 1 →
      ∃ s ∈ Set.Icc x (2 * x), ∃ t ∈ Set.Icc (1 / x) (6 / x),
        realExtension phi s t = y ∧ realExtension psi s t = z := by
  intro x y z hx hxz hzy hy
  obtain ⟨st, hs, ht, hφ, hψ⟩ := h x y z hx hxz hzy hy
  exact ⟨st.1, hs, st.2, ht, (realExtension_coe phi st).trans hφ,
    (realExtension_coe psi st).trans hψ⟩

/-- `(s, t, φ(s,t), ψ(s,t)) ∈ S` for `s, t > 0`. -/
theorem mem_uncoupledScales_realExtension
    (phi psi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)) {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) :
    ![s, t, realExtension phi s t, realExtension psi s t] ∈ uncoupledScales phi psi := by
  refine ⟨(⟨s, hs⟩, ⟨t, ht⟩), ?_⟩
  show ![s, t, (phi (⟨s, hs⟩, ⟨t, ht⟩) : ℝ), (psi (⟨s, hs⟩, ⟨t, ht⟩) : ℝ)] = _
  rw [realExtension_of_pos phi hs ht, realExtension_of_pos psi hs ht]

/-- `(s, t, φ(s,t), ψ(s,t), u) ∈ S × (0, ∞)` for `s, t, u > 0`. -/
theorem mem_uncoupledFreeScales_realExtension
    (phi psi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)) {s t u : ℝ} (hs : 0 < s)
    (ht : 0 < t) (hu : 0 < u) :
    ![s, t, realExtension phi s t, realExtension psi s t, u] ∈ uncoupledFreeScales phi psi := by
  refine ⟨?_, hu⟩
  have h : Fin.init ![s, t, realExtension phi s t, realExtension psi s t, u] =
      ![s, t, realExtension phi s t, realExtension psi s t] := by
    funext i
    fin_cases i <;> rfl
  rw [h]
  exact mem_uncoupledScales_realExtension phi psi hs ht

/-- **The example with two dependent sides sharing one free side, strong lower bounds for `1 < p ≤ 2`**. If
`φ, ψ` have the completion of Soria's Proposition 6, then for Lebesgue measure
`‖M_{𝓡(S)}‖_{L^p → L^p} ≥ c (p')^3` and `‖M_{𝓡⁺}‖_{L^p → L^p} ≥ c (p')^4`, with `c > 0`
depending only on `d`: the tensor tests on the free factors `1, 3, 4` and `1, 3, 4, 5`. -/
theorem uncoupledSoria_strongLower_of_realization
    {phi psi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)}
    (h : UncoupledRealization phi psi) :
    (∀ d : Fin 4 → ℕ, (∀ i, 0 < d i) → ∃ c : ℝ, 0 < c ∧ ∀ p : ℝ, 1 < p → p ≤ 2 →
      NormLowerBound volume openRectangle
        (Continuous.scaleRectangles (d := d) (uncoupledScales phi psi)) p
        (c * (p / (p - 1)) ^ 3)) ∧
    (∀ d : Fin 5 → ℕ, (∀ i, 0 < d i) → ∃ c : ℝ, 0 < c ∧ ∀ p : ℝ, 1 < p → p ≤ 2 →
      NormLowerBound volume openRectangle
        (Continuous.scaleRectangles (d := d) (uncoupledFreeScales phi psi)) p
        (c * (p / (p - 1)) ^ 4)) := by
  refine ⟨fun d hd => ?_, fun d hd => ?_⟩
  · obtain ⟨c, hc, hlow⟩ := normLower_four_of_completion d hd
    exact ⟨c, hc, hlow (uncoupledScales phi psi) (realExtension phi) (realExtension psi)
      (realExtension_scales h) fun s t hs ht => mem_uncoupledScales_realExtension phi psi hs ht⟩
  · obtain ⟨c, hc, hlow⟩ := normLower_five_of_completion d hd
    exact ⟨c, hc, hlow (uncoupledFreeScales phi psi) (realExtension phi) (realExtension psi)
      (realExtension_scales h)
      fun s t u hs ht hu => mem_uncoupledFreeScales_realExtension phi psi hs ht hu⟩

/-- **The example with two dependent sides sharing one free side, strong lower bounds for `1 < p < ∞`**: the tensor tests of
`uncoupledSoria_strongLower_of_realization`, with the test on one grid rectangle for `p > 2`. -/
theorem uncoupledSoriaStrongLowerAllExponents_of_realization
    {phi psi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)}
    (h : UncoupledRealization phi psi) : UncoupledSoriaStrongLowerAllExponents phi psi := by
  refine ⟨fun d hd => ?_, fun d hd => ?_⟩
  · obtain ⟨c, hc, hlow⟩ := normLower_four_of_completion_all d hd
    exact ⟨c, hc, hlow (uncoupledScales phi psi) (realExtension phi) (realExtension psi)
      (realExtension_scales h) fun s t hs ht => mem_uncoupledScales_realExtension phi psi hs ht⟩
  · obtain ⟨c, hc, hlow⟩ := normLower_five_of_completion_all d hd
    exact ⟨c, hc, hlow (uncoupledFreeScales phi psi) (realExtension phi) (realExtension psi)
      (realExtension_scales h)
      fun s t u hs ht hu => mem_uncoupledFreeScales_realExtension phi psi hs ht hu⟩

/-- **The example with two dependent sides sharing one free side, the four Lebesgue lower bounds**. The strong lower
bounds are `uncoupledSoria_strongLower_of_realization`. For the endpoint, an estimate with power
`α` gives strong power `α + 1` by the passage from the endpoint to strong L^p (`openEndpointImpliesStrong`), and the
strong lower bounds force `α + 1 ≥ 3` for `𝓡(S)` and `α + 1 ≥ 4` for `𝓡⁺`. -/
theorem uncoupledSoriaLower_of_realization
    {phi psi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)}
    (h : UncoupledRealization phi psi) : UncoupledSoriaLower phi psi := by
  obtain ⟨h4, h5⟩ := uncoupledSoria_strongLower_of_realization h
  refine ⟨h4, h5, fun d hd α C hα hE => ?_, fun d hd α C hα hE => ?_⟩
  · obtain ⟨C', hC'⟩ := openEndpointImpliesStrong d α C hα
    have hS := hC' volume inferInstance _ hE
    obtain ⟨c, hc, hlow⟩ := h4 d hd
    have hk := le_of_strongBound_of_normLowerBound (k := ((3 : ℕ) : ℝ)) hc hS
      fun p hp1 hp2 => by
        have h := hlow p hp1 hp2
        rwa [← Real.rpow_natCast] at h
    norm_num at hk
    linarith
  · obtain ⟨C', hC'⟩ := openEndpointImpliesStrong d α C hα
    have hS := hC' volume inferInstance _ hE
    obtain ⟨c, hc, hlow⟩ := h5 d hd
    have hk := le_of_strongBound_of_normLowerBound (k := ((4 : ℕ) : ℝ)) hc hS
      fun p hp1 hp2 => by
        have h := hlow p hp1 hp2
        rwa [← Real.rpow_natCast] at h
    norm_num at hk
    linarith

/-! ## The example with two dependent sides sharing one free side -/

/-- **The example with two dependent sides sharing one free side.** The upper bounds hold uniformly for every coordinatewise
nondecreasing pair, and Soria's pair, which is coordinatewise nondecreasing and has the
completion of Soria's Proposition 6, attains all four powers for Lebesgue measure. -/
theorem uncoupledSoria : UncoupledSoria :=
  ⟨uncoupledSoriaUpper, uncoupledSoriaFreeUpper, monotone_soriaPhi, monotone_soriaPsi,
    uncoupledSoriaLower_of_realization soria_realization,
    uncoupledSoriaStrongLowerAllExponents_of_realization soria_realization⟩

end

end Zygmund.DyadicFamilies.HalfOpen.Uncoupled
