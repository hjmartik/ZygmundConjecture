module

public import Zygmund.DyadicFamilies.Signed.Upper
public import Zygmund.DyadicFamilies.Signed.Sparse
public import Zygmund.DyadicFamilies.Signed.VolumeOne
public import Zygmund.MaximalEstimates.Dyadic.Overlap
public import Zygmund.FixedFamily.Implications.Estimates

/-!
# Sharp exponents for signed dyadic families and continuous monotone graphs

These exponent bounds and lower-bound examples apply in arbitrary
positive block dimensions:

* **Full-grid weighted endpoint (`m - 1`)**: every grid family satisfies the antichain width bound
  `W_ℰ(T) ≤ (T + 1)^{m - 1}`, which via the endpoint part of the counting principle gives the weighted full-grid
  endpoint power `m - 1` for all `dμ = ϱ dx` with `ϱ ∈ A_∞`, and via the transfer of dyadic maximal estimates
  the matching upper endpoint power `m - 1` for every continuous graph family `𝓡_φ` (in particular
  for `φ` nonincreasing in every variable).
* **The all-nonincreasing continuous branch (`A_+ = ∅`)**: when `φ` is nonincreasing in every
  variable, each rounded family `𝓔_φ^τ` is weakly incomparable, so the uniform weighted bounds from the Lebesgue maximal estimate and
  the transfer of dyadic maximal estimates give the weighted `L^p(μ)` bound `‖M_{𝓡_φ,μ}‖_{p→p} ≲_μ (p')^{m-1}`
  for all `1 < p < ∞`.
* **Strong estimate for separately monotone maps**: weighted `L^p(μ)` strong bound `(p')^{m-1}` for all
  separately monotone `φ` and `1 < p < ∞`, Lebesgue two-sided strong sharpness `~_{m,d} (p')^{m-1}`,
  general weighted endpoint power `m - 1`, Lebesgue endpoint lower bound `α ≥ m - 2` for every `φ`,
  and sharp Lebesgue endpoint power `m - 1` for the volume-one family.
* **Signed dyadic families** and **separately monotone continuous graphs**, together with `IncomparableEndpointLowerBlocks` in arbitrary positive
  block dimensions and the explicit endpoint-versus-strong sharpness distinction between the
  mixed-sign class (sharp endpoint `m - 2 < m - 1` sharp strong) and ordinary weak
  incomparability (sharp endpoint `m - 1 = m - 1` sharp strong). The optimal endpoint power for
  four-factor Soria / coupled families remains open.
-/

open MeasureTheory Zygmund.RectangleGeometry Zygmund.Weighted
open scoped ENNReal

namespace Zygmund.DyadicFamilies.HalfOpen.Signed.Exponents

/-! ## Unified sign-pattern predicate -/

/-- Weak incomparability with signs `(P, Pᶜ)` in the unified sense of the maximal estimates under weak incomparability with signs:
`E` excludes the full strict sign pattern with `+` on `P` and `-` on `Pᶜ`. When both `P` and
`Pᶜ` are nonempty this is mixed-sign weak incomparability (`Zygmund.DyadicFamilies.SignedWeaklyIncomparable`);
when `P = ∅` or `P = Finset.univ` it is ordinary weak incomparability (`WeaklyIncomparable`). -/
@[expose] public def WeaklyIncomparableWithSigns {m : ℕ} {d : Fin m → ℕ}
    (E : Set (Rectangle d)) (P : Finset (Fin m)) : Prop :=
  _root_.Zygmund.DyadicFamilies.ExcludesPattern E Finset.univ (fun i => if i ∈ P then 1 else -1)

/-! ## Label width bound and weighted full-grid / continuous endpoint power `m - 1` -/

/-- General antichain width bound: every family `E` in `m = n + 1` factors has width count
`W_E(T) ≤ (T + 1)^n = (T + 1)^{m - 1}`, since dropping the last coordinate is injective on
any coordinatewise antichain in `{0, …, T}^{n + 1}`. -/
public theorem widthCount_le_pow {n : ℕ} {d : Fin (n + 1) → ℕ} (E : Set (Rectangle d)) (T : ℕ) :
    _root_.Zygmund.DyadicFamilies.LabelCounting.widthCount E T ≤ (T + 1) ^ n := by
  classical
  have hwidth : ∀ V : Finset (Fin (n + 1) → Fin (T + 1)),
      Zygmund.IncomparableLabelVectors.width V ≤ (T + 1) ^ n := by
    intro V
    unfold Zygmund.IncomparableLabelVectors.width
    refine Finset.sup_le fun A hA => ?_
    have hanti : IsAntichain (· ≤ ·) (A : Set (Fin (n + 1) → Fin (T + 1))) :=
      (Finset.mem_filter.1 hA).2
    let proj : (Fin (n + 1) → Fin (T + 1)) → (Fin n → Fin (T + 1)) := fun v i => v i.castSucc
    have hinj : Set.InjOn proj (A : Set (Fin (n + 1) → Fin (T + 1))) := by
      intro u hu v hv huv
      rcases le_total (u (Fin.last n)) (v (Fin.last n)) with h | h
      · have hle : u ≤ v := fun i => by
          rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
          · exact (congrFun huv j).le
          · exact h
        exact hanti.eq hu hv hle
      · have hle : v ≤ u := fun i => by
          rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
          · exact (congrFun huv j).symm.le
          · exact h
        exact (hanti.eq hv hu hle).symm
    calc A.card = (A.image proj).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card (Fin n → Fin (T + 1)) := Finset.card_le_univ _
      _ = (T + 1) ^ n := by simp
  unfold _root_.Zygmund.DyadicFamilies.LabelCounting.widthCount
  refine csSup_le ⟨_, ∅, fun _ _ => 0, _root_.Zygmund.DyadicFamilies.LabelCounting.admissibleLabels_empty _, rfl⟩ ?_
  rintro k ⟨H, r, -, rfl⟩
  exact hwidth _

/-- Weighted full-grid endpoint with power `m - 1 = n` (`(lower, upper]` rectangles),
parameterized by `LabelCountEndpoint`: for `m = n + 1 ≥ 2`, `dμ = ϱ dx` with `[ϱ]_{A_s} ≤ A`,
and every product grid `D`, `M_{𝒟,μ}` satisfies the logarithmic endpoint inequality with power `n`. -/
public theorem weightedFullGridEndpoint_of_countTheorem {n : ℕ} (d : Fin (n + 1) → ℕ)
    (hcount : _root_.Zygmund.DyadicFamilies.LabelCounting.LabelCountEndpoint d)
    (hn : 1 ≤ n) (hd : ∀ i, 0 < d i) (s : ℝ) (hs : 1 < s) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ w : Point d → ℝ, IsWeight w →
        rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        ∀ D : ∀ i, CubeGrid (d i),
          _root_.Zygmund.DyadicFamilies.FixedFamily.EndpointEstimate (weightedMeasure w) rectangle
            (gridRectangles D) (n : ℝ) C := by
  obtain ⟨C, hC⟩ := hcount (by omega : 2 ≤ n + 1) hd s hs A 1 (n : ℝ) (Nat.cast_nonneg n)
  set C' : ℝ := max C 1
  refine ⟨C', lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun w hw hchar D f hf lam hlam => ?_⟩
  have hw_le : ∀ T : ℕ, (_root_.Zygmund.DyadicFamilies.LabelCounting.widthCount (gridRectangles D) T : ℝ) ≤
      1 * ((T : ℝ) + 1) ^ (n : ℝ) := fun T => by
    rw [one_mul, Real.rpow_natCast]
    exact_mod_cast widthCount_le_pow (gridRectangles D) T
  have h := hC w hw hchar D (gridRectangles D) subset_rfl hw_le f hf lam hlam
  have h' : weightedMeasure w
        {x | ENNReal.ofReal lam <
          Endpoint.Specification.setAverageMaximal (weightedMeasure w) rectangle
            (gridRectangles D) f x} ≤
      ENNReal.ofReal C *
        ∫⁻ x, ENNReal.ofReal (_root_.Zygmund.DyadicFamilies.FixedFamily.logPowerOrlicz (n : ℝ) (|f x| / lam))
          ∂weightedMeasure w := by
    simpa only [_root_.Zygmund.DyadicFamilies.FixedFamily.logPowerOrlicz,
      _root_.Zygmund.DyadicFamilies.Continuous.setAverageMaximal_rectangle_eq_measureMaximal] using h
  exact h'.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl)

/-- Unconditional weighted full-grid endpoint with power `m - 1 = n` on half-open rectangles
`rectangleIco` for all `dμ = ϱ dx` with `ϱ ∈ A_∞`. -/
public theorem weightedFullGridEndpoint {n : ℕ} (d : Fin (n + 1) → ℕ)
    (hn : 1 ≤ n) (hd : ∀ i, 0 < d i) (s : ℝ) (hs : 1 < s) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ w : Point d → ℝ, IsWeight w →
        rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        ∀ D : ∀ i, CubeGrid (d i),
          _root_.Zygmund.DyadicFamilies.FixedFamily.EndpointEstimate (weightedMeasure w) rectangleIco
            (gridRectangles D) (n : ℝ) C := by
  obtain ⟨C, hCpos, hC⟩ :=
    weightedFullGridEndpoint_of_countTheorem d (_root_.Zygmund.DyadicFamilies.LabelCounting.labelCountEndpoint d)
      hn hd s hs A
  refine ⟨C, hCpos, fun w hw hchar D => ?_⟩
  rw [← _root_.Zygmund.DyadicFamilies.Continuous.endpointBound_iff_endpointEstimate,
    _root_.Zygmund.DyadicFamilies.Continuous.endpointBound_rectangleIco_iff_of_grid subset_rfl w,
    _root_.Zygmund.DyadicFamilies.Continuous.endpointBound_iff_endpointEstimate]
  exact hC w hw hchar D

/-- Matching upper endpoint bound for the all-nonincreasing case and the strong estimate for separately monotone maps:
for `m = n + 1 ≥ 2`, every scale function `φ` (in particular every all-nonincreasing `φ`), and
every `dμ = ϱ dx` with `[ϱ]_{A_s} ≤ A`, the open family `𝓡_φ` satisfies the logarithmic endpoint inequality
with power `m - 1 = n`, uniformly in `φ`. -/
public theorem weightedContinuousEndpoint_all {n : ℕ} (d : Fin (n + 1) → ℕ)
    (hn : 1 ≤ n) (hd : ∀ i, 0 < d i) (s : ℝ) (hs : 1 < s) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ),
        ∀ w : Point d → ℝ, IsWeight w →
          rectangularCharacteristic s w ≤ ENNReal.ofReal A →
          _root_.Zygmund.DyadicFamilies.Continuous.EndpointBound (weightedMeasure w) _root_.Zygmund.DyadicFamilies.Continuous.openRectangle
            (zygmundRectangles d phi) (n : ℝ) C := by
  obtain ⟨C₀, -, hC₀⟩ := weightedFullGridEndpoint d hn hd s hs A
  obtain ⟨C, hC⟩ := _root_.Zygmund.DyadicFamilies.Continuous.continuousTransferAp (n + 1) d hd s A (n : ℝ) 0 C₀ hs
    (Nat.cast_nonneg n)
  set C' : ℝ := max C 1
  refine ⟨C', lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun phi w hw hchar => ?_⟩
  have hT := (hC w hw hchar (_root_.Zygmund.DyadicFamilies.Continuous.graphScales phi)
    (_root_.Zygmund.DyadicFamilies.Continuous.graphScales_pos phi)).1 fun tau => by
    rw [_root_.Zygmund.DyadicFamilies.Continuous.endpointBound_iff_endpointEstimate]
    intro f hf lam hlam
    have hsub : _root_.Zygmund.DyadicFamilies.Continuous.roundedFamily tau (_root_.Zygmund.DyadicFamilies.Continuous.graphScales phi) ⊆
        gridRectangles fun i => Endpoint.shiftedGrid (tau i) := by
      rw [← _root_.Zygmund.DyadicFamilies.Continuous.shiftedRectangles_eq_gridRectangles]
      exact _root_.Zygmund.DyadicFamilies.Continuous.roundedFamily_subset_shiftedRectangles tau _
    refine (measure_mono fun x hx => ?_).trans
      (hC₀ w hw hchar (fun i => Endpoint.shiftedGrid (tau i)) f hf lam hlam)
    exact lt_of_lt_of_le hx
      (Zygmund.Endpoint.setAverageMaximal_mono_family _ rectangleIco hsub f x)
  rw [_root_.Zygmund.DyadicFamilies.Continuous.scaleRectangles_graphScales] at hT
  exact _root_.Zygmund.DyadicFamilies.Continuous.endpointBound_of_le_const hT (le_max_left _ _)

/-! ## Sign patterns and the all-nonincreasing continuous case (`A_+ = ∅`) -/

/-- `WeaklyIncomparableWithSigns E P` equals `Zygmund.DyadicFamilies.SignedWeaklyIncomparable E P` when `(P, Pᶜ)`
is mixed, and `WeaklyIncomparable E` when `P = ∅` or `P = Finset.univ`. -/
public theorem weaklyIncomparableWithSigns_iff {m : ℕ} {d : Fin m → ℕ}
    (E : Set (Rectangle d)) (P : Finset (Fin m)) :
    WeaklyIncomparableWithSigns E P ↔
      if P.Nonempty ∧ Pᶜ.Nonempty then _root_.Zygmund.DyadicFamilies.SignedWeaklyIncomparable E P
      else WeaklyIncomparable E := by
  by_cases hmix : P.Nonempty ∧ Pᶜ.Nonempty
  · simp only [hmix]
    exact ⟨fun h => (_root_.Zygmund.DyadicFamilies.signedIffExcludes m d E P).2 ⟨hmix.1, hmix.2, h⟩,
      fun h => ((_root_.Zygmund.DyadicFamilies.signedIffExcludes m d E P).1 h).2.2⟩
  · simp only [hmix, ↓reduceIte]
    by_cases hPe : P.Nonempty
    · have hPc : Pᶜ = ∅ := Finset.not_nonempty_iff_eq_empty.1 fun hc => hmix ⟨hPe, hc⟩
      have hPu : P = Finset.univ := by
        ext i
        simp only [Finset.mem_univ, iff_true]
        by_contra hi
        have : i ∈ Pᶜ := Finset.mem_compl.2 hi
        rw [hPc] at this
        exact Finset.notMem_empty i this
      subst hPu
      simpa only [WeaklyIncomparableWithSigns, Finset.mem_univ, ↓reduceIte] using
        (_root_.Zygmund.DyadicFamilies.weaklyIncomparableIffExcludes m d E).symm
    · have hP0 : P = ∅ := Finset.not_nonempty_iff_eq_empty.1 hPe
      subst hP0
      rw [_root_.Zygmund.DyadicFamilies.weaklyIncomparableIffExcludes m d E]
      constructor
      · intro h I hI J hJ hIJ hall
        refine h J hJ I hI hIJ.symm fun i hi => ?_
        simp only [Finset.notMem_empty, ↓reduceIte]
        rw [_root_.Zygmund.DyadicFamilies.factorSignSwap m d I J i, hall i hi]
      · intro h I hI J hJ hIJ hall
        refine h J hJ I hI hIJ.symm fun i hi => ?_
        have := hall i hi
        simp only [Finset.notMem_empty, ↓reduceIte] at this
        rw [_root_.Zygmund.DyadicFamilies.factorSignSwap m d I J i, this]
        rfl

/-- Separate monotonicity splits into the mixed-sign branch (`A_+ ≠ ∅`, i.e.,
`Zygmund.DyadicFamilies.Continuous.SeparatelyMonotone`) and the all-nonincreasing branch (`A_+ = ∅`). -/
public theorem separatelyMonotoneReal_iff {n : ℕ}
    (phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)) :
    Upper.SeparatelyMonotoneReal phi ↔
      _root_.Zygmund.DyadicFamilies.Continuous.SeparatelyMonotone phi ∨
        ∀ i : Fin n, _root_.Zygmund.DyadicFamilies.Continuous.AntitoneIn phi i := by
  constructor
  · intro h
    by_cases hex : ∃ i : Fin n, _root_.Zygmund.DyadicFamilies.Continuous.MonotoneIn phi i
    · exact Or.inl ⟨{i | _root_.Zygmund.DyadicFamilies.Continuous.MonotoneIn phi i}, hex,
        fun _ hi => hi, fun i hi => (h i).resolve_left hi⟩
    · exact Or.inr fun i => (h i).resolve_left fun hm => hex ⟨i, hm⟩
  · rintro (⟨P, -, hP, hN⟩ | hanti) i
    · by_cases hi : i ∈ P
      · exact Or.inl (hP i hi)
      · exact Or.inr (hN i hi)
    · exact Or.inr (hanti i)

/-- When `φ` is nonincreasing in every variable (`A_+ = ∅`), each rounded family `𝓔_φ^τ` is
weakly incomparable (the strong estimate for separately monotone maps). -/
public theorem weaklyIncomparable_roundedFamily_of_antitone {n : ℕ} {d : Fin (n + 1) → ℕ}
    {phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)}
    (hanti : ∀ i : Fin n, _root_.Zygmund.DyadicFamilies.Continuous.AntitoneIn phi i)
    (tau : ∀ i, Fin (d i) → Fin 3) :
    WeaklyIncomparable (_root_.Zygmund.DyadicFamilies.Continuous.roundedFamily tau
      (_root_.Zygmund.DyadicFamilies.Continuous.graphScales phi)) := by
  have hex0 := _root_.Zygmund.DyadicFamilies.Continuous.roundedFamily_graph_excludes (d := d) (P := ∅)
    (fun i hi => absurd hi (Set.notMem_empty i)) (fun i _ => hanti i) tau
    (fun _ => false) (by simp)
  have hex := hex0.not_swap
  intro I hI J hJ hall
  have hlt : ∀ i, I i < J i := fun i => _root_.Zygmund.DyadicFamilies.coe_ssubset_coe_iff.1 (hall i)
  have hinter : (rectangleIco I ∩ rectangleIco J).Nonempty :=
    _root_.Zygmund.DyadicFamilies.rectanglesIntersect_of_le_or_le fun i => Or.inl (hlt i).le
  exact hex I hI J hJ hinter fun i _ => by
    simpa [_root_.Zygmund.DyadicFamilies.Continuous.RealizesSign] using _root_.Zygmund.DyadicFamilies.Continuous.cubeIco_ssubset_iff_coe.2 (hall i)

/-- **The all-nonincreasing continuous branch** (the strong estimate for separately monotone maps, `A_+ = ∅`):
for `m = n + 1 ≥ 2`, `φ` nonincreasing in every variable, `dμ = ϱ dx` with `[ϱ]_{A_s} ≤ A`,
and all `1 < p < ∞`, the uniform weighted bounds from the Lebesgue maximal estimate on the weakly incomparable rounded families `𝓔_φ^τ`
and the transfer of dyadic maximal estimates give `‖M_{𝓡_φ,μ} f‖_{L^p(μ)} ≤ C (p')^{m-1} ‖f‖_{L^p(μ)}`,
uniformly in `φ`. -/
public theorem weightedStrong_allAntitoneContinuous {n : ℕ} (d : Fin (n + 1) → ℕ)
    (hn : 1 ≤ n) (hd : ∀ i, 0 < d i) (s : ℝ) (hs : 1 < s) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ),
        (∀ i : Fin n, _root_.Zygmund.DyadicFamilies.Continuous.AntitoneIn phi i) →
        ∀ w : Point d → ℝ, IsWeight w →
          rectangularCharacteristic s w ≤ ENNReal.ofReal A →
          ∀ p : ℝ, 1 < p →
            _root_.Zygmund.DyadicFamilies.FixedFamily.StrongBound (weightedMeasure w) _root_.Zygmund.DyadicFamilies.Continuous.openRectangle
              (zygmundRectangles d phi) p (C * (p / (p - 1)) ^ n) := by
  obtain ⟨C₀, hC₀⟩ := _root_.Zygmund.DyadicFamilies.Maximal.weightedMaximal (n + 1) d (by omega) hd s hs A
  obtain ⟨C₁, hC₁⟩ := _root_.Zygmund.DyadicFamilies.Continuous.continuousTransferAp (n + 1) d hd s A 0 (n : ℝ) C₀ hs le_rfl
  set B : ℝ := max C₁ 1 with hBdef
  have hB1 : 1 ≤ B := le_max_right _ _
  have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
  set C : ℝ := B * 2 ^ n with hCdef
  have hCpos : 0 < C := by positivity
  refine ⟨C, hCpos, fun phi hanti w hw hchar => ?_⟩
  have hstrong12 : _root_.Zygmund.DyadicFamilies.Continuous.StrongBound (weightedMeasure w)
      _root_.Zygmund.DyadicFamilies.Continuous.openRectangle (zygmundRectangles d phi) (n : ℝ) B := by
    have hT := (hC₁ w hw hchar (_root_.Zygmund.DyadicFamilies.Continuous.graphScales phi)
      (_root_.Zygmund.DyadicFamilies.Continuous.graphScales_pos phi)).2 fun tau => by
      have hsub : _root_.Zygmund.DyadicFamilies.Continuous.roundedFamily tau (_root_.Zygmund.DyadicFamilies.Continuous.graphScales phi) ⊆
          gridRectangles fun i => Endpoint.shiftedGrid (tau i) := by
        rw [← _root_.Zygmund.DyadicFamilies.Continuous.shiftedRectangles_eq_gridRectangles]
        exact _root_.Zygmund.DyadicFamilies.Continuous.roundedFamily_subset_shiftedRectangles tau _
      have hcount := (_root_.Zygmund.DyadicFamilies.FixedFamily.gridRectangles_countable _).mono hsub
      intro p hp1 _ f hf
      have hae : Endpoint.Specification.setAverageMaximal (weightedMeasure w) rectangleIco
            (_root_.Zygmund.DyadicFamilies.Continuous.roundedFamily tau (_root_.Zygmund.DyadicFamilies.Continuous.graphScales phi)) f
          =ᵐ[weightedMeasure w]
          Endpoint.Specification.setAverageMaximal (weightedMeasure w) rectangle
            (_root_.Zygmund.DyadicFamilies.Continuous.roundedFamily tau (_root_.Zygmund.DyadicFamilies.Continuous.graphScales phi)) f := by
        have hμac : weightedMeasure w ≪ volume := MeasureTheory.withDensity_absolutelyContinuous volume _
        have hB : ∀ R : Rectangle d,
            weightedMeasure w
              ((rectangleIco R \ _root_.Zygmund.DyadicFamilies.Continuous.openRectangle R) ∪
                (rectangle R \ _root_.Zygmund.DyadicFamilies.Continuous.openRectangle R)) = 0 ∧
            _root_.Zygmund.DyadicFamilies.Continuous.openRectangle R ⊆ rectangleIco R ∧
            _root_.Zygmund.DyadicFamilies.Continuous.openRectangle R ⊆ rectangle R := by
          intro R
          have hU_pi : _root_.Zygmund.DyadicFamilies.Continuous.openRectangle R = Set.univ.pi fun k : Fin (∑ i, d i) =>
              Set.Ioo ((R (finSigmaFinEquiv.symm k).1).lower (finSigmaFinEquiv.symm k).2)
                ((R (finSigmaFinEquiv.symm k).1).upper (finSigmaFinEquiv.symm k).2) :=
            _root_.Zygmund.DyadicFamilies.Signed.openRectangle_eq_univ_pi R
          have hIco_pi : rectangleIco R = Set.univ.pi fun k : Fin (∑ i, d i) =>
              Set.Ico ((R (finSigmaFinEquiv.symm k).1).lower (finSigmaFinEquiv.symm k).2)
                ((R (finSigmaFinEquiv.symm k).1).upper (finSigmaFinEquiv.symm k).2) :=
            _root_.Zygmund.DyadicFamilies.Signed.rectangleIco_eq_univ_pi R
          have hIoc_pi : rectangle R = Set.univ.pi fun k : Fin (∑ i, d i) =>
              Set.Ioc ((R (finSigmaFinEquiv.symm k).1).lower (finSigmaFinEquiv.symm k).2)
                ((R (finSigmaFinEquiv.symm k).1).upper (finSigmaFinEquiv.symm k).2) := by
            ext x
            simp only [rectangle, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Ioc]
            exact ⟨fun h k => by
                simpa only [Sigma.eta, Equiv.apply_symm_apply] using
                  h (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2,
              fun h i j => by
                let P : ((a : Fin (n + 1)) × Fin (d a)) → Prop := fun p =>
                  (R p.1).lower p.2 < x (finSigmaFinEquiv p) ∧
                    x (finSigmaFinEquiv p) ≤ (R p.1).upper p.2
                have hk : P (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, j⟩)) := by
                  dsimp only [P]
                  rw [Equiv.apply_symm_apply]
                  exact h (finSigmaFinEquiv ⟨i, j⟩)
                exact (congrArg P (Equiv.symm_apply_apply finSigmaFinEquiv ⟨i, j⟩)).mp hk⟩
          have hUm : MeasurableSet (_root_.Zygmund.DyadicFamilies.Continuous.openRectangle R) := by
            rw [hU_pi]
            exact MeasurableSet.univ_pi fun _ => measurableSet_Ioo
          have hUvol : volume (_root_.Zygmund.DyadicFamilies.Continuous.openRectangle R) =
              ∏ k : Fin (∑ i, d i), ENNReal.ofReal
                ((R (finSigmaFinEquiv.symm k).1).upper (finSigmaFinEquiv.symm k).2 -
                  (R (finSigmaFinEquiv.symm k).1).lower (finSigmaFinEquiv.symm k).2) := by
            rw [hU_pi, Real.volume_pi_Ioo]
          have hUtop : volume (_root_.Zygmund.DyadicFamilies.Continuous.openRectangle R) ≠ ⊤ := by
            rw [hUvol]
            exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
          have hIco_sub : _root_.Zygmund.DyadicFamilies.Continuous.openRectangle R ⊆ rectangleIco R := by
            rw [hU_pi, hIco_pi]
            exact Set.pi_mono fun _ _ => Set.Ioo_subset_Ico_self
          have hIoc_sub : _root_.Zygmund.DyadicFamilies.Continuous.openRectangle R ⊆ rectangle R := by
            rw [hU_pi, hIoc_pi]
            exact Set.pi_mono fun _ _ => Set.Ioo_subset_Ioc_self
          have h1 : volume (rectangleIco R \ _root_.Zygmund.DyadicFamilies.Continuous.openRectangle R) = 0 := by
            rw [measure_sdiff hIco_sub hUm.nullMeasurableSet hUtop, hIco_pi, Real.volume_pi_Ico,
              hUvol, tsub_self]
          have h2 : volume (rectangle R \ _root_.Zygmund.DyadicFamilies.Continuous.openRectangle R) = 0 := by
            rw [measure_sdiff hIoc_sub hUm.nullMeasurableSet hUtop, hIoc_pi, Real.volume_pi_Ioc,
              hUvol, tsub_self]
          exact ⟨measure_union_null (hμac h1) (hμac h2), hIco_sub, hIoc_sub⟩
        have hrec_ae : ∀ R : Rectangle d, rectangleIco R =ᵐ[weightedMeasure w] rectangle R := fun R =>
          MeasureTheory.ae_eq_set.2
            ⟨measure_mono_null (fun x hx => Or.inl ⟨hx.1, fun hU => hx.2 ((hB R).2.2 hU)⟩) (hB R).1,
             measure_mono_null (fun x hx => Or.inr ⟨hx.1, fun hU => hx.2 ((hB R).2.1 hU)⟩) (hB R).1⟩
        have hN : weightedMeasure w
            (⋃ R ∈ _root_.Zygmund.DyadicFamilies.Continuous.roundedFamily tau (_root_.Zygmund.DyadicFamilies.Continuous.graphScales phi),
              (rectangleIco R \ _root_.Zygmund.DyadicFamilies.Continuous.openRectangle R) ∪
                (rectangle R \ _root_.Zygmund.DyadicFamilies.Continuous.openRectangle R)) = 0 :=
          (measure_biUnion_null_iff hcount).2 fun R _ => (hB R).1
        show ∀ᵐ x ∂weightedMeasure w, _ = _
        rw [ae_iff]
        refine measure_mono_null (fun x hx => ?_) hN
        by_contra hxN
        apply hx
        unfold Endpoint.Specification.setAverageMaximal
        refine iSup_congr fun R => iSup_congr fun hR => ?_
        have hxB : x ∉ (rectangleIco R \ _root_.Zygmund.DyadicFamilies.Continuous.openRectangle R) ∪
            (rectangle R \ _root_.Zygmund.DyadicFamilies.Continuous.openRectangle R) :=
          fun h => hxN (Set.mem_biUnion hR h)
        have hiff : x ∈ rectangleIco R ↔ x ∈ rectangle R := by
          constructor
          · intro h1
            have hU : x ∈ _root_.Zygmund.DyadicFamilies.Continuous.openRectangle R := by
              by_contra hnu; exact hxB (Or.inl ⟨h1, hnu⟩)
            exact (hB R).2.2 hU
          · intro h2
            have hU : x ∈ _root_.Zygmund.DyadicFamilies.Continuous.openRectangle R := by
              by_contra hnu; exact hxB (Or.inr ⟨h2, hnu⟩)
            exact (hB R).2.1 hU
        have hvol : weightedMeasure w (rectangleIco R) = weightedMeasure w (rectangle R) :=
          measure_congr (hrec_ae R)
        have hint : ∫⁻ y in rectangleIco R, ENNReal.ofReal |f y| ∂weightedMeasure w =
            ∫⁻ y in rectangle R, ENNReal.ofReal |f y| ∂weightedMeasure w :=
          setLIntegral_congr (hrec_ae R)
        by_cases hx1 : x ∈ rectangleIco R
        · have hx2 : x ∈ rectangle R := hiff.1 hx1
          simp [hx1, hx2, hvol, hint]
        · have hx2 : x ∉ rectangle R := fun h => hx1 (hiff.2 h)
          simp [hx1, hx2]
      rw [eLpNorm_congr_ae hae]
      have h := hC₀ w hw hchar (fun i => Endpoint.shiftedGrid (tau i)) _ hsub
        (weaklyIncomparable_roundedFamily_of_antitone hanti tau) p hp1 f hf
      have hexp : (((n + 1 : ℕ) : ℝ) - 1) = (n : ℝ) := by push_cast; ring
      rwa [hexp] at h
    rw [_root_.Zygmund.DyadicFamilies.Continuous.scaleRectangles_graphScales] at hT
    intro p hp1 hp2
    exact _root_.Zygmund.DyadicFamilies.Signed.strongBound_mono (hT p hp1 hp2)
      (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _))
  intro p hp
  have hp' : 1 ≤ p / (p - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hpn : 1 ≤ (p / (p - 1)) ^ n := one_le_pow₀ hp'
  rcases le_or_gt p 2 with hp2 | hp2
  · have h := hstrong12 p hp hp2
    rw [Real.rpow_natCast] at h
    refine _root_.Zygmund.DyadicFamilies.Signed.strongBound_mono h ?_
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith) h2n) (by positivity)
  · have h2 := hstrong12 2 one_lt_two le_rfl
    have h22 : (2 : ℝ) / (2 - 1) = 2 := by norm_num
    rw [h22, Real.rpow_natCast] at h2
    have hA1 : 1 ≤ B * 2 ^ n := one_le_mul_of_one_le_of_one_le hB1 h2n
    have hpow := (_root_.Zygmund.DyadicFamilies.FixedFamily.fixedPower (n + 1) d (weightedMeasure w)
      _root_.Zygmund.DyadicFamilies.Continuous.openRectangle (zygmundRectangles d phi) p (B * 2 ^ n)
      hp2 (by linarith)).2 h2
    refine _root_.Zygmund.DyadicFamilies.Signed.strongBound_mono hpow ?_
    calc (B * 2 ^ n) ^ (2 / p) ≤ (B * 2 ^ n) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hA1 (by rw [div_le_one (by linarith)]; linarith)
      _ = C := by rw [Real.rpow_one, hCdef]
      _ ≤ C * (p / (p - 1)) ^ n := le_mul_of_one_le_right hCpos.le hpn

/-- Weighted strong `L^p(μ)` estimate (the strong estimate for separately monotone maps) for **all** separately
monotone `φ` (combining the maximal estimates for separately monotone maps + the passage from the endpoint to strong L^p for `A_+ ≠ ∅`
and `weightedStrong_allAntitoneContinuous` for `A_+ = ∅`), uniformly in `φ`, for all
`1 < p < ∞`. -/
public theorem weightedStrong_separatelyMonotoneContinuous {n : ℕ} (d : Fin (n + 1) → ℕ)
    (hn : 2 ≤ n) (hd : ∀ i, 0 < d i) (s : ℝ) (hs : 1 < s) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ),
        Upper.SeparatelyMonotoneReal phi →
        ∀ w : Point d → ℝ, IsWeight w →
          rectangularCharacteristic s w ≤ ENNReal.ofReal A →
          ∀ p : ℝ, 1 < p →
            _root_.Zygmund.DyadicFamilies.FixedFamily.StrongBound (weightedMeasure w) _root_.Zygmund.DyadicFamilies.Continuous.openRectangle
              (zygmundRectangles d phi) p (C * (p / (p - 1)) ^ n) := by
  have hα : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨C₀, hC₀⟩ := Upper.continuousZygmund hn d hd s A hs
  obtain ⟨C₁, hC₁⟩ := _root_.Zygmund.DyadicFamilies.Continuous.openEndpointImpliesStrong d ((n : ℝ) - 1) C₀ hα
  set B₁ : ℝ := max C₁ 1
  have hB₁ : 1 ≤ B₁ := le_max_right _ _
  have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
  set Cmix : ℝ := B₁ * 2 ^ n
  obtain ⟨Canti, hCanti_pos, hCanti⟩ := weightedStrong_allAntitoneContinuous d (by omega) hd s hs A
  set C : ℝ := max Cmix Canti
  have hCpos : 0 < C := lt_of_lt_of_le hCanti_pos (le_max_right _ _)
  refine ⟨C, hCpos, fun phi hphi w hw hchar p hp => ?_⟩
  rcases (separatelyMonotoneReal_iff phi).1 hphi with hmix | hanti
  · have hstrong12 : _root_.Zygmund.DyadicFamilies.Continuous.StrongBound (weightedMeasure w)
        _root_.Zygmund.DyadicFamilies.Continuous.openRectangle (zygmundRectangles d phi) (n : ℝ) B₁ := by
      obtain ⟨hsep, hinc⟩ := (Upper.continuousSeparatelyMonotone_iff phi).2 hmix
      have hE := hC₀ phi hsep hinc w hw hchar
      have hS := hC₁ (weightedMeasure w) (_root_.Zygmund.DyadicFamilies.Signed.isLocallyFiniteMeasure_weightedMeasure_of hw.2)
        (zygmundRectangles d phi) hE
      rw [show (n : ℝ) - 1 + 1 = (n : ℝ) by ring] at hS
      intro q hq1 hq2
      exact _root_.Zygmund.DyadicFamilies.Signed.strongBound_mono (hS q hq1 hq2)
        (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _))
    have hp' : 1 ≤ p / (p - 1) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    have hpn : 1 ≤ (p / (p - 1)) ^ n := one_le_pow₀ hp'
    rcases le_or_gt p 2 with hp2 | hp2
    · have h := hstrong12 p hp hp2
      rw [Real.rpow_natCast] at h
      refine _root_.Zygmund.DyadicFamilies.Signed.strongBound_mono h ?_
      exact mul_le_mul_of_nonneg_right
        ((le_mul_of_one_le_right (by linarith) h2n).trans (le_max_left _ _)) (by positivity)
    · have h2 := hstrong12 2 one_lt_two le_rfl
      have h22 : (2 : ℝ) / (2 - 1) = 2 := by norm_num
      rw [h22, Real.rpow_natCast] at h2
      have hA1 : 1 ≤ Cmix := one_le_mul_of_one_le_of_one_le hB₁ h2n
      have hpow := (_root_.Zygmund.DyadicFamilies.FixedFamily.fixedPower (n + 1) d (weightedMeasure w)
        _root_.Zygmund.DyadicFamilies.Continuous.openRectangle (zygmundRectangles d phi) p Cmix
        hp2 (by linarith)).2 h2
      refine _root_.Zygmund.DyadicFamilies.Signed.strongBound_mono hpow ?_
      calc Cmix ^ (2 / p) ≤ Cmix ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hA1 (by rw [div_le_one (by linarith)]; linarith)
        _ = Cmix := Real.rpow_one _
        _ ≤ C := le_max_left _ _
        _ ≤ C * (p / (p - 1)) ^ n := le_mul_of_one_le_right hCpos.le hpn
  · exact _root_.Zygmund.DyadicFamilies.Signed.strongBound_mono (hCanti phi hanti w hw hchar p hp)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-! ## Strong sharpness and endpoint lower bounds (the strong estimate for separately monotone maps) -/

/-- Full-range (`1 < p < ∞`) Lebesgue strong norm lower bound `‖M_{𝓡_φ}‖_{p→p} ≥ c (p')^{m-1}`
for every scale function `φ` (the lower bound from the free sides on `(1, 2]` and testing on a single open
rectangle on `(2, ∞)`). -/
public theorem continuousZygmundStrongLower_allP {n : ℕ} (d : Fin (n + 1) → ℕ)
    (hn : 1 ≤ n) (hd : ∀ i, 0 < d i) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)) (p : ℝ), 1 < p →
        _root_.Zygmund.DyadicFamilies.Continuous.NormLowerBound volume _root_.Zygmund.DyadicFamilies.Continuous.openRectangle
          (zygmundRectangles d phi) p (c * (p / (p - 1)) ^ n) := by
  obtain ⟨c₀, hc₀, hlow⟩ := _root_.Zygmund.DyadicFamilies.Continuous.continuousZygmundStrongLower n hn d hd
  set c : ℝ := min c₀ ((2 : ℝ) ^ (-(n : ℤ)))
  have hc : 0 < c := lt_min hc₀ (zpow_pos zero_lt_two _)
  refine ⟨c, hc, fun phi p hp => ?_⟩
  rcases le_or_gt p 2 with hp2 | hp2
  · intro B hB
    have h := hlow phi p hp hp2 B hB
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans h
  · intro B hB
    let s₀ : Fin n → Set.Ioi (0 : ℝ) := fun _ => ⟨1, zero_lt_one⟩
    let ℓ : Fin (n + 1) → ℝ := Fin.snoc (fun a => (s₀ a : ℝ)) (phi s₀ : ℝ)
    have hℓpos : ∀ i, 0 < ℓ i := fun i => by
      rcases Fin.eq_castSucc_or_eq_last i with ⟨a, rfl⟩ | rfl
      · simp [ℓ, s₀]
      · simp only [ℓ, Fin.snoc_last]
        exact (phi s₀).2
    let R : Rectangle d := fun i => ⟨fun _ => 0, fun _ => ℓ i, fun _ => hℓpos i⟩
    have hRmem : R ∈ zygmundRectangles d phi := ⟨s₀, fun i _ => by simp [R, ℓ]⟩
    set U : Set (Point d) := _root_.Zygmund.DyadicFamilies.Continuous.openRectangle R
    have hU_pi : U = Set.univ.pi fun k : Fin (∑ i, d i) =>
        Set.Ioo (0 : ℝ) (ℓ (finSigmaFinEquiv.symm k).1) := by
      change _root_.Zygmund.DyadicFamilies.Signed.openRectangle R = _
      rw [_root_.Zygmund.DyadicFamilies.Signed.openRectangle_eq_univ_pi]
    have hUopen : IsOpen U := by
      rw [hU_pi]
      exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
    have hUm : MeasurableSet U := hUopen.measurableSet
    have hUne : U.Nonempty := by
      rw [hU_pi]
      refine ⟨fun k => ℓ (finSigmaFinEquiv.symm k).1 / 2, fun k _ => ?_⟩
      constructor <;> linarith [hℓpos (finSigmaFinEquiv.symm k).1]
    have hUpos : 0 < volume U := hUopen.measure_pos volume hUne
    have hUvol : volume U =
        ∏ k : Fin (∑ i, d i), ENNReal.ofReal (ℓ (finSigmaFinEquiv.symm k).1 - 0) := by
      rw [hU_pi, Real.volume_pi_Ioo]
    have hUtop : volume U ≠ ⊤ := by
      rw [hUvol]
      exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
    let f : Point d → ℝ := U.indicator (fun _ => 1)
    have hp0 : 0 < p := zero_lt_one.trans hp
    have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
    have hfm : Measurable f := measurable_const.indicator hUm
    have hnormf : eLpNorm f (ENNReal.ofReal p) volume = volume U ^ (1 / p) := by
      unfold eLpNorm eLpNorm'
      simp only [hp_ne0, ENNReal.ofReal_ne_top, hfm.aestronglyMeasurable, ↓reduceIte,
        ENNReal.toReal_ofReal hp0.le]
      have hint : ∫⁻ x, ‖f x‖ₑ ^ p = volume U := by
        have hpt : (fun x => ‖f x‖ₑ ^ p) = U.indicator (1 : Point d → ℝ≥0∞) := by
          funext x
          by_cases hx : x ∈ U
          · simp [f, Set.indicator_of_mem hx, ENNReal.one_rpow]
          · simp [f, Set.indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hp0]
        rw [hpt]
        exact lintegral_indicator_one hUm
      rw [hint]
    have hmemf : MemLp f (ENNReal.ofReal p) volume := by
      change eLpNorm f (ENNReal.ofReal p) volume < ⊤
      rw [hnormf]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hUtop
    have hptM : ∀ x, ‖f x‖ₑ ≤
        Endpoint.Specification.setAverageMaximal volume _root_.Zygmund.DyadicFamilies.Continuous.openRectangle
          (zygmundRectangles d phi) f x := by
      intro x
      by_cases hx : x ∈ U
      · have havg : (1 : ℝ≥0∞) ≤
            (∫⁻ y in U, ENNReal.ofReal |f y|) / volume U := by
          have h1 : ∫⁻ y in U, ENNReal.ofReal |f y| = volume U := by
            have hpt : ∀ y ∈ U, ENNReal.ofReal |f y| = 1 := fun y hy => by
              simp [f, Set.indicator_of_mem hy]
            rw [setLIntegral_congr_fun hUm hpt, setLIntegral_one]
          rw [h1, ENNReal.div_self hUpos.ne' hUtop]
        have hfx : ‖f x‖ₑ = 1 := by simp [f, Set.indicator_of_mem hx]
        rw [hfx]
        exact havg.trans (le_iSup₂_of_le R hRmem (le_iSup_of_le hx le_rfl))
      · have hfx : ‖f x‖ₑ = 0 := by simp [f, Set.indicator_of_notMem hx]
        rw [hfx]
        exact zero_le
    have hle_norm : eLpNorm f (ENNReal.ofReal p) volume ≤
        eLpNorm (Endpoint.Specification.setAverageMaximal volume _root_.Zygmund.DyadicFamilies.Continuous.openRectangle
          (zygmundRectangles d phi) f) (ENNReal.ofReal p) volume := by
      unfold eLpNorm eLpNorm'
      simp only [hp_ne0, ENNReal.ofReal_ne_top, hfm.aestronglyMeasurable, ↓reduceIte,
        ENNReal.toReal_ofReal hp0.le]
      split_ifs
      · refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) (by positivity)
        exact ENNReal.rpow_le_rpow (hptM x) hp0.le
      · exact le_top
    have hB1 : (1 : ℝ) ≤ B := by
      have h1 := hle_norm.trans (hB f hmemf)
      rw [hnormf] at h1
      have hVpos : 0 < volume U ^ (1 / p) := ENNReal.rpow_pos hUpos hUtop
      have hVtop : volume U ^ (1 / p) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hUtop
      have h1' : (1 : ℝ≥0∞) * volume U ^ (1 / p) ≤ ENNReal.ofReal B * volume U ^ (1 / p) := by
        simpa only [one_mul] using h1
      have h1'' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal B := by
        have hmul := mul_le_mul' h1' (le_refl (volume U ^ (1 / p))⁻¹)
        rwa [mul_assoc, mul_assoc, ENNReal.mul_inv_cancel hVpos.ne' hVtop, mul_one, mul_one] at hmul
      rw [← ENNReal.ofReal_one] at h1''
      by_contra hlt
      push Not at hlt
      rcases le_or_gt B 0 with hB0 | hB0
      · rw [ENNReal.ofReal_of_nonpos hB0] at h1''
        exact not_lt.2 h1'' (by simp)
      · exact not_lt.2 ((ENNReal.ofReal_le_ofReal_iff hB0.le).1 h1'') hlt
    have hp'2 : p / (p - 1) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hpow2 : (p / (p - 1)) ^ n ≤ (2 : ℝ) ^ n :=
      pow_le_pow_left₀ (div_nonneg hp0.le (by linarith)) hp'2 n
    calc c * (p / (p - 1)) ^ n
        ≤ (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ n :=
          mul_le_mul (min_le_right _ _) hpow2 (by positivity) (zpow_pos zero_lt_two _).le
      _ = 1 := by rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
      _ ≤ B := hB1

/-- Lebesgue endpoint lower bound (the strong estimate for separately monotone maps): for `m = n + 1 ≥ 3` and
every scale function `φ`, any admissible Lebesgue endpoint power `α` for `𝓡_φ` satisfies
`α ≥ m - 2 = n - 1`. -/
public theorem continuousZygmundEndpointLower_all {n : ℕ} (d : Fin (n + 1) → ℕ)
    (hn : 2 ≤ n) (hd : ∀ i, 0 < d i)
    (phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)) (α C : ℝ)
    (h : _root_.Zygmund.DyadicFamilies.Continuous.EndpointBound volume _root_.Zygmund.DyadicFamilies.Continuous.openRectangle
      (zygmundRectangles d phi) α C) :
    (n : ℝ) - 1 ≤ α := by
  rcases le_or_gt 0 α with hα | hα
  · exact _root_.Zygmund.DyadicFamilies.Continuous.continuousZygmundEndpointLowerFromStrongGrowth n hn d hd
      (_root_.Zygmund.DyadicFamilies.Continuous.openEndpointImpliesStrong d) phi α C hα h
  · have h0 : _root_.Zygmund.DyadicFamilies.Continuous.EndpointBound volume _root_.Zygmund.DyadicFamilies.Continuous.openRectangle
        (zygmundRectangles d phi) 0 C := by
      intro f hf lam hlam
      refine (h f hf lam hlam).trans (mul_le_mul_of_nonneg_left (lintegral_mono fun x =>
        ENNReal.ofReal_le_ofReal ?_) zero_le)
      unfold _root_.Zygmund.DyadicFamilies.Continuous.logOrliczReal
      have hu : 0 ≤ |f x| / lam := div_nonneg (abs_nonneg _) hlam.le
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (_root_.Zygmund.DyadicFamilies.Signed.one_le_log_exp_add hu) hα.le) hu
    have hcontra := _root_.Zygmund.DyadicFamilies.Continuous.continuousZygmundEndpointLowerFromStrongGrowth n hn d hd
      (_root_.Zygmund.DyadicFamilies.Continuous.openEndpointImpliesStrong d) phi 0 C le_rfl h0
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith

/-- **Strong estimates and lower bounds for the endpoint** (the strong estimate for separately monotone maps):
for `m = n + 1 ≥ 3`, arbitrary positive block dimensions `d`, and `dμ = ϱ dx` with
`[ϱ]_{A_s} ≤ A`:

1. `‖M_{𝓡_φ,μ}‖_{L^p(μ)→L^p(μ)} ≤ C_μ (p')^{m-1}` for all `1 < p < ∞` and all separately
   monotone `φ`;
2. `c_{m,d} (p')^{m-1} ≤ ‖M_{𝓡_φ}‖_{L^p→L^p} ≤ C_{m,d} (p')^{m-1}` for all `1 < p < ∞` and all
   separately monotone `φ`;
3. the weighted endpoint estimate with power `m - 1` holds for every `φ` and every such `μ`;
4. for Lebesgue measure, every admissible endpoint power for any `φ` is at least `m - 2`;
5. the open volume-one family (`VolumeOne.volumeOnePhiReal d`) has sharp Lebesgue endpoint
   power `m - 1`. -/
public theorem continuousZygmundStrong_prop {n : ℕ} (d : Fin (n + 1) → ℕ)
    (hn : 2 ≤ n) (hd : ∀ i, 0 < d i) (s : ℝ) (hs : 1 < s) (A : ℝ) :
    (∃ C : ℝ, 0 < C ∧
      ∀ phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ), Upper.SeparatelyMonotoneReal phi →
        ∀ w : Point d → ℝ, IsWeight w →
          rectangularCharacteristic s w ≤ ENNReal.ofReal A →
          ∀ p : ℝ, 1 < p →
            _root_.Zygmund.DyadicFamilies.FixedFamily.StrongBound (weightedMeasure w) _root_.Zygmund.DyadicFamilies.Continuous.openRectangle
              (zygmundRectangles d phi) p (C * (p / (p - 1)) ^ n)) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ), Upper.SeparatelyMonotoneReal phi →
        ∀ p : ℝ, 1 < p →
          _root_.Zygmund.DyadicFamilies.Continuous.NormLowerBound volume _root_.Zygmund.DyadicFamilies.Continuous.openRectangle
            (zygmundRectangles d phi) p (c * (p / (p - 1)) ^ n) ∧
          _root_.Zygmund.DyadicFamilies.FixedFamily.StrongBound volume _root_.Zygmund.DyadicFamilies.Continuous.openRectangle
            (zygmundRectangles d phi) p (C * (p / (p - 1)) ^ n)) ∧
    (∃ C : ℝ, 0 < C ∧
      ∀ phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ),
        ∀ w : Point d → ℝ, IsWeight w →
          rectangularCharacteristic s w ≤ ENNReal.ofReal A →
          _root_.Zygmund.DyadicFamilies.Continuous.EndpointBound (weightedMeasure w) _root_.Zygmund.DyadicFamilies.Continuous.openRectangle
            (zygmundRectangles d phi) (n : ℝ) C) ∧
    (∀ (phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)) (α C : ℝ),
      _root_.Zygmund.DyadicFamilies.Continuous.EndpointBound volume _root_.Zygmund.DyadicFamilies.Continuous.openRectangle
        (zygmundRectangles d phi) α C → (n : ℝ) - 1 ≤ α) ∧
    ((∃ C : ℝ, _root_.Zygmund.DyadicFamilies.Continuous.EndpointBound volume _root_.Zygmund.DyadicFamilies.Continuous.openRectangle
        (zygmundRectangles d (VolumeOne.volumeOnePhiReal d)) (n : ℝ) C) ∧
      ∀ α C : ℝ, _root_.Zygmund.DyadicFamilies.Continuous.EndpointBound volume _root_.Zygmund.DyadicFamilies.Continuous.openRectangle
        (zygmundRectangles d (VolumeOne.volumeOnePhiReal d)) α C → (n : ℝ) ≤ α) := by
  have h1 := weightedStrong_separatelyMonotoneContinuous d hn hd s hs A
  have h3 := weightedContinuousEndpoint_all d (by omega) hd s hs A
  have hunit : rectangularCharacteristic 2 (fun _ : Point d => (1 : ℝ)) ≤ ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_one]
    exact rectangularCharacteristic_one_le 2
  refine ⟨h1, ?_, h3, continuousZygmundEndpointLower_all d hn hd, ?_⟩
  · obtain ⟨c, hc, hlow⟩ := continuousZygmundStrongLower_allP d (by omega) hd
    obtain ⟨C, hC, hup⟩ := weightedStrong_separatelyMonotoneContinuous d hn hd 2 one_lt_two 1
    refine ⟨c, C, hc, hC, fun phi hphi p hp => ⟨hlow phi p hp, ?_⟩⟩
    have h := hup phi hphi (fun _ => 1) isWeight_one hunit p hp
    rwa [weightedMeasure_one] at h
  · obtain ⟨C, -, hup⟩ := weightedContinuousEndpoint_all d (by omega) hd 2 one_lt_two 1
    refine ⟨⟨C, ?_⟩, VolumeOne.endpointPower_ge_of_volumeOneContinuous (by omega) d hd⟩
    have h := hup (VolumeOne.volumeOnePhiReal d) (fun _ => 1) isWeight_one hunit
    rwa [weightedMeasure_one] at h

/-! ## Signed dyadic families, separately monotone graphs and their endpoint and strong powers -/

/-- Weighted strong `L^p(μ)` bound (`1 < p < ∞`) with power `m - 1` on half-open rectangles
`rectangleIco` for every family `E ⊆ 𝒟` satisfying `WeaklyIncomparableWithSigns E P` (mixed
or ordinary). -/
public theorem weightedStrongBound_of_weaklyIncomparableWithSigns {m : ℕ} (d : Fin m → ℕ)
    (hm : 2 ≤ m) (hd : ∀ i, 0 < d i) (s : ℝ) (hs : 1 < s) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ w : Point d → ℝ, IsWeight w →
        rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)) (P : Finset (Fin m)),
          E ⊆ gridRectangles D → WeaklyIncomparableWithSigns E P →
          ∀ p : ℝ, 1 < p →
            _root_.Zygmund.DyadicFamilies.FixedFamily.StrongBound (weightedMeasure w) rectangleIco E p
              (C * (p / (p - 1)) ^ ((m : ℝ) - 1)) := by
  obtain ⟨_, C₁, _, hC₁pos, hC₁⟩ := Sparse.signedMaximalOverlap d hm hd s hs A
  obtain ⟨C₂, hC₂⟩ := _root_.Zygmund.DyadicFamilies.Maximal.weightedMaximal m d hm hd s hs A
  set C : ℝ := max C₁ (max C₂ 1)
  have hCpos : 0 < C := lt_of_lt_of_le hC₁pos (le_max_left _ _)
  refine ⟨C, hCpos, fun w hw hchar D E P hE hP p hp f hf => ?_⟩
  have hcount : E.Countable := (_root_.Zygmund.DyadicFamilies.FixedFamily.gridRectangles_countable D).mono hE
  have hae : Endpoint.Specification.setAverageMaximal (weightedMeasure w) rectangleIco E f
      =ᵐ[weightedMeasure w]
      Endpoint.Specification.setAverageMaximal (weightedMeasure w) rectangle E f := by
    have hμac : weightedMeasure w ≪ volume := MeasureTheory.withDensity_absolutelyContinuous volume _
    have hB : ∀ R : Rectangle d,
        weightedMeasure w
          ((rectangleIco R \ _root_.Zygmund.DyadicFamilies.Continuous.openRectangle R) ∪
            (rectangle R \ _root_.Zygmund.DyadicFamilies.Continuous.openRectangle R)) = 0 ∧
        _root_.Zygmund.DyadicFamilies.Continuous.openRectangle R ⊆ rectangleIco R ∧
        _root_.Zygmund.DyadicFamilies.Continuous.openRectangle R ⊆ rectangle R := by
      intro R
      have hU_pi : _root_.Zygmund.DyadicFamilies.Continuous.openRectangle R = Set.univ.pi fun k : Fin (∑ i, d i) =>
          Set.Ioo ((R (finSigmaFinEquiv.symm k).1).lower (finSigmaFinEquiv.symm k).2)
            ((R (finSigmaFinEquiv.symm k).1).upper (finSigmaFinEquiv.symm k).2) :=
        _root_.Zygmund.DyadicFamilies.Signed.openRectangle_eq_univ_pi R
      have hIco_pi : rectangleIco R = Set.univ.pi fun k : Fin (∑ i, d i) =>
          Set.Ico ((R (finSigmaFinEquiv.symm k).1).lower (finSigmaFinEquiv.symm k).2)
            ((R (finSigmaFinEquiv.symm k).1).upper (finSigmaFinEquiv.symm k).2) :=
        _root_.Zygmund.DyadicFamilies.Signed.rectangleIco_eq_univ_pi R
      have hIoc_pi : rectangle R = Set.univ.pi fun k : Fin (∑ i, d i) =>
          Set.Ioc ((R (finSigmaFinEquiv.symm k).1).lower (finSigmaFinEquiv.symm k).2)
            ((R (finSigmaFinEquiv.symm k).1).upper (finSigmaFinEquiv.symm k).2) := by
        ext x
        simp only [rectangle, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Ioc]
        exact ⟨fun h k => by
            simpa only [Sigma.eta, Equiv.apply_symm_apply] using
              h (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2,
          fun h i j => by
            let P : ((a : Fin m) × Fin (d a)) → Prop := fun p =>
              (R p.1).lower p.2 < x (finSigmaFinEquiv p) ∧
                x (finSigmaFinEquiv p) ≤ (R p.1).upper p.2
            have hk : P (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, j⟩)) := by
              dsimp only [P]
              rw [Equiv.apply_symm_apply]
              exact h (finSigmaFinEquiv ⟨i, j⟩)
            exact (congrArg P (Equiv.symm_apply_apply finSigmaFinEquiv ⟨i, j⟩)).mp hk⟩
      have hUm : MeasurableSet (_root_.Zygmund.DyadicFamilies.Continuous.openRectangle R) := by
        rw [hU_pi]
        exact MeasurableSet.univ_pi fun _ => measurableSet_Ioo
      have hUvol : volume (_root_.Zygmund.DyadicFamilies.Continuous.openRectangle R) =
          ∏ k : Fin (∑ i, d i), ENNReal.ofReal
            ((R (finSigmaFinEquiv.symm k).1).upper (finSigmaFinEquiv.symm k).2 -
              (R (finSigmaFinEquiv.symm k).1).lower (finSigmaFinEquiv.symm k).2) := by
        rw [hU_pi, Real.volume_pi_Ioo]
      have hUtop : volume (_root_.Zygmund.DyadicFamilies.Continuous.openRectangle R) ≠ ⊤ := by
        rw [hUvol]
        exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
      have hIco_sub : _root_.Zygmund.DyadicFamilies.Continuous.openRectangle R ⊆ rectangleIco R := by
        rw [hU_pi, hIco_pi]
        exact Set.pi_mono fun _ _ => Set.Ioo_subset_Ico_self
      have hIoc_sub : _root_.Zygmund.DyadicFamilies.Continuous.openRectangle R ⊆ rectangle R := by
        rw [hU_pi, hIoc_pi]
        exact Set.pi_mono fun _ _ => Set.Ioo_subset_Ioc_self
      have h1 : volume (rectangleIco R \ _root_.Zygmund.DyadicFamilies.Continuous.openRectangle R) = 0 := by
        rw [measure_sdiff hIco_sub hUm.nullMeasurableSet hUtop, hIco_pi, Real.volume_pi_Ico,
          hUvol, tsub_self]
      have h2 : volume (rectangle R \ _root_.Zygmund.DyadicFamilies.Continuous.openRectangle R) = 0 := by
        rw [measure_sdiff hIoc_sub hUm.nullMeasurableSet hUtop, hIoc_pi, Real.volume_pi_Ioc,
          hUvol, tsub_self]
      exact ⟨measure_union_null (hμac h1) (hμac h2), hIco_sub, hIoc_sub⟩
    have hrec_ae : ∀ R : Rectangle d, rectangleIco R =ᵐ[weightedMeasure w] rectangle R := fun R =>
      MeasureTheory.ae_eq_set.2
        ⟨measure_mono_null (fun x hx => Or.inl ⟨hx.1, fun hU => hx.2 ((hB R).2.2 hU)⟩) (hB R).1,
         measure_mono_null (fun x hx => Or.inr ⟨hx.1, fun hU => hx.2 ((hB R).2.1 hU)⟩) (hB R).1⟩
    have hN : weightedMeasure w
        (⋃ R ∈ E,
          (rectangleIco R \ _root_.Zygmund.DyadicFamilies.Continuous.openRectangle R) ∪
            (rectangle R \ _root_.Zygmund.DyadicFamilies.Continuous.openRectangle R)) = 0 :=
      (measure_biUnion_null_iff hcount).2 fun R _ => (hB R).1
    show ∀ᵐ x ∂weightedMeasure w, _ = _
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) hN
    by_contra hxN
    apply hx
    unfold Endpoint.Specification.setAverageMaximal
    refine iSup_congr fun R => iSup_congr fun hR => ?_
    have hxB : x ∉ (rectangleIco R \ _root_.Zygmund.DyadicFamilies.Continuous.openRectangle R) ∪
        (rectangle R \ _root_.Zygmund.DyadicFamilies.Continuous.openRectangle R) :=
      fun h => hxN (Set.mem_biUnion hR h)
    have hiff : x ∈ rectangleIco R ↔ x ∈ rectangle R := by
      constructor
      · intro h1
        have hU : x ∈ _root_.Zygmund.DyadicFamilies.Continuous.openRectangle R := by
          by_contra hnu; exact hxB (Or.inl ⟨h1, hnu⟩)
        exact (hB R).2.2 hU
      · intro h2
        have hU : x ∈ _root_.Zygmund.DyadicFamilies.Continuous.openRectangle R := by
          by_contra hnu; exact hxB (Or.inr ⟨h2, hnu⟩)
        exact (hB R).2.1 hU
    have hvol : weightedMeasure w (rectangleIco R) = weightedMeasure w (rectangle R) :=
      measure_congr (hrec_ae R)
    have hint : ∫⁻ y in rectangleIco R, ENNReal.ofReal |f y| ∂weightedMeasure w =
        ∫⁻ y in rectangle R, ENNReal.ofReal |f y| ∂weightedMeasure w :=
      setLIntegral_congr (hrec_ae R)
    by_cases hx1 : x ∈ rectangleIco R
    · have hx2 : x ∈ rectangle R := hiff.1 hx1
      simp [hx1, hx2, hvol, hint]
    · have hx2 : x ∉ rectangle R := fun h => hx1 (hiff.2 h)
      simp [hx1, hx2]
  rw [eLpNorm_congr_ae hae]
  have hcases := (weaklyIncomparableWithSigns_iff E P).1 hP
  by_cases hmix : P.Nonempty ∧ Pᶜ.Nonempty
  · simp only [hmix] at hcases
    have h := (hC₁ w hw hchar D E P hE hcases).1 p hp f hf
    refine h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _)
  · simp only [hmix, ↓reduceIte] at hcases
    have h := hC₂ w hw hchar D E hE hcases p hp f hf
    refine h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
      (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _)

/-- **Dyadic maximal estimates for signed weakly incomparable families.** For `m ≥ 3` and arbitrary positive block
dimensions `d`:

1. For every `E ⊆ 𝒟` weakly incomparable with signs `(P, Pᶜ)` (mixed or ordinary) and every
   `1 < p < ∞`, `‖M_E f‖_p ≤ C₁ (p')^{m-1} ‖f‖_p`.
2. If the signs `(P, Pᶜ)` are mixed (`P.Nonempty ∧ Pᶜ.Nonempty`), `M_E` satisfies the weak
   `L (log L)^{m-2}` endpoint estimate with constant `C₂`.
3. Under ordinary weak incomparability (`WeaklyIncomparable E`), the weak `L (log L)^{m-1}`
   endpoint holds with constant `C₃`, and endpoint power `m - 1` is already necessary for the
   incomparable dyadic volume-one family `VolumeOne.volumeOneDyadic d`. -/
public theorem dyadicSignedFamilyMaximalEstimates {m : ℕ} (d : Fin m → ℕ)
    (hm : 3 ≤ m) (hd : ∀ i, 0 < d i) :
    ∃ C₁ C₂ C₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
      (∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)) (P : Finset (Fin m)),
        E ⊆ gridRectangles D → WeaklyIncomparableWithSigns E P →
        ∀ p : ℝ, 1 < p →
          _root_.Zygmund.DyadicFamilies.FixedFamily.StrongBound volume rectangleIco E p
            (C₁ * (p / (p - 1)) ^ ((m : ℝ) - 1))) ∧
      (∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)) (P : Finset (Fin m)),
        E ⊆ gridRectangles D → P.Nonempty → Pᶜ.Nonempty → WeaklyIncomparableWithSigns E P →
        _root_.Zygmund.DyadicFamilies.FixedFamily.EndpointEstimate volume rectangleIco E ((m : ℝ) - 2) C₂) ∧
      ((∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)),
          E ⊆ gridRectangles D → WeaklyIncomparable E →
          _root_.Zygmund.DyadicFamilies.FixedFamily.EndpointEstimate volume rectangleIco E ((m : ℝ) - 1) C₃) ∧
        Incomparable (VolumeOne.volumeOneDyadic d) ∧
        WeaklyIncomparable (VolumeOne.volumeOneDyadic d) ∧
        WeaklyIncomparableWithSigns (VolumeOne.volumeOneDyadic d) ∅ ∧
        ∀ α C : ℝ, _root_.Zygmund.DyadicFamilies.FixedFamily.EndpointEstimate volume rectangleIco
          (VolumeOne.volumeOneDyadic d) α C → (m : ℝ) - 1 ≤ α) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hunit : rectangularCharacteristic 2 (fun _ : Point d => (1 : ℝ)) ≤ ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_one]
    exact rectangularCharacteristic_one_le 2
  obtain ⟨C₁, hC₁pos, hC₁⟩ := weightedStrongBound_of_weaklyIncomparableWithSigns d (by omega) hd 2 one_lt_two 1
  obtain ⟨C₂₀, hC₂₀⟩ := Upper.signedDyadic_rectangleIco d (by omega) hd 2 one_lt_two 1
  set C₂ : ℝ := max C₂₀ 1
  have hC₂pos : 0 < C₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨C₃, hC₃pos, hC₃⟩ := weightedFullGridEndpoint d (by omega) hd 2 one_lt_two 1
  have hinc : Incomparable (VolumeOne.volumeOneDyadic d) := VolumeOne.incomparable_volumeOneDyadic d hd
  have hwi : WeaklyIncomparable (VolumeOne.volumeOneDyadic d) :=
    _root_.Zygmund.DyadicFamilies.incomparableWeaklyIncomparable (n + 1) d _ (Nat.succ_pos n) hinc
  have hws : WeaklyIncomparableWithSigns (VolumeOne.volumeOneDyadic d) ∅ := by
    rw [weaklyIncomparableWithSigns_iff]
    simp [hwi]
  have hn1 : (((n + 1 : ℕ) : ℝ) - 1) = (n : ℝ) := by push_cast; ring
  refine ⟨C₁, C₂, C₃, hC₁pos, hC₂pos, hC₃pos, ?_, ?_, ?_, hinc, hwi, hws, ?_⟩
  · intro D E P hE hP p hp
    have h := hC₁ (fun _ => 1) isWeight_one hunit D E P hE hP p hp
    rwa [weightedMeasure_one] at h
  · intro D E P hE hPn hPcn hP f hf lam hlam
    have hsigned : _root_.Zygmund.DyadicFamilies.SignedWeaklyIncomparable E P := by
      have h := (weaklyIncomparableWithSigns_iff E P).1 hP
      simpa only [hPn, hPcn, and_self, ↓reduceIte] using h
    have h := hC₂₀ (fun _ => 1) isWeight_one hunit D E P hE hsigned
    rw [weightedMeasure_one] at h
    exact (h f hf lam hlam).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl)
  · intro D E hE _ f hf lam hlam
    have h := hC₃ (fun _ => 1) isWeight_one hunit D
    rw [weightedMeasure_one, ← hn1] at h
    refine (measure_mono fun x hx => ?_).trans (h f hf lam hlam)
    exact lt_of_lt_of_le hx
      (Zygmund.Endpoint.setAverageMaximal_mono_family volume rectangleIco hE f x)
  · intro α C hE
    rw [hn1]
    exact VolumeOne.endpointPower_ge_of_volumeOneDyadic (by omega) d hd α C hE

/-- Arbitrary-block-dimension incomparable endpoint lower bound
(`Zygmund.DyadicFamilies.IncomparableEndpointLowerBlocks`), discharging the arbitrary-block witness
via `VolumeOne.endpointPower_ge_of_volumeOneDyadic`. -/
public theorem incomparableEndpointLowerBlocks :
    _root_.Zygmund.DyadicFamilies.IncomparableEndpointLowerBlocks := by
  intro m d hm hd α _ hα ⟨K, hK⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hE : VolumeOne.volumeOneDyadic d ⊆
      _root_.Zygmund.DyadicFamilies.halfOpenGridRectangles fun i => _root_.Zygmund.DyadicFamilies.EstimateImplications.standardHalfOpenGrid (d i) :=
    fun R hR => hR.1
  have hest := hK (fun i => _root_.Zygmund.DyadicFamilies.EstimateImplications.standardHalfOpenGrid (d i)) _ hE
    (VolumeOne.incomparable_volumeOneDyadic d hd)
  have hn := VolumeOne.endpointPower_ge_of_volumeOneDyadic (by omega) d hd α K hest
  push_cast at hα
  linarith

/-- **Endpoint-versus-strong sharpness distinction** in arbitrary positive block dimensions
(`m ≥ 3`):

* For mixed-sign weakly incomparable families (`signedClass d`), the sharp uniform endpoint power
  is `m - 2` while the sharp uniform strong power is `m - 1` (separated by `1`).
* For ordinary weakly incomparable and incomparable families (`weaklyIncomparableClass d`,
  `incomparableClass d`), the sharp uniform endpoint power is `m - 1` and the sharp uniform
  strong power is also `m - 1`. The endpoint-to-strong implication alone gives power `m`. -/
public theorem dyadicSignedSharpnessDistinction {m : ℕ} (d : Fin m → ℕ)
    (hm : 3 ≤ m) (hd : ∀ i, 0 < d i) :
    (_root_.Zygmund.DyadicFamilies.UniformEndpoint (_root_.Zygmund.DyadicFamilies.signedClass d) ((m : ℝ) - 2) ∧
      (∀ α : ℝ, 0 ≤ α → α < (m : ℝ) - 2 →
        ¬ _root_.Zygmund.DyadicFamilies.UniformEndpoint (_root_.Zygmund.DyadicFamilies.signedClass d) α) ∧
      _root_.Zygmund.DyadicFamilies.UniformStrong (_root_.Zygmund.DyadicFamilies.signedClass d) ((m : ℝ) - 1) ∧
      (∀ β : ℝ, β < (m : ℝ) - 1 →
        ¬ _root_.Zygmund.DyadicFamilies.UniformStrong (_root_.Zygmund.DyadicFamilies.signedClass d) β)) ∧
    (_root_.Zygmund.DyadicFamilies.UniformEndpoint (_root_.Zygmund.DyadicFamilies.incomparableClass d) ((m : ℝ) - 1) ∧
      _root_.Zygmund.DyadicFamilies.UniformEndpoint (_root_.Zygmund.DyadicFamilies.weaklyIncomparableClass d) ((m : ℝ) - 1) ∧
      (∀ α : ℝ, 0 ≤ α → α < (m : ℝ) - 1 →
        ¬ _root_.Zygmund.DyadicFamilies.UniformEndpoint (_root_.Zygmund.DyadicFamilies.incomparableClass d) α) ∧
      (∀ α : ℝ, 0 ≤ α → α < (m : ℝ) - 1 →
        ¬ _root_.Zygmund.DyadicFamilies.UniformEndpoint (_root_.Zygmund.DyadicFamilies.weaklyIncomparableClass d) α) ∧
      _root_.Zygmund.DyadicFamilies.UniformStrong (_root_.Zygmund.DyadicFamilies.incomparableClass d) ((m : ℝ) - 1) ∧
      _root_.Zygmund.DyadicFamilies.UniformStrong (_root_.Zygmund.DyadicFamilies.weaklyIncomparableClass d) ((m : ℝ) - 1) ∧
      (∀ β : ℝ, β < (m : ℝ) - 1 →
        ¬ _root_.Zygmund.DyadicFamilies.UniformStrong (_root_.Zygmund.DyadicFamilies.incomparableClass d) β) ∧
      (∀ β : ℝ, β < (m : ℝ) - 1 →
        ¬ _root_.Zygmund.DyadicFamilies.UniformStrong (_root_.Zygmund.DyadicFamilies.weaklyIncomparableClass d) β)) := by
  obtain ⟨C₁, C₂, _, _, _, _, hC₁, hC₂, _⟩ := dyadicSignedFamilyMaximalEstimates d hm hd
  obtain ⟨hs_end, hs_str, -⟩ := _root_.Zygmund.DyadicFamilies.EstimateImplications.signedSharpness m d (by omega) hd
  obtain ⟨hinc_end, hinc_str, -⟩ := _root_.Zygmund.DyadicFamilies.EstimateImplications.incomparableRow (by omega) hd
  obtain ⟨hwi_end, hwi_str, -⟩ := _root_.Zygmund.DyadicFamilies.EstimateImplications.weaklyIncomparableRow (by omega) hd
  obtain ⟨hinc_low_str, -, hwi_low_str, -⟩ := _root_.Zygmund.DyadicFamilies.EstimateImplications.incomparableSharpness m d hm hd
  have hinc_low_end := incomparableEndpointLowerBlocks m d (by omega) hd
  refine ⟨⟨?_, hs_end, ?_, hs_str⟩,
    ⟨hinc_end, hwi_end, hinc_low_end, ?_, hinc_str, hwi_str, hinc_low_str, hwi_low_str⟩⟩
  · refine ⟨C₂, fun G E hE ⟨P, hP⟩ => ?_⟩
    have hws : WeaklyIncomparableWithSigns E P := by
      rw [weaklyIncomparableWithSigns_iff]
      simpa only [hP.1, hP.2.1, and_self, ↓reduceIte] using hP
    exact hC₂ (fun i => (G i).toCubeGrid) E P hE hP.1 hP.2.1 hws
  · refine ⟨C₁, fun G E hE ⟨P, hP⟩ p hp _ => ?_⟩
    have hws : WeaklyIncomparableWithSigns E P := by
      rw [weaklyIncomparableWithSigns_iff]
      simpa only [hP.1, hP.2.1, and_self, ↓reduceIte] using hP
    exact hC₁ (fun i => (G i).toCubeGrid) E P hE hws p hp
  · intro α hα0 hα ⟨K, hK⟩
    exact hinc_low_end α hα0 hα ⟨K, fun G E hE hinc =>
      hK G E hE (_root_.Zygmund.DyadicFamilies.incomparableWeaklyIncomparable m d E (by omega) hinc)⟩

/-- **Continuous maximal estimates for separately monotone graphs.** For `m = n + 1 ≥ 3` and arbitrary positive
block dimensions `d`, there exist `φ`-uniform constants `c, C₁, C₂, C₃ > 0` such that:

1. For every separately monotone `φ` (`Upper.SeparatelyMonotoneReal phi`) and every `1 < p < ∞`,
   `‖M_{𝓡_φ} f‖_p ≤ C₁ (p')^{m-1} ‖f‖_p`, and this power is sharp as `p ↓ 1`
   (`‖M_{𝓡_φ}‖_{p→p} ≥ c (p')^{m-1}`).
2. If `φ` is nondecreasing in at least one variable (`Zygmund.DyadicFamilies.Continuous.SeparatelyMonotone phi`),
   `𝓡_φ` satisfies the sharp weak `L (log L)^{m-2}` endpoint estimate with constant `C₂`.
3. If `φ` is nonincreasing in every variable, `𝓡_φ` satisfies the weak `L (log L)^{m-1}`
   endpoint estimate with constant `C₃`, and endpoint power `m - 1` is sharp in general, being
   required by the all-nonincreasing volume-one family `VolumeOne.volumeOnePhiReal d`. -/
public theorem continuousSeparateMonotonicityEstimates {n : ℕ} (d : Fin (n + 1) → ℕ)
    (hn : 2 ≤ n) (hd : ∀ i, 0 < d i) :
    ∃ c C₁ C₂ C₃ : ℝ, 0 < c ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
      (∀ (phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)), Upper.SeparatelyMonotoneReal phi →
        ∀ p : ℝ, 1 < p →
          _root_.Zygmund.DyadicFamilies.FixedFamily.StrongBound volume _root_.Zygmund.DyadicFamilies.Continuous.openRectangle
            (zygmundRectangles d phi) p (C₁ * (p / (p - 1)) ^ n) ∧
          _root_.Zygmund.DyadicFamilies.Continuous.NormLowerBound volume _root_.Zygmund.DyadicFamilies.Continuous.openRectangle
            (zygmundRectangles d phi) p (c * (p / (p - 1)) ^ n)) ∧
      (∀ phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ),
        _root_.Zygmund.DyadicFamilies.Continuous.SeparatelyMonotone phi →
        _root_.Zygmund.DyadicFamilies.Continuous.EndpointBound volume _root_.Zygmund.DyadicFamilies.Continuous.openRectangle
          (zygmundRectangles d phi) ((n : ℝ) - 1) C₂ ∧
        ∀ α C : ℝ, _root_.Zygmund.DyadicFamilies.Continuous.EndpointBound volume _root_.Zygmund.DyadicFamilies.Continuous.openRectangle
          (zygmundRectangles d phi) α C → (n : ℝ) - 1 ≤ α) ∧
      ((∀ phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ),
          (∀ i : Fin n, _root_.Zygmund.DyadicFamilies.Continuous.AntitoneIn phi i) →
          _root_.Zygmund.DyadicFamilies.Continuous.EndpointBound volume _root_.Zygmund.DyadicFamilies.Continuous.openRectangle
            (zygmundRectangles d phi) (n : ℝ) C₃) ∧
        (∀ i : Fin n, _root_.Zygmund.DyadicFamilies.Continuous.AntitoneIn (VolumeOne.volumeOnePhiReal d) i) ∧
        ∀ α C : ℝ, _root_.Zygmund.DyadicFamilies.Continuous.EndpointBound volume _root_.Zygmund.DyadicFamilies.Continuous.openRectangle
          (zygmundRectangles d (VolumeOne.volumeOnePhiReal d)) α C → (n : ℝ) ≤ α) := by
  have hunit : rectangularCharacteristic 2 (fun _ : Point d => (1 : ℝ)) ≤ ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_one]
    exact rectangularCharacteristic_one_le 2
  obtain ⟨_, ⟨c, C₁, hc, hC₁, hstr⟩, _, hlow_end, ⟨_, hvol_low⟩⟩ :=
    continuousZygmundStrong_prop d hn hd 2 one_lt_two 1
  obtain ⟨C₂₀, hC₂₀⟩ := Upper.continuousZygmund hn d hd 2 1 one_lt_two
  set C₂ : ℝ := max C₂₀ 1
  have hC₂pos : 0 < C₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨C₃, hC₃pos, hC₃⟩ := weightedContinuousEndpoint_all d (by omega) hd 2 one_lt_two 1
  refine ⟨c, C₁, C₂, C₃, hc, hC₁, hC₂pos, hC₃pos,
    fun phi hphi p hp => ⟨(hstr phi hphi p hp).2, (hstr phi hphi p hp).1⟩,
    fun phi hphi => ⟨?_, hlow_end phi⟩,
    ⟨fun phi _ => ?_, VolumeOne.antitoneIn_volumeOnePhiReal d hd, hvol_low⟩⟩
  · obtain ⟨hsep, hinc⟩ := (Upper.continuousSeparatelyMonotone_iff phi).2 hphi
    have h := hC₂₀ phi hsep hinc (fun _ => 1) isWeight_one hunit
    rw [weightedMeasure_one] at h
    exact _root_.Zygmund.DyadicFamilies.Continuous.endpointBound_of_le_const h (le_max_left _ _)
  · have h := hC₃ phi (fun _ => 1) isWeight_one hunit
    rwa [weightedMeasure_one] at h

end Zygmund.DyadicFamilies.HalfOpen.Signed.Exponents
