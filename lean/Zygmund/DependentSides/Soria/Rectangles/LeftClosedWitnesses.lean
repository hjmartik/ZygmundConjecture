module

public import Zygmund.DependentSides.Soria.Rectangles.RetainedIntervals
public import Zygmund.DependentSides.Soria.Rectangles.FixedWitnesses
public import Zygmund.FixedFamily.Implications.LowerWitnesses

/-!
# Left-closed witnesses of the local overlap lower bound for the Soria example

The dyadic rectangles are the half-open products `I = ∏ᵢ [lower, upper)`
(`rectangleIco`). The witnesses are the set
`E_N = ∏ᵢ E^{N²}_i ⊆ [0,1)⁴` of retained points and the family
`𝒢_N = ⋃_z 𝒢_z`, where `𝒢_z` consists of the rectangles of Soria's standard family in
`[0,1)⁴` with side lengths `2^{-nᵢ(z)}` meeting `E_N`.

**Translated generation table.** Here the side lengths are `2^{-gen b N z i}` with
`gen b N z i = nᵢ(z) + cᵢ b`, `c = (1, 1, 2, 3)`, where `nᵢ(z)` are the generation indices and the construction uses `A = L²N + 1`. The offsets preserve the relations
`n₃ = n₁ + n₂`, `n₄ = n₂ + n₃`, the group positions and the separation, so the shifted indices give the same scale relations and separation.

As corner data these rectangles are exactly the kept rectangles `keptFamily b N`, whose
measured quantities were computed in `Zygmund.DependentSides.Soria.DigitConstruction.LocalSharpness` using the
`(lower, upper]` convention of `rectangle`, binary digits and the marked set. The two
conventions differ by null sets: `E_N` agrees with `markedSet b N` up to a null set. Set
inclusions, however, are proved directly in the half-open convention.

The conclusions are `SoriaLeftClosedWitnesses`,
`SoriaLeftClosedTransfer` and `SoriaHalfOpenMeasures`. Their proofs use the null-boundary
identifications of the measured quantities, the facts about dyadic rationals, and a description
of the retained sets by binary digits: away from the dyadic rationals, step `k` keeps a point
exactly when its `b` digits in the block of the group `k` vanish, so `E^{N²}` is the set of
marked digits of `(0, 1]` off a null set.

-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.Soria

open Zygmund.RectangleGeometry LabelCounting Zygmund.DyadicFamilies.FixedFamily

noncomputable section

/-- The set `E_N = ∏ᵢ E^{N²}_i` of points retained in all four coordinates. -/
def retainedProduct (b N : ℕ) : Set (Point scalarDims) :=
  scalarProd fun i => retainedSet b N i (N ^ 2)

/-- **Left-closed witnesses**. For `b ≥ 1` and `N ≥ 2`:

* `E_N` is a Borel subset of `[0,1)⁴`;
* the half-open shadow `⋃_{I ∈ 𝒢_N} I` of the kept family lies in `[0,1)⁴`;
* a rectangle belongs to `𝒢_N` exactly when,
  for some scale tuple `z`, its factors are standard dyadic intervals with side lengths
  `2^{-gen b N z i}` (the translated table `nᵢ(z) + cᵢ b`, `c = (1, 1, 2, 3)`), its
  half-open rectangle lies in `[0,1)⁴` and meets `E_N`;
* `E_N` agrees with the marked set up to a Lebesgue-null set. -/
def SoriaLeftClosedWitnesses : Prop :=
  ∀ b N : ℕ, 1 ≤ b → 2 ≤ N →
    MeasurableSet (retainedProduct b N) ∧
    retainedProduct b N ⊆ unitCubeIco ∧
    setShadow rectangleIco (keptFamily b N : Set (Rectangle scalarDims)) ⊆ unitCubeIco ∧
    (∀ I : Rectangle scalarDims, I ∈ keptFamily b N ↔
      ∃ z : ScaleIndex N,
        (∀ i, I i ∈ shiftedCubes (fun _ => 0) (-(gen b N z i : ℤ))) ∧
        rectangleIco I ⊆ unitCubeIco ∧
        (rectangleIco I ∩ retainedProduct b N).Nonempty) ∧
    retainedProduct b N =ᵐ[volume] markedSet b N

/-- **Transfer of the local lower bound to the retained set**. For
`0 < ρ < 1`, `b = ⌈log₂(4/ρ)⌉`, `K_N = 4bN²` and `N ≥ 2`, replacing the marked set by the
half-open retained set `E_N` keeps `|E_N| > 0`, the values `|E_N ∩ I| = |markedSet ∩ I|`, the
density family `(𝒢_N)_{K_N}(E_N)` and the local lower bound
`∑_{I ∈ (𝒢_N)_{K_N}(E_N)} |E_N ∩ I| ≥ (4b)^{-3/2} K_N^{3/2} |E_N|`.

The rectangles `I` here keep the `(lower, upper]` convention of `rectangle`, as do
`densityFamily` and the condition `SmallOverlap` of the main statement. For Lebesgue measure the
half-open rectangle `rectangleIco I` differs from `rectangle I` by a null set
(`Endpoint.rectangleIco_ae_eq_rectangle`), so the measured values agree in both conventions. The marked-set calculation also gives `(𝒢_N)_{K_N}(E_N) = 𝒢_N`, the density `2^{-K_N}` of each rectangle, `h_{𝒢_N} = N³` on `E_N`
or `∑ = N³ |E_N|`. Those are proved for the marked set in `Zygmund.DependentSides.Soria.DigitConstruction.LocalSharpness`.

-/
def SoriaLeftClosedTransfer : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∀ N : ℕ, 2 ≤ N →
    0 < volume (retainedProduct (soriaMarkCount ρ) N) ∧
    (∀ I : Rectangle scalarDims,
      volume (retainedProduct (soriaMarkCount ρ) N ∩ rectangle I) =
        volume (markedSet (soriaMarkCount ρ) N ∩ rectangle I)) ∧
    densityFamily volume (retainedProduct (soriaMarkCount ρ) N) (soriaThreshold ρ N)
        (keptFamily (soriaMarkCount ρ) N) =
      densityFamily volume (markedSet (soriaMarkCount ρ) N) (soriaThreshold ρ N)
        (keptFamily (soriaMarkCount ρ) N) ∧
    ENNReal.ofReal (((4 * (soriaMarkCount ρ : ℝ)) ^ (3 / 2 : ℝ))⁻¹ *
        soriaThreshold ρ N ^ (3 / 2 : ℝ)) * volume (retainedProduct (soriaMarkCount ρ) N) ≤
      ∑ I ∈ densityFamily volume (retainedProduct (soriaMarkCount ρ) N) (soriaThreshold ρ N)
          (keptFamily (soriaMarkCount ρ) N),
        volume (retainedProduct (soriaMarkCount ρ) N ∩ rectangle I)

/-- **The half-open measured quantities** (for half-open
rectangles). For every finite family `𝒢` of rectangles of `ℝ⁴` (in particular the kept family
`𝒢_N`), every set `S` (in particular `E_N`) and all reals `ρ, K, c, ξ`:

* the half-open mutual-overlap condition `|I ∩ sh(𝒢 ∖ {I})| ≤ ρ |I|` (`I ∈ 𝒢`) is
  `SmallOverlap ρ 𝒢`;
* the half-open density family `{I ∈ 𝒢 : |S ∩ I| ≥ 2^{-K} |I|}` is `densityFamily volume S K 𝒢`,
  and `|S ∩ I|` is the same for both conventions, so the local sums agree;
* the half-open shadow has measure `|sh 𝒢|`;
* `∫_{sh 𝒢} exp(c h_𝒢^ξ)` is the same for the half-open shadow and overlap. -/
def SoriaHalfOpenMeasures : Prop :=
  ∀ (G : Finset (Rectangle scalarDims)) (S : Set (Point scalarDims)) (ρ K c ξ : ℝ),
    ((∀ I ∈ G, volume (rectangleIco I ∩
        setShadow rectangleIco ((G : Set (Rectangle scalarDims)) \ {I})) ≤
          ENNReal.ofReal ρ * volume (rectangleIco I)) ↔
      SmallOverlap ρ (G : Set (Rectangle scalarDims))) ∧
    G.filter (fun I => ENNReal.ofReal ((2 : ℝ) ^ (-K)) * volume (rectangleIco I) ≤
        volume (S ∩ rectangleIco I)) = densityFamily volume S K G ∧
    (∀ I : Rectangle scalarDims, volume (S ∩ rectangleIco I) = volume (S ∩ rectangle I)) ∧
    volume (setShadow rectangleIco (G : Set (Rectangle scalarDims))) =
      volume (shadow (G : Set (Rectangle scalarDims))) ∧
    ∫⁻ x in setShadow rectangleIco (G : Set (Rectangle scalarDims)),
        exp (ENNReal.ofReal c * setOverlap rectangleIco (G : Set (Rectangle scalarDims)) x ^ ξ) =
      ∫⁻ x in shadow (G : Set (Rectangle scalarDims)),
        exp (ENNReal.ofReal c * overlap (G : Set (Rectangle scalarDims)) x ^ ξ)

/-! ## The half-open rectangles

The rectangles are the half-open products `rectangleIco I`; the measured
quantities elsewhere use the `(lower, upper]` sets `rectangle I`. The two differ by a
Lebesgue-null set (`Endpoint.rectangleIco_ae_eq_rectangle`), so for a countable family the
half-open shadow and overlap agree almost everywhere with `shadow` and `overlap`
(`Zygmund.DyadicFamilies.EstimateImplications.ae_mem_rectangleIco_iff`, `Zygmund.DyadicFamilies.EstimateImplications.setShadow_rectangleIco_ae_eq`). The lemmas below prove
exactly these boundary-convention equalities: of `|S ∩ I|`, `|I|`, `|I ∩ sh(𝒢 ∖ {I})|`,
`|sh 𝒢|`, the overlap (almost everywhere) and the exponential integral over the shadow. -/

/-- `|S ∩ I|` is the same for the half-open and the `(lower, upper]` rectangle. -/
theorem volume_inter_rectangleIco (S : Set (Point scalarDims)) (I : Rectangle scalarDims) :
    volume (S ∩ rectangleIco I) = volume (S ∩ rectangle I) := by
  refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [Filter.eventuallyEqSet_iff.1
    (Endpoint.rectangleIco_ae_eq_rectangle Measure.AbsolutelyContinuous.rfl I)] with x hx
  exact and_congr Iff.rfl hx

/-- `|I|` is the same for the half-open and the `(lower, upper]` rectangle. -/
theorem volume_rectangleIco_eq (I : Rectangle scalarDims) :
    volume (rectangleIco I) = volume (rectangle I) :=
  measure_congr (Endpoint.rectangleIco_ae_eq_rectangle Measure.AbsolutelyContinuous.rfl I)

/-- For a countable family the half-open overlap `∑_{I} 1_{rectangleIco I}` is almost
everywhere the overlap `h_𝒢`. -/
theorem setOverlap_rectangleIco_ae_eq_overlap {G : Set (Rectangle scalarDims)}
    (hG : G.Countable) :
    (fun x => setOverlap rectangleIco G x) =ᵐ[volume] fun x => overlap G x := by
  filter_upwards [_root_.Zygmund.DyadicFamilies.EstimateImplications.ae_mem_rectangleIco_iff hG] with x hx
  unfold setOverlap overlap
  refine tsum_congr fun R => ?_
  by_cases h : x ∈ rectangle R.1
  · rw [Set.indicator_of_mem ((hx R.1 R.2).2 h), Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem (mt (hx R.1 R.2).1 h), Set.indicator_of_notMem h]

/-- `|sh 𝒢|` is the same for the half-open shadow. -/
theorem volume_setShadow_rectangleIco {G : Set (Rectangle scalarDims)} (hG : G.Countable) :
    volume (setShadow rectangleIco G) = volume (shadow G) :=
  measure_congr (_root_.Zygmund.DyadicFamilies.EstimateImplications.setShadow_rectangleIco_ae_eq hG)

/-- `|I ∩ sh(𝒢 ∖ {I})|` is the same for the half-open rectangles. -/
theorem volume_rectangleIco_inter_setShadow {G : Set (Rectangle scalarDims)}
    (hG : G.Countable) (I : Rectangle scalarDims) :
    volume (rectangleIco I ∩ setShadow rectangleIco (G \ {I})) =
      volume (rectangle I ∩ shadow (G \ {I})) := by
  refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [Filter.eventuallyEqSet_iff.1
      (Endpoint.rectangleIco_ae_eq_rectangle Measure.AbsolutelyContinuous.rfl I),
    Filter.eventuallyEqSet_iff.1 (_root_.Zygmund.DyadicFamilies.EstimateImplications.setShadow_rectangleIco_ae_eq (hG.mono Set.sdiff_subset))]
    with x h1 h2
  exact and_congr h1 h2

/-- `∫_{sh 𝒢} exp(c h_𝒢^ξ)` is the same for the half-open shadow and overlap. -/
theorem lintegral_exp_setShadow_rectangleIco {G : Set (Rectangle scalarDims)}
    (hG : G.Countable) (c ξ : ℝ) :
    ∫⁻ x in setShadow rectangleIco G, exp (ENNReal.ofReal c * setOverlap rectangleIco G x ^ ξ) =
      ∫⁻ x in shadow G, exp (ENNReal.ofReal c * overlap G x ^ ξ) := by
  rw [Measure.restrict_congr_set (_root_.Zygmund.DyadicFamilies.EstimateImplications.setShadow_rectangleIco_ae_eq hG)]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [setOverlap_rectangleIco_ae_eq_overlap hG] with x hx
  rw [hx]

/-! ## Dyadic rationals

The two boundary conventions for dyadic intervals differ only at the dyadic rationals
`q 2^{-n}`, a countable and hence Lebesgue-null set. -/

/-- The dyadic rationals `q 2^{-n}`, `q ∈ ℤ`, `n ∈ ℕ`. -/
def dyadicRationals : Set ℝ :=
  ⋃ n : ℕ, Set.range fun q : ℤ => (q : ℝ) / 2 ^ n

theorem dyadicRationals_countable : dyadicRationals.Countable :=
  Set.countable_iUnion fun _ => Set.countable_range _

theorem volume_dyadicRationals : volume dyadicRationals = 0 :=
  dyadicRationals_countable.measure_zero volume

/-- Away from the dyadic rationals, the half-open dyadic interval
`[q 2^{-n}, (q + 1) 2^{-n})` and the cell `(q 2^{-n}, (q + 1) 2^{-n}]` contain the same
points. -/
theorem mem_Ico_iff_mem_dyadicCell {x : ℝ} (hx : x ∉ dyadicRationals) (n : ℕ) (q : ℤ) :
    x ∈ Set.Ico ((q : ℝ) / 2 ^ n) (((q : ℝ) + 1) / 2 ^ n) ↔ x ∈ dyadicCell n q := by
  have h1 : x ≠ (q : ℝ) / 2 ^ n := fun h =>
    hx (Set.mem_iUnion.2 ⟨n, q, h.symm⟩)
  have h2 : x ≠ ((q : ℝ) + 1) / 2 ^ n := fun h =>
    hx (Set.mem_iUnion.2 ⟨n, q + 1, by rw [h]; push_cast; rfl⟩)
  rw [dyadicCell, Set.mem_Ico, Set.mem_Ioc]
  constructor
  · rintro ⟨ha, hb⟩
    exact ⟨lt_of_le_of_ne ha (Ne.symm h1), hb.le⟩
  · rintro ⟨ha, hb⟩
    exact ⟨ha.le, lt_of_le_of_ne hb h2⟩

/-! ## The half-open measured quantities -/

/-- **The half-open measured quantities**: the overlap condition, the density
family, `|S ∩ I|`, the shadow measure and the exponential integral are the same for the
half-open rectangles as for the `(lower, upper]` rectangles. -/
theorem soriaHalfOpenMeasures : SoriaHalfOpenMeasures := by
  intro G S ρ K c ξ
  have hG : (G : Set (Rectangle scalarDims)).Countable := G.countable_toSet
  refine ⟨?_, ?_, fun I => volume_inter_rectangleIco S I, volume_setShadow_rectangleIco hG,
    lintegral_exp_setShadow_rectangleIco hG c ξ⟩
  · constructor
    · intro h I hI
      have h' := h I (Finset.mem_coe.1 hI)
      rwa [volume_rectangleIco_inter_setShadow hG, volume_rectangleIco_eq] at h'
    · intro h I hI
      rw [volume_rectangleIco_inter_setShadow hG, volume_rectangleIco_eq]
      exact h I (Finset.mem_coe.2 hI)
  · unfold densityFamily
    exact Finset.filter_congr fun I _ => by
      rw [volume_rectangleIco_eq, volume_inter_rectangleIco]

/-! ## Standard dyadic intervals

Away from the dyadic rationals, a point lies in the standard dyadic interval of generation `n`
and index `q` exactly when `q` is the index of its cell. An interval of generation `m ≥ n` and
index `r` lies in the interval of generation `n` and index `⌊r / 2^{m-n}⌋`. -/

/-- Away from the dyadic rationals, `x ∈ [q 2^{-n}, (q + 1) 2^{-n})` iff `q = ⌈2^n x⌉ - 1`. -/
theorem mem_leftCell_iff_cellIndex {x : ℝ} (hx : x ∉ dyadicRationals) (n : ℕ) (q : ℤ) :
    x ∈ leftCell n q ↔ cellIndex n x = q := by
  rw [leftCell, mem_Ico_iff_mem_dyadicCell hx, mem_dyadicCell_iff]

/-- The standard dyadic interval of generation `m ≥ n` and index `r` lies in the interval of
generation `n` and index `⌊r / 2^{m-n}⌋`. -/
theorem leftCell_subset_leftCell_of_ediv {n m : ℕ} (h : n ≤ m) {r q : ℤ} (hq : r / 2 ^ (m - n) = q) :
    leftCell m r ⊆ leftCell n q := by
  subst hq
  intro y hy
  rw [leftCell, Set.mem_Ico] at hy ⊢
  have hm : (2 : ℝ) ^ m = 2 ^ n * 2 ^ (m - n) := by
    rw [← pow_add, Nat.add_sub_cancel' h]
  have hk : (0 : ℤ) < 2 ^ (m - n) := pow_pos two_pos _
  have h1 : r / 2 ^ (m - n) * 2 ^ (m - n) ≤ r := Int.ediv_mul_le r hk.ne'
  have h2 : r < (r / 2 ^ (m - n) + 1) * 2 ^ (m - n) := Int.lt_ediv_add_one_mul_self r hk
  have h1' : ((r / 2 ^ (m - n) : ℤ) : ℝ) * 2 ^ (m - n) ≤ r := by exact_mod_cast h1
  have h2' : (r : ℝ) + 1 ≤ (((r / 2 ^ (m - n) : ℤ) : ℝ) + 1) * 2 ^ (m - n) := by
    have : r + 1 ≤ (r / 2 ^ (m - n) + 1) * 2 ^ (m - n) := h2
    exact_mod_cast this
  have hn := two_pow_pos' n
  have hkpos := two_pow_pos' (m - n)
  rw [hm, div_le_iff₀ (mul_pos hn hkpos), lt_div_iff₀ (mul_pos hn hkpos)] at hy
  constructor
  · rw [div_le_iff₀ hn]
    refine le_of_mul_le_mul_right ?_ hkpos
    linarith [hy.1]
  · rw [lt_div_iff₀ hn]
    refine lt_of_mul_lt_mul_right ?_ hkpos.le
    linarith [hy.2]

/-! ## The retained sets as digit conditions

The retained set `E^k` is the union of standard dyadic intervals of generation `F_k`
(with `F_0 = 0`). Away from the dyadic rationals, step `k + 1` keeps a point of `E^k` exactly
when its cell index at generation `F_{k+1}` is divisible by `2^b`, that is, when its `b` binary
digits at the positions `F_{k+1} - b + 1, …, F_{k+1}` of the block of the group `k + 1`
vanish. Hence `E^{N²}` agrees with the marked digits of `(0, 1]` off the dyadic rationals. -/

section Retained

variable {b N : ℕ} {i : Fin 4}

theorem retainedSet_zero_eq_Ico : retainedSet b N i 0 = Set.Ico 0 1 := rfl

theorem retainedSet_succ_eq_iUnion (k : ℕ) :
    retainedSet b N i (k + 1) =
      ⋃ q ∈ {q : ℤ | leftCell (groupFirst b N i (k + 1) - b) q ⊆ retainedSet b N i k},
        leftCell (groupFirst b N i (k + 1)) (2 ^ b * q) := rfl

/-- `E^k` is a union of standard dyadic intervals of a generation `g` with
`g + b ≤ F_{k+1}`: `g = 0` for `k = 0` and `g = F_k` otherwise. -/
theorem exists_leftCell_gen_retainedSet (hN : 2 ≤ N) {k : ℕ} (hk : k + 1 ≤ N ^ 2) :
    ∃ g, g + b ≤ groupFirst b N i (k + 1) ∧
      ∀ y ∈ retainedSet b N i k, ∃ q, y ∈ leftCell g q ∧ leftCell g q ⊆ retainedSet b N i k := by
  rcases k with _ | k
  · simp only [Nat.zero_add] at hk ⊢
    refine ⟨0, by have := le_groupFirst (b := b) hN i le_rfl hk; omega, fun y hy => ⟨0, ?_, ?_⟩⟩
    · have hy' : y ∈ Set.Ico (0 : ℝ) 1 := hy
      simpa [leftCell] using hy'
    · intro z hz
      show z ∈ Set.Ico (0 : ℝ) 1
      simpa [leftCell] using hz
  · refine ⟨groupFirst b N i (k + 1),
      groupFirst_add_le hN i (by omega) (by omega) hk, fun y hy => ?_⟩
    rw [retainedSet_succ_eq_iUnion] at hy
    obtain ⟨q, hq, hyq⟩ := Set.mem_iUnion₂.1 hy
    refine ⟨2 ^ b * q, hyq, fun z hz => ?_⟩
    rw [retainedSet_succ_eq_iUnion]
    exact Set.mem_biUnion hq hz

/-- If `S` is a union of standard dyadic intervals of generation `g ≤ m`, then for a point
`x` away from the dyadic rationals, the interval of generation `m` containing `x` lies in `S`
exactly when `x ∈ S`. -/
theorem leftCell_cellIndex_subset_iff {S : Set ℝ} {g m : ℕ} (hgm : g ≤ m)
    (hS : ∀ y ∈ S, ∃ q, y ∈ leftCell g q ∧ leftCell g q ⊆ S) {x : ℝ}
    (hx : x ∉ dyadicRationals) :
    leftCell m (cellIndex m x) ⊆ S ↔ x ∈ S := by
  constructor
  · intro h
    exact h ((mem_leftCell_iff_cellIndex hx m _).2 rfl)
  · intro hxS
    obtain ⟨q, hxq, hqS⟩ := hS x hxS
    refine (leftCell_subset_leftCell_of_ediv hgm ?_).trans hqS
    rw [← cellIndex_eq_div_of_le hgm x]
    exact (mem_leftCell_iff_cellIndex hx g q).1 hxq

/-- **One retaining step**. Away from the dyadic rationals, `x ∈ E^{k+1}` iff
`x ∈ E^k` and `2^b` divides the cell index of `x` at generation `F_{k+1}`: the leftmost
descendant `b` generations below a cell of index `q` has index `2^b q`. -/
theorem mem_retainedSet_succ_iff (hN : 2 ≤ N) {k : ℕ} (hk : k + 1 ≤ N ^ 2) {x : ℝ}
    (hx : x ∉ dyadicRationals) :
    x ∈ retainedSet b N i (k + 1) ↔
      x ∈ retainedSet b N i k ∧ (2 : ℤ) ^ b ∣ cellIndex (groupFirst b N i (k + 1)) x := by
  obtain ⟨g, hg, hS⟩ := exists_leftCell_gen_retainedSet (b := b) (i := i) hN hk
  have hdiv : cellIndex (groupFirst b N i (k + 1) - b) x =
      cellIndex (groupFirst b N i (k + 1)) x / 2 ^ b := by
    have := cellIndex_eq_div (groupFirst b N i (k + 1) - b) b x
    rwa [Nat.sub_add_cancel (by omega)] at this
  have hb0 : (2 : ℤ) ^ b ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [retainedSet_succ_eq_iUnion, Set.mem_iUnion₂]
  constructor
  · rintro ⟨q, hqS, hxq⟩
    rw [mem_leftCell_iff_cellIndex hx] at hxq
    refine ⟨hqS ((mem_leftCell_iff_cellIndex hx _ _).2 ?_), ⟨q, hxq⟩⟩
    rw [hdiv, hxq, Int.mul_ediv_cancel_left _ hb0]
  · rintro ⟨hxS, m, hm⟩
    refine ⟨cellIndex (groupFirst b N i (k + 1) - b) x,
      (leftCell_cellIndex_subset_iff (by omega) hS hx).2 hxS, ?_⟩
    rw [mem_leftCell_iff_cellIndex hx, hdiv, hm, Int.mul_ediv_cancel_left _ hb0]

/-- `2^b ∣ c` iff the binary digits `⌊c / 2^t⌋ mod 2` of `c` vanish for `t < b`. -/
theorem two_pow_dvd_iff_forall (c : ℤ) :
    ∀ b : ℕ, (2 : ℤ) ^ b ∣ c ↔ ∀ t < b, (2 : ℤ) ∣ c / 2 ^ t
  | 0 => by simp
  | b + 1 => by
    have hb : (2 : ℤ) ^ b ≠ 0 := pow_ne_zero _ two_ne_zero
    have step : (2 : ℤ) ^ (b + 1) ∣ c ↔ (2 : ℤ) ^ b ∣ c ∧ (2 : ℤ) ∣ c / 2 ^ b := by
      constructor
      · intro h
        have h1 : (2 : ℤ) ^ b ∣ c := (pow_dvd_pow (2 : ℤ) (Nat.le_succ b)).trans h
        refine ⟨h1, ?_⟩
        obtain ⟨m, rfl⟩ := h1
        rw [Int.mul_ediv_cancel_left _ hb]
        rw [pow_succ] at h
        exact (mul_dvd_mul_iff_left hb).1 h
      · rintro ⟨⟨m, rfl⟩, h2⟩
        rw [Int.mul_ediv_cancel_left _ hb] at h2
        rw [pow_succ]
        exact mul_dvd_mul_left _ h2
    rw [step, two_pow_dvd_iff_forall c b]
    constructor
    · rintro ⟨h1, h2⟩ t ht
      rcases (show t < b ∨ t = b by omega) with h | rfl
      · exact h1 t h
      · exact h2
    · intro h
      exact ⟨fun t ht => h t (by omega), h b (by omega)⟩

/-- The `b` marked digits of the group `j` vanish iff `2^b` divides the cell index at the first
generation `F_j` of the group. -/
theorem mem_digitZeroSet_markBlock_iff (hN : 2 ≤ N) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ N ^ 2)
    (x : ℝ) :
    x ∈ digitZeroSet (markBlock b N i j) ↔ (2 : ℤ) ^ b ∣ cellIndex (groupFirst b N i j) x := by
  have hbF := le_groupFirst (b := b) hN i hj1 hj2
  rw [two_pow_dvd_iff_forall]
  constructor
  · intro h t ht
    have h' := h (groupFirst b N i j - t) (mem_markBlock.2 ⟨by omega, by omega⟩)
    rw [digit_eq_of_le (by omega : groupFirst b N i j - t ≤ groupFirst b N i j),
      show groupFirst b N i j - (groupFirst b N i j - t) = t by omega] at h'
    exact Int.dvd_of_emod_eq_zero h'
  · intro h p hp
    rw [mem_markBlock] at hp
    rw [digit_eq_of_le hp.2]
    exact Int.emod_eq_zero_of_dvd (h _ (by omega))

/-- **The retained set as digit conditions.** Away from the dyadic rationals, for `k ≤ N²`,
`x ∈ E^k` iff `x ∈ (0, 1]` and `2^b` divides the cell indices of `x` at the generations
`F_1, …, F_k`. -/
theorem mem_retainedSet_iff (hN : 2 ≤ N) {x : ℝ} (hx : x ∉ dyadicRationals) :
    ∀ k, k ≤ N ^ 2 → (x ∈ retainedSet b N i k ↔
      x ∈ Set.Ioc 0 1 ∧ ∀ j, 1 ≤ j → j ≤ k → (2 : ℤ) ^ b ∣ cellIndex (groupFirst b N i j) x)
  | 0, _ => by
    have h := mem_Ico_iff_mem_dyadicCell hx 0 0
    simp only [Int.cast_zero, zero_add, pow_zero, div_one] at h
    rw [retainedSet_zero_eq_Ico, h, dyadicCell_zero_zero]
    exact ⟨fun h => ⟨h, fun j hj1 hj2 => absurd hj2 (by omega)⟩, fun h => h.1⟩
  | k + 1, hk => by
    rw [mem_retainedSet_succ_iff hN hk hx, mem_retainedSet_iff hN hx k (by omega)]
    constructor
    · rintro ⟨⟨h0, h1⟩, h2⟩
      refine ⟨h0, fun j hj1 hj2 => ?_⟩
      rcases (show j ≤ k ∨ j = k + 1 by omega) with h | rfl
      · exact h1 j hj1 h
      · exact h2
    · rintro ⟨h0, h1⟩
      exact ⟨⟨h0, fun j hj1 hj2 => h1 j hj1 (by omega)⟩, h1 (k + 1) (by omega) le_rfl⟩

/-- Away from the dyadic rationals, `E^{N²}` consists of the points of `(0, 1]` all of whose
marked digits vanish. -/
theorem mem_retainedSet_iff_marks (hN : 2 ≤ N) {x : ℝ} (hx : x ∉ dyadicRationals) :
    x ∈ retainedSet b N i (N ^ 2) ↔ x ∈ dyadicCell 0 0 ∩ digitZeroSet (marks b N i) := by
  rw [mem_retainedSet_iff hN hx (N ^ 2) le_rfl, dyadicCell_zero_zero, Set.mem_inter_iff]
  refine and_congr Iff.rfl ?_
  constructor
  · intro h p hp
    obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.1 hp
    rw [Finset.mem_Icc] at hj
    exact (mem_digitZeroSet_markBlock_iff hN hj.1 hj.2 x).2 (h j hj.1 hj.2) p hpj
  · intro h j hj1 hj2
    exact (mem_digitZeroSet_markBlock_iff hN hj1 hj2 x).1 fun p hp =>
      h p (Finset.mem_biUnion.2 ⟨j, Finset.mem_Icc.2 ⟨hj1, hj2⟩, hp⟩)

/-! ### Retained sets at every point

At every point, dyadic or not, the standard dyadic interval of generation `n` containing `y`
has index `⌊2^n y⌋`. The retained sets decrease, lie in `[0, 1)`, and a point of `E^k` has
`⌊2^{F_j} y⌋` divisible by `2^b` for `1 ≤ j ≤ k`. -/

/-- `y ∈ [q 2^{-n}, (q + 1) 2^{-n})` iff `⌊2^n y⌋ = q`. -/
theorem mem_leftCell_iff_floor (n : ℕ) (q : ℤ) (y : ℝ) :
    y ∈ leftCell n q ↔ ⌊(2 : ℝ) ^ n * y⌋ = q := by
  have h := two_pow_pos' n
  rw [leftCell, Set.mem_Ico, Int.floor_eq_iff, div_le_iff₀ h, lt_div_iff₀ h]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- `⌊2^n y⌋ = ⌊⌊2^m y⌋ / 2^{m-n}⌋` for `n ≤ m`. -/
theorem floor_two_pow_mul_eq_ediv {n m : ℕ} (h : n ≤ m) (y : ℝ) :
    ⌊(2 : ℝ) ^ n * y⌋ = ⌊(2 : ℝ) ^ m * y⌋ / 2 ^ (m - n) :=
  (mem_leftCell_iff_floor n _ y).1 (leftCell_subset_leftCell_of_ediv h rfl
    ((mem_leftCell_iff_floor m _ y).2 rfl))

theorem measurableSet_retainedSet (b N : ℕ) (i : Fin 4) :
    ∀ k, MeasurableSet (retainedSet b N i k)
  | 0 => measurableSet_Ico
  | k + 1 => by
    rw [retainedSet_succ_eq_iUnion]
    exact MeasurableSet.biUnion (Set.to_countable _) fun _ _ => measurableSet_Ico

/-- `E^{k+1} ⊆ E^k`: the leftmost descendant of `P` lies in `P`. -/
theorem retainedSet_succ_subset_of_le (hN : 2 ≤ N) {k : ℕ} (hk : k + 1 ≤ N ^ 2) :
    retainedSet b N i (k + 1) ⊆ retainedSet b N i k := by
  have hbF := le_groupFirst (b := b) hN i (by omega : 1 ≤ k + 1) hk
  intro y hy
  rw [retainedSet_succ_eq_iUnion] at hy
  obtain ⟨q, hq, hyq⟩ := Set.mem_iUnion₂.1 hy
  refine hq (leftCell_subset_leftCell_of_ediv (Nat.sub_le _ b) ?_ hyq)
  rw [Nat.sub_sub_self hbF, Int.mul_ediv_cancel_left _ (pow_ne_zero _ two_ne_zero)]

/-- `E^k ⊆ [0, 1)` for `k ≤ N²`. -/
theorem retainedSet_subset_Ico (hN : 2 ≤ N) :
    ∀ k, k ≤ N ^ 2 → retainedSet b N i k ⊆ Set.Ico 0 1
  | 0, _ => fun _ h => h
  | k + 1, hk => (retainedSet_succ_subset_of_le hN hk).trans (retainedSet_subset_Ico hN k (by omega))

/-- A point `y ∈ E^k` has `2^b ∣ ⌊2^{F_j} y⌋` for `1 ≤ j ≤ k`. -/
theorem dvd_floor_of_mem_retainedSet (hN : 2 ≤ N) {y : ℝ} :
    ∀ k, k ≤ N ^ 2 → y ∈ retainedSet b N i k →
      ∀ j, 1 ≤ j → j ≤ k → (2 : ℤ) ^ b ∣ ⌊(2 : ℝ) ^ groupFirst b N i j * y⌋
  | 0, _, _, j, hj1, hj2 => absurd hj2 (by omega)
  | k + 1, hk, hy, j, hj1, hj2 => by
    rcases (show j ≤ k ∨ j = k + 1 by omega) with h | rfl
    · exact dvd_floor_of_mem_retainedSet hN k (by omega) (retainedSet_succ_subset_of_le hN hk hy) j
        hj1 h
    · rw [retainedSet_succ_eq_iUnion] at hy
      obtain ⟨q, -, hyq⟩ := Set.mem_iUnion₂.1 hy
      exact ⟨q, (mem_leftCell_iff_floor _ _ y).1 hyq⟩

/-- **Kept intervals**. If the standard dyadic interval of
generation `nᵢ(z)` and index `q` meets `E^{N²}`, then the marked digits at positions at most
`nᵢ(z)` vanish on the cell of generation `nᵢ(z)` and index `q`. These positions belong to the
groups `j ≤ kᵢ(z)`, whose first generations satisfy `F_j ≤ nᵢ(z)`. -/
theorem dyadicCell_subset_lowMarks_of_mem (hN : 2 ≤ N) {z : ScaleIndex N} {q : ℤ} {y : ℝ}
    (hyq : y ∈ leftCell (gen b N z i) q) (hy : y ∈ retainedSet b N i (N ^ 2)) :
    dyadicCell (gen b N z i) q ⊆ digitZeroSet (lowMarks b N z i) := by
  intro x hx p hp
  have hpm : p ∈ marks b N i := (Finset.mem_filter.1 hp).1
  have hpg : p ≤ gen b N z i := (Finset.mem_filter.1 hp).2
  obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.1 hpm
  rw [Finset.mem_Icc] at hj
  rw [mem_markBlock] at hpj
  obtain ⟨hp1, hp2⟩ := hpj
  -- the digit at `p` on the cell is the digit of `⌊2^{F_j} y⌋` at the place `F_j - p < b`
  have hq' := (mem_leftCell_iff_floor _ _ y).1 hyq
  have hdvd := dvd_floor_of_mem_retainedSet hN (N ^ 2) le_rfl hy j hj.1 hj.2
  rw [digit_eq_of_mem_dyadicCell hpg hx, ← hq', ← floor_two_pow_mul_eq_ediv hpg y,
    floor_two_pow_mul_eq_ediv hp2 y]
  exact Int.emod_eq_zero_of_dvd ((two_pow_dvd_iff_forall _ b).1 hdvd _ (by omega))

end Retained

/-- **`E_N` is the marked set up to a null set.** The points with a dyadic rational
coordinate form a null set; off it the two sets agree coordinatewise. -/
theorem retainedProduct_ae_eq_markedSet {b N : ℕ} (hN : 2 ≤ N) :
    retainedProduct b N =ᵐ[volume] markedSet b N := by
  have hB : volume (⋃ i : Fin 4,
      scalarProd fun j => if j = i then dyadicRationals else Set.univ) = 0 := by
    refine measure_iUnion_null fun i => ?_
    rw [volume_scalarProd fun j => by
      split_ifs
      · exact dyadicRationals_countable.measurableSet
      · exact MeasurableSet.univ]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [volume_dyadicRationals])
  refine Filter.eventuallyEqSet_iff.2 ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hB] with x hx
  have hxi : ∀ i, x (finSigmaFinEquiv ⟨i, 0⟩) ∉ dyadicRationals := by
    intro i hi
    refine hx (Set.mem_iUnion.2 ⟨i, ?_⟩)
    simp only [scalarProd, Set.mem_ofPred_eq]
    intro j
    split_ifs with h
    · subst h
      exact hi
    · trivial
  simp only [retainedProduct, markedSet, scalarProd, Set.mem_ofPred_eq]
  exact forall_congr' fun i => mem_retainedSet_iff_marks hN (hxi i)

/-- `|E_N ∩ I| = |markedSet ∩ I|` for every rectangle `I`. -/
theorem volume_retainedProduct_inter {b N : ℕ} (hN : 2 ≤ N) (I : Rectangle scalarDims) :
    volume (retainedProduct b N ∩ rectangle I) = volume (markedSet b N ∩ rectangle I) :=
  measure_congr (Filter.eventuallyEqSet_iff.2 (by
    filter_upwards [Filter.eventuallyEqSet_iff.1 (retainedProduct_ae_eq_markedSet (b := b) hN)]
      with x hx
    exact and_congr hx Iff.rfl))

/-! ## Transfer of the local lower bound -/

/-- **Transfer of the local lower bound to the retained set**. Since
`E_N` agrees with the marked set up to a null set, all measured quantities are unchanged. -/
theorem soriaLeftClosedTransfer : SoriaLeftClosedTransfer := by
  intro ρ hρ hρ1 N hN
  obtain ⟨-, -, -, -, hpos, hsum⟩ := soriaFixedWitnessEstimates ρ hρ hρ1 N hN
  have hae := retainedProduct_ae_eq_markedSet (b := soriaMarkCount ρ) hN
  have hI : ∀ I : Rectangle scalarDims,
      volume (retainedProduct (soriaMarkCount ρ) N ∩ rectangle I) =
        volume (markedSet (soriaMarkCount ρ) N ∩ rectangle I) :=
    volume_retainedProduct_inter hN
  have hD : densityFamily volume (retainedProduct (soriaMarkCount ρ) N) (soriaThreshold ρ N)
        (keptFamily (soriaMarkCount ρ) N) =
      densityFamily volume (markedSet (soriaMarkCount ρ) N) (soriaThreshold ρ N)
        (keptFamily (soriaMarkCount ρ) N) := by
    unfold densityFamily
    exact Finset.filter_congr fun I _ => by rw [hI I]
  refine ⟨by rw [measure_congr hae]; exact hpos, hI, hD, ?_⟩
  rw [hD, measure_congr hae]
  simp only [hI]
  exact hsum

/-! ## The left-closed witnesses -/

/-- **Left-closed witnesses**. `E_N` is a Borel subset of `[0,1)⁴`; the
half-open shadow of the kept family lies in `[0,1)⁴`; the kept rectangles are exactly the
rectangles of the translated side lengths in `[0,1)⁴` meeting `E_N`; and `E_N` agrees with the
marked set up to a null set. A kept rectangle meets `E_N` because their intersection has
positive measure. Conversely, a rectangle meeting `E_N` at `y` has, in each coordinate, the
index `⌊2^{nᵢ(z)} yᵢ⌋`, and the marked digits up to `nᵢ(z)` vanish on its cell. -/
theorem soriaLeftClosedWitnesses : SoriaLeftClosedWitnesses := by
  intro b N hb hN
  have hae := retainedProduct_ae_eq_markedSet (b := b) hN
  have hsubE : retainedProduct b N ⊆ unitCubeIco := by
    intro x hx i
    exact retainedSet_subset_Ico hN (N ^ 2) le_rfl (hx i)
  refine ⟨measurableSet_scalarProd fun i => measurableSet_retainedSet b N i _, hsubE,
    setShadow_rectangleIco_subset_unitCubeIco fun I hI =>
      inUnitCube_of_mem_keptFamily (Finset.mem_coe.1 hI),
    fun I => ⟨fun hI => ?_, fun hI => ?_⟩, hae⟩
  · -- a kept rectangle is a product of standard intervals in `[0,1)⁴` meeting `E_N`
    obtain ⟨z, q, hq, rfl⟩ := mem_keptFamily.1 hI
    refine ⟨z, fun i => cellBox_mem_shiftedCubes _ _,
      rectangleIco_subset_unitCubeIco (inUnitCube_of_mem_keptFamily hI),
      nonempty_of_measure_ne_zero (μ := volume) ?_⟩
    rw [Set.inter_comm, volume_inter_rectangleIco, volume_retainedProduct_inter hN,
      volume_markedSet_inter_kept hN hb hq, volume_rectangle_cellRect]
    refine mul_ne_zero ?_ ?_ <;>
      exact Finset.prod_ne_zero_iff.2 fun i _ =>
        pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)
  · -- a rectangle of the translated side lengths meeting `E_N` is kept
    obtain ⟨z, hshift, -, y, hyI, hyE⟩ := hI
    have hbox : ∀ i, ∃ q : ℤ, I i = cellBox (gen b N z i) q := by
      intro i
      obtain ⟨zz, hzz⟩ := hshift i
      have hl : (I i).lower = (cellBox (gen b N z i) (zz 0)).lower := funext fun j => by
        rw [Subsingleton.elim j 0, (hzz 0).1]
        simp [cellBox]
      have hu : (I i).upper = (cellBox (gen b N z i) (zz 0)).upper := funext fun j => by
        rw [Subsingleton.elim j 0, (hzz 0).2, (hzz 0).1]
        simp [cellBox, mul_add]
      exact ⟨zz 0, BoxIntegral.Box.ext fun w => by
        rw [BoxIntegral.Box.mem_def, BoxIntegral.Box.mem_def, hl, hu]⟩
    choose q hq using hbox
    have hIq : I = cellRect (gen b N z) q := funext hq
    subst hIq
    have hcell : ∀ i, y (finSigmaFinEquiv ⟨i, 0⟩) ∈ leftCell (gen b N z i) (q i) := by
      intro i
      have h := hyI i 0
      simp only [cellRect, cellBox, two_zpow_neg_mul] at h
      exact h
    have hyR : ∀ i, y (finSigmaFinEquiv ⟨i, 0⟩) ∈ retainedSet b N i (N ^ 2) := fun i => hyE i
    refine mem_keptFamily.2 ⟨z, q, mem_keptIndices.2 ⟨fun i => ?_, fun i =>
      dyadicCell_subset_lowMarks_of_mem hN (hcell i) (hyR i)⟩, rfl⟩
    have h1 := (mem_leftCell_iff_floor _ _ _).1 (hcell i)
    have h2 := retainedSet_subset_Ico hN (N ^ 2) le_rfl (hyR i)
    refine ⟨?_, ?_⟩
    · rw [← h1]
      exact Int.floor_nonneg.2 (mul_nonneg (two_pow_pos' _).le h2.1)
    · rw [← h1, Int.floor_lt]
      push_cast
      exact mul_lt_of_lt_one_right (two_pow_pos' _) h2.2

end

end Zygmund.DyadicFamilies.Soria
