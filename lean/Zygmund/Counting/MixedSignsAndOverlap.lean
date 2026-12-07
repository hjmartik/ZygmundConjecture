module

public import Zygmund.Counting.WidthEndpoint
import Zygmund.FixedFamily.Weighted.Pairing
import Zygmund.Counting.DistinctBounds
import Zygmund.Counting.DistinctGrowth
import Zygmund.Counting.Comparable.SmallOverlapMoments
import Zygmund.Continuous.GridTransport
import Zygmund.Counting.FiniteFamilies.Selection
import Zygmund.Counting.FiniteFamilies.Maximal
import Zygmund.ChangeOfMeasure.MeasureBoundary
import Zygmund.Counting.SignedCounts.Anchor
public import Zygmund.DyadicFamilies.Signed.VolumeOne
import Zygmund.Slicing.Graph

/-! The mixed-sign dyadic endpoint from the width count, and its application to
the dyadic graph with at least one nondecreasing free coordinate. -/

open MeasureTheory
open scoped Classical ENNReal

namespace Zygmund.HalfOpen

open Zygmund.RectangleGeometry Zygmund.Weighted
open Zygmund.DyadicFamilies
open Zygmund.DyadicFamilies.FixedFamily
open Zygmund.Endpoint.Specification (setAverageMaximal)
open Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection
open Zygmund.DyadicFamilies.HalfOpen.Counts.Anchor

variable {m : ℕ}

/-- The dyadic endpoint for mixed signs. The modular endpoint estimate uses the width
bound obtained by subtracting the label in one fixed coordinate of each sign group. -/
public theorem signedEndpointByWidth (d : Fin (m + 1) → ℕ) (hm : 2 ≤ m + 1)
    (hd : ∀ i, 0 < d i) {s A : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (w : Point d → ℝ), IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (𝓔 : Set (Rectangle d)) (P : Finset (Fin (m + 1))),
      𝓔 ⊆ halfOpenGridRectangles D →
      SignedWeaklyIncomparable 𝓔 P →
      Continuous.EndpointBound (weightedMeasure w) rectangleIco 𝓔 (↑(m + 1 - 2) : ℝ) C := by
  let B := (2 : ℝ) ^ (m + 1 - 2)
  have hB : 0 < B := by positivity
  obtain ⟨C, hC, hendpoint⟩ := labelCountLogarithmicEndpoint d hm hd (A := A) hs
    (α := (↑(m + 1 - 2) : ℝ)) (θ := 0) (by positivity) le_rfl
  refine ⟨C * B, mul_pos hC hB, ?_⟩
  intro w hw hchar D 𝓔 P h𝓔 hsign f hf lam hlam
  have hright : 𝓔 ⊆ gridRectangles (fun i => (D i).toCubeGrid) := h𝓔
  have hcount (T : ℝ) (hT : 0 ≤ T) :
      (pairwiseWidthCount 𝓔 ⌊T⌋₊ : ℝ) ≤ B * (1 + T) ^ (↑(m + 1 - 2) : ℝ) *
        Real.log (Real.exp 1 + T) ^ (0 : ℝ) := by
    have hfloor : (↑⌊T⌋₊ : ℝ) ≤ T := Nat.floor_le hT
    calc
      _ ≤ B * ((↑⌊T⌋₊ : ℝ) + 1) ^ (↑(m + 1 - 2) : ℝ) :=
        pairwiseWidthCount_real_le_of_signedWeaklyIncomparable hright hsign ⌊T⌋₊
      _ ≤ _ := by
        rw [Real.rpow_zero, mul_one]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)) hB.le
  simpa only [Continuous.logOrliczReal, Real.rpow_zero, mul_one] using
    hendpoint w hw hchar D 𝓔 h𝓔 B hB hcount f hf lam hlam

/-- The endpoint for separately monotone integer graphs with a nonempty set of
nondecreasing variables, using the mixed-sign width bound. -/
public theorem dyadicGraphEndpointByWidth (d : Fin (m + 1) → ℕ) (hm : 2 ≤ m + 1)
    (hd : ∀ i, 0 < d i) {s A : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (w : Point d → ℝ), IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (Φ : (Fin m → ℤ) → ℤ) (P : Finset (Fin m)),
      P.Nonempty → (∀ i ∈ P, MonotoneIn Φ i) → (∀ i ∉ P, AntitoneIn Φ i) →
      Continuous.EndpointBound (weightedMeasure w) rectangleIco
        (dyadicZygmundRectangles (fun i => (D i).toCubeGrid) Φ) (↑(m + 1 - 2) : ℝ) C := by
  obtain ⟨C, hC, he⟩ := signedEndpointByWidth d hm hd (A := A) hs
  refine ⟨C, hC, ?_⟩
  intro w hw hchar D Φ P hP hmono hanti
  exact he w hw hchar D _ (P.map Fin.castSuccEmb)
    (Slicing.dyadicZygmundRectangles_subset_gridRectangles _ Φ)
    (signedGraph m d (fun i => (D i).toCubeGrid) Φ P hd hP hmono hanti)

/-- The selected-family pairing gives an endpoint whenever the small-overlap
subfamilies have the stated exponential bound. -/
private theorem endpoint_of_smallOverlap_exponential (d : Fin (m + 1) → ℕ)
    (hd : ∀ i, 0 < d i) {s A ρ c C₀ γ : ℝ} (hs : 1 < s)
    (hρ : 0 < ρ) (hρhalf : ρ < 1 / 2) (hc : 0 < c) (hC₀ : 0 < C₀) (hγ : 0 < γ)
    (Class : (Point d → ℝ) → Set (Rectangle d) → Prop)
    (hExp : ∀ (w : Point d → ℝ), IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (𝓔 : Set (Rectangle d)), 𝓔 ⊆ halfOpenGridRectangles D → Class w 𝓔 →
      ∀ G : Finset (Rectangle d), (G : Set (Rectangle d)) ⊆ 𝓔 → Density.SmallOverlapIco ρ (G : Set (Rectangle d)) →
        (∫⁻ x in setShadow rectangleIco (G : Set (Rectangle d)),
          exp (ENNReal.ofReal c * setOverlap rectangleIco (G : Set (Rectangle d)) x ^ (1 / γ))
            ∂(weightedMeasure w)) ≤ ENNReal.ofReal C₀ *
          weightedMeasure w (setShadow rectangleIco (G : Set (Rectangle d)))) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (w : Point d → ℝ), IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (𝓔 : Set (Rectangle d)),
      𝓔 ⊆ halfOpenGridRectangles D → Class w 𝓔 →
      Continuous.EndpointBound (weightedMeasure w) rectangleIco 𝓔 γ C := by
  obtain ⟨B, hB, hPair⟩ := FixedFamily.fixedFamilyPairingAndPolynomialMoment.2.1 c C₀ γ hc hC₀ hγ
  obtain ⟨Cₛ, hsel⟩ := LabelCounting.labelSelection hd s hs A ρ hρ (by linarith)
  refine ⟨max Cₛ 1 * B, mul_pos (zero_lt_one.trans_le (le_max_right _ _)) hB, ?_⟩
  intro w hw hchar D 𝓔 hE hClass f hf lam hlam
  let μ := weightedMeasure w
  let D' := fun i => (D i).toCubeGrid
  have hE' : 𝓔 ⊆ gridRectangles D' := hE
  have hEc := (Weighted.gridRectangles_countable D').mono hE'
  have hac : μ ≪ volume := withDensity_absolutelyContinuous _ _
  have hmax := Continuous.setAverageMaximal_rectangleIco_ae_eq_measureMaximal hac hEc f
  have hlevel : {x | ENNReal.ofReal lam < setAverageMaximal μ rectangleIco 𝓔 f x} =ᵐ[μ]
      {x | ENNReal.ofReal lam < measureMaximal μ 𝓔 f x} :=
    hmax.mono fun _ h => by simp only [Set.mem_ofPred_eq, h]
  change μ {x | ENNReal.ofReal lam < setAverageMaximal μ rectangleIco 𝓔 f x} ≤ _
  rw [measure_congr hlevel]
  apply LabelCounting.Endpoint.measure_level_le_of_finset hEc f lam
  intro F hF hFavg
  obtain ⟨G, hGF, hsmall, hsh⟩ := hsel w hw hchar D' F (hF.trans hE')
  have hGE : (G : Set (Rectangle d)) ⊆ 𝓔 := fun I hI => hF (hGF hI)
  have hGc := G.countable_toSet
  have hGsh := _root_.Zygmund.DyadicFamilies.HalfOpen.MeasureComparison.setShadow_rectangleIco_ae_eq hac hGc
  have hfin : μ (setShadow rectangleIco (G : Set (Rectangle d))) < ⊤ := by
    rw [measure_congr hGsh]
    exact (LabelCounting.Local.weightedMeasure_shadow_ne_top hw.2 G).lt_top
  have hfabs : AEMeasurable (fun x => |f x|) μ := by
    simpa only [Real.norm_eq_abs] using hf.aestronglyMeasurable.norm.aemeasurable
  have havg (I : Rectangle d) (hI : I ∈ G) :
      ENNReal.ofReal lam <
        (∫⁻ x in rectangleIco I, ENNReal.ofReal |f x| ∂μ) / μ (rectangleIco I) := by
    rw [Zygmund.Endpoint.average_rectangleIco hac I f]
    exact hFavg I (hGF hI)
  have hp := hPair μ rectangleIco (G : Set (Rectangle d)) hGc
    (fun I _ => measurableSet_rectangleIco I) hfin (fun x => |f x|) hfabs (fun _ => abs_nonneg _)
    lam hlam havg (hExp w hw hchar D 𝓔 hE hClass G hGE (smallOverlapIco_of_smallOverlap hGc hsmall))
  rw [← measure_congr hGsh] at hsh
  exact hsh.trans ((mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    (hp.trans (mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)))).trans_eq
    (by rw [← mul_assoc, ← ENNReal.ofReal_mul (zero_le_one.trans (le_max_right _ _))]
        rfl))

/-- The second mixed-sign count proof. The sparse overlap for mixed signs bounds the overlap of
the selected family, and the pairing inequality bounds the shadow in terms of the input and that overlap. -/
public theorem signedEndpointByOverlapPairing (d : Fin (m + 1) → ℕ) (hm : 3 ≤ m + 1)
    (hd : ∀ i, 0 < d i) {s A : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (w : Point d → ℝ), IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (𝓔 : Set (Rectangle d)) (P : Finset (Fin (m + 1))),
      𝓔 ⊆ halfOpenGridRectangles D → SignedWeaklyIncomparable 𝓔 P →
      Continuous.EndpointBound (weightedMeasure w) rectangleIco 𝓔 ((↑(m + 1) : ℝ) - 2) C := by
  obtain ⟨ρ, c, C₀, hρ, hρhalf, hc, hC₀, hExp⟩ := Density.smallOverlap_signedExponential d hm hd
    (A := A) hs
  let γ := (↑(m + 1) : ℝ) - 2
  have hγ : 0 < γ := by
    have h : (3 : ℝ) ≤ (↑(m + 1) : ℝ) := by exact_mod_cast hm
    dsimp [γ]
    linarith
  obtain ⟨C, hC, hEndpoint⟩ := endpoint_of_smallOverlap_exponential d hd (A := A) hs
    hρ hρhalf hc hC₀ hγ (fun _ E => ∃ P, SignedWeaklyIncomparable E P) (by
      rintro w hw hA D E hE ⟨P, hP⟩ G hGE hsmall
      exact hExp w hw hA D G P (hGE.trans hE)
        ⟨hP.1, hP.2.1, fun I hI J hJ => hP.2.2 I (hGE hI) J (hGE hJ)⟩ hsmall)
  exact ⟨C, hC, fun w hw hA D E P hE hP => hEndpoint w hw hA D E hE ⟨P, hP⟩⟩

/-- The volume-one family already rules out larger exponential powers when
the finite sparse witnesses have any fixed small mutual overlap. -/
public theorem volumeOne_smallOverlap_sharp (d : Fin (m + 1) → ℕ) (hm : 1 ≤ m)
    (hd : ∀ i, 0 < d i) {ρ c C ξ : ℝ} (hρ : 0 < ρ) (hρhalf : ρ < 1 / 2)
    (hc : 0 < c) (hC : 0 < C) (hξ : 1 / (m : ℝ) < ξ) :
    ∃ G : Finset (Rectangle d),
      (G : Set (Rectangle d)) ⊆ _root_.Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.volumeOneDyadic d ∧
      Density.SmallOverlapIco ρ (G : Set (Rectangle d)) ∧
      ENNReal.ofReal C * volume (setShadow rectangleIco (G : Set (Rectangle d))) <
        ∫⁻ x in setShadow rectangleIco (G : Set (Rectangle d)),
          exp (ENNReal.ofReal c * setOverlap rectangleIco (G : Set (Rectangle d)) x ^ ξ) := by
  let V := _root_.Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.volumeOneDyadic d
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hξpos : 0 < ξ := (one_div_pos.mpr hmpos).trans hξ
  let γ := 1 / ξ
  have hγ : 0 < γ := one_div_pos.mpr hξpos
  by_contra! hn
  obtain ⟨K, _, hE⟩ := endpoint_of_smallOverlap_exponential d hd (A := 1) one_lt_two
    hρ hρhalf hc hC hγ (fun w E => w = (fun _ => 1) ∧ E = V) (by
      rintro w hw hA D E hD ⟨rfl, rfl⟩ G hGV hsmall
      rw [weightedMeasure_one, show 1 / γ = ξ by simp [γ, one_div]]
      exact hn G hGV hsmall)
  let D (i : Fin (m + 1)) : HalfOpenGrid (d i) :=
    _root_.Zygmund.DyadicFamilies.EstimateImplications.halfOpenGridOfIcoGrid (Endpoint.shiftedGrid (fun _ => 0)) (Endpoint.icoGrid_shiftedGrid _)
  have hV : V ⊆ halfOpenGridRectangles D := by
    rw [_root_.Zygmund.DyadicFamilies.EstimateImplications.halfOpenGridRectangles_eq_gridRectangles]
    have hD : (fun i => (D i).toCubeGrid) = _root_.Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.standardProductGrid d := by
      funext i
      exact _root_.Zygmund.DyadicFamilies.EstimateImplications.toCubeGrid_halfOpenGridOfIcoGrid _ _
    rw [hD]
    exact fun I hI => hI.1
  have hone : rectangularCharacteristic 2 (fun _ : Point d => (1 : ℝ)) ≤ ENNReal.ofReal 1 := by
    simpa only [ENNReal.ofReal_one] using (rectangularCharacteristic_one_le (d := d) 2)
  have he := hE _ isWeight_one hone D V hV ⟨rfl, rfl⟩
  rw [weightedMeasure_one] at he
  have hbound := _root_.Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.endpointPower_ge_of_volumeOneDyadic hm d hd γ K he
  have hlt : γ < (m : ℝ) := by
    apply (div_lt_iff₀ hξpos).2
    have := (div_lt_iff₀ hmpos).1 hξ
    rwa [mul_comm]
  exact (not_lt_of_ge hbound) hlt

/-- The distinct-label proof of the strong inequality in Rey’s conjecture,
on all weakly incomparable dyadic families and for every finite `p > 1`. -/
public theorem weaklyIncomparableStrongByCounts (d : Fin (m + 1) → ℕ) (hm : 2 ≤ m + 1)
    (hd : ∀ i, 0 < d i) {s A : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (w : Point d → ℝ), IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (𝓔 : Set (Rectangle d)),
      𝓔 ⊆ halfOpenGridRectangles D → WeaklyIncomparable 𝓔 →
    ∀ p : ℝ, 1 < p → StrongBound (weightedMeasure w) rectangleIco 𝓔 p (C * (p / (p - 1)) ^ m) := by
  obtain ⟨C, hC, hstrong⟩ := Density.strongDistinctBound d hm hd (A := A) hs
  refine ⟨C * (4 : ℝ) ^ m, mul_pos (zero_lt_one.trans_le hC) (by positivity), ?_⟩
  intro w hw hchar D 𝓔 h𝓔 hweak p hp f hf
  have h𝓔' : 𝓔 ⊆ gridRectangles (fun i => (D i).toCubeGrid) := h𝓔
  have hq : 1 ≤ p / (p - 1) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  have hfloor : (↑⌊p / (p - 1)⌋₊ : ℝ) ≤ p / (p - 1) := Nat.floor_le (by linarith)
  have hcount := pairwiseDistinctCount_real_le_of_weaklyIncomparable h𝓔' hweak ⌊p / (p - 1)⌋₊
  rw [Nat.add_sub_cancel, Real.rpow_natCast] at hcount
  have hscaled : C * (pairwiseDistinctCount 𝓔 ⌊p / (p - 1)⌋₊ : ℝ) ≤
      (C * (4 : ℝ) ^ m) * (p / (p - 1)) ^ m := by
    have hbase : (↑⌊p / (p - 1)⌋₊ : ℝ) + 1 ≤ 2 * (p / (p - 1)) := by linarith
    calc
      _ ≤ C * ((2 : ℝ) ^ m * ((↑⌊p / (p - 1)⌋₊ : ℝ) + 1) ^ m) :=
        mul_le_mul_of_nonneg_left hcount (by linarith)
      _ ≤ C * ((2 : ℝ) ^ m * (2 * (p / (p - 1))) ^ m) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase m) (by positivity))
          (by linarith)
      _ = _ := by rw [mul_pow, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
  exact (hstrong w hw hchar D 𝓔 h𝓔 p hp f hf).trans
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hscaled) le_rfl)

/-- The Lebesgue endpoint for the same nondecreasing dyadic integer graph and
the same half-open maximal function in the slicing and counting proofs. -/
@[expose] public def MonotoneDyadicLebesgueEndpoint (d : Fin (m + 1) → ℕ) : Prop :=
  ∃ C : ℝ, ∀ (D : ∀ i, HalfOpenGrid (d i)) (Φ : (Fin m → ℤ) → ℤ),
    (∀ i, MonotoneIn Φ i) →
    Zygmund.Endpoint.Specification.LogEndpointBound volume rectangleIco
      (dyadicZygmundRectangles (fun i => (D i).toCubeGrid) Φ) C

/-- The width-count proof of the nondecreasing graph endpoint. -/
public theorem monotoneDyadicLebesgueEndpoint_counting (d : Fin (m + 1) → ℕ)
    (hm : 2 ≤ m) (hd : ∀ i, 0 < d i) : MonotoneDyadicLebesgueEndpoint d := by
  obtain ⟨C, _, he⟩ := dyadicGraphEndpointByWidth d (by omega) hd (s := 2) (A := 1) one_lt_two
  refine ⟨C, fun D Φ hΦ => ?_⟩
  have hchar : rectangularCharacteristic 2 (fun _ : Point d => (1 : ℝ)) ≤ ENNReal.ofReal 1 := by
    simpa only [ENNReal.ofReal_one] using (rectangularCharacteristic_one_le (d := d) 2)
  have h := he (fun _ => 1) isWeight_one hchar D Φ Finset.univ
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i _ => hΦ i)
    (fun i hi => False.elim (hi (Finset.mem_univ i)))
  rw [weightedMeasure_one] at h
  intro f hf lam hlam
  simpa only [Continuous.logOrliczReal, Zygmund.Endpoint.Specification.logOrlicz,
    Real.rpow_natCast, show m + 1 - 2 = m - 1 by omega] using h f hf lam hlam

/-- The slicing proof of the same nondecreasing graph endpoint. -/
public theorem monotoneDyadicLebesgueEndpoint_slicing (d : Fin (m + 1) → ℕ)
    (hm : 2 ≤ m) (hd : ∀ i, 0 < d i) : MonotoneDyadicLebesgueEndpoint d := by
  obtain ⟨C, he⟩ := Slicing.dyadicZygmundBySlicing m hm (∑ i, d i) 2 1 one_lt_two
  refine ⟨C, fun D Φ hΦ => ?_⟩
  let D' := fun i => (D i).toCubeGrid
  have hslice : Slicing.SliceCoordinateWeight (Fin.last m) 2 1 (fun _ : Point d => (1 : ℝ)) :=
    Filter.Eventually.of_forall fun _ => by
      rw [ENNReal.ofReal_one]
      exact rectangularCharacteristic_one_le 2
  have h := he d hd rfl D' Φ (Fin.last m) (Or.inl ⟨hΦ, rfl⟩) (fun _ => 1) isWeight_one hslice
  rw [weightedMeasure_one] at h
  have hcount := (Weighted.gridRectangles_countable D').mono
    (Slicing.dyadicZygmundRectangles_subset_gridRectangles D' Φ)
  exact Zygmund.Endpoint.logEndpointBound_Ico_of_Ioc Measure.AbsolutelyContinuous.rfl hcount h

/-- The sparse exponential conclusion of Rey’s conjecture by counting. This is the
distinct-label logarithmic estimate at zero extra logarithmic power. -/
public theorem weaklyIncomparableSparseByCounts (d : Fin (m + 1) → ℕ) (hm : 2 ≤ m + 1)
    (hd : ∀ i, 0 < d i) {s A : ℝ} (hs : 1 < s) :
    ∃ c : ℝ, 0 < c ∧
    ∀ (w : Point d → ℝ), IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (𝓔 : Set (Rectangle d)),
      𝓔 ⊆ halfOpenGridRectangles D → WeaklyIncomparable 𝓔 →
    ∀ G ⊆ 𝓔, ∀ η : ℝ, 0 < η → η ≤ 1 → SetSparse (weightedMeasure w) rectangleIco η G →
      let μ := weightedMeasure w
      (∫⁻ x in setShadow rectangleIco G,
        exp (ENNReal.ofReal c *
          (ENNReal.ofReal η * setOverlap rectangleIco G x) ^ (1 / (m : ℝ))) ∂μ) ≤
        ENNReal.ofReal (Real.exp 1 + 1) * μ (setShadow rectangleIco G) := by
  let B := (2 : ℝ) ^ m
  have hB : 0 < B := by positivity
  have hmR : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  obtain ⟨c, hc, hexp⟩ := Density.labelCountLogarithmicSparseExponential d hm hd
    (A := A) (B := B) (β := (m : ℝ)) (θ := 0) hs hB hmR le_rfl
  refine ⟨c, hc, ?_⟩
  intro w hw hchar D 𝓔 h𝓔 hweak G hG η hη hη1 hsp μ
  have h𝓔' : 𝓔 ⊆ gridRectangles (fun i => (D i).toCubeGrid) := h𝓔
  have hN (T : ℝ) (hT : 0 ≤ T) :
      (pairwiseDistinctCount 𝓔 ⌊T⌋₊ : ℝ) ≤ B * (1 + T) ^ (m : ℝ) *
        Real.log (Real.exp 1 + T) ^ (0 : ℝ) := by
    have h := pairwiseDistinctCount_real_le_of_weaklyIncomparable h𝓔' hweak ⌊T⌋₊
    rw [Nat.add_sub_cancel] at h
    rw [Real.rpow_zero, mul_one]
    exact h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by linarith [Nat.floor_le hT]) hmR.le) hB.le)
  have he := hexp w hw hchar D 𝓔 h𝓔 hN G hG η hη hη1 hsp
  simpa only [Density.normalizedOverlapExponential_zero_log hc hmR] using he

end Zygmund.HalfOpen
