module

import Zygmund.Proofs.GridConversions
public import Zygmund.Specification.Slicing
public import Zygmund.Proofs.RectangularCharacteristic
import Zygmund.Proofs.Geometry.MonotoneGraphs
import Zygmund.Proofs.Maximal.FixedFamily
import Zygmund.FixedFamily.Forward
import Zygmund.FixedFamily.Exhaustion.StrongRange
import Zygmund.Continuous.Comparison
import Zygmund.Slicing.IndependentSideEndpoint
import Zygmund.Slicing.SingletonSignEndpoint
import Zygmund.ChangeOfMeasure.EndpointWeights

/-! # Half-open slicing and the slice-weight estimates -/

open MeasureTheory
open scoped BigOperators Classical ENNReal

namespace Zygmund.Proofs

open Zygmund.Specification

private theorem sliceApBoundAt_eq {n : ℕ} {d : Fin (n + 1) → ℕ} {j : Fin (n + 1)}
    {s A : ℝ} {w : Point d → ℝ} (hw : SliceApBoundAt j s A w) :
    Zygmund.DyadicFamilies.Slicing.SliceCoordinateWeight j s A w := by
  filter_upwards [hw] with t ht
  exact (rectangularCharacteristic_eq_library _ _).ge.trans ht

private theorem signedIco_to_pattern {n : ℕ} {d : Fin n → ℕ} {P : Set (Fin n)}
    {E : Set (Rectangle d)} (hP : P.Nonempty) (hPc : Pᶜ.Nonempty)
    (h : SignedWeaklyIncomparable E P) :
    Zygmund.DyadicFamilies.Slicing.SignedWeaklyIncomparable P E :=
  Zygmund.SingletonSlices.signedWeaklyIncomparable_iff_excludes.mpr
    ⟨hP, hPc, fun I hI J hJ hinter hpat => h ⟨I, hI, J, hJ, hinter, hpat.1, hpat.2⟩⟩

/-- The Córdoba–Fefferman selection for a finite half-open family. -/
public theorem orderedSliceSelection : OrderedSliceSelection := by
  intro n hn d hd D F hF hFD
  obtain ⟨G, hGF, hinc, hsp, hs⟩ :=
    Zygmund.SingletonSlices.orderedSliceSelection n hn d hd
      (fun i => (D i).toProofGrid.toCubeGrid)
      (fun i => ⟨(D i).pairwise_disjoint, (D i).covers, (D i).nested⟩) F hF hFD
  exact ⟨G, hGF, Zygmund.DyadicFamilies.incomparable_iff_rectangleIco.mp hinc, hsp, hs⟩

/-- Slicing a family with the last coordinate alone in its sign group leaves weak incomparability. -/
public theorem weakIncomparabilityOfSlices : WeakIncomparabilityOfSlices := by
  intro n hn d _ D E hE hsign G hGE hG t
  have hne : ({Fin.last n}ᶜ : Set (Fin (n + 1))).Nonempty :=
    ⟨(⟨0, hn⟩ : Fin n).castSucc, Fin.castSucc_ne_last _⟩
  have hsig := signedIco_to_pattern hne (by simp) hsign
  have h := Zygmund.SingletonSlices.weaklyIncomparable_sliceFamilyIco hn
    (D := fun i => (D i).toProofGrid.toCubeGrid)
    (fun i => ⟨(D i).pairwise_disjoint, (D i).covers, (D i).nested⟩) hE hsig hGE
    (Zygmund.DyadicFamilies.incomparable_iff_rectangleIco.mpr hG) t
  intro R hR S hS hrs
  exact h R hR S hS fun i =>
    (Zygmund.SingletonSlices.coe_ssubset_coe_iff_cubeIco_ssubset).mpr (hrs i)

/-- The half-open singleton endpoint obtained by integrating the overlap moments
of the selected slices, in the notation of the public corollaries. -/
private theorem singletonEndpointFromSliceMoments : SingletonSignedEndpoint := by
  intro n N hn s A hs
  obtain ⟨C, hend⟩ := Zygmund.SingletonSlices.weightedDyadicZygmundEndpoint n hn N s A hs
  refine ⟨max C 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro d hd hN D j P hj E hE hsign w hw hslices
  have hother : ({j}ᶜ : Set (Fin (n + 1))).Nonempty :=
    ⟨j.succAbove ⟨0, by omega⟩, Fin.succAbove_ne _ _⟩
  have hsign' : Zygmund.DyadicFamilies.Slicing.SignedWeaklyIncomparable {j} E ∨
      Zygmund.DyadicFamilies.Slicing.SignedWeaklyIncomparable ({j}ᶜ) E := by
    rcases hj with rfl | hj
    · exact Or.inl (signedIco_to_pattern (Set.singleton_nonempty _) hother hsign)
    · have hneg : SignedWeaklyIncomparable E ({j}ᶜ) := by rwa [← hj, compl_compl]
      exact Or.inr (signedIco_to_pattern hother (by simp) hneg)
  have h := hend d hd hN j (fun i => (D i).toProofGrid.toCubeGrid)
    (fun i => ⟨(D i).pairwise_disjoint, (D i).covers, (D i).nested⟩)
    w hw.2 hw.1 (sliceApBoundAt_eq hslices) E hE hsign'
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  intro f hf a ha
  exact (h f hf a ha).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl)

/-- The weighted dyadic graph corollary of the singleton endpoint. -/
public theorem dyadicGraphSlicingEndpoint : DyadicGraphSlicingEndpoint := by
  intro n N hn s A hs
  obtain ⟨C, hC, hend⟩ := singletonEndpointFromSliceMoments n N hn s A hs
  refine ⟨C, hC, ?_⟩
  intro d hd hN D j Φ hmono hanti w hw hslice
  have hgrid : dyadicZygmundRectangles D Φ ⊆ halfOpenGridRectangles D := by
    rintro R ⟨k, _, hR⟩ i
    exact ⟨k i, hR i⟩
  by_cases hj : j = Fin.last n
  · subst j
    have hsign := (monotoneGraphExcludesPattern n (by omega) Set.univ).2.2 d hd D Φ
      (fun i _ => hmono i (Or.inl rfl)) (by simp)
    have hcoords : positiveGraphCoordinates (Set.univ : Set (Fin n)) = {Fin.last n}ᶜ := by
      ext i
      exact Fin.lastCases (by simp [positiveGraphCoordinates])
        (fun k => by simp [positiveGraphCoordinates]) i
    rw [hcoords] at hsign
    exact hend d hd hN D _ _ (Or.inr (compl_compl _)) _ hgrid hsign w hw hslice
  · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hj
    have hsign := (monotoneGraphExcludesPattern n (by omega) {i}).2.2 d hd D Φ
      (fun k hk => hmono k (Or.inr (congrArg Fin.castSucc (Set.mem_singleton_iff.mp hk))))
      (fun k hk => hanti k hj (fun he => hk (Fin.castSucc_injective _ he)))
    exact hend d hd hN D i.castSucc {i.castSucc} (Or.inl rfl) _ hgrid
      (by simpa only [positiveGraphCoordinates, Set.image_singleton] using hsign) w hw hslice

/-- The sparse overlap corollary under the complementary slice weight condition. -/
public theorem singletonSignedSparseOverlap : SingletonSignedSparseOverlap := by
  intro n N hn s A hs
  obtain ⟨C, hC, hend⟩ := singletonEndpointFromSliceMoments n N hn s A hs
  obtain ⟨K, hK, hstrong⟩ := Supporting.endpointToStrong (n - 1 : ℕ) (Nat.cast_nonneg _)
  let B := K * max C 1
  have hB : 0 < B := mul_pos hK (zero_lt_one.trans_le (le_max_right _ _))
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  refine ⟨(1 / 2) * (Real.exp 1 * B) ^ (-(1 / (n : ℝ))), Real.exp 1 + 1,
    by positivity, by positivity, ?_⟩
  intro d hd hN D j P hj E hE hsign w hw hslice η hη hη₁
  let : IsLocallyFiniteMeasure (weightedMeasure w) :=
    Zygmund.DyadicFamilies.Continuous.isLocallyFiniteMeasure_weightedMeasure hw.1
  have hfamily : FixedRectangleFamily rectangleIco E := by
    refine Or.inl ⟨(Zygmund.DyadicFamilies.FixedFamily.gridRectangles_countable
      (fun i => (D i).toProofGrid.toCubeGrid)).mono hE, fun R _ => ?_⟩
    exact ⟨Zygmund.DyadicFamilies.FixedFamily.measurableSet_rectangleIco R,
      fun _ hx i k => ⟨(hx i k).1.le, (hx i k).2⟩,
      fun _ hx i k => ⟨(hx i k).1, (hx i k).2.le⟩⟩
  have hEnd := hend d hd hN D j P hj E hE hsign w hw hslice
  -- Endpoint power n - 1 gives strong power n, uniformly in p.
  have hLp : StrongEstimate (weightedMeasure w) rectangleIco E n B := by
    intro p hp _
    have h := hstrong _ _ _ hfamily C hC hEnd p hp
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_add_cancel] at h
    apply Zygmund.DyadicFamilies.HalfOpen.Exhaustion.StrongRange.strongBound_const_mono _ h
    have hpower : C ^ (1 / p) ≤ max C 1 := by
      rcases le_total C 1 with h | h
      · exact (Real.rpow_le_one hC.le h (by positivity)).trans (le_max_right _ _)
      · simpa only [Real.rpow_one, max_eq_left h] using
          Real.rpow_le_rpow_of_exponent_le h ((div_le_one (zero_lt_one.trans hp)).mpr hp.le)
    dsimp only [B]
    gcongr
  exact (Supporting.strongToSparseOverlap _ _ _ hfamily n B hnpos.le hB hLp η hη hη₁).2 hnpos

/-- The slice endpoint when all cubes of the last grid are allowed. -/
public theorem independentFactorEndpoint : IndependentFactorEndpoint := by
  intro n N hn s A B β hs _ hβ
  obtain ⟨C, hC⟩ := Zygmund.SingletonSlices.independentSideEndpoint n hn N s A B β hs hβ
  refine ⟨max C 1, lt_max_of_lt_right zero_lt_one, ?_⟩
  intro d hd hN D E hE hstr w hw hslice
  have hs' : Zygmund.Endpoint.Specification.SliceApBound s A w := by
    filter_upwards [hslice] with t ht
    exact Zygmund.Endpoint.apBound_iff_characteristic.mpr
      ((rectangularCharacteristic_eq_library _ _).ge.trans ht)
  have hfamily : independentLastRectangles E (⋃ l, (D (Fin.last n)).cubes l) =
      Zygmund.SingletonSlices.independentSideFamily E
        (D (Fin.last n)).toProofGrid.toCubeGrid := by
    ext R
    exact and_congr_right fun _ => Set.mem_iUnion
  rw [hfamily]
  intro f hf a ha
  exact (hC d hd hN (fun i => (D i).toProofGrid.toCubeGrid)
    (fun i => ⟨(D i).pairwise_disjoint, (D i).covers, (D i).nested⟩)
    E hE hstr w hw.2 hw.1 hs' f hf a ha).trans
    (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl)

end Zygmund.Proofs
