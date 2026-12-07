module

public import Zygmund.Lacunary.Specification
public import Zygmund.Lacunary.Corner
public import Zygmund.Lacunary.Growth

open MeasureTheory
open scoped ENNReal

namespace Zygmund.Lacunary

open Zygmund.RectangleGeometry
open Zygmund.DyadicFamilies.Continuous
open Zygmund.Endpoint.Specification

private theorem lacunarySideLengths_pos {s : ℝ} (hs : 0 < s) (j : ℕ) (i : Fin 3) :
    0 < lacunarySideLengths s j i := by
  fin_cases i <;> simp [lacunarySideLengths] <;> positivity

private noncomputable def lacunaryOriginBox (s : ℝ) (hs : 0 < s) (j : ℕ) :
    Rectangle (fun _ : Fin 3 => 1) :=
  fun i => ⟨fun _ => 0, fun _ => lacunarySideLengths s j i, fun _ => lacunarySideLengths_pos hs j i⟩

private theorem lacunaryOriginBox_mem {s : ℝ} (hs : 0 < s) {j : ℕ} (hj : 1 ≤ j) :
    lacunaryOriginBox s hs j ∈ lacunaryFamily := by
  refine ⟨lacunarySideLengths s j, ⟨s, hs, j, hj, rfl⟩, ?_⟩
  intro i k
  exact sub_zero _

private theorem openRectangle_lacunaryOriginBox {s : ℝ} (hs : 0 < s) (j : ℕ) :
    openRectangle (lacunaryOriginBox s hs j) = lacunaryRectangle s j := by
  have coord (i : Fin 3) :
      finSigmaFinEquiv (n := fun _ : Fin 3 => 1) ⟨i, 0⟩ = i := by
    fin_cases i <;> rfl
  ext x
  constructor
  · intro hx
    apply Set.mem_univ_pi.2
    intro i
    have h := hx i 0
    change x (finSigmaFinEquiv (n := fun _ : Fin 3 => 1) ⟨i, 0⟩) ∈
      Set.Ioo 0 (lacunarySideLengths s j i) at h
    simpa only [coord, lacunarySideLengths] using h
  · intro hx i k
    have h := Set.mem_univ_pi.1 hx i
    change x (finSigmaFinEquiv (n := fun _ : Fin 3 => 1) ⟨i, k⟩) ∈
      Set.Ioo 0 (lacunarySideLengths s j i)
    simpa only [Fin.eq_zero k, coord, lacunarySideLengths] using h

private theorem measurableSet_testCube (N : ℕ) : MeasurableSet (testCube N) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)

private theorem ofReal_inv_two_pow (n : ℕ) :
    ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹) = ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- The disjoint corners lie in the strict level set of the maximal operator for
the translated lacunary family, at half the volume of the test cube. -/
public theorem lacunaryCube_levelSet_lower (N : ℕ) (hN : 16 ≤ N) :
    (((N / 4 + 1) * Nat.log 2 (N / 4) : ℕ) : ℝ≥0∞) / 8 ≤
      volume {x | ENNReal.ofReal (((2 : ℝ) ^ (3 * N + 1))⁻¹) <
        setAverageMaximal volume openRectangle lacunaryFamily
          ((testCube N).indicator fun _ => (1 : ℝ)) x} := by
  obtain ⟨hvolume, hcorners⟩ := corner_cube_test N hN
  rw [← hvolume]
  apply measure_mono
  intro x hx
  obtain ⟨s, j, hs, hj, hxR, havg⟩ := hcorners hx
  have hrealize := openRectangle_lacunaryOriginBox hs j
  change ENNReal.ofReal (((2 : ℝ) ^ (3 * N + 1))⁻¹) <
    setAverageMaximal volume openRectangle lacunaryFamily ((testCube N).indicator fun _ => 1) x
  rw [ofReal_inv_two_pow]
  refine havg.trans_le (le_iSup₂_of_le (lacunaryOriginBox s hs j)
    (lacunaryOriginBox_mem hs hj) (le_iSup_of_le (hrealize ▸ hxR) ?_))
  have hfun : (fun y => ENNReal.ofReal |(testCube N).indicator (fun _ => (1 : ℝ)) y|) =
      (testCube N).indicator 1 := by
    funext y
    by_cases hy : y ∈ testCube N <;> simp [hy]
  have hint :
      (∫⁻ y in lacunaryRectangle s j, (testCube N).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) y) =
        volume (testCube N ∩ lacunaryRectangle s j) := by
    rw [lintegral_indicator_one (measurableSet_testCube N),
      Measure.restrict_apply (measurableSet_testCube N)]
  change _ ≤ (∫⁻ y : Fin 3 → ℝ in openRectangle (lacunaryOriginBox s hs j),
    ENNReal.ofReal |(testCube N).indicator (fun _ => (1 : ℝ)) y|) /
    volume (openRectangle (lacunaryOriginBox s hs j))
  rw [hrealize, hfun]
  exact le_of_eq (congrArg (fun a => a / volume (lacunaryRectangle s j)) hint.symm)

private theorem lintegral_testCube (Θ : ℝ → ℝ) (hΘ₀ : Θ 0 = 0) (N : ℕ) (lam : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Θ (|(testCube N).indicator (fun _ => (1 : ℝ)) x| / lam)) =
      ENNReal.ofReal (Θ (1 / lam)) * volume (testCube N) := by
  have hfun : (fun x => ENNReal.ofReal (Θ (|(testCube N).indicator (fun _ => (1 : ℝ)) x| / lam))) =
      (testCube N).indicator (fun _ => ENNReal.ofReal (Θ (1 / lam))) := by
    funext x
    by_cases hx : x ∈ testCube N <;> simp [hx, hΘ₀]
  rw [hfun, lintegral_indicator_const (measurableSet_testCube N)]

/-- A Lebesgue weak endpoint bound for the translated lacunary family with a Young
function forces eventual domination of the iterated-logarithmic endpoint. The
proof uses monotonicity on the nonnegative axis and the value at zero. -/
public theorem lacunaryEndpoint_sharpGrowth (Θ : ℝ → ℝ) (hΘ₀ : Θ 0 = 0)
    (hΘ : MonotoneOn Θ (Set.Ici 0)) (hest : ∃ B > (0 : ℝ), LacunaryEndpointBound volume Θ B) :
    ∃ c > (0 : ℝ), ∃ t₀ : ℝ, ∀ t : ℝ, t₀ ≤ t → c * iteratedLogGrowth t ≤ Θ t := by
  obtain ⟨B, hB, hbound⟩ := hest
  apply sharpGrowth_of_cubeTests Θ hΘ B hB
  intro N hN
  let lam : ℝ := ((2 : ℝ) ^ (3 * N + 1))⁻¹
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hinv : 1 / lam = (2 : ℝ) ^ (3 * N + 1) := by simp [lam]
  have hΘN : 0 ≤ Θ ((2 : ℝ) ^ (3 * N + 1)) := by
    have ht : 0 ≤ (2 : ℝ) ^ (3 * N + 1) := by positivity
    calc
      0 = Θ 0 := hΘ₀.symm
      _ ≤ Θ ((2 : ℝ) ^ (3 * N + 1)) := hΘ le_rfl ht ht
  have hvol : volume (testCube N) = ENNReal.ofReal (((2 : ℝ) ^ (3 * N))⁻¹) :=
    (corner_geometry N hN).2.2.2.trans (ofReal_inv_two_pow _).symm
  have hloc : LocallyIntegrable ((testCube N).indicator fun _ => (1 : ℝ)) volume :=
    (locallyIntegrable_const 1).indicator (measurableSet_testCube N)
  have h := (lacunaryCube_levelSet_lower N hN).trans (hbound _ hloc lam hlam)
  change _ ≤ ENNReal.ofReal B * ∫⁻ x : Fin 3 → ℝ,
    ENNReal.ofReal (Θ (|(testCube N).indicator (fun _ => (1 : ℝ)) x| / lam)) at h
  have hcount : ENNReal.ofReal
      ((((N / 4 + 1) * Nat.log 2 (N / 4) : ℕ) : ℝ) / 8) =
        (((N / 4 + 1) * Nat.log 2 (N / 4) : ℕ) : ℝ≥0∞) / 8 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_natCast]
    norm_num
  rw [lintegral_testCube Θ hΘ₀ N lam, hinv, hvol, ← hcount, ← ENNReal.ofReal_mul hΘN,
    ← ENNReal.ofReal_mul hB.le,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB.le (mul_nonneg hΘN (by positivity)))] at h
  calc
    _ ≤ B * (Θ ((2 : ℝ) ^ (3 * N + 1)) * ((2 : ℝ) ^ (3 * N))⁻¹) := h
    _ = _ := by ring

end Zygmund.Lacunary
