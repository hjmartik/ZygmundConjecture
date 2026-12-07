module

public import Zygmund.Relabelling.Trees
public import Zygmund.DyadicGeometry.GridDescendants

/-!
# Equal best constants under two-sided relabelling (the two-sided relabelling estimate)

Apply the one-way relabelling estimate (`RelabellingTransferStatement`) in both
directions to compare the best constants.

* Each of the three estimates passes to subfamilies: the maximal function
  `M_G f = sup_{R ∈ G, x ∈ R} ⟨|f|⟩_R` increases with `G`
  (`setAverageMaximal_mono`), and the sparse overlap estimate quantifies over the finite
  sparse subfamilies of `G`. The family `𝒟_T` increases with the exponent set `T`
  (`scaleRectangles_mono`).
* If `κ(Γ) ⊆ Γ'`, a bound on `𝒟_{Γ'}` holds on `𝒟_{κ(Γ)} ⊆ 𝒟_{Γ'}`, hence on `𝒟_Γ` by
  the one-way relabelling estimate. Applying this to the two inclusions gives `twoSided_of_transfer`.
* For `Γ = V ∩ ℤᵐ` and `Γ' = AV ∩ ℤᵐ`, with `A` diagonal with positive rational
  entries, take positive integers `h, j` clearing the denominators of `A` and `A⁻¹`:
  here `h = ∏ᵢ den(Aᵢ)` and `j = ∏ᵢ num(Aᵢ)`. The relabellings `κᵢ(a) = hAᵢ a` and
  `κ'ᵢ(a) = jAᵢ⁻¹ a` multiply by positive integers and satisfy
  `hA(V ∩ ℤᵐ) ⊆ AV ∩ ℤᵐ` and `jA⁻¹(AV ∩ ℤᵐ) ⊆ V ∩ ℤᵐ` (`diagonal_of_twoSided`).
-/

open BoxIntegral MeasureTheory
open scoped ENNReal Classical

@[expose] public section

noncomputable section

namespace Zygmund.DyadicFamilies.Relabelling

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification
open Zygmund.DyadicFamilies.Continuous

/-! ## The estimates pass to subfamilies -/

section Subfamilies

variable {m : ℕ} {d : Fin m → ℕ}

/-- `𝒟_T` increases with the exponent set `T`. -/
theorem scaleRectangles_mono (D : ∀ i, CubeGrid (d i)) {T T' : Set (Fin m → ℤ)}
    (h : T ⊆ T') : _root_.Zygmund.DyadicFamilies.scaleRectangles D T ⊆ _root_.Zygmund.DyadicFamilies.scaleRectangles D T' := by
  rintro R ⟨κ, hκ, hR⟩
  exact ⟨κ, h hκ, hR⟩

/-- The maximal function increases with the family. -/
theorem setAverageMaximal_mono (μ : Measure (Point d)) (S : Rectangle d → Set (Point d))
    {G G' : Set (Rectangle d)} (h : G ⊆ G') (f : Point d → ℝ) (x : Point d) :
    setAverageMaximal μ S G f x ≤ setAverageMaximal μ S G' f x :=
  biSup_mono fun _ hR => h hR

/-- The endpoint estimate passes to subfamilies with the same constant. -/
theorem EndpointBound.mono {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)}
    {G G' : Set (Rectangle d)} (h : G ⊆ G') {α C : ℝ} (hG' : EndpointBound μ S G' α C) :
    EndpointBound μ S G α C := by
  intro f hf lam hlam
  refine le_trans (measure_mono fun x hx => ?_) (hG' f hf lam hlam)
  exact lt_of_lt_of_le hx (setAverageMaximal_mono μ S h f x)

/-- Rectangles are Borel sets. -/
theorem rectangle_measurableSet (R : Rectangle d) : MeasurableSet (rectangle R) := by
  simp only [rectangle, Set.ofPred_forall, Set.ofPred_and]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    (measurableSet_lt measurable_const (measurable_pi_apply _)).inter
      (measurableSet_le (measurable_pi_apply _) measurable_const)

/-- A family `𝒟_T` of grid rectangles is countable, since each grid has countably many
cubes. -/
theorem scaleRectangles_countable (D : ∀ i, CubeGrid (d i)) (T : Set (Fin m → ℤ)) :
    (_root_.Zygmund.DyadicFamilies.scaleRectangles D T).Countable := by
  have hS : {R : Rectangle d | ∀ i, R i ∈ ⋃ n : ℤ, (D i).cubesAtGeneration n}.Countable :=
    Set.countable_pi fun i => (D i).countable_all_cubes
  refine hS.mono ?_
  rintro R ⟨κ, -, hR⟩ i
  exact Set.mem_iUnion.mpr ⟨-κ i, by simpa using hR i⟩

/-- For a countable family the maximal function is measurable: it is the supremum of the
countably many functions `⟨|f|⟩_R 1_R`. -/
theorem measurable_setAverageMaximal {G : Set (Rectangle d)} (hG : G.Countable)
    (f : Point d → ℝ) : Measurable (setAverageMaximal volume rectangle G f) := by
  unfold setAverageMaximal
  refine Measurable.biSup _ hG fun R _ => ?_
  have hind : (fun x => ⨆ (_ : x ∈ rectangle R),
      (∫⁻ y in rectangle R, ENNReal.ofReal |f y|) / volume (rectangle R)) =
      (rectangle R).indicator
        (fun _ => (∫⁻ y in rectangle R, ENNReal.ofReal |f y|) / volume (rectangle R)) := by
    funext x
    by_cases hx : x ∈ rectangle R <;> simp [hx]
  rw [hind]
  exact measurable_const.indicator (rectangle_measurableSet R)

/-- The `L^p` bound passes to subfamilies of a countable family with the same constant.
Countability makes the maximal function of the smaller family measurable, as the
monotonicity of `eLpNorm` requires. -/
theorem LpMaximalBound.mono {G G' : Set (Rectangle d)} (hG' : G'.Countable) (h : G ⊆ G')
    {p C : ℝ} (hb : LpMaximalBound G' p C) : LpMaximalBound G p C := by
  intro f hf
  refine le_trans (eLpNorm_mono_eNorm
    (measurable_setAverageMaximal (hG'.mono h) f).aestronglyMeasurable fun x => ?_) (hb f hf)
  simpa only [eNorm_eq_self] using setAverageMaximal_mono volume rectangle h f x

/-- The sparse overlap estimate passes to subfamilies with the same constant. -/
theorem SparseOverlapBound.mono {G G' : Set (Rectangle d)} (h : G ⊆ G') {eta : ℝ}
    {ω : ℝ≥0∞ → ℝ≥0∞} {C : ℝ} (hG' : SparseOverlapBound G' eta ω C) :
    SparseOverlapBound G eta ω C :=
  fun H hH hfin hsp => hG' H (hH.trans h) hfin hsp

end Subfamilies

/-! ## The two-sided relabelling estimate -/

/-- One direction of the two-sided relabelling estimate: if `κ(Γ) ⊆ Γ'`, each estimate on `𝒟_{Γ'}` holds on
`𝒟_{κ(Γ)}` and therefore, by the one-way relabelling estimate, on `𝒟_Γ` with the same constant. -/
theorem transfer_of_subset (h : RelabellingTransferStatement) {m : ℕ} {d : Fin m → ℕ}
    (hd : ∀ i, 0 < d i) (D : ∀ i, CubeGrid (d i)) {Γ Γ' : Set (Fin m → ℤ)}
    {κ : Fin m → ℤ → ℤ} (hκ : ∀ i, StrictMono (κ i)) (hsub : relabelTuple κ '' Γ ⊆ Γ') :
    (∀ α C : ℝ,
      EndpointBound volume rectangle (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ') α C →
        EndpointBound volume rectangle (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) α C) ∧
    (∀ p C : ℝ, 1 < p →
      LpMaximalBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ') p C →
        LpMaximalBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) p C) ∧
    (∀ (eta : ℝ) (ω : ℝ≥0∞ → ℝ≥0∞) (C : ℝ), 0 < eta → eta ≤ 1 →
      SparseOverlapBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ') eta ω C →
        SparseOverlapBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) eta ω C) := by
  obtain ⟨h1, h2, h3⟩ := h m d hd D Γ κ hκ
  have hmono := scaleRectangles_mono D hsub
  exact ⟨fun α C hb => h1 α C (EndpointBound.mono hmono hb),
    fun p C hp hb => h2 p C hp (LpMaximalBound.mono (scaleRectangles_countable D Γ') hmono hb),
    fun eta ω C he he1 hb => h3 eta ω C he he1 (SparseOverlapBound.mono hmono hb)⟩

/-- **The two-sided relabelling estimate**, first assertion, from the one-way relabelling estimate: apply the one-way relabelling estimate to the
two inclusions `κ(Γ) ⊆ Γ'` and `κ'(Γ') ⊆ Γ`. -/
theorem twoSided_of_transfer (h : RelabellingTransferStatement) :
    TwoSidedRelabellingStatement := by
  intro m d hd D Γ Γ' κ κ' hκ hκ' hsub hsub'
  obtain ⟨a1, a2, a3⟩ := transfer_of_subset h hd D hκ hsub
  obtain ⟨b1, b2, b3⟩ := transfer_of_subset h hd D hκ' hsub'
  exact ⟨fun α C => ⟨b1 α C, a1 α C⟩, fun p C hp => ⟨b2 p C hp, a2 p C hp⟩,
    fun eta ω C he he1 => ⟨b3 eta ω C he he1, a3 eta ω C he he1⟩⟩

/-! ## Diagonal rational relabellings -/

section Diagonal

variable {m : ℕ}

/-- `num(Aᵢ) ∏_{j ≠ i} den(Aⱼ) = Aᵢ ∏ⱼ den(Aⱼ)`: multiplication by `h = ∏ⱼ den(Aⱼ)` clears
the denominators of `A`. -/
theorem num_mul_prod_den (A : Fin m → ℚ) (i : Fin m) :
    (((A i).num * ∏ j ∈ Finset.univ.erase i, ((A j).den : ℤ) : ℤ) : ℚ) =
      A i * ∏ j, ((A j).den : ℚ) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun j => ((A j).den : ℚ)) (Finset.mem_univ i)]
  push_cast
  rw [← mul_assoc, Rat.mul_den_eq_num]

/-- `den(Aᵢ) ∏_{j ≠ i} num(Aⱼ) = Aᵢ⁻¹ ∏ⱼ num(Aⱼ)`: multiplication by `j = ∏ⱼ num(Aⱼ)`
clears the denominators of `A⁻¹`. -/
theorem den_mul_prod_num (A : Fin m → ℚ) (hA : ∀ i, 0 < A i) (i : Fin m) :
    ((((A i).den : ℤ) * ∏ j ∈ Finset.univ.erase i, (A j).num : ℤ) : ℚ) =
      (A i)⁻¹ * ∏ j, ((A j).num : ℚ) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun j => ((A j).num : ℚ)) (Finset.mem_univ i)]
  have hnum : ((A i).num : ℚ) ≠ 0 := by
    exact_mod_cast (Rat.num_pos.2 (hA i)).ne'
  have hAi : (A i)⁻¹ * ((A i).num : ℚ) = (A i).den := by
    rw [inv_mul_eq_iff_eq_mul₀ (hA i).ne']
    exact (Rat.mul_den_eq_num (A i)).symm
  push_cast
  rw [← mul_assoc, hAi]

/-- **The two-sided relabelling estimate**, second assertion, from the first: for a linear subspace `V` and a
diagonal `A` with positive rational entries, `κᵢ(a) = hAᵢ a` and `κ'ᵢ(a) = jAᵢ⁻¹ a`
satisfy `hA(V ∩ ℤᵐ) ⊆ AV ∩ ℤᵐ` and `jA⁻¹(AV ∩ ℤᵐ) ⊆ V ∩ ℤᵐ`. -/
theorem diagonal_of_twoSided (h : TwoSidedRelabellingStatement) :
    DiagonalRelabellingStatement := by
  intro m d hd D V A hA
  -- the integer factors `hAᵢ` and `jAᵢ⁻¹`
  set N : Fin m → ℤ := fun i => (A i).num * ∏ j ∈ Finset.univ.erase i, ((A j).den : ℤ)
    with hNdef
  set N' : Fin m → ℤ := fun i => ((A i).den : ℤ) * ∏ j ∈ Finset.univ.erase i, (A j).num
    with hN'def
  have hnum : ∀ j, 0 < (A j).num := fun j => Rat.num_pos.2 (hA j)
  have hN : ∀ i, 0 < N i := fun i =>
    mul_pos (hnum i) (Finset.prod_pos fun j _ => by exact_mod_cast (A j).den_pos)
  have hN' : ∀ i, 0 < N' i := fun i =>
    mul_pos (by exact_mod_cast (A i).den_pos) (Finset.prod_pos fun j _ => hnum j)
  -- the factors in real form
  have hNr : ∀ i, (N i : ℝ) = (A i : ℝ) * ∏ j, ((A j).den : ℝ) := by
    intro i
    have := congrArg (fun q : ℚ => (q : ℝ)) (num_mul_prod_den A i)
    push_cast at this
    simpa [hNdef] using this
  have hN'r : ∀ i, (N' i : ℝ) = (A i : ℝ)⁻¹ * ∏ j, ((A j).num : ℝ) := by
    intro i
    have := congrArg (fun q : ℚ => (q : ℝ)) (den_mul_prod_num A hA i)
    push_cast at this
    simpa [hN'def] using this
  refine h m d hd D _ _ (fun i a => N i * a) (fun i a => N' i * a)
    (fun i => strictMono_mul_left_of_pos (hN i)) (fun i => strictMono_mul_left_of_pos (hN' i))
    ?_ ?_
  · -- `hA(V ∩ ℤᵐ) ⊆ AV ∩ ℤᵐ`, with witness `h • k ∈ V`
    rintro _ ⟨k, hk, rfl⟩
    refine ⟨(∏ j, ((A j).den : ℝ)) • (fun i => (k i : ℝ)), V.smul_mem _ hk, fun i => ?_⟩
    simp only [relabelTuple, Int.cast_mul, hNr, Pi.smul_apply, smul_eq_mul]
    ring
  · -- `jA⁻¹(AV ∩ ℤᵐ) ⊆ V ∩ ℤᵐ`, since `jA⁻¹(Av) = j • v`
    rintro _ ⟨k, ⟨v, hv, hkv⟩, rfl⟩
    have hAr : ∀ i, (A i : ℝ) ≠ 0 := fun i => by exact_mod_cast (hA i).ne'
    have heq : (fun i => ((relabelTuple (fun i a => N' i * a) k i : ℤ) : ℝ)) =
        (∏ j, ((A j).num : ℝ)) • v := by
      funext i
      simp only [relabelTuple, Int.cast_mul, hN'r, hkv i, Pi.smul_apply, smul_eq_mul]
      field_simp [hAr i]
    show (fun i => ((relabelTuple (fun i a => N' i * a) k i : ℤ) : ℝ)) ∈ V
    rw [heq]
    exact V.smul_mem _ hv

end Diagonal

end Zygmund.DyadicFamilies.Relabelling
