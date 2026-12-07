module

public import Zygmund.Slicing.Statements
public import Zygmund.Weights.StrongMaximal
import Zygmund.Counting.FiniteFamilies.Density
import Zygmund.DependentSides.IndependentSide.Slices

/-! The ordinary characteristic on a coordinate fibre. Keep the selected
coordinate as one factor and group all complementary coordinates into a second
factor. A cube in the second factor splits into cubes in the original blocks. -/

open BoxIntegral MeasureTheory Set
open scoped ENNReal

namespace Zygmund.HalfOpen.Fibre

open _root_.Zygmund.RectangleGeometry Weighted
open _root_.Zygmund.DyadicFamilies.LabelCounting (block_apply oneFactorEquiv block_oneFactorEquiv
  measurePreserving_oneFactorEquiv preimage_rectangle_oneFactorEquiv
  continuous_oneFactorEquiv)

variable {n : ℕ} {d : Fin (n + 1) → ℕ}

private abbrev complementDims (i : Fin (n + 1)) : Fin n → ℕ :=
  fun j => d (i.succAbove j)

private abbrev twoBlockDims (i : Fin (n + 1)) : Fin 2 → ℕ :=
  Fin.cases (d i) fun _ => ∑ j, complementDims (d := d) i j

private abbrev leftDims (i : Fin (n + 1)) : Fin 1 → ℕ :=
  fun j => twoBlockDims (d := d) i j.castSucc

private def regroupIndex (i : Fin (n + 1)) :
    (Σ k, Fin (d k)) → (Σ k, Fin (twoBlockDims (d := d) i k)) :=
  fun q => Fin.insertNth (α := fun k => Fin (d k) →
        (Σ l, Fin (twoBlockDims (d := d) i l))) i
    (fun j => ⟨0, j⟩)
    (fun k j => ⟨Fin.last 1, finSigmaFinEquiv (n := complementDims i) ⟨k, j⟩⟩)
    q.1 q.2

private theorem regroupIndex_chosen (i : Fin (n + 1)) (j : Fin (d i)) :
    regroupIndex i ⟨i, j⟩ = ⟨0, j⟩ := by
  unfold regroupIndex
  rw [Fin.insertNth_apply_same]

private theorem regroupIndex_other (i : Fin (n + 1)) (k : Fin n)
    (j : Fin (d (i.succAbove k))) :
    regroupIndex i ⟨i.succAbove k, j⟩ =
      ⟨Fin.last 1, finSigmaFinEquiv (n := complementDims i) ⟨k, j⟩⟩ := by
  unfold regroupIndex
  rw [Fin.insertNth_apply_succAbove]

private theorem regroupIndex_bijective (i : Fin (n + 1)) :
    Function.Bijective (regroupIndex (d := d) i) := by
  constructor
  · have hi : ∀ k : Fin (n + 1), ∀ j : Fin (d k),
        ∀ l : Fin (n + 1), ∀ q : Fin (d l),
        regroupIndex i ⟨k, j⟩ = regroupIndex i ⟨l, q⟩ →
          (⟨k, j⟩ : Σ l, Fin (d l)) = ⟨l, q⟩ := by
      rw [Fin.forall_iff_succAbove i]
      constructor
      · intro j
        rw [Fin.forall_iff_succAbove i]
        constructor
        · intro q h
          simp only [regroupIndex_chosen, Sigma.mk.injEq, heq_eq_eq, true_and] at h ⊢
          exact eq_of_heq (Sigma.mk.inj h).2
        · intro l q h
          have h' := congrArg Sigma.fst h
          simp only [regroupIndex_chosen, regroupIndex_other] at h'
          exact ((by decide : (0 : Fin 2) ≠ Fin.last 1) h').elim
      · intro k j
        rw [Fin.forall_iff_succAbove i]
        constructor
        · intro q h
          have h' := congrArg Sigma.fst h
          simp only [regroupIndex_chosen, regroupIndex_other] at h'
          exact ((by decide : (Fin.last 1 : Fin 2) ≠ 0) h').elim
        · intro l q h
          rw [regroupIndex_other, regroupIndex_other] at h
          have h' : (⟨k, j⟩ : Σ u, Fin (complementDims i u)) = ⟨l, q⟩ :=
            finSigmaFinEquiv.injective (eq_of_heq (Sigma.mk.inj h).2)
          exact congrArg (fun p : (Σ u, Fin (complementDims i u)) => (⟨i.succAbove p.1, p.2⟩ :
            Σ u, Fin (d u))) h'
    rintro ⟨k, j⟩ ⟨l, q⟩
    exact hi k j l q
  · rintro ⟨k, j⟩
    induction k using Fin.lastCases with
    | last =>
      obtain ⟨⟨l, q⟩, rfl⟩ := (finSigmaFinEquiv (n := complementDims i)).surjective j
      exact ⟨⟨i.succAbove l, q⟩, regroupIndex_other i l q⟩
    | cast k =>
      have hk : k = 0 := Subsingleton.elim _ _
      subst k
      exact ⟨⟨i, j⟩, regroupIndex_chosen i j⟩

private noncomputable def regroupScalar (i : Fin (n + 1)) :
    Fin (∑ j, d j) ≃ Fin (∑ j, twoBlockDims (d := d) i j) :=
  finSigmaFinEquiv.symm.trans ((Equiv.ofBijective _ (regroupIndex_bijective i)).trans finSigmaFinEquiv)

private noncomputable def ungroupPoint (i : Fin (n + 1)) :
    Point (twoBlockDims (d := d) i) ≃ᵐ Point d :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) (regroupScalar i).symm

private theorem measurePreserving_ungroupPoint (i : Fin (n + 1)) :
    MeasurePreserving (ungroupPoint (d := d) i) volume volume :=
  volume_measurePreserving_piCongrLeft (fun _ => ℝ) (regroupScalar i).symm

private theorem ungroupPoint_eq (i : Fin (n + 1))
    (x : Point (twoBlockDims (d := d) i)) (q : Σ k, Fin (d k)) :
    ungroupPoint i x (finSigmaFinEquiv q) = x (finSigmaFinEquiv (regroupIndex i q)) := by
  let k := finSigmaFinEquiv (n := d) q
  have h := MeasurableEquiv.piCongrLeft_apply_apply (regroupScalar i).symm
    (β := fun _ : Fin (∑ j, d j) => ℝ) x ((regroupScalar i) k)
  rw [Equiv.symm_apply_apply] at h
  have hk : regroupScalar i k = finSigmaFinEquiv (regroupIndex i q) := by
    simp only [regroupScalar, Equiv.trans_apply, k, Equiv.symm_apply_apply, Equiv.ofBijective_apply]
  exact h.trans (congrArg x hk)

private theorem ungroupPoint_chosen (i : Fin (n + 1))
    (x : Point (twoBlockDims (d := d) i)) (j : Fin (d i)) :
    ungroupPoint i x (finSigmaFinEquiv (n := d) ⟨i, j⟩) =
      x (finSigmaFinEquiv (n := twoBlockDims i) ⟨0, j⟩) :=
  (ungroupPoint_eq i x ⟨i, j⟩).trans (congrArg (fun q => x (finSigmaFinEquiv q))
    (regroupIndex_chosen i j))

private theorem ungroupPoint_other (i : Fin (n + 1))
    (x : Point (twoBlockDims (d := d) i)) (k : Fin n) (j : Fin (d (i.succAbove k))) :
    ungroupPoint i x (finSigmaFinEquiv (n := d) ⟨i.succAbove k, j⟩) =
      x (finSigmaFinEquiv (n := twoBlockDims i)
        ⟨Fin.last 1, finSigmaFinEquiv (n := complementDims i) ⟨k, j⟩⟩) :=
  (ungroupPoint_eq i x ⟨i.succAbove k, j⟩).trans (congrArg (fun q => x (finSigmaFinEquiv q))
    (regroupIndex_other i k j))

private theorem continuous_ungroupPoint (i : Fin (n + 1)) :
    Continuous (ungroupPoint (d := d) i) := by
  refine continuous_pi fun l => ?_
  obtain ⟨⟨k, j⟩, rfl⟩ := (finSigmaFinEquiv (n := d)).surjective l
  suffices h : ∀ k : Fin (n + 1), ∀ j : Fin (d k),
      Continuous (fun x => ungroupPoint i x (finSigmaFinEquiv (n := d) ⟨k, j⟩)) from h k j
  rw [Fin.forall_iff_succAbove i]
  constructor
  · intro j
    simp only [ungroupPoint_chosen]
    exact continuous_apply _
  · intro k j
    simp only [ungroupPoint_other]
    exact continuous_apply _

private def splitComplementBox (i : Fin (n + 1))
    (Q : Box (Fin (∑ j, complementDims (d := d) i j))) (k : Fin n) :
    Box (Fin (d (i.succAbove k))) where
  lower j := Q.lower (finSigmaFinEquiv (n := complementDims i) ⟨k, j⟩)
  upper j := Q.upper (finSigmaFinEquiv (n := complementDims i) ⟨k, j⟩)
  lower_lt_upper j := Q.lower_lt_upper (finSigmaFinEquiv (n := complementDims i) ⟨k, j⟩)

private def ungroupRectangle (i : Fin (n + 1)) (R : Rectangle (twoBlockDims (d := d) i)) :
    Rectangle d :=
  Fin.insertNth (α := fun j => Box (Fin (d j))) i (R 0) (splitComplementBox i (R (Fin.last 1)))

private theorem ungroupRectangle_chosen (i : Fin (n + 1))
    (R : Rectangle (twoBlockDims (d := d) i)) : ungroupRectangle i R i = R 0 :=
  Fin.insertNth_apply_same (α := fun j => Box (Fin (d j))) i _ _

private theorem ungroupRectangle_other (i : Fin (n + 1))
    (R : Rectangle (twoBlockDims (d := d) i)) (k : Fin n) :
    ungroupRectangle i R (i.succAbove k) = splitComplementBox i (R (Fin.last 1)) k :=
  Fin.insertNth_apply_succAbove (α := fun j => Box (Fin (d j))) i _ _ k

private theorem ungroupRectangle_cube (i : Fin (n + 1))
    {R : Rectangle (twoBlockDims (d := d) i)} (hR : R ∈ cubeRectangles _) :
    ungroupRectangle i R ∈ cubeRectangles d := by
  simp only [cubeRectangles, mem_ofPred_eq] at hR ⊢
  rw [Fin.forall_iff_succAbove i]
  constructor
  · intro j j'
    simpa only [ungroupRectangle_chosen] using hR 0 j j'
  · intro k j j'
    simpa only [ungroupRectangle_other, splitComplementBox] using
      hR (Fin.last 1) (finSigmaFinEquiv (n := complementDims i) ⟨k, j⟩)
        (finSigmaFinEquiv (n := complementDims i) ⟨k, j'⟩)

private theorem ungroupPoint_preimage (i : Fin (n + 1))
    (R : Rectangle (twoBlockDims (d := d) i)) :
    ungroupPoint i ⁻¹' rectangle (ungroupRectangle i R) = rectangle R := by
  ext x
  simp only [mem_preimage, rectangle, mem_ofPred_eq]
  rw [Fin.forall_iff_succAbove i, Fin.forall_fin_two]
  simp only [ungroupRectangle_chosen, ungroupRectangle_other,
    splitComplementBox, ungroupPoint_chosen, ungroupPoint_other]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h j
    obtain ⟨⟨k, l⟩, rfl⟩ := (finSigmaFinEquiv (n := complementDims i)).surjective j
    exact h k l
  · intro h k l
    exact h (finSigmaFinEquiv (n := complementDims i) ⟨k, l⟩)

private theorem measureAverage_ungroupPoint (i : Fin (n + 1))
    (R : Rectangle (twoBlockDims (d := d) i)) (F : Point d → ℝ≥0∞) :
    measureAverage volume R (fun x => F (ungroupPoint i x)) =
      measureAverage volume (ungroupRectangle i R) F := by
  let e := ungroupPoint (d := d) i
  have hpres := measurePreserving_ungroupPoint (d := d) i
  unfold measureAverage
  rw [← ungroupPoint_preimage i R]
  congr 1
  · exact hpres.setLIntegral_comp_preimage_emb e.measurableEmbedding F _
  · exact hpres.measure_preimage (measurableSet_rectangle _).nullMeasurableSet

private theorem groupedWeight (i : Fin (n + 1)) {w : Point d → ℝ} (hw : IsWeight w) :
    IsWeight (fun x => w (ungroupPoint i x)) := by
  refine ⟨fun x => hw.1 _, (locallyIntegrable_iff).2 fun K hK => ?_⟩
  let e := ungroupPoint (d := d) i
  have hpres := measurePreserving_ungroupPoint (d := d) i
  have hK' := hK.image (continuous_ungroupPoint i)
  have hint := hw.2.integrableOn_isCompact hK'
  rw [← hpres.integrableOn_comp_preimage e.measurableEmbedding, preimage_image_eq _ e.injective] at hint
  exact hint

private theorem groupedCharacteristic (i : Fin (n + 1)) (w : Point d → ℝ) (s : ℝ) :
    rectangularCharacteristic s (fun x => w (ungroupPoint i x)) ≤
      rectangularCharacteristic s w := by
  unfold rectangularCharacteristic
  refine iSup₂_le fun R hR => ?_
  rw [measureAverage_ungroupPoint (d := d) i R (fun x => ENNReal.ofReal (w x)),
    measureAverage_ungroupPoint (d := d) i R (fun x => ENNReal.ofReal (w x ^ (-(s - 1)⁻¹)))]
  exact le_iSup₂_of_le (ungroupRectangle i R) (ungroupRectangle_cube i hR) le_rfl

private theorem measureAverage_oneFactor {b : Fin 1 → ℕ} (R : Rectangle b) (F : Point b → ℝ≥0∞) :
    measureAverage volume R F =
      Weighted.cubeAverage volume (R 0) (fun y => F (oneFactorEquiv b y)) := by
  let e := oneFactorEquiv b
  have hpres := measurePreserving_oneFactorEquiv (d := b)
  unfold measureAverage Weighted.cubeAverage
  rw [← preimage_rectangle_oneFactorEquiv R]
  congr 1
  · exact (hpres.setLIntegral_comp_preimage_emb e.measurableEmbedding F _).symm
  · exact (hpres.measure_preimage (measurableSet_rectangle _).nullMeasurableSet).symm

private theorem oneFactor_weight_preimage {b : Fin 1 → ℕ} {v : Point b → ℝ}
    (hv : LocallyIntegrable v volume) :
    LocallyIntegrable (v ∘ oneFactorEquiv b) volume := by
  refine (locallyIntegrable_iff).2 fun K hK => ?_
  let e := oneFactorEquiv b
  have hint := hv.integrableOn_isCompact (hK.image (continuous_oneFactorEquiv (d := b)))
  rw [← (measurePreserving_oneFactorEquiv (d := b)).integrableOn_comp_preimage
    e.measurableEmbedding, preimage_image_eq _ e.injective] at hint
  exact hint

private theorem oneFactor_apply_scalar {b : Fin 1 → ℕ} (y : Fin (b 0) → ℝ) (j : Fin (b 0)) :
    oneFactorEquiv b y (finSigmaFinEquiv (n := b) ⟨0, j⟩) = y j := by
  have h := congrFun (block_oneFactorEquiv y) j
  simpa only [block_apply] using h

private theorem appendLastPoint_oneFactor {b : Fin 2 → ℕ}
    (z : Fin (b (Fin.last 1)) → ℝ) (y : Fin (b (0 : Fin 1).castSucc) → ℝ)
    (j : Fin (b (0 : Fin 1).castSucc)) :
    appendLastPoint (d := b) (oneFactorEquiv (fun k : Fin 1 => b k.castSucc) y) z
      (finSigmaFinEquiv (n := b) ⟨(0 : Fin 1).castSucc, j⟩) = y j := by
  rw [appendLastPoint_apply_castSucc (d := b)]
  exact oneFactor_apply_scalar (b := fun k : Fin 1 => b k.castSucc) y j

private theorem ungroupPoint_section (i : Fin (n + 1))
    (z : Point (complementDims (d := d) i)) (y : Fin (d i) → ℝ) :
    ungroupPoint i (appendLastPoint (d := twoBlockDims i) (oneFactorEquiv (leftDims i) y) z) =
      _root_.Zygmund.DyadicFamilies.Slicing.insertBlock i z y := by
  let a := oneFactorEquiv (leftDims (d := d) i) y
  funext l
  obtain ⟨⟨k, j⟩, rfl⟩ := (finSigmaFinEquiv (n := d)).surjective l
  suffices h : ∀ k : Fin (n + 1), ∀ j : Fin (d k),
      ungroupPoint i (appendLastPoint (d := twoBlockDims i) a z)
          (finSigmaFinEquiv (n := d) ⟨k, j⟩) =
        _root_.Zygmund.DyadicFamilies.Slicing.insertBlock i z y (finSigmaFinEquiv (n := d) ⟨k, j⟩) from h k j
  rw [Fin.forall_iff_succAbove i]
  constructor
  · intro j
    rw [ungroupPoint_chosen, _root_.Zygmund.DyadicFamilies.Slicing.insertBlock_self]
    have hcoord : (⟨0, j⟩ : Σ k, Fin (twoBlockDims (d := d) i k)) =
        ⟨(0 : Fin 1).castSucc, j⟩ := rfl
    rw [hcoord]
    exact appendLastPoint_oneFactor (b := twoBlockDims (d := d) i) z y j
  · intro k j
    rw [ungroupPoint_other, _root_.Zygmund.DyadicFamilies.Slicing.insertBlock_succAbove]
    exact appendLastPoint_apply_last (d := twoBlockDims i) a z
      (finSigmaFinEquiv (n := complementDims i) ⟨k, j⟩)

/-- On almost every coordinate fibre, the ordinary A_s characteristic is
bounded by the full rectangular characteristic of the original weight.
Every axis-parallel cube in the coordinate may be tested. -/
public theorem fibre_allCubeCharacteristic (hn : 1 ≤ n) (hd : ∀ i, 0 < d i)
    {s : ℝ} {w : Point d → ℝ} (hw : RectangularAp s w) (i : Fin (n + 1)) :
    ∀ᵐ z : Point (fun j : Fin n => d (i.succAbove j)) ∂volume,
      (∀ y, 0 < w (_root_.Zygmund.DyadicFamilies.Slicing.insertBlock i z y)) ∧
      LocallyIntegrable (fun y => w (_root_.Zygmund.DyadicFamilies.Slicing.insertBlock i z y)) volume ∧
      ∀ Q : Box (Fin (d i)),
        (∀ j j', Q.upper j - Q.lower j = Q.upper j' - Q.lower j') →
        Weighted.cubeAverage volume Q (fun y => ENNReal.ofReal (w (_root_.Zygmund.DyadicFamilies.Slicing.insertBlock i z y))) *
          Weighted.cubeAverage volume Q (fun y => ENNReal.ofReal (w (_root_.Zygmund.DyadicFamilies.Slicing.insertBlock i z y) ^
            (-(s - 1)⁻¹))) ^ (s - 1) ≤ rectangularCharacteristic s w := by
  let d₂ := twoBlockDims (d := d) i
  let e := ungroupPoint (d := d) i
  let W := fun x => w (e x)
  let A := (rectangularCharacteristic s w).toReal
  have hA : ENNReal.ofReal A = rectangularCharacteristic s w := ENNReal.ofReal_toReal hw.2.2.ne
  have hd₂ : ∀ j, 0 < d₂ j := by
    rw [Fin.forall_fin_two]
    refine ⟨hd i, ?_⟩
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact Finset.sum_pos (fun j _ => hd (i.succAbove j)) Finset.univ_nonempty
  have hW : IsWeight W := groupedWeight i hw.2.1
  have hchar : rectangularCharacteristic s W ≤ ENNReal.ofReal A := by
    rw [hA]
    exact groupedCharacteristic i w s
  have hslice := _root_.Zygmund.DyadicFamilies.HalfOpen.IndependentSide.rectangularWeight_lastSlice
    (n := 1) le_rfl hd₂ hw.1 hW hchar
  have hslice' : ∀ᵐ z : Fin (d₂ (Fin.last 1)) → ℝ ∂volume,
      rectangularCharacteristic s (fun u => W (appendLastPoint u z)) ≤ rectangularCharacteristic s w := by
    unfold _root_.Zygmund.DyadicFamilies.Slicing.SliceCoordinateWeight at hslice
    filter_upwards [hslice] with z hz
    rwa [_root_.Zygmund.DyadicFamilies.Slicing.rectangularCharacteristic_slice_last, hA] at hz
  have hloc := Endpoint.ae_locallyIntegrable_slice (n := 1) (d := d₂) hW.2
  filter_upwards [hslice', hloc] with z hx hxl
  let v := fun a => W (appendLastPoint (d := d₂) a z)
  let j₀ := oneFactorEquiv (leftDims (d := d) i)
  have heq (y : Fin (d i) → ℝ) : w (_root_.Zygmund.DyadicFamilies.Slicing.insertBlock i z y) = v (j₀ y) :=
    (congrArg w (ungroupPoint_section i z y)).symm
  have hv : LocallyIntegrable v volume := hxl
  refine ⟨fun y => hw.2.1.1 _, ?_, ?_⟩
  · have hvg : (fun y => w (_root_.Zygmund.DyadicFamilies.Slicing.insertBlock i z y)) = v ∘ j₀ := funext heq
    rw [hvg]
    exact oneFactor_weight_preimage hv
  · intro Q hQ
    let R : Rectangle (leftDims (d := d) i) := Fin.cases Q (fun k => k.elim0)
    have hR : R ∈ cubeRectangles (leftDims (d := d) i) := by
      intro k
      rw [Subsingleton.elim k 0]
      exact hQ
    have htest := (measureAverage_mul_le_rectangularCharacteristic (s := s) (w := v) hR).trans hx
    rw [measureAverage_oneFactor, measureAverage_oneFactor] at htest
    change Weighted.cubeAverage volume Q (fun y => ENNReal.ofReal (v (j₀ y))) *
      Weighted.cubeAverage volume Q (fun y => ENNReal.ofReal (v (j₀ y) ^ (-(s - 1)⁻¹))) ^ (s - 1) ≤ _ at htest
    simpa only [heq] using htest

end Zygmund.HalfOpen.Fibre
