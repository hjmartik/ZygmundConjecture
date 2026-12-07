module

public import Zygmund.Counting.FiniteFamilies.RectangleTransport
public import Zygmund.Counting.FiniteFamilies.Projections
public import Zygmund.Counting.FiniteFamilies.FixedFamily

/-!
# From rectangle families to label vectors

Fix a family `ℰ ⊆ 𝒟`, a finite `H ⊆ ℰ` whose members contain a common point, and labels
`rᵢ(Iⁱ) ∈ {0, …, T}` nondecreasing under inclusion. At the common point the cubes of each
coordinate are nested, so a strict inequality `rᵢ(Iⁱ) < rᵢ(Jⁱ)` forces `Iⁱ ⊊ Jⁱ`
(`ssubset_of_label_lt`). Consequently every strict sign pattern which no intersecting pair
of `ℰ` realizes is also realized by no pair of label vectors of `H`.

Equal labels allow different cubes, and several rectangles may have one label vector.
The distinct-label count `N_ℰ(T)` counts the vectors themselves. For the width count
`W_ℰ(T)` we select one rectangle for each vector of an antichain of label vectors; the
selected rectangles form a common-point family whose label vectors are pairwise
incomparable, which is the setting of the weak incomparability with mixed signs.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.LabelCounting

open Zygmund.RectangleGeometry Zygmund.Weighted

variable {m : ℕ} {d : Fin m → ℕ}

/-! ## Common points and subfamilies -/

/-- Rectangles with a common point intersect in the half-open convention of the
comparison signs. -/
theorem rectanglesIntersect_of_mem {x : Point d} {I J : Rectangle d}
    (hI : x ∈ rectangle I) (hJ : x ∈ rectangle J) : RectanglesIntersect I J := by
  rw [rectanglesIntersect_iff]
  intro i
  rw [cubeIco_inter_nonempty_iff_coe]
  exact rectangle_inter_nonempty_iff.1 ⟨x, hI, hJ⟩ i

/-- A subfamily of an admissible family is admissible with the same labels. -/
theorem AdmissibleLabels.mono {E : Set (Rectangle d)} {T : ℕ} {H G : Finset (Rectangle d)}
    {r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1)} (h : AdmissibleLabels E T H r)
    (hG : G ⊆ H) : AdmissibleLabels E T G r := by
  obtain ⟨hHE, ⟨x, hx⟩, hmono⟩ := h
  exact ⟨fun I hI => hHE (hG hI), ⟨x, fun I hI => hx I (hG hI)⟩,
    fun i I hI J hJ => hmono i I (hG hI) J (hG hJ)⟩

/-- An admissible family is admissible as a family in its own right. -/
theorem AdmissibleLabels.self {E : Set (Rectangle d)} {T : ℕ} {H : Finset (Rectangle d)}
    {r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1)} (h : AdmissibleLabels E T H r) :
    AdmissibleLabels (H : Set (Rectangle d)) T H r :=
  ⟨subset_rfl, h.2.1, h.2.2⟩

/-! ## Strict labels and comparison signs -/

section Signs

variable {D : ∀ i, CubeGrid (d i)} {E : Set (Rectangle d)} {T : ℕ}
  {H : Finset (Rectangle d)} {r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1)}

/-- A strict label inequality is a strict inclusion of the cubes, hence the comparison
sign `+` of the ordered pair. -/
theorem factorSSubset_of_label_lt (hE : E ⊆ gridRectangles D) (h : AdmissibleLabels E T H r)
    {I J : Rectangle d} (hI : I ∈ H) (hJ : J ∈ H) {i : Fin m}
    (hlt : r i (I i) < r i (J i)) : FactorSSubset I J i :=
  factorSSubset_iff.2 (coe_ssubset_coe_iff.1 (ssubset_of_label_lt hE h hI hJ hlt))

theorem factorSign_eq_one_of_label_lt (hE : E ⊆ gridRectangles D)
    (h : AdmissibleLabels E T H r) {I J : Rectangle d} (hI : I ∈ H) (hJ : J ∈ H) {i : Fin m}
    (hlt : r i (I i) < r i (J i)) : factorSign I J i = 1 :=
  factorSign_eq_one_iff.2 (factorSSubset_iff.1 (factorSSubset_of_label_lt hE h hI hJ hlt))

theorem factorSign_eq_neg_one_of_label_lt (hE : E ⊆ gridRectangles D)
    (h : AdmissibleLabels E T H r) {I J : Rectangle d} (hI : I ∈ H) (hJ : J ∈ H) {i : Fin m}
    (hlt : r i (J i) < r i (I i)) : factorSign I J i = -1 := by
  have hJI := factorSSubset_iff.1 (factorSSubset_of_label_lt hE h hJ hI hlt)
  simp [factorSign_eq, lt_asymm hJI, hJI]

/-- **Transport of an excluded pattern.** If no intersecting pair of `ℰ` realizes the
strict pattern `σ` on `A`, then no pair of label vectors of an admissible family realizes
the corresponding strict label comparisons on `A`. -/
theorem excludesSigns_labelImage (hE : E ⊆ gridRectangles D) (h : AdmissibleLabels E T H r)
    {A : Finset (Fin m)} {σ : Fin m → SignType} (hσ : ∀ i ∈ A, σ i ≠ 0)
    (hex : ExcludesPattern E A σ) :
    ExcludesSigns (labelImage r H : Set (Fin m → Fin (T + 1))) A
      (fun i => decide (σ i = 1)) := by
  intro u hu v hv huv
  obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
  obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
  obtain ⟨x, hx⟩ := h.2.1
  refine hex I (h.1 hI) J (h.1 hJ) (rectanglesIntersect_of_mem (hx I hI) (hx J hJ))
    fun i hi => ?_
  have hs := huv i hi
  rcases hσi : σ i with _ | _ | _
  · exact absurd hσi (hσ i hi)
  · have hs' : r i (J i) < r i (I i) := by
      simpa [StrictSign, hσi, labelVector] using hs
    exact factorSign_eq_neg_one_of_label_lt hE h hI hJ hs'
  · have hs' : r i (I i) < r i (J i) := by
      simpa [StrictSign, hσi, labelVector] using hs
    exact factorSign_eq_one_of_label_lt hE h hI hJ hs'

/-- Exclusions on every set of `k + 1` coordinates pass to the label image. -/
theorem excludesOnSubsets_labelImage (hE : E ⊆ gridRectangles D)
    (h : AdmissibleLabels E T H r) {k : ℕ} (hk : _root_.Zygmund.DyadicFamilies.ExcludesOnSubsets E k) :
    ExcludesOnSubsets k (labelImage r H : Set (Fin m → Fin (T + 1))) := by
  intro S hS
  obtain ⟨σ, hσ, hex⟩ := hk S hS
  exact ⟨_, excludesSigns_labelImage hE h hσ hex⟩

end Signs

/-! ## One rectangle for each label vector -/

/-- For a set `W` of label vectors of `H`, choose one rectangle of `H` for each vector:
the chosen subfamily has image `W` and distinct members have distinct vectors. -/
theorem exists_representatives {T : ℕ} (r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1))
    (H : Finset (Rectangle d)) (W : Finset (Fin m → Fin (T + 1))) (hW : W ⊆ labelImage r H) :
    ∃ G ⊆ H, labelImage r G = W ∧ Set.InjOn (labelVector r) (G : Set (Rectangle d)) := by
  classical
  have hpre : ∀ v ∈ W, ∃ I ∈ H, labelVector r I = v := fun v hv => Finset.mem_image.1 (hW hv)
  choose g hgH hgv using hpre
  refine ⟨W.attach.image (fun v => g v.1 v.2), ?_, ?_, ?_⟩
  · intro I hI
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hI
    exact hgH _ _
  · ext v
    simp only [labelImage, Finset.mem_image, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      rw [hgv]
      exact u.2
    · intro hv
      exact ⟨_, ⟨⟨v, hv⟩, rfl⟩, hgv v hv⟩
  · intro I hI J hJ hIJ
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hI)
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hJ)
    have huv : u = v := Subtype.ext (by rw [← hgv u.1 u.2, ← hgv v.1 v.2]; exact hIJ)
    subst huv
    rfl

/-- **The width count through subfamilies with incomparable labels.** If every admissible
family whose distinct members have incomparable label vectors has at most `n` members,
then `W_ℰ(T) ≤ n`. -/
theorem widthCount_le_of_incomparable_bound {E : Set (Rectangle d)} {T n : ℕ}
    (h : ∀ (G : Finset (Rectangle d)) (r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1)),
      AdmissibleLabels E T G r →
      (G : Set (Rectangle d)).Pairwise (fun I J => ¬ labelVector r I ≤ labelVector r J) →
      G.card ≤ n) :
    widthCount E T ≤ n := by
  classical
  refine widthCount_le fun H r hadm => ?_
  unfold _root_.Zygmund.IncomparableLabelVectors.width
  refine Finset.sup_le fun W hW => ?_
  obtain ⟨hWH, hanti⟩ := Finset.mem_filter.1 hW
  obtain ⟨G, hGH, hGW, hinj⟩ := exists_representatives r H W (Finset.mem_powerset.1 hWH)
  have hcard : G.card = W.card := by
    rw [← hGW, labelImage, Finset.card_image_of_injOn hinj]
  rw [← hcard]
  refine h G r (hadm.mono hGH) fun I hI J hJ hIJ hle => ?_
  have hne : labelVector r I ≠ labelVector r J := fun heq => hIJ (hinj hI hJ heq)
  have hIW : labelVector r I ∈ (W : Set (Fin m → Fin (T + 1))) := by
    rw [← hGW]; exact Finset.mem_image_of_mem _ hI
  have hJW : labelVector r J ∈ (W : Set (Fin m → Fin (T + 1))) := by
    rw [← hGW]; exact Finset.mem_image_of_mem _ hJ
  exact hanti hIW hJW hne hle

/-- On a family whose distinct members have incomparable label vectors, the label vector
map is injective, so the family has as many members as label vectors. -/
theorem card_eq_card_labelImage_of_incomparable {T : ℕ}
    {r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1)} {G : Finset (Rectangle d)}
    (h : (G : Set (Rectangle d)).Pairwise (fun I J => ¬ labelVector r I ≤ labelVector r J)) :
    G.card = (labelImage r G).card := by
  classical
  refine (Finset.card_image_of_injOn fun I hI J hJ heq => ?_).symm
  by_contra hIJ
  exact h hI hJ hIJ (le_of_eq heq)

/-- The label vectors of a family whose distinct members have incomparable label vectors
form an antichain. -/
theorem isAntichain_labelImage_of_incomparable {T : ℕ}
    {r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1)} {G : Finset (Rectangle d)}
    (h : (G : Set (Rectangle d)).Pairwise (fun I J => ¬ labelVector r I ≤ labelVector r J)) :
    IsAntichain (· ≤ ·) (labelImage r G : Set (Fin m → Fin (T + 1))) := by
  rintro u hu v hv huv hle
  obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
  obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
  have hIJ : I ≠ J := fun h' => huv (by rw [h'])
  exact h hI hJ hIJ hle

/-! ## Signed exclusions on coordinate projections -/

/-- **The label count under exclusions on every set of k + 1 coordinates, count.** The exclusions on every `k + 1` coordinates pass to
the label image of every admissible assignment, whose size is then at most
`∑_{j=0}^{k} C(m, j) T^j` by the induction on the number of coordinates
(`card_le_projectionCount`). -/
theorem labelProjections (d : Fin m → ℕ) : LabelProjections d := by
  intro D E hE k _ _ hk T
  refine distinctCount_le fun H r hadm => ?_
  exact card_le_projectionCount k (labelImage r H) (excludesOnSubsets_labelImage hE hadm hk)

/-- `∑_{j=0}^{k} C(m, j) T^j ≤ (∑_{j=0}^{k} C(m, j)) (T + 1)^k`. -/
theorem projectionCount_le_mul_pow (m k T : ℕ) :
    ((∑ j ∈ Finset.range (k + 1), m.choose j * T ^ j : ℕ) : ℝ) ≤
      (∑ j ∈ Finset.range (k + 1), (m.choose j : ℝ)) * ((T : ℝ) + 1) ^ (k : ℝ) := by
  rw [Real.rpow_natCast, Finset.sum_mul]
  push_cast
  refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  exact (pow_le_pow_left₀ (Nat.cast_nonneg T) (by linarith) j).trans
    (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)]) hjk)

/-- **The label count under exclusions on every set of k + 1 coordinates, strong estimate.** The count gives
`N_ℰ(T) ≤ B (T + 1)^k` with `B = ∑_{j=0}^{k} C(m, j)`, and the distinct-label part of
the counting principle for geometric maximal operators (`labelCountStrong`) gives the strong bound with power growth in p′ with `β = k`. The constant
depends on `m, d, s, A, k`. The weight `w` is the everywhere-positive representative
required by `IsWeight`; an a.e.-defined `A_s` weight has such a representative with the same
measure `w dx` and the same characteristic. -/
theorem labelProjectionsStrong (d : Fin m → ℕ) : LabelProjectionsStrong d := by
  intro hm hd s hs A k hk1 hkm
  obtain ⟨C, hC⟩ := labelCountStrong d hm hd s hs A
    (∑ j ∈ Finset.range (k + 1), (m.choose j : ℝ)) k (Nat.cast_nonneg k)
  refine ⟨C, fun w hw hchar D E hE hex p hp1 hp2 =>
    hC w hw hchar D E hE (fun T => ?_) p hp1 hp2⟩
  exact (Nat.cast_le.2 (labelProjections d D E hE k hk1 hkm hex T)).trans
    (projectionCount_le_mul_pow m k T)

end Zygmund.DyadicFamilies.LabelCounting
