module

public import Zygmund.Counting.SignedCounts.Intersection

open Zygmund.RectangleGeometry
open Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection

namespace Zygmund.HalfOpen

/-- The distinct-label and width counts at a larger budget are controlled by the
counts at the smaller budget, with a constant depending only on the number of factors. -/
public theorem labelCountRescaling (m : ℕ) (_hm : 2 ≤ m) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d : Fin m → ℕ) (_hd : ∀ i, 0 < d i)
        (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)),
        E ⊆ gridRectangles D →
        ∀ T L : ℝ, 0 ≤ T → T ≤ L →
          (pairwiseDistinctCount E ⌊L⌋₊ : ℝ) ≤
            C * ((1 + L) / (1 + T)) ^ m * (pairwiseDistinctCount E ⌊T⌋₊ : ℝ) ∧
          (pairwiseWidthCount E ⌊L⌋₊ : ℝ) ≤
            C * ((1 + L) / (1 + T)) ^ m * (pairwiseWidthCount E ⌊T⌋₊ : ℝ) := by
  classical
  refine ⟨((2 : ℝ) * 2) ^ m, pow_pos (mul_pos zero_lt_two zero_lt_two) m, ?_⟩
  intro d _hd D E _hE T L hT hTL
  let t : ℕ := ⌊T⌋₊
  let ℓ : ℕ := ⌊L⌋₊
  let n : ℕ := t + 1
  let q : ℕ := ℓ / n + 1
  let labelBlock : (Fin m → Fin (ℓ + 1)) → (Fin m → Fin q) := fun u i =>
    ⟨(u i).val / n,
      Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt_succ (u i).isLt))⟩
  let labelShift : (Fin m → Fin (ℓ + 1)) → (Fin m → Fin (t + 1)) := fun u i =>
    ⟨(u i).val % n, Nat.mod_lt _ (Nat.succ_pos t)⟩
  let shiftLabelling :
      (∀ i, BoxIntegral.Box (Fin (d i)) → Fin (ℓ + 1)) →
      (∀ i, BoxIntegral.Box (Fin (d i)) → Fin (t + 1)) :=
    fun r i Q => ⟨(r i Q).val % n, Nat.mod_lt _ (Nat.succ_pos t)⟩
  have hle_of_block : ∀ {u v : Fin m → Fin (ℓ + 1)},
      labelBlock u = labelBlock v → labelShift u ≤ labelShift v → u ≤ v := by
    intro u v hb hs i
    have hdiv : (u i).val / n = (v i).val / n :=
      congrArg Fin.val (congrFun hb i)
    have hmod : (u i).val % n ≤ (v i).val % n := Fin.le_def.1 (hs i)
    refine Fin.le_def.2 ?_
    rw [← Nat.div_add_mod (u i).val n, ← Nat.div_add_mod (v i).val n, hdiv]
    exact Nat.add_le_add_left hmod _
  have heq_of_block : ∀ {u v : Fin m → Fin (ℓ + 1)},
      labelBlock u = labelBlock v → labelShift u = labelShift v → u = v :=
    fun hb hs => le_antisymm
      (hle_of_block hb (le_of_eq hs))
      (hle_of_block hb.symm (le_of_eq hs.symm))
  have hadm_shift : ∀ (k : Fin m → Fin q) {H Hk : Finset (Rectangle d)}
      {r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (ℓ + 1)},
      AdmissiblePairwiseLabels E ℓ H r → Hk ⊆ H →
      (∀ I ∈ Hk, labelBlock (Zygmund.DyadicFamilies.LabelCounting.labelVector r I) = k) →
      AdmissiblePairwiseLabels E t Hk (shiftLabelling r) := by
    intro k H Hk r h hsub hk
    refine ⟨(Finset.coe_subset.2 hsub).trans h.1,
      fun I hI J hJ => h.2.1 I (hsub hI) J (hsub hJ),
      fun i Q hQ Q' hQ' hQQ' => ?_⟩
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 hQ
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hQ'
    have hIk : (r i (I i)).val / n = (k i).val :=
      congrArg Fin.val (congrFun (hk I hI) i)
    have hJk : (r i (J i)).val / n = (k i).val :=
      congrArg Fin.val (congrFun (hk J hJ) i)
    have hle : (r i (I i)).val ≤ (r i (J i)).val :=
      Fin.le_def.1 (h.2.2 i (I i) (Finset.mem_image_of_mem _ (hsub hI))
        (J i) (Finset.mem_image_of_mem _ (hsub hJ)) hQQ')
    rw [← Nat.div_add_mod (r i (I i)).val n, ← Nat.div_add_mod (r i (J i)).val n, hIk, hJk] at hle
    exact Fin.le_def.2 (Nat.le_of_add_le_add_left hle)
  have hcard_shift : ∀ (k : Fin m → Fin q) {S : Finset (Fin m → Fin (ℓ + 1))},
      (∀ v ∈ S, labelBlock v = k) → (S.image labelShift).card = S.card := by
    intro k S hS
    refine Finset.card_image_of_injOn fun u hu v hv huv => ?_
    exact heq_of_block
      ((hS u (Finset.mem_coe.1 hu)).trans (hS v (Finset.mem_coe.1 hv)).symm) huv
  have hincomp_shift : ∀ (k : Fin m → Fin q) {A B : Finset (Fin m → Fin (ℓ + 1))},
      IsIncomparable A → B ⊆ A →
      (∀ v ∈ B, labelBlock v = k) → IsIncomparable (B.image labelShift) := by
    intro k A B hA hBA hk w₁ hw₁ w₂ hw₂ hne hle
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hw₁)
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hw₂)
    have huv : u ≠ v := fun heq => hne (by rw [heq])
    exact hA (Finset.mem_coe.2 (hBA hu)) (Finset.mem_coe.2 (hBA hv)) huv
      (hle_of_block ((hk u hu).trans (hk v hv).symm) hle)
  have hsub_shift : ∀ (k : Fin m → Fin q) {H Hk : Finset (Rectangle d)}
      {r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (ℓ + 1)}
      {S : Finset (Fin m → Fin (ℓ + 1))},
      S ⊆ Zygmund.DyadicFamilies.LabelCounting.labelImage r H →
      (∀ v ∈ S, labelBlock v = k) →
      (∀ I ∈ H, labelBlock (Zygmund.DyadicFamilies.LabelCounting.labelVector r I) = k → I ∈ Hk) →
      S.image labelShift ⊆
        Zygmund.DyadicFamilies.LabelCounting.labelImage (shiftLabelling r) Hk := by
    intro k H Hk r S hS hSk hHk w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨I, hIH, hIv⟩ := Finset.mem_image.1 (hS hv)
    refine Finset.mem_image.2 ⟨I, hHk I hIH ?_, ?_⟩
    · rw [hIv]
      exact hSk v hv
    · rw [← hIv]
      rfl
  have hN_nat : pairwiseDistinctCount E ℓ ≤ q ^ m * pairwiseDistinctCount E t := by
    refine pairwiseDistinctCount_le fun H r hadm => ?_
    set V := Zygmund.DyadicFamilies.LabelCounting.labelImage r H
    calc V.card
        ≤ pairwiseDistinctCount E t * (Finset.univ : Finset (Fin m → Fin q)).card := by
          refine Finset.card_le_mul_card_image_of_maps_to
            (fun v _ => Finset.mem_univ (labelBlock v)) _ fun k _ => ?_
          let Hk := H.filter fun I =>
            labelBlock (Zygmund.DyadicFamilies.LabelCounting.labelVector r I) = k
          refine le_trans ?_
            (card_labelImage_le_pairwiseDistinctCount
              (hadm_shift k hadm (Finset.filter_subset _ H)
                (fun _ hI => (Finset.mem_filter.1 hI).2)))
          refine le_trans (le_of_eq (hcard_shift k ?_).symm) ?_
          · exact fun _ hv => (Finset.mem_filter.1 hv).2
          · refine Finset.card_le_card (hsub_shift k (Finset.filter_subset _ V) ?_ ?_)
            · exact fun _ hv => (Finset.mem_filter.1 hv).2
            · exact fun I hIH hIk => Finset.mem_filter.2 ⟨hIH, hIk⟩
      _ = q ^ m * pairwiseDistinctCount E t := by
          rw [Nat.mul_comm]
          simp
  have hW_nat : pairwiseWidthCount E ℓ ≤ q ^ m * pairwiseWidthCount E t := by
    refine pairwiseWidthCount_le fun H r hadm => ?_
    refine ambientWidth_le fun A hAV hA => ?_
    calc A.card
        ≤ pairwiseWidthCount E t * (Finset.univ : Finset (Fin m → Fin q)).card := by
          refine Finset.card_le_mul_card_image_of_maps_to
            (fun v _ => Finset.mem_univ (labelBlock v)) _ fun k _ => ?_
          let Hk := H.filter fun I =>
            labelBlock (Zygmund.DyadicFamilies.LabelCounting.labelVector r I) = k
          refine le_trans ?_
            (ambientWidth_labelImage_le_pairwiseWidthCount
              (hadm_shift k hadm (Finset.filter_subset _ H)
                (fun _ hI => (Finset.mem_filter.1 hI).2)))
          refine le_trans (le_of_eq (hcard_shift k ?_).symm) ?_
          · exact fun _ hv => (Finset.mem_filter.1 hv).2
          · refine card_le_ambientWidth
              (hsub_shift k ((Finset.filter_subset _ A).trans hAV) ?_ ?_)
              (hincomp_shift k hA (Finset.filter_subset _ A) ?_)
            · exact fun _ hv => (Finset.mem_filter.1 hv).2
            · exact fun I hIH hIk => Finset.mem_filter.2 ⟨hIH, hIk⟩
            · exact fun _ hv => (Finset.mem_filter.1 hv).2
      _ = q ^ m * pairwiseWidthCount E t := by
          rw [Nat.mul_comm]
          simp
  have hn_cast : (n : ℝ) = (t : ℝ) + 1 := by
    dsimp only [n]
    rw [Nat.cast_add, Nat.cast_one]
  have h1T : (0 : ℝ) < 1 + T := add_pos_of_pos_of_nonneg zero_lt_one hT
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by
    rw [hn_cast]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hTlt : T < (n : ℝ) := by
    rw [hn_cast]
    exact Nat.lt_floor_add_one T
  have h1T_le : 1 + T ≤ 2 * (n : ℝ) := by
    rw [two_mul]
    exact add_le_add h1n (le_of_lt hTlt)
  have hqn_nat : q * n ≤ ℓ + n := by
    dsimp only [q]
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self ℓ n) n
  have hqn_cast : (q : ℝ) * (n : ℝ) ≤ (ℓ : ℝ) + (n : ℝ) := by
    rw [← Nat.cast_mul, ← Nat.cast_add]
    exact Nat.cast_le.2 hqn_nat
  have hfloorL : (ℓ : ℝ) ≤ 1 + L :=
    (Nat.floor_le (hT.trans hTL)).trans (le_add_of_nonneg_left (le_of_lt zero_lt_one))
  have hn_le : (n : ℝ) ≤ 1 + L := by
    rw [hn_cast, add_comm (t : ℝ) 1]
    exact add_le_add le_rfl ((Nat.floor_le hT).trans hTL)
  have hqn_le : (q : ℝ) * (n : ℝ) ≤ 2 * (1 + L) := by
    rw [two_mul]
    exact hqn_cast.trans (add_le_add hfloorL hn_le)
  have hq_mul : (q : ℝ) * (1 + T) ≤ ((2 : ℝ) * 2) * (1 + L) := by
    calc (q : ℝ) * (1 + T)
        ≤ (q : ℝ) * (2 * (n : ℝ)) := mul_le_mul_of_nonneg_left h1T_le (Nat.cast_nonneg q)
      _ = 2 * ((q : ℝ) * (n : ℝ)) := by rw [← mul_assoc, mul_comm (q : ℝ) 2, mul_assoc]
      _ ≤ 2 * (2 * (1 + L)) := mul_le_mul_of_nonneg_left hqn_le (le_of_lt zero_lt_two)
      _ = ((2 : ℝ) * 2) * (1 + L) := (mul_assoc (2 : ℝ) 2 (1 + L)).symm
  have hq_le : (q : ℝ) ≤ ((2 : ℝ) * 2) * ((1 + L) / (1 + T)) := by
    rw [← mul_div_assoc]
    exact (le_div_iff₀ h1T).2 hq_mul
  have hblk : (q : ℝ) ^ m ≤ ((2 : ℝ) * 2) ^ m * ((1 + L) / (1 + T)) ^ m := by
    calc (q : ℝ) ^ m
        ≤ (((2 : ℝ) * 2) * ((1 + L) / (1 + T))) ^ m := pow_le_pow_left₀ (Nat.cast_nonneg q) hq_le m
      _ = ((2 : ℝ) * 2) ^ m * ((1 + L) / (1 + T)) ^ m := mul_pow ((2 : ℝ) * 2) _ m
  constructor
  · calc (pairwiseDistinctCount E ℓ : ℝ)
        ≤ ((q ^ m * pairwiseDistinctCount E t : ℕ) : ℝ) :=
          Nat.cast_le.2 hN_nat
      _ = (q : ℝ) ^ m * (pairwiseDistinctCount E t : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_pow]
      _ ≤ ((2 : ℝ) * 2) ^ m * ((1 + L) / (1 + T)) ^ m * (pairwiseDistinctCount E t : ℝ) :=
          mul_le_mul_of_nonneg_right hblk (Nat.cast_nonneg _)
  · calc (pairwiseWidthCount E ℓ : ℝ)
        ≤ ((q ^ m * pairwiseWidthCount E t : ℕ) : ℝ) :=
          Nat.cast_le.2 hW_nat
      _ = (q : ℝ) ^ m * (pairwiseWidthCount E t : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_pow]
      _ ≤ ((2 : ℝ) * 2) ^ m * ((1 + L) / (1 + T)) ^ m * (pairwiseWidthCount E t : ℝ) :=
          mul_le_mul_of_nonneg_right hblk (Nat.cast_nonneg _)

end Zygmund.HalfOpen
