module

public import Zygmund.DependentSides.Soria.Dyadic.CornerRectangles

namespace Zygmund.HalfOpen.Soria

/-- The rectangles with a common corner realize the width lower bound for every positive spacing. -/
public theorem tableCornerLabels : TableGeometry ∧ TableLabels := by
  open Zygmund.RectangleGeometry Zygmund.DyadicFamilies.Soria Zygmund.DyadicFamilies.LabelCounting in
  have hgeom : TableGeometry := by
    intro b N hb hN
    have htg := tableGenerations b N hb hN
    have hn : (2 : ℤ) ≤ N := by exact_mod_cast hN
    -- Scale spacing inequalities for `L = 4N`.
    have hL1 : 3 * ((N : ℤ) - 1) < soriaL N := by
      unfold soriaL
      linarith
    have hL2 : (soriaL N + 3) * ((N : ℤ) - 1) < (soriaL N) ^ 2 := by
      unfold soriaL
      nlinarith
    refine ⟨hL1, hL2, ?_, ?_, ?_, ?_⟩
    · -- Divisibility, monomial relations, corner-rectangle inclusion, and group sums.
      intro z
      have hdvd : ∀ i, (b : ℤ) ∣ tableGeneration b N z i := fun i =>
        dvd_mul_right (b : ℤ) _
      have h2 : tableGeneration b N z 2 = tableGeneration b N z 0 + tableGeneration b N z 1 := by
        unfold tableGeneration
        dsimp
        ring
      have h3 : tableGeneration b N z 3 = tableGeneration b N z 1 + tableGeneration b N z 2 := by
        unfold tableGeneration
        dsimp
        ring
      have hmem : tableCorner b N z ∈ soriaStandardFamily := by
        refine ⟨fun i => -tableGeneration b N z i, ?_,
          fun i => cornerInterval_mem_shiftedCubes (tableGeneration b N z i)⟩
        refine ⟨(-tableGeneration b N z 0, -tableGeneration b N z 1), ?_⟩
        funext i
        fin_cases i
        · rfl
        · rfl
        · dsimp
          linarith
        · dsimp
          linarith
      have hzero : (0 : Point scalarDims) ∈ rectangleIco (tableCorner b N z) := by
        intro i j
        refine ⟨?_, ?_⟩
        · rw [tableCorner, cornerInterval_lower]
          exact le_rfl
        · rw [tableCorner, cornerInterval_upper]
          exact zpow_pos (by norm_num) _
      have hsub : rectangleIco (tableCorner b N z) ⊆ unitCubeIco := by
        refine rectangleIco_subset_unitCubeIco fun i j => ⟨?_, ?_⟩
        · rw [tableCorner, cornerInterval_lower]
        · rw [tableCorner, cornerInterval_upper]
          have hnonneg : (0 : ℤ) ≤ tableGeneration b N z i :=
            (Int.natCast_nonneg b).trans ((htg i).1 z).1
          exact zpow_le_one_of_nonpos₀ (by norm_num) (by linarith)
      have hsum01 : soriaGroup N z 0 + soriaGroup N z 1 = N ^ 2 + 1 := by
        have hu := z.1.is_lt
        have hv := z.2.1.is_lt
        change z.1.val * N + (N - 1 - z.2.1.val) + 1 +
            ((N - 1 - z.1.val) * N + z.2.1.val + 1) = N ^ 2 + 1
        have hmul : z.1.val * N + (N - 1 - z.1.val) * N = (N - 1) * N := by
          rw [← add_mul, show z.1.val + (N - 1 - z.1.val) = N - 1 by omega]
        have hsq : (N - 1) * N + N = N ^ 2 := by
          calc
            (N - 1) * N + N = (N - 1 + 1) * N := by rw [add_mul, one_mul]
            _ = N * N := by rw [Nat.sub_add_cancel (by omega)]
            _ = N ^ 2 := (sq N).symm
        omega
      have hsum23 : soriaGroup N z 2 + soriaGroup N z 3 = (z.1.val + z.2.1.val + 1) * N + 1 := by
        have hj := z.2.2.is_lt
        change z.1.val * N + z.2.2.val + 1 +
            (z.2.1.val * N + (N - 1 - z.2.2.val) + 1) = (z.1.val + z.2.1.val + 1) * N + 1
        have hmul : (z.1.val + z.2.1.val + 1) * N = z.1.val * N + z.2.1.val * N + N := by
          rw [add_mul, add_mul, one_mul]
        omega
      exact ⟨hdvd, h2, h3, hmem, hzero, hsub, hsum01, hsum23⟩
    · -- Surjectivity of each coordinate group index onto `{1, …, N²}`.
      intro i g hg1 hg2
      exact soriaGroup_surjective N (by omega) i g hg1 hg2
    · -- Successive group minima are separated by at least `b`.
      intro i g hg1 hg2
      have hshift1 := ((htg i).2.1 g hg1 (by omega)).2
      have hshift2 := ((htg i).2.1 (g + 1) (by omega) (by omega)).2
      have hgap := groupFirst_add_le (b := b) hN i hg1 (by omega : g < g + 1) (by omega)
      omega
    · -- Every later group begins at least `b` generations after `nᵢ(z)`.
      intro i z l hlt hl
      have hshift_z := ((htg i).1 z).2.2
      have hshift_l := ((htg i).2.1 l (by omega) hl).2
      have hgap := gen_add_le_groupFirst (b := b) hN hlt hl
      omega
  open Zygmund.RectangleGeometry Zygmund.DyadicFamilies.Soria Zygmund.DyadicFamilies.LabelCounting in
  have hlab : TableLabels := by
    classical
    intro b N hb hN
    have htg := tableGenerations b N hb hN
    obtain ⟨-, -, hrec, -, -, -⟩ := hgeom b N hb hN
    let H := Finset.univ.image (tableCorner b N)
    -- Order-reversing relation between generation indices and group indices.
    have hgroup_mono : ∀ {z z' : ScaleIndex N} {i : Fin 4},
        tableGeneration b N z' i ≤ tableGeneration b N z i →
        soriaGroup N z' i ≤ soriaGroup N z i := by
      intro z z' i hle
      by_contra hlt
      have hsep := ((htg i).2.2 z z' (not_le.1 hlt)).1
      have hbZ : (1 : ℤ) ≤ b := by exact_mod_cast hb
      linarith
    -- Coordinate labels `rᵢ(I_zⁱ) = N² - kᵢ(z)`.
    let r : ∀ i, BoxIntegral.Box (Fin (scalarDims i)) → Fin (N ^ 2 - 1 + 1) :=
      fun i Q =>
        if h : ∃ z : ScaleIndex N, tableCorner b N z i = Q then
          ⟨N ^ 2 - soriaGroup N h.choose i, by
            have h1 := (soriaGroup_mem_Icc h.choose i).1
            have h2 := (soriaGroup_mem_Icc h.choose i).2
            omega⟩
        else 0
    have hr_val : ∀ z i, (r i (tableCorner b N z i) : ℕ) = N ^ 2 - soriaGroup N z i := by
      intro z i
      dsimp only [r]
      split_ifs with h
      · have hgen : tableGeneration b N h.choose i = tableGeneration b N z i :=
          cornerInterval_injective (h.choose_spec : cornerInterval (tableGeneration b N h.choose i) =
            cornerInterval (tableGeneration b N z i))
        have hk : soriaGroup N h.choose i = soriaGroup N z i :=
          le_antisymm (hgroup_mono hgen.le) (hgroup_mono hgen.ge)
        simp [hk]
      · exact absurd ⟨z, rfl⟩ h
    -- Admissibility of `r` on the corner family with common point `0`.
    have hadm : AdmissibleLabelsIco soriaStandardFamily (N ^ 2 - 1) H r := by
      refine ⟨?_, ?_, ?_⟩
      · intro I hI
        obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hI)
        exact (hrec z).2.2.2.1
      · refine ⟨0, fun I hI => ?_⟩
        obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hI
        exact (hrec z).2.2.2.2.1
      · intro i I hI J hJ hsub
        obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hI
        obtain ⟨z', -, rfl⟩ := Finset.mem_image.1 hJ
        have hgen : tableGeneration b N z' i ≤ tableGeneration b N z i := by
          by_contra hlt
          push Not at hlt
          have hpow : (2 : ℝ) ^ (-tableGeneration b N z' i) <
              (2 : ℝ) ^ (-tableGeneration b N z i) :=
            (zpow_lt_zpow_iff_right₀ (by norm_num)).2 (by linarith)
          have hmem : (fun _ : Fin 1 => (2 : ℝ) ^ (-tableGeneration b N z' i)) ∈
              cubeIco (tableCorner b N z i) := fun j =>
            ⟨by rw [tableCorner, cornerInterval_lower]; exact (zpow_pos (by norm_num) _).le,
              by rw [tableCorner, cornerInterval_upper]; exact hpow⟩
          have hlt_self := (hsub hmem 0).2
          rw [tableCorner, cornerInterval_upper] at hlt_self
          exact lt_irrefl _ hlt_self
        have hk := hgroup_mono hgen
        show (r i (tableCorner b N z i) : ℕ) ≤ (r i (tableCorner b N z' i) : ℕ)
        rw [hr_val, hr_val]
        omega
    -- Pairwise incomparability of group vectors from the two group-sum identities.
    have hlt_coord : ∀ {z z' : ScaleIndex N}, z ≠ z' →
        ∃ i : Fin 4, soriaGroup N z i < soriaGroup N z' i := by
      intro z z' hne
      by_cases huv : z.1 = z'.1 ∧ z.2.1 = z'.2.1
      · obtain ⟨hu, hv⟩ := huv
        have hsum := (hrec z).2.2.2.2.2.2.2
        have hsum' := (hrec z').2.2.2.2.2.2.2
        have hj : z.2.2 ≠ z'.2.2 := by
          intro hj
          apply hne
          exact Prod.ext hu (Prod.ext hv hj)
        have hjval : z.2.2.val ≠ z'.2.2.val := fun h => hj (Fin.ext h)
        have hk2_ne : soriaGroup N z 2 ≠ soriaGroup N z' 2 := by
          change z.1.val * N + z.2.2.val + 1 ≠ z'.1.val * N + z'.2.2.val + 1
          rw [hu]
          omega
        rcases lt_or_gt_of_ne hk2_ne with h | h
        · exact ⟨2, h⟩
        · refine ⟨3, ?_⟩
          rw [hu, hv] at hsum
          omega
      · have hsum := (hrec z).2.2.2.2.2.2.1
        have hsum' := (hrec z').2.2.2.2.2.2.1
        have hk0_ne : soriaGroup N z 0 ≠ soriaGroup N z' 0 := by
          intro h0
          change z.1.val * N + (N - 1 - z.2.1.val) + 1 =
              z'.1.val * N + (N - 1 - z'.2.1.val) + 1 at h0
          have hv := z.2.1.is_lt
          have hv' := z'.2.1.is_lt
          have hdig := (digit_eq_iff (N := N) (p := z.1.val) (q := N - 1 - z.2.1.val)
            (p' := z'.1.val) (q' := N - 1 - z'.2.1.val) (by omega) (by omega)).1 (by omega)
          exact huv ⟨Fin.ext hdig.1, Fin.ext (by omega)⟩
        rcases lt_or_gt_of_ne hk0_ne with h | h
        · exact ⟨0, h⟩
        · exact ⟨1, by omega⟩
    -- Distinct tuples yield distinct, pairwise incomparable label vectors.
    have hinj : Function.Injective fun z : ScaleIndex N =>
        labelVector r (tableCorner b N z) := by
      intro z z' h
      by_contra hne
      obtain ⟨i, hi⟩ := hlt_coord hne
      have hval := congrArg (fun v => (v i : ℕ)) h
      simp only [labelVector, hr_val] at hval
      have hle := (soriaGroup_mem_Icc z' i).2
      omega
    have hanti : IsAntichain (· ≤ ·)
        (labelImage r H : Set (Fin 4 → Fin (N ^ 2 - 1 + 1))) := by
      intro a ha c hc hne hac
      obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
      obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hc)
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hI
      obtain ⟨z', -, rfl⟩ := Finset.mem_image.1 hJ
      have hzz : z ≠ z' := fun h => hne (by rw [h])
      obtain ⟨i, hi⟩ := hlt_coord hzz
      have hle : (labelVector r (tableCorner b N z) i : ℕ) ≤
          (labelVector r (tableCorner b N z') i : ℕ) := hac i
      simp only [labelVector, hr_val] at hle
      have hbound := (soriaGroup_mem_Icc z' i).2
      omega
    have hcard : (labelImage r H).card = N ^ 3 := by
      rw [labelImage, Finset.image_image,
        Finset.card_image_of_injective (f := labelVector r ∘ tableCorner b N) _ hinj,
        Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
      ring
    exact ⟨r, hadm, hr_val, hanti, hcard⟩
  exact ⟨hgeom, hlab⟩

end Zygmund.HalfOpen.Soria
