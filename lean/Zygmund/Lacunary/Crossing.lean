module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Antichain
public import Mathlib.Tactic

namespace Zygmund.Lacunary

/-- The three logarithmic side lengths at center `center` and half-gap `2 ^ k`. -/
@[expose] public noncomputable def lacunaryScaleTuple (center : ℝ) (k : ℤ) : Fin 3 → ℝ :=
  let δ := (2 : ℝ) ^ k
  ![center + δ, center - δ, -2 * center]

/-- Label vectors of intervals crossing a fixed point are bounded in number
by the sum of the label changes in the three coordinates. -/
public theorem lacunaryCrossingLabelCount
    (T : ℕ) (U : Finset (ℝ × ℤ)) (y : ℝ) (label : Fin 3 → ℝ → Fin (T + 1))
    (crosses : ∀ q ∈ U, |q.1 - y| < (2 : ℝ) ^ q.2)
    (monotoneLabel : ∀ i, MonotoneOn (label i)
      ((fun q : ℝ × ℤ => lacunaryScaleTuple q.1 q.2 i) '' (U : Set (ℝ × ℤ))))
    (distinctLabels : Set.InjOn
      (fun (q : ℝ × ℤ) i => label i (lacunaryScaleTuple q.1 q.2 i)) (U : Set (ℝ × ℤ)))
    (incomparable : IsAntichain (· ≤ ·)
      ((fun (q : ℝ × ℤ) i => label i (lacunaryScaleTuple q.1 q.2 i)) '' (U : Set (ℝ × ℤ)))) :
    U.card ≤ 9 * (1 + 2 * ∑ i : Fin 3,
      ((U.image fun q => label i (lacunaryScaleTuple q.1 q.2 i)).card - 1)) := by
  classical
  let δ (q : ℝ × ℤ) : ℝ := (2 : ℝ) ^ q.2
  let v (q : ℝ × ℤ) := lacunaryScaleTuple q.1 q.2
  let L (q : ℝ × ℤ) (i : Fin 3) := label i (v q i)
  let D (i : Fin 3) := U.image (fun q => L q i)
  let N (i : Fin 3) := (D i).card - 1
  let total := ∑ i : Fin 3, N i
  let w (q : ℝ × ℤ) (i : Fin 3) := if i = 2 then q.1 else v q i
  have three (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
    fin_cases i <;> decide
  have labelLe (i : Fin 3) {p q : ℝ × ℤ} (hp : p ∈ U) (hq : q ∈ U)
      (h : v p i ≤ v q i) : L p i ≤ L q i :=
    monotoneLabel i ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ h
  have comparableEq {p q : ℝ × ℤ} (hp : p ∈ U) (hq : q ∈ U)
      (h : L p ≤ L q) : p = q :=
    distinctLabels hp hq (incomparable.eq ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ h)
  -- On an antichain, two coordinates determine the vector.
  have projection (i j k : Fin 3) (cover : ∀ a, a = i ∨ a = j ∨ a = k)
      {p q : ℝ × ℤ} (hp : p ∈ U) (hq : q ∈ U)
      (hi : L p i = L q i) (hj : L p j = L q j) : p = q := by
    rcases le_total (L p k) (L q k) with h | h
    · apply comparableEq hp hq
      intro a
      rcases cover a with rfl | rfl | rfl
      · exact hi.le
      · exact hj.le
      · exact h
    · symm
      apply comparableEq hq hp
      intro a
      rcases cover a with rfl | rfl | rfl
      · exact hi.ge
      · exact hj.ge
      · exact h
  -- Consecutive ranks represent consecutive label changes, without gaps in the labels.
  let below (i : Fin 3) (a : Fin (T + 1)) := (D i).filter (fun b => b < a)
  let raw (i : Fin 3) (q : ℝ × ℤ) := (below i (L q i)).card
  have labelMem (i : Fin 3) {q : ℝ × ℤ} (hq : q ∈ U) : L q i ∈ D i :=
    Finset.mem_image_of_mem _ hq
  have rawBound (i : Fin 3) {q : ℝ × ℤ} (hq : q ∈ U) : raw i q ≤ N i := by
    have h : raw i q < (D i).card := by
      apply Finset.card_lt_card
      exact Finset.filter_ssubset.mpr ⟨L q i, labelMem i hq, lt_irrefl _⟩
    change raw i q ≤ (D i).card - 1
    omega
  have belowMono (i : Fin 3) {a b : Fin (T + 1)} (h : a ≤ b) :
      below i a ⊆ below i b := by
    intro c hc
    obtain ⟨hcD, hca⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨hcD, hca.trans_le h⟩
  have rawMono (i : Fin 3) {p q : ℝ × ℤ} (h : L p i ≤ L q i) :
      raw i p ≤ raw i q :=
    Finset.card_le_card (belowMono i h)
  have rawStrict (i : Fin 3) {p q : ℝ × ℤ} (hp : p ∈ U) (h : L p i < L q i) :
      raw i p < raw i q := by
    apply Finset.card_lt_card
    apply lt_of_le_not_ge
    · exact belowMono i h.le
    · intro hsub
      have hm : L p i ∈ below i (L q i) := Finset.mem_filter.mpr ⟨labelMem i hp, h⟩
      have hm' : L p i ∈ below i (L p i) := hsub hm
      exact (lt_irrefl _) (Finset.mem_filter.mp hm').2
  have rawEq (i : Fin 3) {p q : ℝ × ℤ} (hp : p ∈ U) (hq : q ∈ U)
      (h : raw i p = raw i q) : L p i = L q i := by
    rcases lt_trichotomy (L p i) (L q i) with hlt | heq | hlt
    · exact ((rawStrict i hp hlt).ne h).elim
    · exact heq
    · exact ((rawStrict i hq hlt).ne h.symm).elim
  -- Use the midpoint itself for the third argument, reversing its label ranks.
  let rank (i : Fin 3) (q : ℝ × ℤ) :=
    if i = 2 then N i - raw i q else raw i q
  have rankBound (i : Fin 3) {q : ℝ × ℤ} (hq : q ∈ U) : rank i q ≤ N i := by
    by_cases hi : i = 2
    · simpa only [rank, ite_eq_left hi] using Nat.sub_le (N i) (raw i q)
    · simpa only [rank, ite_eq_right hi] using rawBound i hq
  have rankEq (i : Fin 3) {p q : ℝ × ℤ} (hp : p ∈ U) (hq : q ∈ U)
      (h : rank i p = rank i q) : L p i = L q i := by
    apply rawEq i hp hq
    by_cases hi : i = 2
    · simp only [rank, ite_eq_left hi] at h
      have hp' := rawBound i hp
      have hq' := rawBound i hq
      omega
    · simpa only [rank, ite_eq_right hi] using h
  have rankMono (i : Fin 3) {p q : ℝ × ℤ} (hp : p ∈ U) (hq : q ∈ U)
      (h : w p i ≤ w q i) : rank i p ≤ rank i q := by
    by_cases hi : i = 2
    · subst i
      have hc : p.1 ≤ q.1 := by simpa [w] using h
      have hv : v q 2 ≤ v p 2 := by
        change -2 * q.1 ≤ -2 * p.1
        linarith only [hc]
      have hr := rawMono 2 (labelLe 2 hq hp hv)
      simpa [rank] using Nat.sub_le_sub_left hr (N 2)
    · have hv : v p i ≤ v q i := by simpa only [w, ite_eq_right hi] using h
      simpa only [rank, ite_eq_right hi] using rawMono i (labelLe i hp hq hv)
  have wCenter (i : Fin 3) {p q : ℝ × ℤ} (hk : p.2 = q.2) (hc : p.1 ≤ q.1) :
      w p i ≤ w q i := by
    have hδ : δ p = δ q := congrArg (fun k : ℤ => (2 : ℝ) ^ k) hk
    rcases three i with rfl | rfl | rfl
    · change p.1 + δ p ≤ q.1 + δ q
      rw [hδ]
      linarith only [hc]
    · change p.1 - δ p ≤ q.1 - δ q
      rw [hδ]
      exact sub_le_sub_right hc _
    · exact hc
  let outArg (i : Fin 3) (positive : Bool) (q : ℝ × ℤ) :=
    if positive then w q i - y else y - w q i
  let outRank (i : Fin 3) (positive : Bool) (q : ℝ × ℤ) :=
    if positive then rank i q else N i - rank i q
  have outBound (i : Fin 3) (s : Bool) {q : ℝ × ℤ} (hq : q ∈ U) :
      outRank i s q ≤ N i := by
    cases s
    · exact Nat.sub_le _ _
    · exact rankBound i hq
  have outEq (i : Fin 3) (s : Bool) {p q : ℝ × ℤ} (hp : p ∈ U) (hq : q ∈ U)
      (h : outRank i s p = outRank i s q) : L p i = L q i := by
    apply rankEq i hp hq
    cases s
    · change N i - rank i p = N i - rank i q at h
      have hp' := rankBound i hp
      have hq' := rankBound i hq
      omega
    · exact h
  have outMono (i : Fin 3) (s : Bool) {p q : ℝ × ℤ} (hp : p ∈ U) (hq : q ∈ U)
      (h : outArg i s p ≤ outArg i s q) : outRank i s p ≤ outRank i s q := by
    cases s
    · change y - w p i ≤ y - w q i at h
      have hw : w q i ≤ w p i := by linarith only [h]
      exact Nat.sub_le_sub_left (rankMono i hq hp hw) (N i)
    · change w p i - y ≤ w q i - y at h
      have hw : w p i ≤ w q i := by linarith only [h]
      exact rankMono i hp hq hw
  have outCenter (i : Fin 3) (s : Bool) {p q : ℝ × ℤ} (hp : p ∈ U) (hq : q ∈ U)
      (hk : p.2 = q.2) (hc : p.1 ≤ q.1) :
      if s then outRank i s p ≤ outRank i s q else outRank i s q ≤ outRank i s p := by
    have h := rankMono i hp hq (wCenter i hk hc)
    cases s
    · exact Nat.sub_le_sub_left h (N i)
    · exact h
  -- The three rows retain two arguments at signed distance in [δ/2, 2δ].
  let row (q : ℝ × ℤ) : Fin 3 :=
    if q.1 - y < -(δ q / 2) then 0 else if δ q / 2 < q.1 - y then 2 else 1
  let I (r : Fin 3) : Fin 3 := if r = 0 then 1 else 0
  let J (r : Fin 3) : Fin 3 := if r = 1 then 1 else 2
  let K (r : Fin 3) : Fin 3 := if r = 0 then 0 else if r = 1 then 2 else 1
  let si (r : Fin 3) := decide (r ≠ 0)
  let sj (r : Fin 3) := decide (r = 2)
  have rowCover (r a : Fin 3) : a = I r ∨ a = J r ∨ a = K r := by
    rcases three r with rfl | rfl | rfl <;> rcases three a with rfl | rfl | rfl <;>
      simp only [I, J, K] <;> decide
  have totalEq : total = N 0 + N 1 + N 2 := by
    simp [total, Fin.sum_univ_three, add_assoc]
  have rowBound (r : Fin 3) : N (I r) + N (J r) ≤ total := by
    rw [totalEq]
    rcases three r with rfl | rfl | rfl
    · change N 1 + N 2 ≤ N 0 + N 1 + N 2
      omega
    · change N 0 + N 1 ≤ N 0 + N 1 + N 2
      omega
    · change N 0 + N 2 ≤ N 0 + N 1 + N 2
      omega
  have bands (q : ℝ × ℤ) (hq : q ∈ U) :
      (δ q / 2 ≤ outArg (I (row q)) (si (row q)) q ∧
        outArg (I (row q)) (si (row q)) q ≤ 2 * δ q) ∧
      (δ q / 2 ≤ outArg (J (row q)) (sj (row q)) q ∧
        outArg (J (row q)) (sj (row q)) q ≤ 2 * δ q) := by
    have h : -(δ q) < q.1 - y ∧ q.1 - y < δ q := abs_lt.mp (crosses q hq)
    have hδ : 0 < δ q := zpow_pos two_pos q.2
    obtain ⟨hleft, hright⟩ := h
    by_cases hl : q.1 - y < -(δ q / 2)
    · have hr : row q = 0 := ite_eq_left hl
      rw [hr]
      change (δ q / 2 ≤ y - (q.1 - δ q) ∧ y - (q.1 - δ q) ≤ 2 * δ q) ∧
        (δ q / 2 ≤ y - q.1 ∧ y - q.1 ≤ 2 * δ q)
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [hleft, hright, hδ, hl]
    · have hl' := le_of_not_gt hl
      by_cases hh : δ q / 2 < q.1 - y
      · have hr : row q = 2 := by simp [row, hl, hh]
        rw [hr]
        change (δ q / 2 ≤ q.1 + δ q - y ∧ q.1 + δ q - y ≤ 2 * δ q) ∧
          (δ q / 2 ≤ q.1 - y ∧ q.1 - y ≤ 2 * δ q)
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [hleft, hright, hδ, hh]
      · have hh' := le_of_not_gt hh
        have hr : row q = 1 := by simp [row, hl, hh]
        rw [hr]
        change (δ q / 2 ≤ q.1 + δ q - y ∧ q.1 + δ q - y ≤ 2 * δ q) ∧
          (δ q / 2 ≤ y - (q.1 - δ q) ∧ y - (q.1 - δ q) ≤ 2 * δ q)
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [hl', hh', hδ]
  let residue (k : ℤ) : Fin 3 := ⟨(k % 3).toNat, by omega⟩
  have separated {p q : ℝ × ℤ} (hk : p.2 < q.2) (hr : residue p.2 = residue q.2) :
      2 * δ p < δ q / 2 := by
    have hm := congrArg Fin.val hr
    change (p.2 % 3).toNat = (q.2 % 3).toNat at hm
    have hgap : p.2 + 3 ≤ q.2 := by omega
    have hpow : (2 : ℝ) ^ (p.2 + 3) ≤ δ q :=
      zpow_le_zpow_right₀ one_le_two hgap
    have hthree : (2 : ℝ) ^ (3 : ℤ) = 8 := by norm_num
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), hthree] at hpow
    change δ p * 8 ≤ δ q at hpow
    have hpos : 0 < δ p := zpow_pos two_pos p.2
    linarith only [hpow, hpos]
  -- For a fixed row and residue, charge both the representative transitions
  -- and the within-scale transitions to the two retained ranks.
  have classCode (S : Finset (ℝ × ℤ)) (f g : ℝ × ℤ → ℕ) (a b : ℕ) (sf sg : Bool)
      (hbound : ∀ q ∈ S, f q ≤ a ∧ g q ≤ b)
      (hproj : ∀ p ∈ S, ∀ q ∈ S, f p = f q → g p = g q → p = q)
      (hscale : ∀ p ∈ S, ∀ q ∈ S, p.2 < q.2 → f p ≤ f q ∧ g p ≤ g q)
      (hcenter : ∀ p ∈ S, ∀ q ∈ S, p.2 = q.2 → p.1 ≤ q.1 →
        (if sf then f p ≤ f q else f q ≤ f p) ∧
        (if sg then g p ≤ g q else g q ≤ g p)) :
      ∃ code : ℝ × ℤ → ℕ, Set.InjOn code (S : Set (ℝ × ℤ)) ∧
        ∀ q ∈ S, code q ≤ 2 * (a + b) := by
    let fiber (k : ℤ) := S.filter (fun q => q.2 = k)
    have fiberSelf {q : ℝ × ℤ} (hq : q ∈ S) : q ∈ fiber q.2 :=
      Finset.mem_filter.mpr ⟨hq, rfl⟩
    have fiberInfo {q : ℝ × ℤ} {k : ℤ} (hq : q ∈ fiber k) : q ∈ S ∧ q.2 = k :=
      Finset.mem_filter.mp hq
    let rep (k : ℤ) : ℝ × ℤ :=
      if h : (fiber k).Nonempty then Classical.choose h else (0, k)
    have repMem {k : ℤ} (h : (fiber k).Nonempty) : rep k ∈ fiber k := by
      simpa only [rep, dite_eq_left h] using (Classical.choose_spec h)
    let repScore (k : ℤ) := f (rep k) + g (rep k)
    have repStrict {p q : ℝ × ℤ} (hp : p ∈ S) (hq : q ∈ S) (hk : p.2 < q.2) :
        repScore p.2 < repScore q.2 := by
      obtain ⟨hpS, hpK⟩ := fiberInfo (repMem ⟨p, fiberSelf hp⟩)
      obtain ⟨hqS, hqK⟩ := fiberInfo (repMem ⟨q, fiberSelf hq⟩)
      have hk' : (rep p.2).2 < (rep q.2).2 := by rw [hpK, hqK]; exact hk
      obtain ⟨hf, hg⟩ := hscale _ hpS _ hqS hk'
      change f (rep p.2) + g (rep p.2) < f (rep q.2) + g (rep q.2)
      by_contra! h
      have he := hproj _ hpS _ hqS (by omega) (by omega)
      exact hk'.ne (congrArg Prod.snd he)
    let values (F : ℝ × ℤ → ℕ) (k : ℤ) := (fiber k).image F
    let lo (F : ℝ × ℤ → ℕ) (k : ℤ) :=
      if h : (values F k).Nonempty then (values F k).min' h else 0
    let hi (F : ℝ × ℤ → ℕ) (k : ℤ) :=
      if h : (values F k).Nonempty then (values F k).max' h else 0
    have endpoints (F : ℝ × ℤ → ℕ) {q : ℝ × ℤ} (hq : q ∈ S) :
        lo F q.2 ∈ values F q.2 ∧ hi F q.2 ∈ values F q.2 ∧
          lo F q.2 ≤ F q ∧ F q ≤ hi F q.2 := by
      have hm : F q ∈ values F q.2 := Finset.mem_image_of_mem F (fiberSelf hq)
      have hn : (values F q.2).Nonempty := ⟨F q, hm⟩
      simp only [lo, hi, dite_eq_left hn]
      exact ⟨Finset.min'_mem _ _, Finset.max'_mem _ _, Finset.min'_le _ _ hm,
        Finset.le_max' _ _ hm⟩
    -- Reflect a decreasing sequence inside its rank interval, without changing its band.
    let adj (F : ℝ × ℤ → ℕ) (s : Bool) (q : ℝ × ℤ) :=
      if s then F q else lo F q.2 + (hi F q.2 - F q)
    have adjBand (F : ℝ × ℤ → ℕ) (s : Bool) {q : ℝ × ℤ} (hq : q ∈ S) :
        lo F q.2 ≤ adj F s q ∧ adj F s q ≤ hi F q.2 := by
      obtain ⟨_, _, hlo, hhi⟩ := endpoints F hq
      cases s
      · change lo F q.2 ≤ lo F q.2 + (hi F q.2 - F q) ∧
          lo F q.2 + (hi F q.2 - F q) ≤ hi F q.2
        constructor <;> omega
      · exact ⟨hlo, hhi⟩
    have adjAcross (F : ℝ × ℤ → ℕ) (s : Bool) {p q : ℝ × ℤ} (hp : p ∈ S) (hq : q ∈ S)
        (hk : p.2 < q.2) (hF : ∀ x ∈ S, ∀ z ∈ S, x.2 < z.2 → F x ≤ F z) :
        adj F s p ≤ adj F s q := by
      obtain ⟨x, hx, hxhi⟩ := Finset.mem_image.mp (endpoints F hp).2.1
      obtain ⟨z, hz, hzlo⟩ := Finset.mem_image.mp (endpoints F hq).1
      obtain ⟨hxS, hxK⟩ := fiberInfo hx
      obtain ⟨hzS, hzK⟩ := fiberInfo hz
      have hxz : x.2 < z.2 := by rw [hxK, hzK]; exact hk
      have hband : hi F p.2 ≤ lo F q.2 := by
        rw [← hxhi, ← hzlo]
        exact hF x hxS z hzS hxz
      exact (adjBand F s hp).2.trans (hband.trans (adjBand F s hq).1)
    have adjWithin (F : ℝ × ℤ → ℕ) (s : Bool) {p q : ℝ × ℤ} (hp : p ∈ S) (hq : q ∈ S)
        (hk : p.2 = q.2) (h : if s then F p ≤ F q else F q ≤ F p) :
        adj F s p ≤ adj F s q ∧ (adj F s p = adj F s q → F p = F q) := by
      cases s
      · have hpHi := (endpoints F hp).2.2.2
        have hqHi := (endpoints F hq).2.2.2
        change F q ≤ F p at h
        change lo F p.2 + (hi F p.2 - F p) ≤ lo F q.2 + (hi F q.2 - F q) ∧
          (lo F p.2 + (hi F p.2 - F p) = lo F q.2 + (hi F q.2 - F q) → F p = F q)
        rw [hk] at hpHi ⊢
        constructor
        · omega
        · intro he
          omega
      · exact ⟨h, fun he => he⟩
    have adjBound (F : ℝ × ℤ → ℕ) (s : Bool) (M : ℕ) {q : ℝ × ℤ} (hq : q ∈ S)
        (hF : ∀ x ∈ S, F x ≤ M) : adj F s q ≤ M := by
      obtain ⟨x, hx, hxhi⟩ := Finset.mem_image.mp (endpoints F hq).2.1
      have hmax : hi F q.2 ≤ M := by
        rw [← hxhi]
        exact hF x (fiberInfo hx).1
      exact (adjBand F s hq).2.trans hmax
    let code (q : ℝ × ℤ) := repScore q.2 + (adj f sf q + adj g sg q)
    have codeAcross {p q : ℝ × ℤ} (hp : p ∈ S) (hq : q ∈ S) (hk : p.2 < q.2) :
        code p < code q := by
      have hf := adjAcross f sf hp hq hk (fun x hx z hz hxz => (hscale x hx z hz hxz).1)
      have hg := adjAcross g sg hp hq hk (fun x hx z hz hxz => (hscale x hx z hz hxz).2)
      exact add_lt_add_of_lt_of_le (repStrict hp hq hk) (Nat.add_le_add hf hg)
    have codeWithin {p q : ℝ × ℤ} (hp : p ∈ S) (hq : q ∈ S) (hk : p.2 = q.2)
        (hc : p.1 ≤ q.1) (he : code p = code q) : p = q := by
      obtain ⟨hf, hg⟩ := hcenter p hp q hq hk hc
      obtain ⟨hf', ef⟩ := adjWithin f sf hp hq hk hf
      obtain ⟨hg', eg⟩ := adjWithin g sg hp hq hk hg
      change repScore p.2 + (adj f sf p + adj g sg p) =
        repScore q.2 + (adj f sf q + adj g sg q) at he
      rw [hk] at he
      exact hproj p hp q hq (ef (by omega)) (eg (by omega))
    refine ⟨code, ?_, ?_⟩
    · intro p hp q hq he
      change p ∈ S at hp
      change q ∈ S at hq
      rcases lt_trichotomy p.2 q.2 with hk | hk | hk
      · exact ((codeAcross hp hq hk).ne he).elim
      · rcases le_total p.1 q.1 with hc | hc
        · exact codeWithin hp hq hk hc he
        · exact (codeWithin hq hp hk.symm hc he.symm).symm
      · exact ((codeAcross hq hp hk).ne he.symm).elim
    · intro q hq
      have hr := hbound _ (fiberInfo (repMem ⟨q, fiberSelf hq⟩)).1
      have hf := adjBound f sf a hq (fun x hx => (hbound x hx).1)
      have hg := adjBound g sg b hq (fun x hx => (hbound x hx).2)
      change f (rep q.2) + g (rep q.2) + (adj f sf q + adj g sg q) ≤ 2 * (a + b)
      obtain ⟨hrf, hrg⟩ := hr
      omega
  let rowClass (r s : Fin 3) := U.filter (fun q => row q = r ∧ residue q.2 = s)
  have groupInfo {r s : Fin 3} {q : ℝ × ℤ} (hq : q ∈ rowClass r s) :
      q ∈ U ∧ (row q = r ∧ residue q.2 = s) :=
    Finset.mem_filter.mp hq
  have groupCode (r s : Fin 3) :
      ∃ code : ℝ × ℤ → ℕ, Set.InjOn code (rowClass r s : Set (ℝ × ℤ)) ∧
        ∀ q ∈ rowClass r s, code q ≤ 2 * total := by
    obtain ⟨code, hinj, hcode⟩ :=
      classCode (rowClass r s) (outRank (I r) (si r)) (outRank (J r) (sj r))
        (N (I r)) (N (J r)) (si r) (sj r) (by
          intro q hq
          have h := (groupInfo hq).1
          exact ⟨outBound _ _ h, outBound _ _ h⟩) (by
          intro p hp q hq hi hj
          have hpU := (groupInfo hp).1
          have hqU := (groupInfo hq).1
          exact projection _ _ _ (rowCover r) hpU hqU
            (outEq _ _ hpU hqU hi) (outEq _ _ hpU hqU hj)) (by
          intro p hp q hq hk
          obtain ⟨hpU, hpr, hps⟩ := groupInfo hp
          obtain ⟨hqU, hqr, hqs⟩ := groupInfo hq
          have hgap := separated hk (hps.trans hqs.symm)
          obtain ⟨⟨_, hpi⟩, ⟨_, hpj⟩⟩ := bands p hpU
          obtain ⟨⟨hqi, _⟩, ⟨hqj, _⟩⟩ := bands q hqU
          rw [hpr] at hpi hpj
          rw [hqr] at hqi hqj
          exact ⟨outMono _ _ hpU hqU (hpi.trans (hgap.le.trans hqi)),
            outMono _ _ hpU hqU (hpj.trans (hgap.le.trans hqj))⟩) (by
          intro p hp q hq hk hc
          have hpU := (groupInfo hp).1
          have hqU := (groupInfo hq).1
          exact ⟨outCenter _ _ hpU hqU hk hc, outCenter _ _ hpU hqU hk hc⟩)
    exact ⟨code, hinj, fun q hq => (hcode q hq).trans (Nat.mul_le_mul_left 2 (rowBound r))⟩
  let code (r s : Fin 3) := Classical.choose (groupCode r s)
  have codeSpec (r s : Fin 3) := Classical.choose_spec (groupCode r s)
  let key (q : ℝ × ℤ) : (Fin 3 × Fin 3) × ℕ :=
    ((row q, residue q.2), code (row q) (residue q.2) q)
  have selfGroup {q : ℝ × ℤ} (hq : q ∈ U) : q ∈ rowClass (row q) (residue q.2) :=
    Finset.mem_filter.mpr ⟨hq, rfl, rfl⟩
  let target := (Finset.univ : Finset (Fin 3 × Fin 3)).product (Finset.range (1 + 2 * total))
  have count : U.card ≤ target.card := by
    apply Finset.card_le_card_of_injOn key
    · intro q hq
      change q ∈ U at hq
      change key q ∈ target
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_univ _, Finset.mem_range.mpr ?_⟩
      have hb : code (row q) (residue q.2) q ≤ 2 * total :=
        (codeSpec (row q) (residue q.2)).2 q (selfGroup hq)
      change code (row q) (residue q.2) q < 1 + 2 * total
      exact lt_of_le_of_lt hb (by omega)
    · intro p hp q hq he
      change p ∈ U at hp
      change q ∈ U at hq
      have hr : row p = row q := congrArg (fun x : (Fin 3 × Fin 3) × ℕ => x.1.1) he
      have hs : residue p.2 = residue q.2 :=
        congrArg (fun x : (Fin 3 × Fin 3) × ℕ => x.1.2) he
      have hval : code (row p) (residue p.2) p = code (row q) (residue q.2) q :=
        congrArg Prod.snd he
      have hq' := selfGroup hq
      rw [← hr, ← hs] at hq' hval
      exact (codeSpec (row p) (residue p.2)).1 (selfGroup hp) hq' hval
  have targetCard : target.card = 9 * (1 + 2 * total) := by
    simp [target]
  rw [targetCard] at count
  exact count

end Zygmund.Lacunary
