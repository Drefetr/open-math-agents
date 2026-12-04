import Order67SoleIsolateDegreeSixRows

/-! The global budget and the local singleton exception for outside topology
398, where two edges at the same outside endpoint are missing. -/
namespace Erdos151.Order67.RootCoverageGroup398

private theorem B_side_linear (i q e t b a d L V s c left seven weak : Nat)
    (hi : i ≤ 5) (hq : q ≤ 5) (he : e ≤ 1 ∧ e ≤ q) (ha : a ≤ 2)
    (hWidth : 6 ≤ i + q) (hb : b + i ≤ 5) (ht : t + e ≤ q)
    (hV0 : t = 0 → V = 0) (hV1 : t = 1 → V + i ≤ 5)
    (hV2 : i = 3 → V ≤ 2 * t) (hV4 : i = 4 → V ≤ t)
    (hShort : 10 ≤ 2 * i + s + V + b)
    (hOldOmit : i < 5 → 2 ≤ s + t + e)
    (hSmallD : d ≤ 1 → L ≤ i + d)
    (hQOne : q = 1 → d ≤ 2 → L + a ≤ i + d + 1)
    (hQTwo : q = 2 → e = 1 → L + a ≤ i + d)
    (hCap : 2 ≤ b → 1 ≤ c) (hLeft : 10 ≤ 2 * q + L + left)
    (hSeven : 2 ≤ q + seven) (hWeak : 4 + 2 * e ≤ 2 * q + a + weak)
    (hBudget : q + t + c + d + s + left + seven + weak ≤ 4 + e) :
    2 ≤ q ∧ (i = 5 ∨ (i = 4 ∧ e = 1 ∧
      ((q = 3 ∧ d ≤ 1 ∧ 3 + d ≤ L) ∨ (q = 4 ∧ d = 0 ∧ 2 ≤ L)))) := by
  have hqTwo : 2 ≤ q := by
    by_contra! hSmall
    have hOne : q = 1 := by omega
    have hD : d ≤ 2 := by omega
    have hL := hQOne hOne hD
    omega
  refine ⟨hqTwo, ?_⟩
  by_cases hOld : i = 5
  · exact Or.inl hOld
  · have hS := hOldOmit (by omega)
    have hOne : e = 1 := by
      by_contra hNot
      have hZero : e = 0 := by omega
      have hd : d = 0 := by omega
      have hL := hSmallD (hd.le.trans (by decide))
      omega
    have hCases : q = 2 ∨ q = 3 ∨ q = 4 := by omega
    rcases hCases with hTwo | hThree | hFour
    · have hiFour : i = 4 := by omega
      have hV := hV4 hiFour
      have hL := hQTwo hTwo hOne
      omega
    · have hiFour : i = 4 := by
        by_contra hn
        have hiThree : i = 3 := by omega
        have hV := hV2 hiThree
        have hC : b ≤ c + 1 := by
          by_cases h : 2 ≤ b
          · have := hCap h
            omega
          · omega
        have hd : d = 0 := by
          have ht' : t ≤ 1 ∨ 2 ≤ t := by omega
          rcases ht' with ht' | ht' <;> omega
        have hL := hSmallD (hd.le.trans (by decide))
        have ht' : t ≤ 1 ∨ 2 ≤ t := by omega
        rcases ht' with ht' | ht' <;> omega
      have hV := hV4 hiFour
      exact Or.inr ⟨hiFour, hOne, Or.inl ⟨hThree, by omega, by omega⟩⟩
    · have hTc : t = 0 ∨ t = 1 := by omega
      have hiFour : i = 4 := by
        rcases hTc with h0 | h1
        · have hV := hV0 h0
          omega
        · have hV := hV1 h1
          have hb' : b ≤ 1 := by
            by_contra! h
            have := hCap h
            omega
          omega
      refine Or.inr ⟨hiFour, hOne, Or.inr ⟨hFour, ?_, ?_⟩⟩
      · rcases hTc with h0 | h1
        · have hV := hV0 h0
          omega
        · omega
      · rcases hTc with h0 | h1
        · have hV := hV0 h0
          omega
        · omega

private theorem twice_sub_cost {n k x : Nat} (hk : k ≤ n) (h : 2 * (n - k) ≤ x) :
    2 * n ≤ 2 * k + x := by omega

private theorem weak_charge {q e a : Nat} (he : e ≤ q) :
    4 + 2 * e ≤ 2 * q + a + (4 - (2 * (q - e) + a)) := by omega

private theorem clipped_left_charge {q L : Nat} (hq : q ≤ 5) :
    10 ≤ 2 * q + L + (2 * (5 - q) - L) := by omega

/-- Coarse classification of global supports on the five-vertex outside side.
Here b counts selected special-column attachments, V counts selected ordinary
column attachments, and s is the omitted-old shortage. -/
theorem B_side_numeric (i q e t b a d L V s : Nat)
    (hi : i ≤ 5) (hq : q ≤ 5) (he : e ≤ 1 ∧ e ≤ q) (ha : a ≤ 2)
    (hWidth : 6 ≤ i + q) (hb : b ≤ 5 - i) (ht : t ≤ q - e)
    (hV0 : t = 0 → V = 0) (hV1 : t = 1 → V ≤ 5 - i)
    (hV2 : i = 3 → V ≤ 2 * t) (hV4 : i = 4 → V ≤ t)
    (hShort : 2 * (5 - i) ≤ s + V + b)
    (hOldOmit : i < 5 → 2 - (t + e) ≤ s)
    (hSmallD : d ≤ 1 → L ≤ i + d)
    (hQOne : q = 1 → d ≤ 2 → L + a ≤ i + d + 1)
    (hQTwo : q = 2 → e = 1 → L + a ≤ i + d)
    (hBudget : (q - e) + t + min 2 (b - 1) + d + s +
      (2 * (5 - q) - L) + (2 - q) + (4 - (2 * (q - e) + a)) ≤ 4) :
    2 ≤ q ∧ (i = 5 ∨ (i = 4 ∧ e = 1 ∧
      ((q = 3 ∧ d ≤ 1 ∧ 3 + d ≤ L) ∨ (q = 4 ∧ d = 0 ∧ 2 ≤ L)))) := by
  let rest := t + min 2 (b - 1) + d + s + (2 * (5 - q) - L) + (2 - q) + (4 - (2 * (q - e) + a))
  have hRest : q - e + rest ≤ 4 := by simpa only [rest, Nat.add_assoc] using hBudget
  have hLinearBudget : q + t + min 2 (b - 1) + d + s +
      (2 * (5 - q) - L) + (2 - q) + (4 - (2 * (q - e) + a)) ≤ 4 + e := by
    have hReg : (q - e) + e = q := Nat.sub_add_cancel he.2
    calc
      _ = q + rest := by simp only [rest, Nat.add_assoc]
      _ = ((q - e) + e) + rest := congrArg (· + rest) hReg.symm
      _ = ((q - e) + rest) + e := Nat.add_right_comm ..
      _ ≤ _ := Nat.add_le_add_right hRest _
  clear hBudget hRest rest
  have hShort' : 10 ≤ 2 * i + s + V + b := by
    simpa only [Nat.add_assoc] using twice_sub_cost hi hShort
  have hOldOmit' (h : i < 5) : 2 ≤ s + t + e := by
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      Nat.le_add_of_sub_le (hOldOmit h)
  have hCharge (h : 2 ≤ b) : 1 ≤ min 2 (b - 1) :=
    le_min (by decide) (Nat.le_sub_of_add_le h)
  exact B_side_linear i q e t b a d L V s (min 2 (b - 1))
    (2 * (5 - q) - L) (2 - q) (4 - (2 * (q - e) + a))
    hi hq he ha hWidth (Nat.add_le_of_le_sub hi hb) (Nat.add_le_of_le_sub he.2 ht)
    hV0 (fun h => Nat.add_le_of_le_sub hi (hV1 h))
    hV2 hV4 hShort' hOldOmit' hSmallD hQOne hQTwo hCharge
    (clipped_left_charge hq) (Nat.sub_le_iff_le_add'.mp (show 2 - q ≤ 2 - q from le_rfl))
    (weak_charge he.2) hLinearBudget

/-- A grade-nine singleton old row has exactly one possible rank. It keeps
both old highs and chooses the mixed triple, with no off-center excess. -/
theorem singleton_center_numeric
    (m w p old out excess sumGrade : Nat) (root mix special : Bool)
    (hm : m ≤ 3) (hp : p ≤ (if root then 1 else 0) + 1)
    (hWidth : w ≤ p + 2 * m) (hParts : w = (if root then 1 else 0) + old + out)
    (hOld : old ≤ 4) (hRootDisjoint : root = true → old = 0) (hOut : out ≤ 5)
    (hMix : mix = true → out = 3 ∧ special = true)
    (hRootEx : (if root then 0 else old - 2) ≤ excess)
    (hExcess : mix = false → 3 ≤ out →
      (if special then (out - 2) + 2 * (out - 3) else 3 * (out - 2)) +
        (if root then 0 else old - 2) ≤ excess)
    (hGrade : sumGrade ≤ 10 * w)
    (hGradeNoRoot : root = false → sumGrade ≤ 9 * w + 3)
    (hTightSpecial : out = 3 → special = true → sumGrade ≤ 9 * w + (if root then 1 else 0) + 2)
    (hSmallMixed : mix = true → root = false → w = 7 → sumGrade ≤ 9 * w + 1)
    (hRaw : degreeSixFloor m + (9 - m - 2) + excess ≤ 5 * (9 + m - w) + sumGrade) :
    m = 1 ∧ root = true ∧ mix = true ∧ w = 4 ∧ excess = 0 ∧ sumGrade = 39 := by
  have hmCases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hmCases with rfl | rfl | rfl | rfl
  · cases root <;> simp [degreeSixFloor] at * <;> omega
  · simp only [degreeSixFloor] at hRaw
    have hr : root = true := by
      cases root
      · simp at hp
        omega
      · rfl
    have ho := hRootDisjoint hr
    subst root
    simp only [↓reduceIte] at hp hParts
    have hFour : w = 4 := by omega
    have hOutThree : out = 3 := by omega
    cases mix
    · have hEx := hExcess rfl hOutThree.ge
      cases special
      · simp only [Bool.false_eq_true, ↓reduceIte] at hEx
        omega
      · have ht := hTightSpecial hOutThree rfl
        simp only [↓reduceIte] at hEx ht
        omega
    · have hm := (hMix rfl).2
      have ht := hTightSpecial hOutThree hm
      simp only [↓reduceIte] at ht
      exact ⟨rfl, rfl, rfl, hFour, by omega, by omega⟩
  · simp only [degreeSixFloor] at hRaw
    by_cases hw : w ≤ 4
    · omega
    · cases root
      · have hG := hGradeNoRoot rfl
        simp only [Bool.false_eq_true, ↓reduceIte] at hp
        omega
      · have ho := hRootDisjoint rfl
        simp only [↓reduceIte] at hParts
        have hOutFour : 4 ≤ out := by omega
        have hNoMix : mix = false := by cases mix <;> simp_all
        have hEx := hExcess hNoMix (by omega)
        cases special <;> simp only [Bool.false_eq_true, ↓reduceIte] at hp hEx <;> omega
  · simp only [degreeSixFloor] at hRaw
    cases root
    · have hG := hGradeNoRoot rfl
      simp only [Bool.false_eq_true, ↓reduceIte] at hp hParts hRootEx
      have hw : w = 7 := by omega
      have hOutThree : 3 ≤ out := by omega
      cases mix
      · have hEx := hExcess rfl hOutThree
        cases special
        · simp only [Bool.false_eq_true, ↓reduceIte] at hEx
          omega
        · by_cases hOut3 : out = 3
          · have ht := hTightSpecial hOut3 rfl
            simp only [Bool.false_eq_true, ↓reduceIte] at hEx ht
            omega
          · simp only [Bool.false_eq_true, ↓reduceIte] at hEx
            omega
      · have hg := hSmallMixed rfl rfl hw
        have hs := (hMix rfl).1
        omega
    · have ho := hRootDisjoint rfl
      simp only [↓reduceIte] at hParts
      have hOutFour : 4 ≤ out := by omega
      have hNoMix : mix = false := by cases mix <;> simp_all
      have hEx := hExcess hNoMix (by omega)
      cases special <;> simp only [Bool.false_eq_true, ↓reduceIte] at hEx <;> omega

/-- When all old vertices are selected and column zero is saturated, the
extra two contacts there leave room for at most one weak-side attachment. -/
theorem saturated_zero_bound (q d shortage L a : Nat) (hq : q ≤ 4)
    (hOld : L + a ≤ 5 + d) (hBudget : d + q + shortage ≤ 4)
    (hCapacity : 2 * (5 - q) + 2 ≤ L + shortage) : 3 ≤ q ∧ a ≤ q - 3 := by
  omega

/-- If both weak-side columns receive old attachments, the three-column
global support forces every old row to spend its width with equality. -/
theorem both_weak_three_exact (d shortage L : Nat)
    (hOld : L + 2 ≤ 5 + d) (hBudget : d + 3 + shortage ≤ 4)
    (hCapacity : 4 ≤ L + shortage) :
    d + shortage = 1 ∧ L + shortage = 4 ∧ L + 2 = 5 + d := by
  omega

/-- With every singly attached old vertex losing a spoke, the only
global rows choose either all five outside B vertices, or three including
the special column and leave two full old rows on the omitted pair. -/
theorem all_singletons_cold_numeric (q e d shortage L weak weakRows full : Nat)
    (hq : 2 ≤ q) (hqmax : q ≤ 5) (he : e ≤ 1)
    (hBudget : d + (q - e) + shortage + (4 - 2 * (q - e) - weak) ≤ 4)
    (hQ : 2 * (5 - q) ≤ L + shortage)
    (hFull : full ≤ d) (hFullL : 2 * full ≤ L) (hL : L ≤ 2 * (5 - q) ∨ e = 0)
    (hOne : e = 1 → q = 4 → full = 0) (hWeak : weak ≤ 2)
    (hWeakRows : weak ≤ 2 * weakRows) (hCut : L ≤ d + full)
    (hCutWithWeak : e = 1 → L + weakRows ≤ d + full) :
    e = 1 ∧ ((q = 3 ∧ d = 2 ∧ weak = 0 ∧ full = 2) ∨ (q = 5 ∧ d = 0)) := by
  have hE : e = 1 := by
    by_contra hn
    have he0 : e = 0 := by omega
    subst e
    omega
  subst e
  have hCases : q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  refine ⟨rfl, ?_⟩
  rcases hCases with rfl | rfl | rfl | rfl
  · have hCut' := hCutWithWeak rfl
    omega
  · have hCut' := hCutWithWeak rfl
    omega
  · have hf := hOne rfl rfl
    omega
  · omega

end Erdos151.Order67.RootCoverageGroup398
