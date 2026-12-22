import Order67ThirteenHighTwelveNoEightATerminalPureNoExcess
import Order67ThirteenHighTwelveNoEightATerminalPureNoLowGrade

/-! Cross-support saturation for the rank-twelve P–A terminal argument. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

/-- Two equal-sized independent high supports cannot have a strict excess on one
crossing side when every crossing degree on the other side is at most two and
all vertices on the first side have at least two contacts. -/
theorem rank_twelve_no_eight_crossing_support_no_strict_excess
    {G : SimpleGraph (Fin 67)} {S T : Finset (Fin 67)}
    (hCard : S.card = T.card)
    (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ Bare G x y)
    (hT : ∀ x ∈ T, ∀ y ∈ T, ¬ Bare G x y)
    (hTlow : ∀ y ∈ T \ S, 2 ≤ bareContacts G S y)
    (hSup : ∀ x ∈ S \ T, bareContacts G T x ≤ 2)
    (hExcess : ∃ y ∈ T \ S, 2 < bareContacts G S y) : False := by
  classical
  have bareSym {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm, fun ⟨z, hza, hzb⟩ => h.2 ⟨z, hzb, hza⟩⟩
  have restrict {A C : Finset (Fin 67)} {v : Fin 67} (hv : v ∈ C)
      (hC : ∀ x ∈ C, ∀ y ∈ C, ¬ Bare G x y) :
      A.filter (Bare G v) = (A \ C).filter (Bare G v) := by
    ext w
    simp only [mem_filter, mem_sdiff]
    exact ⟨fun ⟨hw, hvw⟩ => ⟨⟨hw, fun hwC => (hC v hv w hwC) hvw⟩, hvw⟩,
      fun ⟨⟨hw, _⟩, hvw⟩ => ⟨hw, hvw⟩⟩
  have hEq : (∑ x ∈ S \ T, bareContacts G T x) =
      ∑ y ∈ T \ S, bareContacts G S y := by
    unfold bareContacts
    calc
      _ = ∑ x ∈ S \ T, #((T \ S).filter (Bare G x)) := by
        apply sum_congr rfl
        intro x hx
        rw [restrict (A := T) (mem_sdiff.mp hx).1 hS]
      _ = ∑ x ∈ S \ T, ∑ y ∈ T \ S, if Bare G x y then 1 else 0 := by simp
      _ = ∑ y ∈ T \ S, ∑ x ∈ S \ T, if Bare G x y then 1 else 0 := sum_comm
      _ = ∑ y ∈ T \ S, ∑ x ∈ S \ T, if Bare G y x then 1 else 0 := by
        apply sum_congr rfl
        intro y hy
        apply sum_congr rfl
        intro x hx
        by_cases hb : Bare G x y
        · simp [hb, bareSym hb]
        · have hrev : ¬ Bare G y x := fun h => hb (bareSym h)
          simp [hb, hrev]
      _ = ∑ y ∈ T \ S, #((S \ T).filter (Bare G y)) := by simp
      _ = _ := by
        apply sum_congr rfl
        intro y hy
        rw [(restrict (A := S) (mem_sdiff.mp hy).1 hT).symm]
      _ = _ := rfl
  have hSTstrict : 2 * (T \ S).card <
      ∑ y ∈ T \ S, bareContacts G S y := by
    obtain ⟨y, hy, hyEx⟩ := hExcess
    have hlt : (∑ _y ∈ T \ S, (2 : ℕ)) <
        ∑ y ∈ T \ S, bareContacts G S y :=
      sum_lt_sum hTlow ⟨y, hy, hyEx⟩
    simpa [Nat.mul_comm] using hlt
  have hTSupper :
      ∑ x ∈ S \ T, bareContacts G T x ≤ 2 * (S \ T).card := by
    have h := sum_le_sum hSup
    simpa [Nat.mul_comm] using h
  have hDiff : (T \ S).card = (S \ T).card := by
    have h1 := card_sdiff_add_card_inter T S
    have h2 := card_sdiff_add_card_inter S T
    rw [inter_comm] at h1
    omega
  rw [← hEq] at hSTstrict
  rw [hDiff] at hSTstrict
  omega

/-- A reusable terminal pair: a zero-shortage support gives two contacts from
every omitted high, while a pure second support caps every crossing degree at 2. -/
theorem rank_twelve_no_eight_crossing_support_no_omitted_high_excess
    {G : SimpleGraph (Fin 67)} {H X T : Finset (Fin 67)}
    (hXsub : X ⊆ H) (hTsub : T ⊆ H) (hXcard : X.card = 6) (hTcard : T.card = 6)
    (hX : G.IsIndepSet X) (hT : G.IsIndepSet T)
    (hXshort : ∀ y ∈ H \ X, 2 ≤ bareContacts G X y)
    (hTcap : ∀ x ∈ H \ T, bareContacts G T x ≤ 2)
    (hy : ∃ y ∈ T \ X, 2 < bareContacts G X y) : False := by
  apply rank_twelve_no_eight_crossing_support_no_strict_excess (hXcard.trans hTcard.symm)
  · intro x hx y hy
    intro hxy
    exact hX hx hy hxy.1.ne hxy.1
  · intro x hx y hy
    intro hxy
    exact hT hx hy hxy.1.ne hxy.1
  · intro y hy
    exact hXshort y (by
      have hyH := hTsub (Finset.mem_sdiff.mp hy).1
      exact Finset.mem_sdiff.mpr ⟨hyH, fun hyX => (Finset.mem_sdiff.mp hy).2 hyX⟩)
  · intro x hx
    exact hTcap x (Finset.mem_sdiff.mpr ⟨hXsub (Finset.mem_sdiff.mp hx).1,
      (Finset.mem_sdiff.mp hx).2⟩)
  · exact hy

/-- The dual crossing obstruction: a strict deficit on X\T is incompatible with
two contacts from every omitted member of T. -/
theorem rank_twelve_no_eight_crossing_support_no_omitted_high_deficit
    {G : SimpleGraph (Fin 67)} {H X T : Finset (Fin 67)}
    (hXsub : X ⊆ H) (hTsub : T ⊆ H) (hXcard : X.card = 6) (hTcard : T.card = 6)
    (hX : G.IsIndepSet X) (hT : G.IsIndepSet T)
    (hXshort : ∀ y ∈ H \ X, 2 ≤ bareContacts G X y)
    (hTcap : ∀ x ∈ H \ T, bareContacts G T x ≤ 2)
    (hx : ∃ x ∈ X \ T, bareContacts G T x < 2) : False := by
  classical
  let B : SimpleGraph (Fin 67) :=
    ⟨Bare G, ⟨fun _ _ h => ⟨h.1.symm, fun ⟨z, hza, hzb⟩ => h.2 ⟨z, hzb, hza⟩⟩⟩,
      ⟨fun _ h => h.1.ne rfl⟩⟩
  have hXind : ∀ x ∈ X, ∀ y ∈ X, ¬ B.Adj x y := by
    intro x hx y hy hxy
    exact hX hx hy hxy.1.ne hxy.1
  have hTind : ∀ x ∈ T, ∀ y ∈ T, ¬ B.Adj x y := by
    intro x hx y hy hxy
    exact hT hx hy hxy.1.ne hxy.1
  have hXbare : ∀ x ∈ X, ∀ y ∈ X, ¬ Bare G x y := by
    intro x hx y hy hxy
    exact hX hx hy hxy.1.ne hxy.1
  have hTbare : ∀ x ∈ T, ∀ y ∈ T, ¬ Bare G x y := by
    intro x hx y hy hxy
    exact hT hx hy hxy.1.ne hxy.1
  have bareSym {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm, fun ⟨z, hza, hzb⟩ => h.2 ⟨z, hzb, hza⟩⟩
  have restrict {A C : Finset (Fin 67)} {v : Fin 67} (hv : v ∈ C)
      (hC : ∀ x ∈ C, ∀ y ∈ C, ¬ Bare G x y) :
      A.filter (Bare G v) = (A \ C).filter (Bare G v) := by
    ext w
    simp only [mem_filter, mem_sdiff]
    exact ⟨fun ⟨hw, hvw⟩ => ⟨⟨hw, fun hwC => (hC v hv w hwC) hvw⟩, hvw⟩,
      fun ⟨⟨hw, _⟩, hvw⟩ => ⟨hw, hvw⟩⟩
  have hEq : (∑ x ∈ X \ T, bareContacts G T x) =
      ∑ y ∈ T \ X, bareContacts G X y := by
    unfold bareContacts
    calc
      _ = ∑ x ∈ X \ T, #((T \ X).filter (Bare G x)) := by
        apply sum_congr rfl
        intro x hx
        rw [restrict (A := T) (mem_sdiff.mp hx).1 hXbare]
      _ = ∑ x ∈ X \ T, ∑ y ∈ T \ X, if Bare G x y then 1 else 0 := by simp
      _ = ∑ y ∈ T \ X, ∑ x ∈ X \ T, if Bare G x y then 1 else 0 := sum_comm
      _ = ∑ y ∈ T \ X, ∑ x ∈ X \ T, if Bare G y x then 1 else 0 := by
        apply sum_congr rfl
        intro y hy
        apply sum_congr rfl
        intro x hx
        by_cases hb : Bare G x y
        · simp [hb, bareSym hb]
        · have hrev : ¬ Bare G y x := fun h => hb (bareSym h)
          simp [hb, hrev]
      _ = ∑ y ∈ T \ X, #((X \ T).filter (Bare G y)) := by simp
      _ = _ := by
        apply sum_congr rfl
        intro y hy
        rw [(restrict (A := X) (mem_sdiff.mp hy).1 hTbare).symm]
      _ = _ := rfl
  have hLeftStrict :
      ∑ x ∈ X \ T, bareContacts G T x < 2 * (X \ T).card := by
    obtain ⟨x, hxX, hxDef⟩ := hx
    have hUpper : ∀ x ∈ X \ T, bareContacts G T x ≤ 2 := by
      intro z hz
      exact hTcap z (Finset.mem_sdiff.mpr ⟨hXsub (Finset.mem_sdiff.mp hz).1,
        (Finset.mem_sdiff.mp hz).2⟩)
    have hlt : (∑ z ∈ X \ T, bareContacts G T z) <
        ∑ _z ∈ X \ T, (2 : ℕ) := sum_lt_sum hUpper ⟨x, hxX, hxDef⟩
    simpa [Nat.mul_comm] using hlt
  have hRightLower :
      2 * (T \ X).card ≤ ∑ y ∈ T \ X, bareContacts G X y := by
    have hLower : ∀ y ∈ T \ X, 2 ≤ bareContacts G X y := by
      intro z hz
      exact hXshort z (Finset.mem_sdiff.mpr ⟨hTsub (Finset.mem_sdiff.mp hz).1,
        (Finset.mem_sdiff.mp hz).2⟩)
    have h := sum_le_sum hLower
    simpa [Nat.mul_comm] using h
  have hDiff : (X \ T).card = (T \ X).card := by
    have h1 := card_sdiff_add_card_inter X T
    have h2 := card_sdiff_add_card_inter T X
    rw [inter_comm] at h2
    omega
  rw [hEq, hDiff] at hLeftStrict
  omega

/-- An A-neighbor y of a (9,7) center which is not a grade-ten vertex yields a
pure six-high terminal retaining y. Every high outside the support has at most
two contacts into it. -/
theorem rank_twelve_no_eight_pure_support_at_nonA_neighbor
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a y : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (haH : a ∈ H) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7)
    (hyH : y ∈ H) (hy10 : bareDegree G y ≠ 10)
    (hySpokes : spokes G H y ≤ 6) (hay : Bare G a y) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ J.card = 11 ∧
      (J ∩ H).card = 6 ∧ y ∈ J ∧
      (∀ z ∈ J ∩ H, bareDegree G z = 9) ∧
      (∀ x ∈ H \ (J ∩ H), bareContacts G (J ∩ H) x ≤ 2) ∧
      3 ≤ bareContacts G H y := by
  classical
  obtain ⟨J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal⟩ :=
    rank_twelve_no_eight_nine_seven_six_high_terminal c hH hAlpha hSpokes haH ha9 ha7
  have hyOld : y ∈ bareRow G a ∩ H := by
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hay⟩, hyH⟩
  have hyJ : y ∈ J := hKeep hyOld
  let T := J ∩ H
  have hPure : ∀ z ∈ T, bareDegree G z ≤ 9 := by
    intro z hz
    have hzJ := (mem_inter.mp hz).1
    by_contra! hz10
    have hzH := (mem_inter.mp hz).2
    have hzCap := rank_twelve_no_eight_high_grade_le_ten c hH hAlpha hSpokes hzH
    have hzEq : bareDegree G z = 10 := by omega
    have hProfile := rank_twelve_no_eight_nine_seven_terminal_ten_profile c hH hAlpha hSpokes
      haH hJ hLocal hJ11 hWidth hRet hTotal hzH hzJ hzEq
    by_cases hzy : z = y
    · subst z
      exact hy10 hzEq
    · have hyErase : y ∈ T.erase z := by
        apply mem_erase.mpr
        exact ⟨Ne.symm hzy, mem_inter.mpr ⟨hyJ, hyH⟩⟩
      have hyIsA := hProfile.2.1 y hyErase
      have hySeven : spokes G H y = 7 := hyIsA.1
      omega
  have hGradeNine : ∀ z ∈ T, bareDegree G z = 9 := by
    intro z hz
    have hzLe := hPure z hz
    have hn8 : ¬ bareDegree G z ≤ 8 := by
      intro hz8
      exact False.elim (rank_twelve_no_eight_a_terminal_pure_no_low_grade c haH hJ hLocal
        hJ11 hWidth hRet hTotal hPure (mem_inter.mp hz).2 (mem_inter.mp hz).1 hz8)
    omega
  have hPureCap : ∀ x ∈ H \ T, bareContacts G T x ≤ 2 := by
    intro x hx
    have hxH := (mem_sdiff.mp hx).1
    by_cases hxa : x = a
    · subst x
      have hAll : H.filter (Bare G a) ⊆ T.filter (Bare G a) := by
        intro z hz
        have hzH := (mem_filter.mp hz).1
        have haz := (mem_filter.mp hz).2
        have hzJ : z ∈ J := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, haz⟩, hzH⟩)
        exact mem_filter.mpr ⟨mem_inter.mpr ⟨hzJ, hzH⟩, haz⟩
      have hBack : T.filter (Bare G a) ⊆ H.filter (Bare G a) := by
        intro z hz
        exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hz).1).2, (mem_filter.mp hz).2⟩
      have hCardContacts : bareContacts G T a = bareContacts G H a := by
        unfold bareContacts
        exact le_antisymm (card_le_card hBack) (card_le_card hAll)
      have hSplit : bareDegree G a = spokes G H a + bareContacts G H a := by
        simpa [spokes, ElevenHighThirteen.lows, bareDegree, bareContacts] using
          (bareContacts_partition (G := G) (I := univ) (H := H) a).symm
      rw [hCardContacts]
      omega
    · have hxNotJ : x ∉ J := by
        intro hxJ
        exact (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨hxJ, hxH⟩)
      have hxCap := rank_twelve_no_eight_a_terminal_pure_highs_no_extra_excess c hH hAlpha haH
        hJ hLocal hJ11 hWidth hRet hTotal hPure hxNotJ hxa
      have hSub : T.filter (Bare G x) ⊆ J.filter (Bare G x) :=
        filter_subset_filter (Bare G x) inter_subset_left
      have hle : bareContacts G T x ≤ bareContacts G J x := by
        change (T.filter (Bare G x)).card ≤ (J.filter (Bare G x)).card
        exact card_le_card hSub
      exact hle.trans hxCap
  have hyDegree : bareDegree G y = 9 := hGradeNine y (mem_inter.mpr ⟨hyJ, hyH⟩)
  have hyLow : spokes G H y ≤ 6 := hySpokes
  have hySplit : bareDegree G y = spokes G H y + bareContacts G H y := by
    simpa [spokes, ElevenHighThirteen.lows, bareDegree, bareContacts] using
      (bareContacts_partition (G := G) (I := univ) (H := H) y).symm
  have hyHigh : 3 ≤ bareContacts G H y := by
    omega
  exact ⟨J, hJ, hLocal, hJ11, hWidth, hyJ, hGradeNine, hPureCap, hyHigh⟩

#print axioms rank_twelve_no_eight_crossing_support_no_strict_excess
#print axioms rank_twelve_no_eight_crossing_support_no_omitted_high_excess
#print axioms rank_twelve_no_eight_crossing_support_no_omitted_high_deficit
#print axioms rank_twelve_no_eight_pure_support_at_nonA_neighbor
end Erdos151.Order67
