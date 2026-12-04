import Order67PairedLeafRanks
import Order67PairedSupportClosure

/-! Combining exact terminals at the two ends of a paired mark edge. -/

namespace Erdos151.Order67

open Finset SimpleGraph

/-- Paired marks cannot both have centered terminals under the low-good
and six-spoke-core hypotheses. The supports and their overlap constraints
are extracted from actual ordinary enlargement chains. -/
theorem paired_leaf_endpoints_forbidden
    {n : Nat} {G : SimpleGraph (Fin n)}
    {H I J K L : Finset (Fin n)} {a b : Fin n} {m k : Nat}
    (hH : H.card = 14) (ha : a ∈ H) (hb : b ∈ H)
    (hPair : Bare G a b)
    (hI : I.card = 9) (hJ : J.card = 9)
    (hIHigh : I ∩ H = {b}) (hJHigh : J ∩ H = {a})
    (hOldI : ∀ z ∈ I, Bare G a z) (hOldJ : ∀ z ∈ J, Bare G b z)
    (hChainI : OrdinaryEnlargementChain G I K m)
    (hChainJ : OrdinaryEnlargementChain G J L k)
    (hKInd : G.IsIndepSet K) (hLInd : G.IsIndepSet L)
    (hKMax : K.card ≤ 12) (hLMax : L.card ≤ 12)
    (hLow : ∀ z ∉ H, bareDegree G z ≤ 5)
    (hHigh : ∀ z ∈ H, bareDegree G z ≤ 10)
    (hAGrade : bareDegree G a = 9) (hBGrade : bareDegree G b = 9)
    (hSpokes : ∀ z ∈ H, bareContacts G (univ \ H) z ≤ 8)
    (hNonmark : ∀ z ∈ H \ {a, b}, bareContacts G (univ \ H) z ≤ 7)
    (hNoTenSeven : ∀ z ∈ H \ {a, b}, bareDegree G z = 10 →
      bareContacts G (univ \ H) z ≤ 6)
    (hNoMarkContact : ∀ z ∈ H \ {a, b}, ¬ Bare G z a ∧ ¬ Bare G z b)
    (hTen : ∃ z ∈ H \ {a, b}, bareDegree G z = 10)
    (hNoSixSpokeCore : (∀ z ∈ H \ {a, b}, bareContacts G (univ \ H) z ≤ 6) →
      ∀ z ∈ H \ {a, b}, bareDegree G z = 10 → bareContacts G (univ \ H) z = 6 → False)
    (hLowGood : ∀ z ∈ H \ {a, b},
      ((bareDegree G z = 10 ∧ bareContacts G (univ \ H) z = 6) ∨
       (bareDegree G z = 9 ∧ bareContacts G (univ \ H) z = 7)) →
      ∀ l ∉ H, G.Adj z l → Bare G z l)
    (hKFloor : pairedLeafFloor m ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2)
    (hLFloor : pairedLeafFloor k ≤ ∑ z ∈ univ \ L, min (bareContacts G L z) 2) : False := by
  classical
  let W := H \ {a, b}
  let S := (K ∩ H) \ {b}
  let T := (L ∩ H) \ {a}
  have hMarkEq : ({b, a} : Finset (Fin n)) = {a, b} := by
    rw [Finset.pair_comm]
  obtain ⟨hbK, hCrossK, _, hRankK⟩ :=
    paired_leaf_terminal_ranks hH ha hb hI hIHigh hOldI hChainI hKInd hKMax
      hLow hHigh hBGrade hSpokes hNonmark hNoTenSeven hKFloor
  obtain ⟨haL, hCrossL, hZeroL, hRankL⟩ :=
    paired_leaf_terminal_ranks hH hb ha hJ hJHigh hOldJ hChainJ hLInd hLMax
      hLow hHigh hAGrade hSpokes (by simpa [hMarkEq] using hNonmark)
      (by simpa [hMarkEq] using hNoTenSeven) hLFloor
  change (m = 2 ∧ S.card = 4 ∧ ∀ z ∈ S,
      bareDegree G z = 10 ∧ bareContacts G (univ \ H) z = 6) ∨
    (m = 3 ∧ S.card = 6 ∧ ∀ z ∈ S,
      bareDegree G z = 9 ∧ bareContacts G (univ \ H) z = 7) at hRankK
  change (k = 2 ∧ T.card = 4 ∧ ∀ z ∈ T,
      bareDegree G z = 10 ∧ bareContacts G (univ \ H) z = 6) ∨
    (k = 3 ∧ T.card = 6 ∧ ∀ z ∈ T,
      bareDegree G z = 9 ∧ bareContacts G (univ \ H) z = 7) at hRankL
  have haOut : a ∉ K := fun h => hKInd h hbK hPair.1.ne hPair.1
  have hbOut : b ∉ L := fun h => hLInd haL h hPair.1.ne hPair.1
  have hWCard : W.card = 12 := by
    have hSub : ({a, b} : Finset (Fin n)) ⊆ H := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ha
      · exact hb
    have hCard := card_sdiff_add_card_eq_card hSub
    have hPairCard : ({a, b} : Finset (Fin n)).card = 2 := by simp [hPair.1.ne]
    change W.card + ({a, b} : Finset (Fin n)).card = H.card at hCard
    omega
  have hSW : S ⊆ W := by
    intro z hz
    simp only [S, W, mem_sdiff, mem_inter, mem_insert, mem_singleton] at hz ⊢
    exact ⟨hz.1.2, fun h => h.elim (fun e => haOut (e ▸ hz.1.1)) hz.2⟩
  have hTW : T ⊆ W := by
    intro z hz
    simp only [T, W, mem_sdiff, mem_inter, mem_insert, mem_singleton] at hz ⊢
    exact ⟨hz.1.2, fun h => h.elim hz.2 (fun e => hbOut (e ▸ hz.1.1))⟩
  have hSK : S ⊆ K := sdiff_subset.trans inter_subset_left
  have hTL : T ⊆ L := sdiff_subset.trans inter_subset_left
  have hWCrossK : ∀ z ∈ W \ S, bareContacts G S z = 2 := by
    intro z hz
    obtain ⟨hzW, hzS⟩ := mem_sdiff.mp hz
    have hzH := (mem_sdiff.mp hzW).1
    have hza : z ≠ a := fun e => (mem_sdiff.mp hzW).2 (by simp [e])
    have hzb : z ≠ b := fun e => (mem_sdiff.mp hzW).2 (by simp [e])
    have hzK : z ∉ K ∩ H := fun h => hzS (mem_sdiff.mpr ⟨h, by simpa using hzb⟩)
    have hEq : S.filter (Bare G z) = (K ∩ H).filter (Bare G z) := by
      ext v
      simp only [S, mem_sdiff, mem_filter, mem_singleton]
      constructor
      · exact fun h => ⟨h.1.1, h.2⟩
      · rintro ⟨hv, hEdge⟩
        exact ⟨⟨hv, fun e => (hNoMarkContact z hzW).2 (e ▸ hEdge)⟩, hEdge⟩
    change (S.filter (Bare G z)).card = 2
    rw [hEq]
    exact hCrossK z (mem_erase.mpr ⟨hza, mem_sdiff.mpr ⟨hzH, hzK⟩⟩)
  have hWCrossL : ∀ z ∈ W \ T, bareContacts G T z = 2 := by
    intro z hz
    obtain ⟨hzW, hzT⟩ := mem_sdiff.mp hz
    have hzH := (mem_sdiff.mp hzW).1
    have hza : z ≠ a := fun e => (mem_sdiff.mp hzW).2 (by simp [e])
    have hzb : z ≠ b := fun e => (mem_sdiff.mp hzW).2 (by simp [e])
    have hzL : z ∉ L ∩ H := fun h => hzT (mem_sdiff.mpr ⟨h, by simpa using hza⟩)
    have hEq : T.filter (Bare G z) = (L ∩ H).filter (Bare G z) := by
      ext v
      simp only [T, mem_sdiff, mem_filter, mem_singleton]
      constructor
      · exact fun h => ⟨h.1.1, h.2⟩
      · rintro ⟨hv, hEdge⟩
        exact ⟨⟨hv, fun e => (hNoMarkContact z hzW).1 (e ▸ hEdge)⟩, hEdge⟩
    change (T.filter (Bare G z)).card = 2
    rw [hEq]
    exact hCrossL z (mem_erase.mpr ⟨hzb, mem_sdiff.mpr ⟨hzH, hzL⟩⟩)
  have hGain : (K ∩ H).card = (I ∩ H).card + 2 * m := by
    have hParts := card_inter_add_card_sdiff (K ∩ H) {b}
    have hOne : (K ∩ H) ∩ ({b} : Finset (Fin n)) = {b} := by
      apply inter_eq_right.mpr
      exact singleton_subset_iff.mpr (mem_inter.mpr ⟨hbK, hb⟩)
    rw [hOne, card_singleton] at hParts
    change 1 + S.card = (K ∩ H).card at hParts
    rw [hIHigh, card_singleton]
    rcases hRankK with ⟨hm, hw, _⟩ | ⟨hm, hw, _⟩ <;> omega
  have hGoodST : ∀ z ∈ S ∩ T, ∀ l ∉ H, G.Adj z l → Bare G z l := by
    intro z hz
    have hzS := (mem_inter.mp hz).1
    apply hLowGood z (hSW hzS)
    rcases hRankK with ⟨_, _, hFour⟩ | ⟨_, _, hSix⟩
    · exact Or.inl (hFour z hzS)
    · exact Or.inr (hSix z hzS)
  have hOverlap := ordinary_terminal_shared_low_good_le hChainI hGain hOldI
    hLInd haL haOut (inter_subset_left.trans hSK) (inter_subset_right.trans hTL) hGoodST
  rw [hZeroL, Nat.add_zero] at hOverlap
  change (S ∩ T).card ≤ m at hOverlap
  have hDegreeSplit : ∀ z ∈ W, bareDegree G z =
      bareContacts G (univ \ H) z + bareContacts G W z := by
    intro z hz
    have hSplit := bareContacts_partition (G := G) (I := univ) (H := H) z
    rw [univ_inter] at hSplit
    have hEq : H.filter (Bare G z) = W.filter (Bare G z) := by
      ext v
      simp only [W, mem_filter, mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hvH, he⟩
        have hAbsent := hNoMarkContact z hz
        exact ⟨⟨hvH, fun h => h.elim (fun e => hAbsent.1 (e ▸ he))
          (fun e => hAbsent.2 (e ▸ he))⟩, he⟩
      · exact fun h => ⟨h.1.1, h.2⟩
    have hContactEq : bareContacts G H z = bareContacts G W z :=
      congrArg Finset.card hEq
    rw [hContactEq] at hSplit
    exact hSplit.symm
  apply paired_exact_supports_forbidden H W S T hWCard hSW hTW
    (hKInd.mono hSK) (hLInd.mono hTL) hDegreeSplit
    (fun z hz => hHigh z (mem_sdiff.mp hz).1) hNonmark hTen hNoSixSpokeCore hWCrossK hWCrossL
  · intro hFour _
    rcases hRankK with ⟨hm, _, _⟩ | ⟨_, hSix, _⟩ <;> omega
  · intro hSix _
    rcases hRankK with ⟨_, hFour, _⟩ | ⟨hm, _, _⟩ <;> omega
  · rcases hRankK with ⟨_, hCard, hType⟩ | ⟨_, hCard, hType⟩
    · exact Or.inl ⟨hCard, hType⟩
    · exact Or.inr ⟨hCard, hType⟩
  · rcases hRankL with ⟨_, hCard, hType⟩ | ⟨_, hCard, hType⟩
    · exact Or.inl ⟨hCard, hType⟩
    · exact Or.inr ⟨hCard, hType⟩

end Erdos151.Order67
