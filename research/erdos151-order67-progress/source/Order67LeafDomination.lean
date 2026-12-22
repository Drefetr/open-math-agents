import Order67GraphTerminalOverlap

/-! An eight-spoke bare nine cannot be extended by an independent append. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

/-- Selected high deficits, low contacts at the center, and shortages at
the other omitted highs share the marked packing budget. -/
theorem bare_selected_spoke_deficit_center_and_shortage_bound {S H : Finset (Fin n)}
    {center : Fin n} {floor : Nat} (hInd : G.IsIndepSet S) (hH : H.card = 14)
    (hCenter : center ∈ H) (hOut : center ∉ S)
    (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hSpokes : ∀ x ∈ H, bareContacts G (univ \ H) x ≤ 8)
    (hFloor : floor ≤ ∑ y ∈ univ \ S, min (bareContacts G S y) 2) :
    floor + bareContacts G (S \ H) center +
      (∑ v ∈ S ∩ H, (8 - bareContacts G (univ \ H) v)) +
      (∑ y ∈ (H \ S).erase center, (2 - bareContacts G (S ∩ H) y)) ≤
      5 * S.card + 28 + (S ∩ H).card := by
  classical
  let cost := fun y : Fin n => if y ∈ ({center} : Finset (Fin n)) then bareContacts G (S \ H) y
    else 2 - bareContacts G (S ∩ H) y
  have hMarked := bare_packing_marked_cap (G := G) ({center} : Finset (Fin n)) hInd
    (fun v hv => hLow v (mem_sdiff.mp hv).2)
  change (∑ x ∈ S, bareDegree G x) + (∑ y ∈ H \ S, cost y) ≤ _ at hMarked
  have hY : center ∈ H \ S := mem_sdiff.mpr ⟨hCenter, hOut⟩
  have hCenterCost : cost center = bareContacts G (S \ H) center := by simp [cost]
  have hOtherCost : (∑ y ∈ (H \ S).erase center, cost y) =
      ∑ y ∈ (H \ S).erase center, (2 - bareContacts G (S ∩ H) y) := by
    apply sum_congr rfl
    intro y hy
    simp [cost, (mem_erase.mp hy).1]
  have hCosts := sum_erase_add (H \ S) cost hY
  rw [hOtherCost, hCenterCost] at hCosts
  have hBalance := bareDegree_sum_eq_effective_add_excess hInd
  have hSpokeSum : (∑ v ∈ S ∩ H, bareContacts G (univ \ H) v) +
      (∑ v ∈ S ∩ H, (8 - bareContacts G (univ \ H) v)) = 8 * (S ∩ H).card := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _v ∈ S ∩ H, (8 : ℕ) := by
        apply sum_congr rfl
        intro v hv
        have h := hSpokes v (mem_inter.mp hv).2
        omega
      _ = _ := by simp [Nat.mul_comm]
  have hSCards := card_sdiff_add_card_inter S H
  have hHCards := card_sdiff_add_card_inter H S
  rw [inter_comm H S, hH] at hHCards
  omega

/-- The marked packing bound with just the chosen deficits and the
retained low contacts at the center charged. -/
theorem bare_selected_spoke_deficit_and_center_low_bound {S H : Finset (Fin n)}
    {center : Fin n} {floor : Nat} (hInd : G.IsIndepSet S) (hH : H.card = 14)
    (hCenter : center ∈ H) (hOut : center ∉ S)
    (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hSpokes : ∀ x ∈ H, bareContacts G (univ \ H) x ≤ 8)
    (hFloor : floor ≤ ∑ y ∈ univ \ S, min (bareContacts G S y) 2) :
    floor + bareContacts G (S \ H) center +
      (∑ v ∈ S ∩ H, (8 - bareContacts G (univ \ H) v)) ≤
      5 * S.card + 28 + (S ∩ H).card := by
  have h := bare_selected_spoke_deficit_center_and_shortage_bound
    hInd hH hCenter hOut hLow hSpokes hFloor
  omega

/-- Adding the selected high grade deficit to the raw degree sum fills
each chosen high to grade ten. -/
theorem bare_degree_sum_add_high_deficit_le {S H : Finset (Fin n)}
    (hHigh : ∀ v ∈ H, bareDegree G v ≤ 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5) :
    (∑ v ∈ S, bareDegree G v) + (∑ v ∈ S ∩ H, (10 - bareDegree G v)) ≤
      5 * S.card + 5 * (S ∩ H).card := by
  have hSum := sum_sdiff (f := bareDegree G) (show S ∩ H ⊆ S from inter_subset_left)
  rw [sdiff_inter_self_left] at hSum
  have hLowSum : (∑ v ∈ S \ H, bareDegree G v) ≤ 5 * (S \ H).card := by
    simpa [Nat.mul_comm] using (sum_le_sum (fun v hv => hLow v (mem_sdiff.mp hv).2) :
      (∑ v ∈ S \ H, bareDegree G v) ≤ ∑ _v ∈ S \ H, 5)
  have hHighSum : (∑ v ∈ S ∩ H, bareDegree G v) +
      (∑ v ∈ S ∩ H, (10 - bareDegree G v)) = 10 * (S ∩ H).card := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _v ∈ S ∩ H, (10 : ℕ) := by
        apply sum_congr rfl
        intro v hv
        have h := hHigh v (mem_inter.mp hv).2
        omega
      _ = _ := by simp [Nat.mul_comm]
  have hParts := card_inter_add_card_sdiff S H
  omega

/-- A bare nine with eight low spokes has no independent append in the
independence-twelve branch. At order twelve the append leaves at most six
chosen highs and retains at least six of the old low spokes. The raw floor
forces six highs of combined grade at least 59, while the marked floor
leaves at most four selected spoke-deficit units. -/
theorem bare_nine_eight_spokes_no_independent_append {I H : Finset (Fin n)} {x y : Fin n}
    (hH : H.card = 14) (hx : x ∈ H) (hy : y ∉ I)
    (hOldCard : I.card = 9) (hOldLow : (I \ H).card = 8)
    (hOld : ∀ v ∈ I, Bare G x v)
    (hHigh : ∀ v ∈ H, bareDegree G v ≤ 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, bareContacts G (univ \ H) v ≤ 8)
    (hTen : ∀ v ∈ H, bareDegree G v = 10 → bareContacts G (univ \ H) v ≤ 7)
    (hMax : ∀ S : Finset (Fin n), G.IsIndepSet S → S.card ≤ 12)
    (hFloor : ∀ S : Finset (Fin n), G.IsIndepSet S → OrdinaryLocal G S →
      let effective := ∑ v ∈ univ \ S, min (bareContacts G S v) 2
      (S.card = 10 → 63 ≤ effective) ∧ (S.card = 11 → 74 ≤ effective) ∧
        (S.card = 12 → 84 ≤ effective)) :
    ¬ G.IsIndepSet (insert y I : Finset (Fin n)) := by
  classical
  intro hAppend
  let A := insert y I
  have hIA : I ⊆ A := subset_insert _ _
  have hASize : A.card = 10 := by
    rw [show A = insert y I from rfl, card_insert_of_notMem hy, hOldCard]
  have hOldParts := card_sdiff_add_card_inter I H
  have hAWidth : (A ∩ H).card ≤ 2 := by
    have hSub : A ∩ H ⊆ insert y (I ∩ H) := by
      intro v hv
      obtain ⟨hvA, hvH⟩ := mem_inter.mp hv
      rcases mem_insert.mp hvA with rfl | hvI
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hvI, hvH⟩)
    have hCount := (card_le_card hSub).trans (card_insert_le y (I ∩ H))
    omega
  obtain ⟨S, m, hInd, hLocal, hChain⟩ := exists_ordinary_local_after_adjacency_enlargements
    (show G.IsIndepSet A from hAppend)
  obtain ⟨hSize, hLost, _⟩ := enlargement_chain_bounds hChain.toEnlargementChain
  rw [hASize] at hSize
  have hM : m ≤ 2 := by have := hMax S hInd; omega
  have hWidth := enlargement_chain_high_count (H := H) hChain.toEnlargementChain
  have hOldLost : (I \ S).card ≤ m :=
    (card_le_card (sdiff_subset_sdiff_left S hIA)).trans hLost
  have hKept := card_sdiff_add_card_inter I S
  have hOldContacts : (I ∩ S).card ≤ bareContacts G S x := by
    apply card_le_card
    intro v hv
    obtain ⟨hvI, hvS⟩ := mem_inter.mp hv
    exact mem_filter.mpr ⟨hvS, hOld v hvI⟩
  have hCenterContact : 9 ≤ bareContacts G S x + m := by omega
  have hxOut : x ∉ S := by
    intro hxS
    have hPositive : 0 < (S.filter (Bare G x)).card := by
      change 0 < bareContacts G S x
      omega
    obtain ⟨v, hv⟩ := card_pos.mp hPositive
    obtain ⟨hvS, hvBare⟩ := mem_filter.mp hv
    exact hInd hxS hvS hvBare.1.ne hvBare.1
  let gradeDeficit := ∑ v ∈ S ∩ H, (10 - bareDegree G v)
  have hRawCap : (∑ v ∈ S, bareDegree G v) + gradeDeficit ≤ 5 * S.card + 5 * (S ∩ H).card :=
    bare_degree_sum_add_high_deficit_le hHigh hLow
  obtain ⟨hFloor10, hFloor11, hFloor12⟩ := hFloor S hInd hLocal
  have hTwelve : S.card = 12 := by
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with hm | hm | hm
    · have hBound := terminal_floor_add_excess_le_bare_degree_sum hInd hx hxOut
        (hFloor10 (by omega))
      omega
    · have hBound := terminal_floor_add_excess_le_bare_degree_sum hInd hx hxOut
        (hFloor11 (by omega))
      omega
    · omega
  have hBound := terminal_floor_add_excess_le_bare_degree_sum hInd hx hxOut
    (hFloor12 hTwelve)
  have hSix : (S ∩ H).card = 6 := by omega
  have hGrade : gradeDeficit ≤ 1 := by omega
  let spokeDeficit := ∑ v ∈ S ∩ H, (8 - bareContacts G (univ \ H) v)
  have hEnough : 6 ≤ gradeDeficit + spokeDeficit := by
    dsimp [gradeDeficit, spokeDeficit]
    rw [← sum_add_distrib]
    calc
      _ = ∑ _v ∈ S ∩ H, (1 : ℕ) := by simp [hSix]
      _ ≤ _ := by
        apply sum_le_sum
        intro v hv
        have hvH := (mem_inter.mp hv).2
        by_cases h : bareDegree G v = 10
        · have := hTen v hvH h
          omega
        · have := hHigh v hvH
          omega
  have hBareLow : ((I \ H) ∩ S).card ≤ bareContacts G (S \ H) x := by
    apply card_le_card
    intro v hv
    obtain ⟨hvOld, hvS⟩ := mem_inter.mp hv
    obtain ⟨hvI, hvH⟩ := mem_sdiff.mp hvOld
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvS, hvH⟩, hOld v hvI⟩
  have hOldLowLost : ((I \ H) \ S).card ≤ m :=
    (card_le_card (sdiff_subset_sdiff_left S sdiff_subset)).trans hOldLost
  have hOldLowParts := card_sdiff_add_card_inter (I \ H) S
  have hMarked := bare_selected_spoke_deficit_and_center_low_bound hInd hH hx hxOut hLow hSpokes
    (hFloor12 hTwelve)
  change 84 + bareContacts G (S \ H) x + spokeDeficit ≤ _ at hMarked
  omega

/-- If the old set is the whole bare neighborhood of the eight-spoke
nine, every ordinary edge at its center is bare. -/
theorem bare_nine_eight_spokes_pure {I H : Finset (Fin n)} {x : Fin n}
    (hH : H.card = 14) (hx : x ∈ H)
    (hOldCard : I.card = 9) (hOldLow : (I \ H).card = 8)
    (hOld : ∀ v, v ∈ I ↔ Bare G x v)
    (hHigh : ∀ v ∈ H, bareDegree G v ≤ 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, bareContacts G (univ \ H) v ≤ 8)
    (hTen : ∀ v ∈ H, bareDegree G v = 10 → bareContacts G (univ \ H) v ≤ 7)
    (hMax : ∀ S : Finset (Fin n), G.IsIndepSet S → S.card ≤ 12)
    (hFloor : ∀ S : Finset (Fin n), G.IsIndepSet S → OrdinaryLocal G S →
      let effective := ∑ v ∈ univ \ S, min (bareContacts G S v) 2
      (S.card = 10 → 63 ≤ effective) ∧ (S.card = 11 → 74 ≤ effective) ∧
        (S.card = 12 → 84 ≤ effective)) :
    ∀ y, G.Adj x y → Bare G x y := by
  intro y hy
  by_contra hNotBare
  have hyOut : y ∉ I := fun hyI => hNotBare ((hOld y).mp hyI)
  apply bare_nine_eight_spokes_no_independent_append hH hx hyOut hOldCard hOldLow
    (fun v hv => (hOld v).mp hv) hHigh hLow hSpokes hTen hMax hFloor
  intro a ha b hb hne hAdj
  change a ∈ insert y I at ha
  change b ∈ insert y I at hb
  rcases mem_insert.mp ha with hEq | haOld
  · subst a
    rcases mem_insert.mp hb with hEq | hbOld
    · exact hne hEq.symm
    · exact ((hOld b).mp hbOld).2 ⟨y, hy.symm, hAdj⟩
  · rcases mem_insert.mp hb with hEq | hbOld
    · subst b
      exact ((hOld a).mp haOld).2 ⟨y, hy.symm, hAdj.symm⟩
    · exact ((hOld a).mp haOld).2 ⟨b, ((hOld b).mp hbOld).1.symm, hAdj.symm⟩

end Erdos151.Order67
