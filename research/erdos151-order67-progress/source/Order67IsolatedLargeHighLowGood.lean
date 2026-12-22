import Order67IsolatedSpokePurity

/-! Low goodness of the grade-nine and grade-ten centers with larger bare
high neighborhoods in the isolated-mark branch. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

/-- A bare nine of high width at most three or a bare ten of high width at
most five cannot be enlarged by independently adjoining a low vertex. -/
theorem isolated_large_high_no_low_append {I H : Finset (Fin n)} {x y : Fin n}
    (hH : H.card = 14) (hx : x ∈ H)
    (hSize : (I.card = 9 ∧ (I ∩ H).card ≤ 3) ∨ (I.card = 10 ∧ (I ∩ H).card ≤ 5))
    (hOld : ∀ z, z ∈ I ↔ Bare G x z)
    (hHigh : ∀ z ∈ H, bareDegree G z ≤ 10)
    (hLow : ∀ z ∉ H, bareDegree G z ≤ 5)
    (hSpokes : ∀ z ∈ H, bareContacts G (univ \ H) z ≤ 8)
    (hGradeDeficit : ∀ z ∈ H, bareDegree G z ≤ 8 + (8 - bareContacts G (univ \ H) z))
    (hMax : ∀ S : Finset (Fin n), G.IsIndepSet S → S.card ≤ 12)
    (hFloor : ∀ S : Finset (Fin n), G.IsIndepSet S → OrdinaryLocal G S →
      let effective := ∑ z ∈ univ \ S, min (bareContacts G S z) 2
      (S.card = 10 → 63 ≤ effective) ∧ (S.card = 11 → 74 ≤ effective) ∧
        (S.card = 12 → 84 ≤ effective))
    (hyH : y ∉ H) (hyI : y ∉ I) :
    ¬ G.IsIndepSet (insert y I : Finset (Fin n)) := by
  classical
  intro hAppend
  obtain ⟨K, k, hInd, hLocal, hChain⟩ := exists_ordinary_local_after_adjacency_enlargements hAppend
  obtain ⟨hKCard, hLoss, _⟩ := enlargement_chain_bounds hChain.toEnlargementChain
  rw [card_insert_of_notMem hyI] at hKCard
  have hKMax := hMax K hInd
  have hKMin : 10 ≤ K.card := by rcases hSize with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  let F := if K.card = 10 then 63 else if K.card = 11 then 74 else 84
  have hF : F ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2 := by
    obtain ⟨h10, h11, h12⟩ := hFloor K hInd hLocal
    have hRanks : K.card = 10 ∨ K.card = 11 ∨ K.card = 12 := by omega
    rcases hRanks with h | h | h
    · simpa [F, h] using h10 h
    · simpa [F, h] using h11 h
    · simpa [F, h] using h12 h
  let S := K ∩ H
  let g := ∑ z ∈ S, bareDegree G z
  let d := ∑ z ∈ S, (8 - bareContacts G (univ \ H) z)
  let w := S.card
  have hWidth : w ≤ (I ∩ H).card + 2 * k := by
    have hCount := enlargement_chain_high_count (H := H) hChain.toEnlargementChain
    rw [insert_inter_of_notMem hyH] at hCount
    change w + _ ≤ _ at hCount
    omega
  have hLostOld (J : Finset (Fin n)) (hJI : J ⊆ I) : (J \ K).card ≤ k :=
    (card_le_card (sdiff_subset_sdiff_left K (hJI.trans (subset_insert y I)))).trans hLoss
  have hKept : I.card - k ≤ bareContacts G K x := by
    have hPart := card_sdiff_add_card_inter I K
    have hMissing := hLostOld I (Subset.refl _)
    have hCross : (I ∩ K).card ≤ bareContacts G K x :=
      card_le_card fun z hz => mem_filter.mpr ⟨(mem_inter.mp hz).2, (hOld z).mp (mem_inter.mp hz).1⟩
    omega
  have hKeptLow : I.card - (I ∩ H).card - k ≤ bareContacts G (K \ H) x := by
    have hPart := card_sdiff_add_card_inter (I \ H) K
    have hSplit := card_inter_add_card_sdiff I H
    have hMissing := hLostOld (I \ H) sdiff_subset
    have hCross : ((I \ H) ∩ K).card ≤ bareContacts G (K \ H) x := by
      apply card_le_card
      intro z hz
      obtain ⟨hzI, hzK⟩ := mem_inter.mp hz
      obtain ⟨hzOld, hzH⟩ := mem_sdiff.mp hzI
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hzK, hzH⟩, (hOld z).mp hzOld⟩
    omega
  have hxOut : x ∉ K := by
    intro hxK
    have hIMin : 9 ≤ I.card := by rcases hSize with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hPositive : 0 < bareContacts G K x := by omega
    obtain ⟨u, hu⟩ := card_pos.mp hPositive
    obtain ⟨huK, hxu⟩ := mem_filter.mp hu
    exact hInd hxK huK hxu.1.ne hxu.1
  have hGrade : g ≤ 10 * w := by
    simpa [g, w, Nat.mul_comm] using
      (sum_le_sum (fun z hz => hHigh z (mem_inter.mp hz).2) :
        (∑ z ∈ S, bareDegree G z) ≤ ∑ _ ∈ S, 10)
  have hWeighted : g ≤ 8 * w + d := by
    calc
      g ≤ ∑ z ∈ S, (8 + (8 - bareContacts G (univ \ H) z)) :=
        sum_le_sum fun z hz => hGradeDeficit z (mem_inter.mp hz).2
      _ = _ := by simp [w, d, sum_add_distrib, Nat.mul_comm]
  have hLowCount : w + (K \ H).card = K.card := card_inter_add_card_sdiff K H
  have hLowCap : (∑ z ∈ K \ H, bareDegree G z) ≤ 5 * (K \ H).card := by
    simpa [Nat.mul_comm] using
      (sum_le_sum (fun z hz => hLow z (mem_sdiff.mp hz).2) :
        (∑ z ∈ K \ H, bareDegree G z) ≤ ∑ _ ∈ K \ H, 5)
  have hBareSplit := sum_sdiff (f := bareDegree G) (show K ∩ H ⊆ K from inter_subset_left)
  rw [sdiff_inter_self_left] at hBareSplit
  change (∑ z ∈ K \ H, bareDegree G z) + g = _ at hBareSplit
  have hRawStrong := terminal_floor_add_excess_le_bare_degree_sum hInd hx hxOut hF
  have hRaw : F + (I.card - k - 2) + 5 * w ≤ 5 * K.card + g := by omega
  have hMarkedStrong := bare_selected_spoke_deficit_center_and_shortage_bound
    hInd hH hx hxOut hLow hSpokes hF
  change F + bareContacts G (K \ H) x + d + _ ≤ 5 * K.card + 28 + w at hMarkedStrong
  have hMarked : F + (I.card - (I ∩ H).card - k) + d ≤ 5 * K.card + 28 + w := by omega
  have hRanks : K.card = 10 ∨ K.card = 11 ∨ K.card = 12 := by omega
  rcases hSize with ⟨hI, hOldWidth⟩ | ⟨hI, hOldWidth⟩ <;>
    rcases hRanks with h | h | h <;> simp [F, h] at hRaw hMarked <;> omega

/-- A bare nine of high width at most three or a bare ten of high width
at most five has no nonbare ordinary low neighbor under the grade bound. -/
theorem isolated_large_high_low_good {I H : Finset (Fin n)} {x : Fin n}
    (hH : H.card = 14) (hx : x ∈ H)
    (hSize : (I.card = 9 ∧ (I ∩ H).card ≤ 3) ∨ (I.card = 10 ∧ (I ∩ H).card ≤ 5))
    (hOld : ∀ z, z ∈ I ↔ Bare G x z)
    (hHigh : ∀ z ∈ H, bareDegree G z ≤ 10)
    (hLow : ∀ z ∉ H, bareDegree G z ≤ 5)
    (hSpokes : ∀ z ∈ H, bareContacts G (univ \ H) z ≤ 8)
    (hGradeDeficit : ∀ z ∈ H, bareDegree G z ≤ 8 + (8 - bareContacts G (univ \ H) z))
    (hMax : ∀ S : Finset (Fin n), G.IsIndepSet S → S.card ≤ 12)
    (hFloor : ∀ S : Finset (Fin n), G.IsIndepSet S → OrdinaryLocal G S →
      let effective := ∑ z ∈ univ \ S, min (bareContacts G S z) 2
      (S.card = 10 → 63 ≤ effective) ∧ (S.card = 11 → 74 ≤ effective) ∧
        (S.card = 12 → 84 ≤ effective)) :
    ∀ y ∉ H, G.Adj x y → Bare G x y := by
  classical
  intro y hyH hyAdj
  by_contra hyBare
  have hyI : y ∉ I := fun hy => hyBare ((hOld y).mp hy)
  apply isolated_large_high_no_low_append
    hH hx hSize hOld hHigh hLow hSpokes hGradeDeficit hMax hFloor hyH hyI
  intro u hu v hv hne huv
  change u ∈ insert y I at hu
  change v ∈ insert y I at hv
  rcases mem_insert.mp hu with hEq | hu
  · subst u
    rcases mem_insert.mp hv with hEq | hv
    · exact hne hEq.symm
    · exact ((hOld v).mp hv).2 ⟨y, hyAdj.symm, huv⟩
  · rcases mem_insert.mp hv with hEq | hv
    · subst v
      exact ((hOld u).mp hu).2 ⟨y, hyAdj.symm, huv.symm⟩
    · exact ((hOld u).mp hu).2 ⟨v, ((hOld v).mp hv).1.symm, huv.symm⟩

end Erdos151.Order67
