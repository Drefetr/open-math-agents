import Order67BarePacking

/-! A reusable low-contact count for two isolate neighborhoods. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

/-- If each of two eight-low neighborhoods has a witness for every selected
high, while an exclusive low has baseline capacity one and a common low has
baseline zero, then the number of selected highs plus common lows is bounded
by eight plus the total excess allowance. -/
theorem two_isolate_low_coverage
    (A B W : Finset (Fin n)) (excess : Fin n → Nat)
    (hACard : A.card = 8) (hBCard : B.card = 8)
    (hWitnessA : ∀ w ∈ W, 1 ≤ bareContacts G A w)
    (hWitnessB : ∀ w ∈ W, 1 ≤ bareContacts G B w)
    (hCapA : ∀ l ∈ A,
      bareContacts G W l ≤ (if l ∈ B then 0 else 1) + excess l)
    (hCapB : ∀ l ∈ B,
      bareContacts G W l ≤ (if l ∈ A then 0 else 1) + excess l) :
    W.card + (A ∩ B).card ≤ 8 + ∑ l ∈ A ∪ B, excess l := by
  classical
  let allowance := ∑ l ∈ A ∪ B, excess l
  have hExA : (∑ l ∈ A, excess l) ≤ allowance :=
    sum_le_sum_of_subset_of_nonneg (f := excess) (subset_union_left)
      (fun _ _ _ => Nat.zero_le _)
  have hExB : (∑ l ∈ B, excess l) ≤ allowance :=
    sum_le_sum_of_subset_of_nonneg (f := excess) (subset_union_right)
      (fun _ _ _ => Nat.zero_le _)
  have hBaseA : (∑ l ∈ A, if l ∈ B then (0 : Nat) else 1) = (A \ B).card := by
    calc
      _ = ∑ l ∈ A, if l ∉ B then (1 : Nat) else 0 := by
        apply sum_congr rfl
        intro l hl
        by_cases h : l ∈ B <;> simp [h]
      _ = (A.filter (fun l => l ∉ B)).card := by rw [← sum_filter]; simp
      _ = (A \ B).card := by congr 1; ext l; simp
  have hBaseB : (∑ l ∈ B, if l ∈ A then (0 : Nat) else 1) = (B \ A).card := by
    calc
      _ = ∑ l ∈ B, if l ∉ A then (1 : Nat) else 0 := by
        apply sum_congr rfl
        intro l hl
        by_cases h : l ∈ A <;> simp [h]
      _ = (B.filter (fun l => l ∉ A)).card := by rw [← sum_filter]; simp
      _ = (B \ A).card := by congr 1; ext l; simp
  have hUpperA : (∑ l ∈ A, bareContacts G W l) ≤ (A \ B).card + allowance := by
    calc
      _ ≤ ∑ l ∈ A, ((if l ∈ B then (0 : Nat) else 1) + excess l) :=
        sum_le_sum (fun l hl => hCapA l hl)
      _ = (∑ l ∈ A, if l ∈ B then (0 : Nat) else 1) + ∑ l ∈ A, excess l := sum_add_distrib
      _ ≤ (A \ B).card + allowance := by rw [hBaseA]; exact Nat.add_le_add_left hExA _
  have hUpperB : (∑ l ∈ B, bareContacts G W l) ≤ (B \ A).card + allowance := by
    calc
      _ ≤ ∑ l ∈ B, ((if l ∈ A then (0 : Nat) else 1) + excess l) :=
        sum_le_sum (fun l hl => hCapB l hl)
      _ = (∑ l ∈ B, if l ∈ A then (0 : Nat) else 1) + ∑ l ∈ B, excess l := sum_add_distrib
      _ ≤ (B \ A).card + allowance := by rw [hBaseB]; exact Nat.add_le_add_left hExB _
  have hLower : 2 * W.card ≤
      (∑ w ∈ W, bareContacts G A w) + ∑ w ∈ W, bareContacts G B w := by
    calc
      2 * W.card = ∑ _w ∈ W, (2 : Nat) := by simp [Nat.mul_comm]
      _ ≤ ∑ w ∈ W, (bareContacts G A w + bareContacts G B w) := by
        apply sum_le_sum
        intro w hw
        have hA := hWitnessA w hw
        have hB := hWitnessB w hw
        omega
      _ = _ := by rw [sum_add_distrib]
  rw [sum_bareContacts_comm W A, sum_bareContacts_comm W B] at hLower
  have hUpper : (∑ l ∈ A, bareContacts G W l) + ∑ l ∈ B, bareContacts G W l ≤
      (A \ B).card + (B \ A).card + 2 * allowance := by omega
  have hPartsA := card_sdiff_add_card_inter A B
  have hPartsB := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at hPartsB
  omega

/-- The graph-level version charges excess only within the chosen support `S`.
A low in exactly one isolate neighborhood has one guaranteed center contact;
a common low has both. -/
theorem two_isolate_low_coverage_of_support
    (A B W S : Finset (Fin n)) (j₁ j₂ : Fin n)
    (hACard : A.card = 8) (hBCard : B.card = 8)
    (hWSub : W ⊆ S)
    (hj₁S : j₁ ∈ S) (hj₂S : j₂ ∈ S)
    (hA : ∀ l ∈ A, Bare G j₁ l) (hB : ∀ l ∈ B, Bare G j₂ l)
    (hDistinct : j₁ ≠ j₂) (hNoJ₁ : j₁ ∉ W) (hNoJ₂ : j₂ ∉ W)
    (hWitnessA : ∀ w ∈ W, 1 ≤ bareContacts G A w)
    (hWitnessB : ∀ w ∈ W, 1 ≤ bareContacts G B w) :
    W.card + (A ∩ B).card ≤
      8 + ∑ l ∈ A ∪ B, (bareContacts G S l - 2) := by
  classical
  let e := fun l => bareContacts G S l - 2
  have bare_symm {u v : Fin n} (h : Bare G u v) : Bare G v u := by
    refine ⟨h.1.symm, ?_⟩
    rintro ⟨z, hzu, hzv⟩
    exact h.2 ⟨z, hzv, hzu⟩
  have hBareContactsOne (l c : Fin n) (hlc : Bare G c l) (hcW : c ∉ W)
      (hcS : c ∈ S) : bareContacts G W l + 1 ≤ bareContacts G S l := by
    let C := W.filter (Bare G l)
    have hcNot : c ∉ C := by
      intro hc
      exact hcW (mem_filter.mp hc).1
    have hSub : insert c C ⊆ S.filter (Bare G l) := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hzC
      · exact mem_filter.mpr ⟨hcS, bare_symm hlc⟩
      · exact mem_filter.mpr ⟨hWSub (mem_filter.mp hzC).1, (mem_filter.mp hzC).2⟩
    have hCard := card_le_card hSub
    rw [card_insert_of_notMem hcNot] at hCard
    simpa [C, bareContacts] using hCard
  have hBareContactsTwo (l : Fin n) (hl₁ : Bare G j₁ l) (hl₂ : Bare G j₂ l) :
      bareContacts G W l + 2 ≤ bareContacts G S l := by
    let C := W.filter (Bare G l)
    have hj₁NotC : j₁ ∉ C := by
      intro hz
      exact hNoJ₁ (mem_filter.mp hz).1
    have hcNot : j₁ ∉ insert j₂ C := by
      simp only [mem_insert]
      intro h
      rcases h with hEq | hz
      · exact hDistinct hEq
      · exact hj₁NotC hz
    have hj₂NotC : j₂ ∉ C := by
      intro hz
      exact hNoJ₂ (mem_filter.mp hz).1
    have hSub : insert j₁ (insert j₂ C) ⊆ S.filter (Bare G l) := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_filter.mpr ⟨hj₁S, bare_symm hl₁⟩
      · rcases mem_insert.mp hz with rfl | hzC
        · exact mem_filter.mpr ⟨hj₂S, bare_symm hl₂⟩
        · exact mem_filter.mpr ⟨hWSub (mem_filter.mp hzC).1, (mem_filter.mp hzC).2⟩
    have hCard := card_le_card hSub
    rw [card_insert_of_notMem hcNot, card_insert_of_notMem hj₂NotC] at hCard
    change C.card + 1 + 1 ≤ (S.filter (Bare G l)).card at hCard
    change C.card + 2 ≤ (S.filter (Bare G l)).card
    omega
  have hCapA : ∀ l ∈ A,
      bareContacts G W l ≤ (if l ∈ B then 0 else 1) + e l := by
    intro l hlA
    by_cases hlB : l ∈ B
    · have hTwo := hBareContactsTwo l (hA l hlA) (hB l hlB)
      have hC : bareContacts G W l ≤ bareContacts G S l - 2 := Nat.le_sub_of_add_le hTwo
      simpa [e, hlB] using hC
    · have hOne := hBareContactsOne l j₁ (hA l hlA) hNoJ₁ hj₁S
      by_cases hd : 2 ≤ bareContacts G S l
      · have hC : bareContacts G W l ≤ bareContacts G S l - 1 := Nat.le_sub_of_add_le hOne
        have hEq : bareContacts G S l - 1 = 1 + (bareContacts G S l - 2) := by omega
        simpa [e, hlB, hEq] using hC
      · have hd' : bareContacts G S l = 1 := by
          have : 1 ≤ bareContacts G S l := by omega
          omega
        have hc : bareContacts G W l = 0 := by omega
        simp [e, hlB, hc, hd']
  have hCapB : ∀ l ∈ B,
      bareContacts G W l ≤ (if l ∈ A then 0 else 1) + e l := by
    intro l hlB
    by_cases hlA : l ∈ A
    · have hTwo := hBareContactsTwo l (hA l hlA) (hB l hlB)
      have hC : bareContacts G W l ≤ bareContacts G S l - 2 := Nat.le_sub_of_add_le hTwo
      simpa [e, hlA] using hC
    · have hOne := hBareContactsOne l j₂ (hB l hlB) hNoJ₂ hj₂S
      by_cases hd : 2 ≤ bareContacts G S l
      · have hC : bareContacts G W l ≤ bareContacts G S l - 1 := Nat.le_sub_of_add_le hOne
        have hEq : bareContacts G S l - 1 = 1 + (bareContacts G S l - 2) := by omega
        simpa [e, hlA, hEq] using hC
      · have hd' : bareContacts G S l = 1 := by
          have : 1 ≤ bareContacts G S l := by omega
          omega
        have hc : bareContacts G W l = 0 := by omega
        simp [e, hlA, hc, hd']
  have hCount := two_isolate_low_coverage A B W e hACard hBCard
    hWitnessA hWitnessB hCapA hCapB
  simpa [e] using hCount
end Erdos151.Order67
