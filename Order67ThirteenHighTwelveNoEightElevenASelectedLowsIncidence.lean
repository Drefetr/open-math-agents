import Order67ThirteenHighTwelveNoEightElevenASelectedLowsCount

/-! Simultaneous incidence bound for eleven five-low selections. -/
namespace Erdos151.Order67
open Finset

open Classical in
theorem eleven_a_selected_lows_incidence
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A P : Finset α) (L : Finset β) (R : α → Finset β) (T : β → Finset α)
    (hA : A.card = 11) (hL : L.card = 54) (hP : P.card ≤ 2)
    (hDisj : Disjoint A P) (hSub : ∀ a ∈ A, R a ⊆ L)
    (hEach : ∀ a ∈ A, (R a).card = 5)
    (hInc : ∀ a ∈ A, ∀ x ∈ R a, a ∈ T x) :
    (∑ x ∈ L, (P ∩ T x).card) + 2 ≤
      ∑ a ∈ A, ∑ x ∈ R a, ((T x).card - 1) := by
  let m : β → ℕ := fun x => (A.filter (fun a => x ∈ R a)).card
  let w : β → ℕ := fun x => (P ∩ T x).card
  let k : β → ℕ := fun x => (T x).card - 1
  have hm : (∑ x ∈ L, m x) = 55 := eleven_a_selected_lows_count A L R hA hSub hEach
  have hw : ∀ x ∈ L, w x ≤ 2 := by
    intro x hx
    have := card_le_card (inter_subset_left : P ∩ T x ⊆ P)
    change (P ∩ T x).card ≤ 2
    omega
  have hc : ∀ x ∈ L, m x * (m x - 1) + m x * w x ≤ m x * k x := by
    intro x hx
    let F := A.filter (fun a => x ∈ R a)
    have hF : F ⊆ T x := by
      intro a ha
      exact hInc a (mem_filter.mp ha).1 x (mem_filter.mp ha).2
    have hDP : Disjoint F (P ∩ T x) := by
      apply Finset.disjoint_left.mpr
      intro a ha hp
      exact (Finset.disjoint_left.mp hDisj) (mem_filter.mp ha).1 (mem_inter.mp hp).1
    have hUnion : F ∪ (P ∩ T x) ⊆ T x := union_subset hF inter_subset_right
    have hCard := card_le_card hUnion
    rw [card_union_of_disjoint hDP] at hCard
    change m x + w x ≤ (T x).card at hCard
    change m x * (m x - 1) + m x * w x ≤ m x * ((T x).card - 1)
    by_cases hz : m x = 0
    . simp [hz]
    . have hmpos : 1 ≤ m x := by omega
      have hTpos : 1 ≤ (T x).card := by omega
      have h1 : m x - 1 + 1 = m x := by omega
      have h2 : (T x).card - 1 + 1 = (T x).card := by omega
      nlinarith
  have hMain := eleven_a_low_incidence_arithmetic L m w (fun x => m x * k x) hL hm hw hc
  have hSwap : (∑ x ∈ L, m x * k x) = ∑ a ∈ A, ∑ x ∈ R a, k x := by
    calc
      _ = ∑ x ∈ L, ∑ a ∈ A.filter (fun a => x ∈ R a), k x := by
        apply sum_congr rfl
        intro x hx
        simp [m, sum_const, smul_eq_mul]
      _ = ∑ a ∈ A, ∑ x ∈ L.filter (fun x => x ∈ R a), k x := by
        simp only [sum_filter]
        rw [sum_comm]
      _ = _ := by
        apply sum_congr rfl
        intro a ha
        have he : L.filter (fun x => x ∈ R a) = R a := by
          ext x; simp only [mem_filter]; exact ⟨fun hx => hx.2, fun hx => ⟨hSub a ha hx, hx⟩⟩
        rw [he]
  rw [hSwap] at hMain
  exact hMain

#print axioms eleven_a_selected_lows_incidence
end Erdos151.Order67
