import Order67ThirteenHighTwelveNoEightElevenAGraphBudget

/-! Simultaneously choose the eleven marked terminal rows. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective lows)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_no_eight_eleven_a_terminal_deficit_budget
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA11 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 11)
    (hpH : p ∈ H) (hqH : q ∈ H) (hpq : p ≠ q)
    (hpA : p ∉ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hqA : q ∉ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)) :
    ∃ d : Fin 67 → ℕ,
      spokes G H p + spokes G H q + 2 +
        (∑ a ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7), d a) ≤ 22 ∧
      ∀ a ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7),
        ∀ z ∈ H, Bare G a z → 7 - spokes G H z ≤ d a := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  have hall : ∀ a : Fin 67, ∃ J : Finset (Fin 67), a ∈ A →
      G.IsIndepSet J ∧ OrdinaryLocal G J ∧ J.card = 11 ∧ (J ∩ H).card = 6 ∧
      (bareRow G a ∩ H ⊆ J) ∧ 5 ≤ bareContacts G (J \ H) a ∧ 7 ≤ bareContacts G J a := by
    intro a
    by_cases ha : a ∈ A
    . have ht := (mem_filter.mp ha).2
      obtain ⟨J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal⟩ :=
        rank_twelve_no_eight_nine_seven_six_high_terminal c hH hAlpha hSpokes (mem_filter.mp ha).1 ht.1 ht.2
      exact ⟨J, fun _ => ⟨hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal⟩⟩
    . exact ⟨∅, by simp [ha]⟩
  choose J hJ using hall
  let R : Fin 67 → Finset (Fin 67) := fun a => J a \ H
  let d : Fin 67 → ℕ := fun a => ∑ z ∈ J a ∩ H, (7 - spokes G H z)
  have hRows (a : Fin 67) (ha : a ∈ A) := hJ a ha
  have hSub : ∀ a ∈ A, R a ⊆ lows H := by
    intro a ha x hx
    simp only [R, lows, mem_sdiff, mem_univ, true_and] at *
    exact hx.2
  have hEach : ∀ a ∈ A, (R a).card = 5 := by
    intro a ha
    have h := hRows a ha
    have hc := card_sdiff_add_card_inter (J a) H
    change (R a).card + (J a ∩ H).card = (J a).card at hc
    omega
  have hInc : ∀ a ∈ A, ∀ x ∈ R a, Bare G a x := by
    intro a ha x hx
    have h := hRows a ha
    have he : (R a).filter (Bare G a) = R a := by
      apply eq_of_subset_of_card_le (filter_subset _ _)
      change (R a).card ≤ bareContacts G (J a \ H) a
      have hc := hEach a ha
      omega
    exact (mem_filter.mp (he.symm ▸ hx)).2
  have hBudget : ∀ a ∈ A, d a + (∑ x ∈ R a, bareContacts G H x) ≤ 7 := by
    intro a ha
    have h := hRows a ha
    have ht := (mem_filter.mp ha).2
    have hFloor : 74 ≤ effective G (J a) := effective_floor_at_local_eleven c.fourFree c.no14 h.1 h.2.1 h.2.2.1
    have hb := rank_twelve_no_eight_marked_eleven_low_contact_budget (d a) h.1 h.2.2.1 h.2.2.2.1 hH (mem_filter.mp ha).1
      (fun x hx => hInc a ha x hx) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
      (fun z hz => hSpokes z (mem_inter.mp hz).2) (by rfl) hFloor
    exact hb
  refine ⟨d, ?_, ?_⟩
  . exact eleven_a_selected_lows_graph_budget hH hA11 (filter_subset _ _) hpH hqH hpq hpA hqA R d hSub hEach hInc hBudget
  . intro a ha z hz haz
    have h := hRows a ha
    have hzJ : z ∈ J a := h.2.2.2.2.1 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, haz⟩, hz⟩)
    exact single_le_sum (s := J a ∩ H) (f := fun z => 7 - spokes G H z)
      (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨hzJ, hz⟩)

#print axioms rank_twelve_no_eight_eleven_a_terminal_deficit_budget
end Erdos151.Order67
