import Order67BarePacking

/-! Equality in the marked twelve packing cap without eight-spoke highs. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

/-- In a twelve with eight chosen highs of at most seven spokes, four
retained low contacts at a center exhaust the allowance for contacts from
chosen lows to omitted highs. -/
theorem zero_mark_twelve_four_center_contacts_exclusive
    {I H : Finset (Fin n)} {x : Fin n}
    (hI : I.card = 12) (hH : H.card = 14) (hChosen : (I ∩ H).card = 8)
    (hInd : G.IsIndepSet I) (hxH : x ∈ H) (hxOut : x ∉ I)
    (hLow : ∀ l ∈ I \ H, bareDegree G l ≤ 5)
    (hSpokes : ∀ z ∈ I ∩ H, bareContacts G (univ \ H) z ≤ 7)
    (hCenter : 4 ≤ bareContacts G (I \ H) x)
    (hFloor : 84 ≤ ∑ y ∈ univ \ I, min (bareContacts G I y) 2) :
    ∀ l ∈ I \ H, ∀ y ∈ H, y ≠ x → ¬ Bare G y l := by
  classical
  have hLowCard : (I \ H).card = 4 := by
    have h := card_inter_add_card_sdiff I H
    omega
  have hOutCard : (H \ I).card = 6 := by
    have h := card_sdiff_add_card_inter H I
    rw [inter_comm H I] at h
    omega
  have hChosenCap : (∑ y ∈ I ∩ H, bareContacts G (univ \ H) y) ≤ 56 := by
    calc
      _ ≤ ∑ _y ∈ I ∩ H, (7 : Nat) := sum_le_sum hSpokes
      _ = _ := by simp [hChosen]
  have hPacking := effective_sum_add_low_contacts_to_highs_le hInd hLow
  rw [hLowCard, hOutCard] at hPacking
  have hOther : (∑ y ∈ (H \ I).erase x, bareContacts G (I \ H) y) = 0 := by
    have hx : x ∈ H \ I := mem_sdiff.mpr ⟨hxH, hxOut⟩
    have hSplit := sum_erase_add (H \ I) (bareContacts G (I \ H)) hx
    omega
  intro l hl y hyH hyNe hEdge
  by_cases hyI : y ∈ I
  · exact hInd hyI (mem_sdiff.mp hl).1 hEdge.1.ne hEdge.1
  have hy : y ∈ (H \ I).erase x := mem_erase.mpr ⟨hyNe, mem_sdiff.mpr ⟨hyH, hyI⟩⟩
  have hPositive : 0 < bareContacts G (I \ H) y := card_pos.mpr
    ⟨l, mem_filter.mpr ⟨hl, hEdge⟩⟩
  have hBound := single_le_sum (f := bareContacts G (I \ H))
    (fun _ _ => Nat.zero_le _) hy
  omega

end Erdos151.Order67
