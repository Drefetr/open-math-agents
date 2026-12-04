import Order67BarePacking
import Order67IsolatedDRanks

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

open Classical in
/-- All four chosen lows in an actual D-XII terminal without marks are
bare to the center and have no other bare high neighbor. -/
theorem zero_mark_d_twelve_retains_four_exclusive_lows
    {I K H : Finset (Fin n)} {x : Fin n}
    (hH : H.card = 14) (hx : x ∈ H) (hI : I.card = 10)
    (hOldHigh : (I ∩ H).card = 4) (hOld : ∀ l ∈ I, Bare G x l)
    (hChain : OrdinaryEnlargementChain G I K 2) (hInd : G.IsIndepSet K)
    (hHigh : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hNoMark : ∀ v ∈ H, bareContacts G (univ \ H) v ≤ 7)
    (hNoT : ∀ v ∈ H, bareDegree G v = 10 → bareContacts G (univ \ H) v ≤ 6)
    (hFloor : 84 ≤ ∑ y ∈ univ \ K, min (bareContacts G K y) 2) :
    (K \ H).card = 4 ∧
      ∀ l ∈ K \ H, Bare G x l ∧ ∀ y ∈ H, y ≠ x → ¬ Bare G y l := by
  obtain ⟨hSize, hRemoved, _⟩ := enlargement_chain_bounds hChain.toEnlargementChain
  have hK : K.card = 12 := by omega
  have hRanks := at_most_one_isolate_d_terminal_ranks (M := ∅)
    hH (by simp) (by simp) (by simpa using hx) hI hOldHigh hOld hChain hInd (by omega)
    hHigh hLow (fun v hv => (hNoMark v hv).trans (by decide)) (by simp) (by simp)
    (fun v hv => hNoMark v (mem_sdiff.mp hv).1)
    (fun v hv => hNoT v (mem_sdiff.mp hv).1)
    ⟨fun h => by omega, fun h => by omega, fun _ => hFloor⟩
  obtain ⟨hKeepHigh, hRank⟩ := hRanks
  have hWidth : (K ∩ H).card = 8 := by
    rcases hRank with hXI | hXII
    · omega
    · exact hXII.2.1
  have hLowCard : (K \ H).card = 4 := by
    have hSplit := card_inter_add_card_sdiff K H
    omega
  have hOldSplit := card_sdiff_add_card_inter I K
  have hKeepSplit := card_inter_add_card_sdiff (I ∩ K) H
  rw [inter_right_comm I K H, hKeepHigh] at hKeepSplit
  have hContacts : 4 ≤ bareContacts G (K \ H) x := by
    have hSub : (I ∩ K) \ H ⊆ (K \ H).filter (Bare G x) := by
      intro l hl
      obtain ⟨hlBoth, hlLow⟩ := mem_sdiff.mp hl
      obtain ⟨hlI, hlK⟩ := mem_inter.mp hlBoth
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hlK, hlLow⟩, hOld l hlI⟩
    have hCard := card_le_card hSub
    change ((I ∩ K) \ H).card ≤ bareContacts G (K \ H) x at hCard
    omega
  have hxOut : x ∉ K := by
    intro hxK
    have hPos : 0 < bareContacts G (K \ H) x := by omega
    obtain ⟨l, hl⟩ := card_pos.mp hPos
    obtain ⟨hlLow, hEdge⟩ := mem_filter.mp hl
    exact hInd hxK (mem_sdiff.mp hlLow).1 hEdge.1.ne hEdge.1
  have hFull : (K \ H).filter (Bare G x) = K \ H :=
    eq_of_subset_of_card_le (filter_subset _ _) (by
      change (K \ H).card ≤ bareContacts G (K \ H) x
      omega)
  refine ⟨hLowCard, fun l hl => ⟨?_, ?_⟩⟩
  · have hBare : l ∈ (K \ H).filter (Bare G x) := by simpa only [hFull] using hl
    exact (mem_filter.mp hBare).2
  · exact zero_mark_twelve_four_center_contacts_exclusive hK hH hWidth hInd hx hxOut
      (fun v hv => hLow v (mem_sdiff.mp hv).2) (fun v hv => hNoMark v (mem_inter.mp hv).2)
      hContacts hFloor l hl

end Erdos151.Order67
