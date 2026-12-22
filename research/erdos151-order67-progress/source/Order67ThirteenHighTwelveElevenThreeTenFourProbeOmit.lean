import Order67ThirteenHighTwelveElevenThreeTenFourOldNine

/-! A probe containing the large omission cannot contain the new high. -/
namespace Erdos151.Order67
open Finset SimpleGraph

open Classical in
/-- Under the saturated crossing conditions an independent triple drawn from
the new high and the three omitted highs cannot contain both q and w. -/
theorem rank_twelve_eight_three_probe_omits_new_high
    {G : SimpleGraph (Fin 67)} {S O T : Finset (Fin 67)} {q w : Fin 67}
    (hS8 : S.card = 8) (hO3 : O.card = 3) (hwO : w ∈ O) (hqO : q ∉ O)
    (hOut : ∀ z ∈ S, bareContacts G O z ≤ 1)
    (hIn : ∀ y ∈ O, 1 ≤ bareContacts G S y)
    (hSelected : ∀ y ∈ O, 2 ≤ bareContacts G (insert q S) y)
    (hw6 : ¬ Bare G w q → 6 ≤ bareContacts G S w)
    (hT3 : T.card = 3) (hTind : G.IsIndepSet T) (hTsub : T ⊆ insert q O)
    (hwT : w ∈ T) : q ∉ T := by
  intro hqT
  have hwq : w ≠ q := fun he => hqO (he ▸ hwO)
  have hNot : ¬ Bare G w q := fun h => hTind hwT hqT hwq h.1
  have hSix := hw6 hNot
  have hwTq : w ∈ T.erase q := mem_erase.mpr ⟨hwq, hwT⟩
  have hRemain : ((T.erase q).erase w).card = 1 := by
    rw [card_erase_of_mem hwTq, card_erase_of_mem hqT, hT3]
  obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < ((T.erase q).erase w).card)
  have hxw := ne_of_mem_erase hx
  have hxTq := mem_of_mem_erase hx
  have hxq := ne_of_mem_erase hxTq
  have hxT := mem_of_mem_erase hxTq
  have hxO : x ∈ O := by
    have hh := hTsub hxT
    simp only [mem_insert] at hh
    rcases hh with he | he
    · exact False.elim (hxq he)
    · exact he
  have hOne := rank_twelve_eight_three_six_contact_saturation hS8 hO3 hOut hIn hwO hxO hxw hSix
  have hTwo := hSelected x hxO
  have hxBare : Bare G x q := by
    by_contra hn
    have he : bareContacts G (insert q S) x = bareContacts G S x := by
      simp [bareContacts, filter_insert, hn]
    omega
  exact hTind hxT hqT hxq hxBare.1

#print axioms rank_twelve_eight_three_probe_omits_new_high
end Erdos151.Order67
