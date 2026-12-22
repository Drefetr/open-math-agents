import Order67ThirteenHighTwelveElevenThreeSixContactSaturation

/-! A saturated six-contact omission forces a three-contact new high. -/
namespace Erdos151.Order67
open Finset SimpleGraph

open Classical in
/-- The crossing bounds rule out a six-contact omitted high that also sees the
new selected high. -/
theorem rank_twelve_eight_three_six_contact_new_high_impossible
    {G : SimpleGraph (Fin 67)} {S O : Finset (Fin 67)} {q w : Fin 67}
    (hS8 : S.card = 8) (hO3 : O.card = 3)
    (hOut : ∀ z ∈ S, bareContacts G O z ≤ 1)
    (hIn : ∀ y ∈ O, 1 ≤ bareContacts G S y)
    (hSelected : ∀ y ∈ O, 2 ≤ bareContacts G (insert q S) y)
    (hqCap : bareContacts G O q ≤ 2)
    (hw : w ∈ O) (hw6 : 6 ≤ bareContacts G S w) (hwq : Bare G w q) : False := by
  have hAll : ∀ x ∈ O, Bare G q x := by
    intro x hx
    by_cases hxw : x = w
    · subst x
      exact ⟨hwq.1.symm, fun ⟨z, hqz, hwz⟩ => hwq.2 ⟨z, hwz, hqz⟩⟩
    · have hOne := rank_twelve_eight_three_six_contact_saturation hS8 hO3 hOut hIn hw hx hxw hw6
      have hTwo := hSelected x hx
      have hxq : Bare G x q := by
        by_contra hn
        have hEq : bareContacts G (insert q S) x = bareContacts G S x := by
          simp [bareContacts, filter_insert, hn]
        omega
      exact ⟨hxq.1.symm, fun ⟨z, hqz, hxz⟩ => hxq.2 ⟨z, hxz, hqz⟩⟩
  have he : O.filter (Bare G q) = O := filter_eq_self.mpr hAll
  change (O.filter (Bare G q)).card ≤ 2 at hqCap
  rw [he, hO3] at hqCap
  omega

#print axioms rank_twelve_eight_three_six_contact_new_high_impossible
end Erdos151.Order67
