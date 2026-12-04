import Order67GraphTerminalOverlap

/-! Exact terminal obstruction for the small core in the two-pair case. -/

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- An exact twelve terminal has at most two bare high contacts at
every omitted high other than its center. -/
theorem two_pair_exact_terminal_offcenter_contact_le_two
    {n : Nat} {G : SimpleGraph (Fin n)} {H R : Finset (Fin n)}
    {center x : Fin n}
    (hInd : G.IsIndepSet R) (hCenterHigh : center ∈ H) (hCenterOut : center ∉ R)
    (hFloor : 84 ≤ ∑ z ∈ univ \ R, min (bareContacts G R z) 2)
    (hRaw : (∑ z ∈ R, bareDegree G z) ≤ 90)
    (hCenter : 8 ≤ bareContacts G R center)
    (hxH : x ∈ H) (hxR : x ∉ R) (hxCenter : x ≠ center) :
    bareContacts G (R ∩ H) x ≤ 2 := by
  have hxSet : x ∈ (H \ R).erase center :=
    mem_erase.mpr ⟨hxCenter, mem_sdiff.mpr ⟨hxH, hxR⟩⟩
  have hSingle := single_le_sum
    (f := fun z => bareContacts G (R ∩ H) z - 2)
    (fun _ _ => Nat.zero_le _) hxSet
  have hBound := terminal_floor_add_excess_le_bare_degree_sum
    hInd hCenterHigh hCenterOut hFloor
  omega

open Classical in
/-- If an omitted high sees three distinct selected highs in an exact
terminal, the raw floor and centered contacts give a contradiction.
In the three-T path application these selected highs are the middle T
and the two shared residual highs. -/
theorem two_pair_exact_terminal_three_contacts_false
    {n : Nat} {G : SimpleGraph (Fin n)} {H R : Finset (Fin n)}
    {center x a b c : Fin n}
    (hInd : G.IsIndepSet R) (hCenterHigh : center ∈ H) (hCenterOut : center ∉ R)
    (hFloor : 84 ≤ ∑ z ∈ univ \ R, min (bareContacts G R z) 2)
    (hRaw : (∑ z ∈ R, bareDegree G z) ≤ 90)
    (hCenter : 8 ≤ bareContacts G R center)
    (hxH : x ∈ H) (hxR : x ∉ R) (hxCenter : x ≠ center)
    (ha : a ∈ R ∩ H) (hb : b ∈ R ∩ H) (hc : c ∈ R ∩ H)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxa : Bare G x a) (hxb : Bare G x b) (hxc : Bare G x c) : False := by
  have hSubset : ({a, b, c} : Finset (Fin n)) ⊆ (R ∩ H).filter (Bare G x) := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨ha, hxa⟩
    · exact mem_filter.mpr ⟨hb, hxb⟩
    · exact mem_filter.mpr ⟨hc, hxc⟩
  have hAtLeast : 3 ≤ bareContacts G (R ∩ H) x := by
    have hCard := card_le_card hSubset
    simpa [bareContacts, hab, hac, hbc] using hCard
  have hAtMost := two_pair_exact_terminal_offcenter_contact_le_two
    hInd hCenterHigh hCenterOut hFloor hRaw hCenter hxH hxR hxCenter
  omega

end Erdos151.Order67
