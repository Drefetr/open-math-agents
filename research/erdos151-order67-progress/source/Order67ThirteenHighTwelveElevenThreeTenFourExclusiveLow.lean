import Order67ThirteenHighTwelveElevenThreeTenFourProbeHighContacts

/-! Six exclusive low spokes for each old high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_eleven_three_one_new_high_ten_four_six_exclusive_low_spokes
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u q w z : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J)
    (hNew : ((J ∩ H) \ bareRow G u).card ≤ 1)
    (hqJ : q ∈ J) (hqH : q ∈ H) (hqB : q ∉ bareRow G u)
    (hwW : w ∈ (H \ bareRow G u).erase u) (hwJ : w ∉ J)
    (hw10 : bareDegree G w = 10) (hw4 : spokes G H w = 4)
    (hz : z ∈ bareRow G u ∩ H) :
    6 ≤ (((univ \ H).filter (Bare G z)).filter (fun l => bareContacts G H l = 1)).card := by
  obtain ⟨I, hI, hLocal, hI10, hSet, hRet, hOther⟩ :=
    rank_twelve_eleven_three_one_new_high_ten_four_common_probe_excess_only c hH hAlpha hSpokes
      huH hu11 hu3 hJ hStep hNew hqJ hqH hqB hwW hwJ hw10 hw4 hz
  let F := (I \ H).filter (Bare G z)
  let E := ((univ \ H).filter (Bare G z)).filter (fun l => bareContacts G H l = 1)
  have hSub : F ⊆ E := by
    intro l hl
    have hlIH := (mem_filter.mp hl).1
    have hlI := (mem_sdiff.mp hlIH).1
    have hlH := (mem_sdiff.mp hlIH).2
    have hzl := (mem_filter.mp hl).2
    have hlz : Bare G l z := ⟨hzl.1.symm, fun ⟨a, hla, hza⟩ => hzl.2 ⟨a, hza, hla⟩⟩
    have hUnique : ∀ y ∈ H, Bare G l y → y = z := by
      intro y hyH hly
      by_contra hyz
      have hyl : Bare G y l := ⟨hly.1.symm, fun ⟨a, hya, hla⟩ => hly.2 ⟨a, hla, hya⟩⟩
      by_cases hyI : y ∈ I
      · exact hI hyI hlI hyl.1.ne hyl.1
      · have hHigh := rank_twelve_eleven_three_one_new_high_ten_four_probe_outside_high_two (z := z) c hH hAlpha hSpokes
          huH hu11 hu3 hJ hStep hNew hqJ hqH hqB hwW hwJ hw10 hw4 hSet hyH hyI
        have hCap := hOther y hyI hyz
        have hLowPos : 1 ≤ bareContacts G (I \ H) y := by
          apply Nat.succ_le_of_lt
          exact card_pos.mpr ⟨l, mem_filter.mpr ⟨hlIH, hyl⟩⟩
        have hPart := bareContacts_partition (I := I) (H := H) (G := G) y
        omega
    have hCard : bareContacts G H l = 1 := by
      change (H.filter (Bare G l)).card = 1
      have he : H.filter (Bare G l) = {z} := by
        ext y
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hyH, hly⟩
          exact hUnique y hyH hly
        · intro he
          subst y
          exact ⟨(mem_inter.mp hz).2, hlz⟩
      rw [he, card_singleton]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hlH⟩, hzl⟩, hCard⟩
  have hh := card_le_card hSub
  change bareContacts G (I \ H) z ≤ E.card at hh
  exact hRet.trans hh

#print axioms rank_twelve_eleven_three_one_new_high_ten_four_six_exclusive_low_spokes
end Erdos151.Order67
