import Order67ThirteenHighTwelveNoEightSixAInducedDegree

/-! Two disjoint A edges and a fifth A vertex are impossible. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_no_eight_six_a_no_two_disjoint_edges
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a b c d z : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA6 : (H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 7)).card = 6)
    (ha : a ∈ H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 7))
    (hb : b ∈ H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 7))
    (hc : c ∈ H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 7))
    (hd : d ∈ H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 7))
    (hz : z ∈ H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 7))
    (hab : G.Adj a b) (hcd : G.Adj c d)
    (hDisj : Disjoint ({a,b} : Finset (Fin 67)) {c,d})
    (hzFirst : z ∉ ({a,b} : Finset (Fin 67))) (hzSecond : z ∉ ({c,d} : Finset (Fin 67))) : False := by
  let A := H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 7)
  have hzType := (mem_filter.mp hz).2
  obtain ⟨X, hXA, hXind, hOind, hzO, hO2⟩ :=
    rank_twelve_no_eight_six_a_rooted_independent_partition ctx hH hAlpha hSpokes hA6
      (mem_filter.mp hz).1 hzType.1 hzType.2
  let O := A \ X
  change z ∈ O at hzO
  change O.card ≤ 2 at hO2
  have hFirst : ∃ u ∈ ({a,b} : Finset (Fin 67)), u ∈ O := by
    by_cases haX : a ∈ X
    . have hbX : b ∉ X := fun hbX => (hXind (by simpa using haX) (by simpa using hbX) hab.ne) hab
      exact ⟨b, by simp, mem_sdiff.mpr ⟨hb, hbX⟩⟩
    . exact ⟨a, by simp, mem_sdiff.mpr ⟨ha, haX⟩⟩
  have hSecond : ∃ w ∈ ({c,d} : Finset (Fin 67)), w ∈ O := by
    by_cases hcX : c ∈ X
    . have hdX : d ∉ X := fun hdX => (hXind (by simpa using hcX) (by simpa using hdX) hcd.ne) hcd
      exact ⟨d, by simp, mem_sdiff.mpr ⟨hd, hdX⟩⟩
    . exact ⟨c, by simp, mem_sdiff.mpr ⟨hc, hcX⟩⟩
  obtain ⟨u, huPair, huO⟩ := hFirst
  obtain ⟨w, hwPair, hwO⟩ := hSecond
  have huw : u ≠ w := fun he => (Finset.disjoint_left.mp hDisj huPair) (he ▸ hwPair)
  have hzu : z ≠ u := fun he => hzFirst (he ▸ huPair)
  have hzw : z ≠ w := fun he => hzSecond (he ▸ hwPair)
  have hSub : ({z,u,w} : Finset (Fin 67)) ⊆ O := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    . exact hzO
    . exact huO
    . exact hwO
  have hThree : ({z,u,w} : Finset (Fin 67)).card = 3 := by simp [hzu, hzw, huw]
  have hCard := card_le_card hSub
  omega

#print axioms rank_twelve_no_eight_six_a_no_two_disjoint_edges
end Erdos151.Order67
