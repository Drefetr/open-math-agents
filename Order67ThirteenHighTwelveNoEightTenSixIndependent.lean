import Order67ThirteenHighTwelveNoEightTenSixSelectOtherD

/-! The three D highs form an ordinary independent set. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_no_eight_ten_six_highs_independent
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hwH : w ∈ H) (hw10 : bareDegree G w = 10) (hw6 : spokes G H w = 6) :
    G.IsIndepSet (H.filter (fun x => bareDegree G x = 10 ∧ spokes G H x = 6)) := by
  let P := H.filter (fun x => bareDegree G x = 10 ∧ spokes G H x = 6)
  have hP3 : P.card = 3 := rank_twelve_no_eight_ten_six_forces_three_ten_six
    c hH hAlpha hSpokes hwH hw10 hw6
  intro p hp q hq hpq hpqAdj
  have hqErase : q ∈ P.erase p := mem_erase.mpr ⟨ Ne.symm hpq, hq ⟩
  have hThird : ((P.erase p).erase q).card = 1 := by
    rw [card_erase_of_mem hqErase, card_erase_of_mem hp, hP3]
  obtain ⟨ r, hr ⟩ := card_pos.mp (by omega : 0 < ((P.erase p).erase q).card)
  have hrq := ne_of_mem_erase hr
  have hrp := ne_of_mem_erase (mem_of_mem_erase hr)
  have hrP := mem_of_mem_erase (mem_of_mem_erase hr)
  have hrH := (mem_filter.mp hrP).1
  have hrProf := (mem_filter.mp hrP).2
  obtain ⟨ I, hI, hLocal, hI11, hI6, hKeep, hRet, hTotal, hTypes, hTwo ⟩ :=
    rank_twelve_no_eight_ten_six_successor c hH hAlpha hSpokes hrH hrProf.1 hrProf.2
  have hrI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) r)
  have hSelect := rank_twelve_no_eight_ten_six_successor_selects_other_d c hH hAlpha hSpokes
    hrH hrProf.1 hrProf.2 hI hrI hTypes hTwo
  have hpI : p ∈ I := hSelect (mem_erase.mpr ⟨ Ne.symm hrp, hp ⟩)
  have hqI : q ∈ I := hSelect (mem_erase.mpr ⟨ Ne.symm hrq, hq ⟩)
  exact hI hpI hqI hpq hpqAdj

#print axioms rank_twelve_no_eight_ten_six_highs_independent
end Erdos151.Order67
