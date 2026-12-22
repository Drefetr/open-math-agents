import Order67ThirteenHighTwelveNoEightNineATwoPExternalContradiction

/-! Nine A admit at most one grade-ten high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_no_eight_nine_a_unique_grade_ten
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p r : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA9 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 9)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hrH : r ∈ H) (hr10 : bareDegree G r = 10) : p = r := by
  by_contra hpr
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let O := H \ A
  let R := (O.erase p).erase r
  have hpA : p ∉ A := by intro h; have := (mem_filter.mp h).2.1; omega
  have hrA : r ∉ A := by intro h; have := (mem_filter.mp h).2.1; omega
  have hpO : p ∈ O := mem_sdiff.mpr ⟨hpH,hpA⟩
  have hrO : r ∈ O := mem_sdiff.mpr ⟨hrH,hrA⟩
  have hrErase : r ∈ O.erase p := mem_erase.mpr ⟨Ne.symm hpr,hrO⟩
  have hA9' : A.card = 9 := hA9
  have hO4 : O.card = 4 := by rw [card_sdiff_of_subset (filter_subset _ _), hH, hA9']
  have hR2 : R.card = 2 := by rw [card_erase_of_mem hrErase, card_erase_of_mem hpO, hO4]
  obtain ⟨q,hqR⟩ := card_pos.mp (by omega : 0 < R.card)
  have hqErase : (R.erase q).card = 1 := by rw [card_erase_of_mem hqR, hR2]
  obtain ⟨s,hsErase⟩ := card_pos.mp (by omega : 0 < (R.erase q).card)
  have hsq : s ≠ q := (mem_erase.mp hsErase).1
  have hsR : s ∈ R := (mem_erase.mp hsErase).2
  have hqr : q ≠ r := (mem_erase.mp hqR).1
  have hqp : q ≠ p := (mem_erase.mp (mem_erase.mp hqR).2).1
  have hqO : q ∈ O := (mem_erase.mp (mem_erase.mp hqR).2).2
  have hsr : s ≠ r := (mem_erase.mp hsR).1
  have hsp : s ≠ p := (mem_erase.mp (mem_erase.mp hsR).2).1
  have hsO : s ∈ O := (mem_erase.mp (mem_erase.mp hsR).2).2
  exact rank_twelve_no_eight_nine_a_two_p_external_contradiction c hH hAlpha hSpokes hA9
    hpH hp10 hrH hr10 hpr (mem_sdiff.mp hqO).1 hqp hqr (mem_sdiff.mp hqO).2
    (mem_sdiff.mp hsO).1 hsp hsr hsq (mem_sdiff.mp hsO).2

#print axioms rank_twelve_no_eight_nine_a_unique_grade_ten
end Erdos151.Order67
