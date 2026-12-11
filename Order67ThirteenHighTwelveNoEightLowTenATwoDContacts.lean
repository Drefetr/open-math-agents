import Order67ThirteenHighTwelveNoEightLowTenDLocalTenPrivate

/-! Each A has exactly two D neighbors in the six-A low-ten configuration. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_low_ten_a_two_d_contacts
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p v a : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hp4 : spokes G H p ≤ 4)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (haH : a ∈ H) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7) :
    bareContacts G ((H \ (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7))).erase p) a = 2 := by
  let A := H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7)
  let S := (H \ A).erase p
  obtain ⟨J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal⟩ :=
    rank_twelve_no_eight_nine_seven_six_high_terminal c hH hAlpha hSpokes haH ha9 ha7
  have hType := (rank_twelve_no_eight_low_ten_a_terminal_four_a_two_d c hH hAlpha hSpokes
    hpH hp10 hp4 haH ha9 ha7 hJ hLocal hJ11 hWidth hKeep hRet hTotal).2
  have he : S.filter (Bare G a) = bareRow G a ∩ H := by
    ext z
    simp only [mem_filter, mem_inter, bareRow, mem_univ, true_and]
    constructor
    . intro hz
      exact ⟨hz.2, (mem_sdiff.mp (mem_of_mem_erase hz.1)).1⟩
    . intro hz
      have hzType := hType z (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hz.1⟩, hz.2⟩)
      have hzNotA : z ∉ A := by intro hzA; have := (mem_filter.mp hzA).2.2; omega
      have hzp : z ≠ p := by intro he; subst z; omega
      exact ⟨mem_erase.mpr ⟨hzp, mem_sdiff.mpr ⟨hz.2, hzNotA⟩⟩, hz.1⟩
  change bareContacts G S a = 2
  unfold bareContacts
  rw [he]
  have hc := (bare_row_cut (G := G) (H := H) a).1
  omega

#print axioms rank_twelve_no_eight_low_ten_a_two_d_contacts
end Erdos151.Order67
