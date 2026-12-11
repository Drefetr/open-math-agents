import Order67ThirteenHighTwelveNoEightLowTenATerminalTwoD

/-! The six highs outside A and the low-spoke ten are all (9,6), each seeing two A highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_low_ten_six_a_outside_all_d
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hp4 : spokes G H p ≤ 4)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7) :
    ∀ s ∈ (H \ (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))).erase p,
      bareDegree G s = 9 ∧ spokes G H s = 6 ∧
      bareContacts G (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)) s = 2 := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let S := (H \ A).erase p
  have hForced := rank_twelve_no_eight_low_spoke_ten_forces_six_a c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7
  have hA6 : A.card = 6 := hForced.2
  have hRow := rank_twelve_no_eight_low_ten_six_a_high_row c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7
  change bareRow G p ∩ H = S ∧ G.IsIndepSet S at hRow
  have hS6 : S.card = 6 := by
    have hc := (bare_row_cut (G := G) (H := H) p).1
    rw [hRow.1] at hc
    omega
  have hSym : ∀ x y, Bare G x y → Bare G y x := by
    intro x y h
    exact ⟨ h.1.symm, fun ⟨ r, hyr, hxr ⟩ => h.2 ⟨ r, hxr, hyr ⟩ ⟩
  have hpNotA : p ∉ A := by
    intro hpA
    have hp9 := (mem_filter.mp hpA).2.1
    omega
  have hArowD : ∀ t ∈ A, ∀ z ∈ bareRow G t ∩ H, bareDegree G z = 9 ∧ spokes G H z = 6 := by
    intro t ht z hz
    have htH := (mem_filter.mp ht).1
    have htType := (mem_filter.mp ht).2
    obtain ⟨ J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal ⟩ :=
      rank_twelve_no_eight_nine_seven_six_high_terminal c hH hAlpha hSpokes htH htType.1 htType.2
    have hTerminal := rank_twelve_no_eight_low_ten_a_terminal_four_a_two_d c hH hAlpha hSpokes
      hpH hp10 hp4 htH htType.1 htType.2 hJ hLocal hJ11 hWidth hKeep hRet hTotal
    exact hTerminal.2 z hz
  have hArows : ∀ t ∈ A, bareContacts G S t = 2 := by
    intro t ht
    have htType := (mem_filter.mp ht).2
    have he : S.filter (Bare G t) = bareRow G t ∩ H := by
      ext z
      simp only [mem_filter, mem_inter, bareRow, mem_univ, true_and]
      constructor
      . intro hz
        have hzH := (mem_sdiff.mp (mem_of_mem_erase hz.1)).1
        exact ⟨ hz.2, hzH ⟩
      . intro hz
        have hzType := hArowD t ht z (mem_inter.mpr ⟨ mem_filter.mpr ⟨ mem_univ _, hz.1 ⟩, hz.2 ⟩)
        have hzNotA : z ∉ A := by
          intro hzA
          have hz7 := (mem_filter.mp hzA).2.2
          omega
        have hzp : z ≠ p := by intro he; subst z; omega
        exact ⟨ mem_erase.mpr ⟨ hzp, mem_sdiff.mpr ⟨ hz.2, hzNotA ⟩ ⟩, hz.1 ⟩
    unfold bareContacts
    rw [he]
    have hc := (bare_row_cut (G := G) (H := H) t).1
    omega
  have hEach : ∀ s ∈ S, bareContacts G A s ≤ 2 := by
    intro s hs
    have hsH := (mem_sdiff.mp (mem_of_mem_erase hs)).1
    have hps : Bare G p s := (mem_filter.mp (mem_inter.mp (hRow.1.symm ▸ hs)).1).2
    by_cases hZero : bareContacts G A s = 0
    . omega
    . have hpos : (A.filter (Bare G s)).Nonempty := card_pos.mp (by change 0 < bareContacts G A s; omega)
      obtain ⟨ t, ht ⟩ := hpos
      have htA := (mem_filter.mp ht).1
      have hst := (mem_filter.mp ht).2
      have hts := hSym s t hst
      have hsType := hArowD t htA s (mem_inter.mpr ⟨ mem_filter.mpr ⟨ mem_univ _, hts ⟩, hsH ⟩)
      have hpNot : p ∉ A.filter (Bare G s) := fun hp => hpNotA (mem_filter.mp hp).1
      have hSub : insert p (A.filter (Bare G s)) ⊆ H.filter (Bare G s) := by
        intro z hz
        simp only [mem_insert] at hz
        rcases hz with hz | hz
        . subst z; exact mem_filter.mpr ⟨ hpH, hSym p s hps ⟩
        . exact mem_filter.mpr ⟨ (mem_filter.mp (mem_filter.mp hz).1).1, (mem_filter.mp hz).2 ⟩
      have hc := card_le_card hSub
      rw [card_insert_of_notMem hpNot] at hc
      change bareContacts G A s + 1 ≤ bareContacts G H s at hc
      have hCut := (bare_row_cut (G := G) (H := H) s).1
      have hHigh : bareContacts G H s = (bareRow G s ∩ H).card := by
        unfold bareContacts bareRow
        congr 1
        ext z
        simp only [mem_filter, mem_inter, mem_univ, true_and]
        tauto
      omega
  have hSum : (∑ s ∈ S, bareContacts G A s) = 12 := by
    calc
      _ = ∑ t ∈ A, bareContacts G S t := (sum_bareContacts_comm A S).symm
      _ = ∑ _t ∈ A, (2 : Nat) := sum_congr rfl hArows
      _ = 12 := by simp [hA6]
  have hEq : (∑ s ∈ S, bareContacts G A s) = ∑ _s ∈ S, (2 : Nat) := by
    simp only [sum_const, smul_eq_mul, hS6]
    exact hSum
  have hPoint := (sum_eq_sum_iff_of_le hEach).mp hEq
  change ∀ s ∈ S, bareDegree G s = 9 ∧ spokes G H s = 6 ∧ bareContacts G A s = 2
  intro s hs
  have hsTwo := hPoint s hs
  have hpos : (A.filter (Bare G s)).Nonempty := card_pos.mp (by change 0 < bareContacts G A s; omega)
  obtain ⟨ t, ht ⟩ := hpos
  have htA := (mem_filter.mp ht).1
  have hst := (mem_filter.mp ht).2
  have hsH := (mem_sdiff.mp (mem_of_mem_erase hs)).1
  have hts := hSym s t hst
  have hsType := hArowD t htA s (mem_inter.mpr ⟨ mem_filter.mpr ⟨ mem_univ _, hts ⟩, hsH ⟩)
  exact ⟨ hsType.1, hsType.2, hsTwo ⟩

#print axioms rank_twelve_no_eight_low_ten_six_a_outside_all_d
end Erdos151.Order67
