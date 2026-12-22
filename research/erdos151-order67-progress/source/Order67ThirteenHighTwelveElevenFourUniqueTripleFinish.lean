import Order67ThirteenHighTwelveElevenFourUniqueExceptionalNoSeven

/-! The forced external triple contradicts the local eleven successor. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent low_contacts_drop_at_most_one)

open Classical in
theorem rank_twelve_eleven_four_unique_hub_no_external_rich_triple
    {G : SimpleGraph (Fin 67)} {H T : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu4 : spokes G H u = 4)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hT3 : T.card = 3) (hInd : G.IsIndepSet T)
    (hSub : T ⊆ (H \ bareRow G u).erase u)
    (hqT : q ∈ T) (hq10 : bareDegree G q = 10) : False := by
  let B := bareRow G u
  let S := B ∩ H
  let W := (H \ B).erase u
  let C := bareRow G q
  let X := S.filter (Bare G q)
  have hqW := hSub hqT
  have hqH := (mem_sdiff.mp (mem_of_mem_erase hqW)).1
  have hqProf := rank_twelve_eleven_four_unique_hub_triple_ten_three_old c hH hAlpha hSpokes
    huH hu11 hu4 hUnique hT3 hInd hSub hqT hq10
  have hCross := rank_twelve_eleven_four_unique_hub_external_crossing_excess c hH hAlpha hSpokes
    huH hu11 hu4 hUnique
  change (∑ x ∈ W, (bareContacts G S x - 2)) ≤ 1 at hCross
  have hqEx := single_le_sum (s := W) (f := fun x => bareContacts G S x - 2)
    (fun _ _ => Nat.zero_le _) hqW
  have hqLower := hqProf.1
  change 3 ≤ bareContacts G S q at hqLower
  have hX3 : X.card = 3 := by change bareContacts G S q = 3; omega
  obtain ⟨ s, hsS, hs10, hs5, hsNotQ, hsAll, hCap ⟩ :=
    rank_twelve_eleven_four_unique_hub_exceptional_pair c hH hAlpha hSpokes
      huH hu11 hu4 hUnique hT3 hInd hSub hqT hq10
  have hNot := rank_twelve_eleven_four_unique_hub_external_ten_five_nonlocal c hH hAlpha hSpokes
    huH hu11 hu4 hUnique hT3 hInd hSub hqT hq10
  have hC : G.IsIndepSet C := bare_row_independent q
  have hC10 : C.card = 10 := (bare_row_card q).trans hq10
  have hC5 : (C ∩ H).card = 5 := by
    have hc := (bare_row_cut (G := G) (H := H) q).1
    change (C ∩ H).card + spokes G H q = bareDegree G q at hc
    omega
  obtain ⟨ I, hI, hStep ⟩ := exists_ordinary_enlargement_step hC hNot
  have hI11 : I.card = 11 := by rw [hStep.size, hC10]
  have hOld : bareContacts G (C \ H) q = 5 := by
    have he : bareContacts G (C \ H) q = spokes G H q := by
      unfold bareContacts spokes ElevenHighThirteen.lows
      congr 1
      ext x
      simp only [C, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    omega
  have hAll : bareContacts G C q = 10 := by
    change (C.filter (Bare G q)).card = 10
    have he : C.filter (Bare G q) = C := filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2)
    rw [he, hC10]
  have hDrop := low_contacts_drop_at_most_one (H := H) q hStep
  have hAllDrop := low_contacts_drop_at_most_one (H := ∅) q hStep
  simp only [sdiff_empty] at hAllDrop
  have hRet : 4 ≤ bareContacts G (I \ H) q := by omega
  have hTotal : 9 ≤ bareContacts G I q := by omega
  have hqI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) q)
  have hLocal := retained_contacts_local_of_successor_cap (mem_sdiff.mp (mem_of_mem_erase hqW)).1 hI (k := 2) (by omega)
    (fun J hJ hJsize hqJ => thirteen_high_twelve_retained_contacts_le_two c hH hAlpha hSpokes hJ (by omega) hqJ)
  have huI : u ∉ I := by
    intro huI
    have hLost : X ⊆ C \ I := by
      intro x hx
      have hxS := (mem_filter.mp hx).1
      have hqx := (mem_filter.mp hx).2
      have hux := (mem_filter.mp (mem_inter.mp hxS).1).2.1
      have hxI : x ∉ I := fun hxI => hI huI hxI hux.ne hux
      exact mem_sdiff.mpr ⟨ mem_filter.mpr ⟨ mem_univ _, hqx ⟩, hxI ⟩
    have hh := card_le_card hLost
    have hlost := hStep.lost
    omega
  have hWidth := rank_twelve_eleven_four_exceptional_pair_eleven_at_least_seven c hH hAlpha hSpokes
    hUnique hCap hI hLocal hI11 huI hqI hTotal
  have hChain : EnlargementChain C I 1 := .step hStep.size hStep.lost (.refl I)
  have hCount := enlargement_chain_high_count (H := H) hChain
  have hI7 : (I ∩ H).card = 7 := by omega
  have hKeep : C ∩ H ⊆ I := rank_twelve_ten_to_eleven_five_to_seven_retains_highs hC10 hI11 hC5 hI7 hStep.lost
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hS7 : S.card = 7 := by
    have hc := (bare_row_cut (G := G) (H := H) u).1
    change S.card + spokes G H u = bareDegree G u at hc
    omega
  have hOutside : (H \ B).card = 6 := by
    have hc := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hS7, hH] at hc
    omega
  have hW5 : W.card = 5 := by
    change ((H \ B).erase u).card = 5
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨ huH, huB ⟩), hOutside]
  have hWminus : (W \ T).card = 2 := by
    have hc := card_sdiff_add_card_inter W T
    have he : W ∩ T = T := inter_eq_right.mpr hSub
    rw [he, hT3, hW5] at hc
    omega
  obtain ⟨ z, hz ⟩ := card_pos.mp (by omega : 0 < (W \ T).card)
  have hzW := (mem_sdiff.mp hz).1
  have hGeo := rank_twelve_eleven_four_unique_hub_external_triple_geometry c hH hAlpha hSpokes
    huH hu11 hu4 hUnique hT3 hInd hSub hqT hq10
  change W.filter (Bare G q) = W \ T at hGeo
  have hqz := (mem_filter.mp (hGeo.symm ▸ hz)).2
  have hzH := (mem_sdiff.mp (mem_of_mem_erase hzW)).1
  have hzI : z ∈ I := hKeep (mem_inter.mpr ⟨ mem_filter.mpr ⟨ mem_univ _, hqz ⟩, hzH ⟩)
  have hzq : z ≠ q := Ne.symm hqz.1.ne
  have hsz : Bare G s z := (mem_filter.mp (hsAll (mem_erase.mpr ⟨ hzq, hzW ⟩))).2
  have hsI : s ∉ I := fun hsI => hI hsI hzI hsz.1.ne hsz.1
  exact rank_twelve_eleven_four_exceptional_pair_no_seven_highs c hH hAlpha hSpokes
    huH hqW hsS hsAll hCap hI hLocal hI11 huI hqI hsI hI7 hTotal

#print axioms rank_twelve_eleven_four_unique_hub_no_external_rich_triple
end Erdos151.Order67
