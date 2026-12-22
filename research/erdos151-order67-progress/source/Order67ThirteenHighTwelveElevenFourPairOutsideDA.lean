import Order67ThirteenHighTwelveElevenFourPairCommonDUnique

/-! A common D forces an outside D and an outside A. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent)

open Classical in
theorem rank_twelve_eleven_four_pair_common_d_forces_outside_d_a
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu4 : spokes G H u = 4)
    (hvH : v ∈ H) (hvu : v ≠ u) (hv11 : bareDegree G v = 11) (hv4 : spokes G H v = 4)
    (hq : q ∈ (bareRow G u ∩ H) ∩ (bareRow G v ∩ H)) (hq10 : bareDegree G q = 10) (hq6 : spokes G H q = 6) :
    ∃ d a, d ≠ a ∧ d ∈ H \ ((bareRow G u ∩ H) ∪ (bareRow G v ∩ H)) ∧
      a ∈ H \ ((bareRow G u ∩ H) ∪ (bareRow G v ∩ H)) ∧
      Bare G q d ∧ Bare G q a ∧ bareDegree G d = 10 ∧ spokes G H d = 6 ∧
      bareDegree G a = 9 ∧ spokes G H a = 7 := by
  let B := bareRow G q
  let T := B ∩ H
  let Z := (T.erase u).erase v
  have hqU := (mem_inter.mp hq).1
  have hqV := (mem_inter.mp hq).2
  have hqH := (mem_inter.mp hqU).2
  have huq := (mem_filter.mp (mem_inter.mp hqU).1).2
  have hvq := (mem_filter.mp (mem_inter.mp hqV).1).2
  have hqu : Bare G q u := ⟨ huq.1.symm, fun ⟨ z, hqz, huz ⟩ => huq.2 ⟨ z, huz, hqz ⟩ ⟩
  have hqv : Bare G q v := ⟨ hvq.1.symm, fun ⟨ z, hqz, hvz ⟩ => hvq.2 ⟨ z, hvz, hqz ⟩ ⟩
  have hB : G.IsIndepSet B := bare_row_independent q
  have hB10 : B.card = 10 := (bare_row_card q).trans hq10
  have hqB : q ∉ B := fun hx => (mem_filter.mp hx).2.1.ne rfl
  have huB : u ∈ B := mem_filter.mpr ⟨ mem_univ _, hqu ⟩
  have hvB : v ∈ B := mem_filter.mpr ⟨ mem_univ _, hqv ⟩
  have huT : u ∈ T := mem_inter.mpr ⟨ huB, huH ⟩
  have hvT : v ∈ T.erase u := mem_erase.mpr ⟨ hvu, mem_inter.mpr ⟨ hvB, hvH ⟩ ⟩
  have hT4 : T.card = 4 := by
    have hc := (bare_row_cut (G := G) (H := H) q).1
    change T.card + spokes G H q = bareDegree G q at hc
    omega
  have hZ2 : Z.card = 2 := by
    change ((T.erase u).erase v).card = 2
    rw [card_erase_of_mem hvT, card_erase_of_mem huT, hT4]
  have hRet : bareContacts G (B \ H) q = 6 := by
    have he : bareContacts G (B \ H) q = spokes G H q := by
      unfold bareContacts spokes ElevenHighThirteen.lows
      congr 1
      ext x
      simp only [B, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    omega
  have hAll : bareContacts G B q = 10 := by
    change (B.filter (Bare G q)).card = 10
    have he : B.filter (Bare G q) = B := filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2)
    rw [he, hB10]
  have hLocal := rank_twelve_eleven_ten_six_neighbor_bare_row_local c hH hAlpha hSpokes
    huH hu11 (by omega) hqH huq hq10 hq6
  have hBudget := rank_twelve_eleven_four_local_ten_other_highs_budget c hH hAlpha hSpokes
    huH hu11 hu4 hqH hB hLocal hB10 hT4 huB (by omega) (by omega)
  have hDelta := hBudget.2
  change (∑ x ∈ T.erase u, (7 - spokes G H x)) ≤ 4 at hDelta
  have hDeltaSplit := sum_erase_add (T.erase u) (fun x => 7 - spokes G H x) hvT
  change (∑ x ∈ Z, (7 - spokes G H x)) + (7 - spokes G H v) = _ at hDeltaSplit
  have hDeltaZ : (∑ x ∈ Z, (7 - spokes G H x)) ≤ 1 := by omega
  have hLow := sum_le_sum (s := B \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter B H
  change (B \ H).card + T.card = B.card at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show B ∩ H ⊆ B from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ B \ H, bareDegree G x) + (∑ x ∈ T, bareDegree G x) = _ at hPart
  have hSplitU := sum_erase_add T (fun x => bareDegree G x) huT
  have hSplitV := sum_erase_add (T.erase u) (fun x => bareDegree G x) hvT
  change (∑ x ∈ Z, bareDegree G x) + bareDegree G v = _ at hSplitV
  have hEx := single_le_sum (s := univ \ B) (f := fun x => bareContacts G B x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨ mem_univ _, hqB ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hB
  change (∑ x ∈ B, bareDegree G x) = effective G B + _ at hRaw
  have hFloor : 63 ≤ effective G B := effective_floor_at_local_ten c.fourFree c.no14 hB hLocal hB10
  have hSumZ : 19 ≤ ∑ x ∈ Z, bareDegree G x := by omega
  obtain ⟨ d, a, hda, hZeq ⟩ := card_eq_two.mp hZ2
  have hdZ : d ∈ Z := hZeq.symm ▸ (by simp)
  have haZ : a ∈ Z := hZeq.symm ▸ (by simp)
  have hdT := mem_of_mem_erase (mem_of_mem_erase hdZ)
  have haT := mem_of_mem_erase (mem_of_mem_erase haZ)
  have hdH := (mem_inter.mp hdT).2
  have haH := (mem_inter.mp haT).2
  have hdu := ne_of_mem_erase (mem_of_mem_erase hdZ)
  have hdv := ne_of_mem_erase hdZ
  have hau := ne_of_mem_erase (mem_of_mem_erase haZ)
  have hav := ne_of_mem_erase haZ
  have hdCap := rank_twelve_eleven_four_pair_other_grade_le_ten c hH hAlpha hSpokes
    huH hu11 hu4 hvH hvu hv11 hv4 hdH hdu hdv
  have haCap := rank_twelve_eleven_four_pair_other_grade_le_ten c hH hAlpha hSpokes
    huH hu11 hu4 hvH hvu hv11 hv4 haH hau hav
  have hdSp := hSpokes d hdH
  have haSp := hSpokes a haH
  have hSumPair := hSumZ
  have hDeltaPair := hDeltaZ
  rw [hZeq] at hSumPair hDeltaPair
  simp [hda] at hSumPair hDeltaPair
  have hTenSp (z : Fin 67) (hzH : z ∈ H) (hz10 : bareDegree G z = 10) : spokes G H z ≤ 6 :=
    rank_twelve_grade_ten_spokes_le_six c hH hAlpha hSpokes hzH hz10
  have hGeo := rank_twelve_eleven_four_pair_common_d_geometry c hH hAlpha hSpokes
    huH hu11 hu4 hvH hvu hv11 hv4 hq hq10 hq6
  have hdBare := (mem_filter.mp (mem_inter.mp hdT).1).2
  have haBare := (mem_filter.mp (mem_inter.mp haT).1).2
  have hdOut : d ∈ H \ ((bareRow G u ∩ H) ∪ (bareRow G v ∩ H)) := hGeo ▸ mem_filter.mpr ⟨ hdH, hdBare ⟩
  have haOut : a ∈ H \ ((bareRow G u ∩ H) ∪ (bareRow G v ∩ H)) := hGeo ▸ mem_filter.mpr ⟨ haH, haBare ⟩
  by_cases hd10 : bareDegree G d = 10
  · have hd6 := hTenSp d hdH hd10
    have haNot10 : bareDegree G a ≠ 10 := by
      intro ha10
      have ha6 := hTenSp a haH ha10
      omega
    have ha9 : bareDegree G a = 9 := by omega
    have ha7 : spokes G H a = 7 := by omega
    have hd6eq : spokes G H d = 6 := by omega
    exact ⟨ d, a, hda, hdOut, haOut, hdBare, haBare, hd10, hd6eq, ha9, ha7 ⟩
  · have ha10 : bareDegree G a = 10 := by omega
    have ha6 := hTenSp a haH ha10
    have hd9 : bareDegree G d = 9 := by omega
    have hd7 : spokes G H d = 7 := by omega
    have ha6eq : spokes G H a = 6 := by omega
    exact ⟨ a, d, Ne.symm hda, haOut, hdOut, haBare, hdBare, ha10, ha6eq, hd9, hd7 ⟩

#print axioms rank_twelve_eleven_four_pair_common_d_forces_outside_d_a
end Erdos151.Order67
