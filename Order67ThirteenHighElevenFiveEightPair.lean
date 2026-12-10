import Order67ThirteenHighElevenFiveMixedEdge

/-! The five-hub terminal also excludes ordinary edges inside the eight-spoke class. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow bare_row_cut)

private theorem bareSymmFivePair {u v : Fin 67} (h : Bare G u v) : Bare G v u := by
  refine ⟨h.1.symm, ?_⟩
  intro hw
  obtain ⟨w, hwv, hwu⟩ := hw
  exact h.2 ⟨w, hwu, hwv⟩

open Classical in
/-- Once mixed edges are excluded, the unique high bare contacts of the three
selected eight-spoke highs in the five-hub terminal would all have to land on
the one other omitted eight-spoke high, contradicting its contact cap. -/
theorem rank_eleven_five_eights_no_ordinary_high_edge
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (H.filter fun y => spokes G H y = 8).card = 5)
    (huH : u ∈ H) (hu8 : spokes G H u = 8)
    (hvH : v ∈ H) (huv : G.Adj u v) : False := by
  have hMiss : ∀ x ∈ (lows H).filter (Bare G u), ¬ G.Adj v x := by
    intro x hx hvx
    have hNoCommon := (mem_filter.mp hx).2.2
    exact hNoCommon ⟨v, huv.symm, hvx⟩
  obtain ⟨J, hJ, hJ11, hvJ, hWidth, hRet⟩ :=
    rank_eleven_five_eights_missed_high_terminal c hH hAlpha (by omega)
      huH hu8 hvH huv.ne.symm hMiss
  have hEq := rank_eleven_five_eights_terminal_equality c hH hAlpha huH hu8
    hJ hJ11 hWidth (le_of_eq hRet.symm) hMany
  have hTotal : bareContacts G J u = 6 := hEq.2.2.2.2
  let U := H.filter fun y => spokes G H y = 8
  let S := J ∩ H
  let T := J ∩ U
  let X := S \ U
  have hT3 : T.card = 3 := hEq.1
  have hST : S ∩ U = T := by
    ext x
    simp only [S, T, U, mem_inter, mem_filter]
    tauto
  have hSdiff : S \ T = X := by
    ext x
    simp only [S, T, X, U, mem_sdiff, mem_inter, mem_filter]
    tauto
  have hX2 : X.card = 2 := by
    have h := card_sdiff_add_card_inter S U
    rw [hST, hWidth, hT3] at h
    change (S \ U).card = 2
    omega
  have hProfile := rank_eleven_five_eights_terminal_exterior_profile c hH hAlpha
    huH hu8 hJ hJ11 hWidth (le_of_eq hRet.symm) hMany
  obtain ⟨x, y, hXY, hxy, hTypes⟩ := hProfile
  have hXeq : X = {x, y} := by simpa [X, S] using hXY
  have hxH : x ∈ H := by
    have hx : x ∈ X := by rw [hXeq]; simp
    exact (mem_inter.mp (mem_sdiff.mp hx).1).2
  have hyH : y ∈ H := by
    have hy : y ∈ X := by rw [hXeq]; simp
    exact (mem_inter.mp (mem_sdiff.mp hy).1).2
  have hxGrade : bareDegree G x = 11 ∨ bareDegree G x = 10 := by
    rcases hTypes with ⟨hb11, _, _, _⟩ | ⟨hb10, _, _, _⟩ <;> omega
  have hSumX : (∑ z ∈ X, bareDegree G z) = 21 := by
    rw [hXeq, sum_pair hxy]
    rcases hTypes with ⟨hb11, _, hb10, _⟩ | ⟨hb10, _, hb11, _⟩ <;> omega
  have hTgrade (z : Fin 67) (hz : z ∈ T) : bareDegree G z ≤ 9 := by
    have hzU := (mem_inter.mp hz).2
    have hzH := (mem_filter.mp hzU).1
    have hz8 := (mem_filter.mp hzU).2
    have hc := rank_eleven_eight_spoke_high_contacts_le_one c hH hAlpha hzH hz8
    have hCut := (bare_row_cut (G := G) (H := H) z).1
    have hCut2 := (bare_row_cut (G := G) (H := H) z).2
    change (bareRow G z ∩ H).card + spokes G H z = bareDegree G z at hCut
    change (bareRow G z ∩ H).card = bareContacts G H z at hCut2
    omega
  have hTupper : (∑ z ∈ T, bareDegree G z) ≤ 27 := by
    have h := sum_le_sum (s := T) (fun z hz => hTgrade z hz)
    rw [sum_const, smul_eq_mul, hT3] at h
    omega
  have hTsub : T ⊆ S := by
    intro z hz
    exact mem_inter.mpr ⟨(mem_inter.mp hz).1, (mem_filter.mp (mem_inter.mp hz).2).1⟩
  have hSplitS := sum_sdiff (f := fun z => bareDegree G z) hTsub
  have hSsum : (∑ z ∈ S, bareDegree G z) = (∑ z ∈ T, bareDegree G z) + 21 := by
    have hSTdiff : S \ T = X := hSdiff
    rw [hSTdiff] at hSplitS
    omega
  have hLow : (∑ z ∈ J \ H, bareDegree G z) ≤ 30 := by
    have h := sum_le_sum (s := J \ H) (fun z hz => c.lowGrade z (mem_sdiff.mp hz).2)
    rw [sum_const, smul_eq_mul] at h
    have hCard : (J \ H).card = 6 := by
      have hc := card_sdiff_add_card_inter J H
      omega
    rw [hCard] at h
    omega
  have hRawSplit := sum_sdiff (f := fun z => bareDegree G z)
    (show J ∩ H ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hRawSplit
  change (∑ z ∈ J \ H, bareDegree G z) + (∑ z ∈ S, bareDegree G z) = _ at hRawSplit
  have hTotalRaw : (∑ z ∈ J, bareDegree G z) = 78 := hEq.2.2.2.1
  have hTsum : (∑ z ∈ T, bareDegree G z) = 27 := by omega
  have hTgradeExact (z : Fin 67) (hz : z ∈ T) : bareDegree G z = 9 := by
    have hle := hTgrade z hz
    by_contra hne
    have hlt : bareDegree G z ≤ 8 := by omega
    have hRest := sum_le_sum (s := T.erase z) (fun q hq => hTgrade q (mem_of_mem_erase hq))
    have hErase := sum_erase_add (s := T) (f := fun q => bareDegree G q) hz
    have hCardErase : (T.erase z).card = 2 := by rw [card_erase_of_mem hz, hT3]
    rw [hTsum] at hErase
    rw [sum_const, smul_eq_mul] at hRest
    rw [hCardErase] at hRest
    omega
  let A := (J \ H).filter (Bare G u)
  have hA : A.card = 6 := by
    change bareContacts G (J \ H) u = 6 at hRet
    simpa [A, bareContacts] using hRet
  have hNoRootMate : ∀ z ∈ S, ¬ Bare G u z := by
    intro z hz hbare
    let A' := A
    have hzIn : z ∈ J.filter (Bare G u) := mem_filter.mpr ⟨(mem_inter.mp hz).1, hbare⟩
    have hAIn : A' ⊆ J.filter (Bare G u) := by
      intro q hq
      exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩
    have hzNot : z ∉ A' := by
      intro hzA
      exact (mem_sdiff.mp (mem_filter.mp hzA).1).2 (mem_inter.mp hz).2
    have hInsert : insert z A' ⊆ J.filter (Bare G u) := by
      intro q hq
      rcases mem_insert.mp hq with rfl | hqA
      · exact hzIn
      · exact hAIn hqA
    have hCard : (insert z A').card = 7 := by rw [card_insert_of_notMem hzNot, hA]
    have hContr : 7 ≤ bareContacts G J u := by
      have h := card_le_card hInsert
      change (insert z A').card ≤ bareContacts G J u at h
      omega
    omega
  let Z := U \ T
  have huU : u ∈ U := mem_filter.mpr ⟨huH, hu8⟩
  have huNotJ : u ∉ J := by
    intro huJ
    have hPos : 0 < bareContacts G (J \ H) u := by omega
    have hExists : ∃ q ∈ J \ H, Bare G u q := by
      have hPos' : 0 < ((J \ H).filter (Bare G u)).card := by simpa [bareContacts] using hPos
      obtain ⟨q, hq⟩ := card_pos.mp hPos'
      exact ⟨q, (mem_filter.mp hq).1, (mem_filter.mp hq).2⟩
    obtain ⟨q, hqDiff, hbare⟩ := hExists
    exact (hJ huJ (mem_sdiff.mp hqDiff).1 hbare.1.ne) hbare.1
  have huZ : u ∈ Z := mem_sdiff.mpr ⟨huU, by
    intro huT
    exact huNotJ (mem_inter.mp huT).1⟩
  have hZ2 : Z.card = 2 := by
    have h := card_sdiff_add_card_inter U T
    have hUT : U ∩ T = T := by
      ext q
      simp only [U, T, mem_filter, mem_inter]
      tauto
    have hU5 : U.card = 5 := hMany
    change Z.card + (U ∩ T).card = U.card at h
    rw [hUT, hU5, hT3] at h
    omega
  obtain ⟨z, hzErase⟩ := card_pos.mp (by rw [card_erase_of_mem huZ, hZ2]; decide)
  have hzZ : z ∈ Z := mem_of_mem_erase hzErase
  have hzu : z ≠ u := (mem_erase.mp hzErase).1
  have hzU : z ∈ U := (mem_sdiff.mp hzZ).1
  have hzH := (mem_filter.mp hzU).1
  have hz8 := (mem_filter.mp hzU).2
  have hSelectedContact (q : Fin 67) (hq : q ∈ T) : Bare G q z := by
    have hqH := (mem_filter.mp (mem_inter.mp hq).2).1
    have hq8 := (mem_filter.mp (mem_inter.mp hq).2).2
    have hqDegree := hTgradeExact q hq
    have hCut := (bare_row_cut (G := G) (H := H) q).1
    have hCut2 := (bare_row_cut (G := G) (H := H) q).2
    change (bareRow G q ∩ H).card + spokes G H q = bareDegree G q at hCut
    change (bareRow G q ∩ H).card = bareContacts G H q at hCut2
    have hContacts : bareContacts G H q = 1 := by omega
    have hExists : ∃ w ∈ H, Bare G q w := by
      have hPos : 0 < bareContacts G H q := by omega
      have hNonempty : (H.filter (Bare G q)).Nonempty := by
        apply card_pos.mp
        simpa [bareContacts] using hPos
      obtain ⟨w, hw⟩ := hNonempty
      exact ⟨w, (mem_filter.mp hw).1, (mem_filter.mp hw).2⟩
    obtain ⟨w, hwH, hqw⟩ := hExists
    have hwNotT : w ∉ T := by
      intro hwT
      exact (hJ (mem_inter.mp hq).1 (mem_inter.mp hwT).1 hqw.1.ne) hqw.1
    have hwNotU : w ∈ U := by
      by_contra hwU
      have hAdj := hqw.1
      exact rank_eleven_five_eights_no_mixed_ordinary_edge c hH hAlpha hMany hqH hq8 hwH
        (by intro h; exact hwU (mem_filter.mpr ⟨hwH, h⟩)) hAdj
    have hwNotRoot : w ≠ u := by
      intro hwEq
      subst w
      exact hNoRootMate q (hTsub hq) (bareSymmFivePair hqw)
    have hwZ : w ∈ Z := mem_sdiff.mpr ⟨hwNotU, hwNotT⟩
    have hRestCard : (Z.erase u).card = 1 := by rw [card_erase_of_mem huZ, hZ2]
    obtain ⟨p, hp⟩ := card_eq_one.mp hRestCard
    have hpz : p = z := by
      have hzP : z ∈ ({p} : Finset (Fin 67)) := by rw [← hp]; exact mem_erase.mpr ⟨hzu, hzZ⟩
      have hzEq : z = p := by simpa using hzP
      exact hzEq.symm
    have hRestEq : Z.erase u = {z} := by rw [hp, hpz]
    have hwRest : w ∈ Z.erase u := mem_erase.mpr ⟨hwNotRoot, hwZ⟩
    have hwEqZ : w = z := by
      have hwSingle : w ∈ ({z} : Finset (Fin 67)) := by simpa [hRestEq] using hwRest
      simpa using hwSingle
    subst w
    exact hqw
  have hManyContact : 3 ≤ bareContacts G H z := by
    have hSub : T ⊆ H.filter (Bare G z) := by
      intro q hq
      have hqz := hSelectedContact q hq
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_inter.mp hq).2).1, bareSymmFivePair hqz⟩
    have h := card_le_card hSub
    change T.card ≤ bareContacts G H z at h
    omega
  have hzCap := rank_eleven_eight_spoke_high_contacts_le_one c hH hAlpha hzH hz8
  omega

#print axioms rank_eleven_five_eights_no_ordinary_high_edge

end Erdos151.Order67
