import Order67ThirteenHighElevenFourTypes

/-! A rank-eleven four-hub terminal excludes a nonbare mixed high edge. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)

open Classical in
theorem rank_eleven_four_eights_no_nonbare_mixed
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u a : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (H.filter fun y => spokes G H y = 8).card = 4)
    (huH : u ∈ H) (hu8 : spokes G H u = 8)
    (haH : a ∈ H) (ha8 : spokes G H a ≠ 8) (hua : G.Adj u a) : Bare G u a := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  have haX : a ∈ X := mem_sdiff.mpr ⟨haH,fun h => ha8 (mem_filter.mp h).2⟩
  have hMiss (x : Fin 67) (hx : x ∈ (lows H).filter (Bare G u)) : ¬ G.Adj a x :=
    fun h => (mem_filter.mp hx).2.2 ⟨a,hua.symm,h⟩
  obtain ⟨J,hJ,hn,haJ,hWidth,hRet⟩ :=
    rank_eleven_four_eights_missed_high_terminal c hH hAlpha hMany.ge huH hu8 haH hua.ne.symm hMiss
  have haJX : a ∈ J ∩ X := mem_inter.mpr ⟨haJ,haX⟩
  obtain ⟨b,hbJX,hab,hJX,hSum,_,_⟩ :=
    rank_eleven_four_eights_terminal_nonhub_types c hH hAlpha hMany huH hu8 hJ hn hWidth hRet a haJX
  change J ∩ X = {a,b} at hJX
  have hbH := (mem_sdiff.mp (mem_inter.mp hbJX).2).1
  have haBound := (bare_degree_le_independence_number G a).trans_eq hAlpha
  have hbBound := (bare_degree_le_independence_number G b).trans_eq hAlpha
  have hSym {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
    ⟨h.1.symm,fun ⟨z,hz₁,hz₂⟩ => h.2 ⟨z,hz₂,hz₁⟩⟩
  by_contra hnBare
  have ha10 : bareDegree G a = 10 := by
    have hn11 : bareDegree G a ≠ 11 := fun h => hnBare (hSym (rank_eleven_grade_eleven_pure hAlpha h u hua.symm))
    omega
  have hb11 : bareDegree G b = 11 := by omega
  have hcA : spokes G H a ≤ 5 := by
    have hh := rank_eleven_non_eight_grade_spoke_le_sixteen c hH hAlpha haH ha8
    have hn6 : spokes G H a ≠ 6 := fun h =>
      hnBare (hSym (rank_eleven_ten_six_pure c hH hAlpha haH ha10 h u hua.symm))
    omega
  have hcB := thirteen_high_eleven_grade_eleven_spokes_le_five c hH hAlpha hbH hb11
  obtain ⟨hJU,_,_,hDefHi,_,_,hCut⟩ := rank_eleven_four_eights_terminal_profile
    c hH hAlpha hMany huH hu8 hJ hn hWidth hRet
  change J ∩ U = U.erase u at hJU
  let δ := ∑ x ∈ J ∩ H, (7 - spokes G H x)
  change δ ≤ 4 at hDefHi
  have hPair : ({a,b} : Finset (Fin 67)) ⊆ J ∩ H :=
    insert_subset (mem_inter.mpr ⟨haJ,haH⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hbJX).1,hbH⟩))
  have hPairD := sum_le_sum_of_subset_of_nonneg (f := fun x => 7 - spokes G H x) hPair
    (fun _ _ _ => Nat.zero_le _)
  rw [sum_pair hab.symm] at hPairD
  change (7 - spokes G H a) + (7 - spokes G H b) ≤ δ at hPairD
  have hDef4 : δ = 4 := by omega
  obtain ⟨w,hwu,hwa⟩ : ∃ w, G.Adj w u ∧ G.Adj w a := by
    by_contra h
    exact hnBare ⟨hua,h⟩
  have hwH : w ∈ H := by
    by_contra h
    exact (rank_eleven_eight_spoke_low_purity c hAlpha hu8 h hwu.symm).2 ⟨a,hua.symm,hwa.symm⟩
  have hwJ : w ∉ J := fun h => hJ h haJ hwa.ne hwa
  have hwU : w ∉ U := by
    intro h
    have hh : w ∈ J ∩ U := hJU.symm ▸ mem_erase.mpr ⟨hwu.ne,h⟩
    exact hwJ (mem_inter.mp hh).1
  have hwY : w ∈ (H \ J).erase u := mem_erase.mpr ⟨hwu.ne,mem_sdiff.mpr ⟨hwH,hwJ⟩⟩
  have hwCut := hCut hDef4 w hwY hwU
  have hwMiss (x : Fin 67) (hx : x ∈ (lows H).filter (Bare G u)) : ¬ G.Adj w x :=
    fun h => (mem_filter.mp hx).2.2 ⟨w,hwu,h⟩
  obtain ⟨K,hK,hKn,hwK,hKW,hKR⟩ :=
    rank_eleven_four_eights_missed_high_terminal c hH hAlpha hMany.ge huH hu8 hwH hwu.ne hwMiss
  have hKU := (rank_eleven_four_eights_terminal_profile c hH hAlpha hMany huH hu8 hK hKn hKW hKR).1
  change K ∩ U = U.erase u at hKU
  have hwSub : (J ∩ H).filter (Bare G w) ⊆ {b} := by
    intro x hx
    obtain ⟨⟨hxJ,hxH⟩,hwx⟩ := (mem_filter.mp hx).imp_left mem_inter.mp
    by_cases hxU : x ∈ U
    · have hxu : x ≠ u := by
        have hh : x ∈ U.erase u := hJU ▸ mem_inter.mpr ⟨hxJ,hxU⟩
        exact ne_of_mem_erase hh
      have hxK := (mem_inter.mp (show x ∈ K ∩ U from hKU.symm ▸ mem_erase.mpr ⟨hxu,hxU⟩)).1
      exact (hK hwK hxK hwx.1.ne hwx.1).elim
    · have hh : x ∈ J ∩ X := mem_inter.mpr ⟨hxJ,mem_sdiff.mpr ⟨hxH,hxU⟩⟩
      rw [hJX] at hh
      rcases mem_insert.mp hh with he | he
      · have hwaBare : Bare G w a := he ▸ hwx
        exact (hwaBare.2 ⟨u,hwu.symm,hua⟩).elim
      · exact he
  have hh := card_le_card hwSub
  rw [card_singleton] at hh
  change bareContacts G (J ∩ H) w ≤ 1 at hh
  omega

#print axioms rank_eleven_four_eights_no_nonbare_mixed
end Erdos151.Order67
