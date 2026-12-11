import Order67ThirteenHighTwelveNoPTenMixedSixLeavesRound4
import Order67ThirteenHighTwelveNoPTenMixedTerminalSaturatedRound4
/-! A mixed terminal selects all four leaves of the other two stars. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)
open Classical in
theorem rank_twelve_no_p_ten_mixed_terminal_other_leaves_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h10 : (H.filter fun x => spokes G H x = 8).card = 10)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8)
    (hup : Bare G u p) :
    let U := H.filter (fun x => spokes G H x = 8)
    let X := H \ U
    let F := fun q => U.filter (Bare G q)
    let L := X.biUnion F
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ J.card = 12 ∧ J ∩ X = {p} ∧
      (J ∩ U).card = 6 ∧ bareContacts G (J \ H) u = 5 ∧
      L \ F p ⊆ J ∩ U ∧
      (∀ y, y ∉ J → y ≠ u → bareContacts G J y ≤ 2) ∧
      (∀ l ∉ H, bareContacts G (L \ F p) l ≤ 2) := by
  intro U X F L
  have hStruct := rank_twelve_no_p_ten_mixed_high_structure_round4 ctx hH hAlpha hP h10
  have hpX : p ∈ X := mem_sdiff.mpr ⟨ hpH,fun h => hp8 (mem_filter.mp h).2⟩
  have huU : u ∈ U := mem_filter.mpr ⟨ huH,hu8⟩
  have huFp : u ∈ F p := mem_filter.mpr ⟨ huU,flipBare hup⟩
  obtain ⟨ J,hJ,hJ12,hJ7,hJX,hJ6,hRet,hCols,hRaw,hAll9,hNoEx⟩ :=
    rank_twelve_no_p_ten_mixed_terminal_saturated_round4 ctx hH hAlpha hP h10 huH hu8 hpH hp8 hup.1
  have hSelected : L \ F p ⊆ J ∩ U := by
    intro t ht
    have htL := (mem_sdiff.mp ht).1
    have htNotFp := (mem_sdiff.mp ht).2
    obtain ⟨ q,hqX,htFq⟩ := mem_biUnion.mp htL
    have htU := (mem_filter.mp htFq).1
    have hqt := (mem_filter.mp htFq).2
    have htq := flipBare hqt
    have hqH := (mem_sdiff.mp hqX).1
    have htp : t ≠ u := by intro he; subst t; exact htNotFp huFp
    have hqp : q ≠ p := by intro he; subst q; exact htNotFp htFq
    have hqJ : q ∉ J := by
      intro hqJ
      have hh : q ∈ J ∩ X := mem_inter.mpr ⟨ hqJ,hqX⟩
      rw [hJX] at hh
      exact hqp (mem_singleton.mp hh)
    have htJ : t ∈ J := by
      by_contra htJ
      have htH := (mem_filter.mp htU).1
      have hh := hCols t (mem_erase.mpr ⟨ htp,mem_sdiff.mpr ⟨ htH,htJ⟩⟩)
      change (if t ∈ U then 1 else 2) ≤ bareContacts G (J ∩ H) t at hh
      rw [if_pos htU] at hh
      have hpos : 0 < ((J ∩ H).filter (Bare G t)).card := by
        change 0 < bareContacts G (J ∩ H) t
        omega
      obtain ⟨ r,hrF⟩ := card_pos.mp hpos
      have hrS := (mem_filter.mp hrF).1
      have htr := (mem_filter.mp hrF).2
      have he := (hStruct.2.2 t htU q hqH htq.1).2 r (mem_inter.mp hrS).2 htr.1
      subst r
      exact hqJ (mem_inter.mp hrS).1
    exact mem_inter.mpr ⟨ htJ,htU⟩
  have hLowBound (l : Fin 67) (hlH : l ∉ H) : bareContacts G (L \ F p) l ≤ 2 := by
    by_cases hlJ : l ∈ J
    · have hEmpty : (L \ F p).filter (Bare G l) = ∅ := by
        ext t
        constructor
        · intro ht
          have hlt := (mem_filter.mp ht).2
          exact False.elim (hJ hlJ (mem_inter.mp (hSelected (mem_filter.mp ht).1)).1 hlt.1.ne hlt.1)
        · intro ht; simp at ht
      change ((L \ F p).filter (Bare G l)).card ≤ 2
      rw [hEmpty]
      simp
    · have hlu : l ≠ u := by intro he; subst l; exact hlH huH
      have hCap := hNoEx l hlJ hlu
      have hs : L \ F p ⊆ J := fun t ht => (mem_inter.mp (hSelected ht)).1
      have hc := card_le_card (filter_subset_filter (Bare G l) hs)
      change bareContacts G (L \ F p) l ≤ bareContacts G J l at hc
      omega
  exact ⟨ J,hJ,hJ12,hJX,hJ6,hRet,hSelected,hNoEx,hLowBound⟩
#print axioms rank_twelve_no_p_ten_mixed_terminal_other_leaves_round4
end Erdos151.Order67
