import Order67ThirteenHighTwelveOneMarkNineSevenTerminal
import Order67ThirteenHighTwelveFewRegularExcluded

/-! A one-mark graph with grade ceiling nine would have twelve unmarked highs of type (9,7). -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open RankTwelveCrossing (flipBare)
open scoped Classical

theorem rank_twelve_original_one_mark_needs_grade_ten {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    let M := H.filter fun z => spokes G H z = 8
    M.card=1 → ∃ z ∈ H, 10 ≤ bareDegree G z := by
  intro H M hm
  by_contra! hSmall
  let U := H \ M
  have hH : H.card=13 := hc
  have hUc : U.card=12 := by
    change (H \ M).card=12
    rw [card_sdiff_of_subset (filter_subset _ _),hH,hm]
  have hLow (z : Fin 67) (hz : z ∉ H) : bareDegree G z ≤ 5 := by
    by_contra! hh
    exact hz (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun v _ => bare_low_spokes_le_eight hG hn hLow v⟩
  have hCap (z : Fin 67) (hz : z ∈ H) : bareDegree G z ≤ 9 := by have hh := hSmall z hz; omega
  have h := original_graph_after_isolation hG hc hn ha (show 1≤M.card by omega)
  obtain ⟨x,hx⟩ := card_pos.mp (rank_twelve_original_few_marks_nine_seven hG hc hn ha hCap
    (show M.card ≤ 2 by omega)).1
  obtain ⟨hxH,hx9,hx7⟩ := mem_filter.mp hx
  obtain ⟨e,_,hw,hSU,hS,hKeep,hColumn⟩ := one_mark_nine_seven_terminal ctx hH ha h hm hCap hxH hx9 hx7
  let S := e.J ∩ H
  let O := U \ S
  have hs : S.card=6 := hw
  have ho : O.card=6 := by change (U \ S).card=6; rw [card_sdiff_of_subset hSU,hUc,hs]
  have hDeg (z : Fin 67) (hz : z ∈ S) : bareContacts G U z = 2 := by
    obtain ⟨hz9,hz7⟩ := hS z hz
    have hEq : U.filter (Bare G z) = H.filter (Bare G z) := by
      ext j
      constructor
      · intro hh
        exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hh).1).1,(mem_filter.mp hh).2⟩
      · intro hh
        obtain ⟨hjH,hb⟩ := mem_filter.mp hh
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hjH,fun hjM => (h.1 j hjH (mem_filter.mp hjM).2).1
          z (mem_inter.mp hz).2 hb.1.symm⟩,hb⟩
    have hd := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) z
    change (U.filter (Bare G z)).card=2
    rw [hEq]
    change bareContacts G H z=2
    omega
  have hCross (z : Fin 67) (hz : z ∈ S) : bareContacts G O z=2 := by
    have h0 : bareContacts G S z=0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr (fun j hj =>
      e.independent (mem_inter.mp hz).1 (mem_inter.mp (mem_filter.mp hj).1).1 (mem_filter.mp hj).2.1.ne
        (mem_filter.mp hj).2.1))
    have he := bareContacts_partition (G := G) (I := U) (H := S) z
    have hUS : U ∩ S = S := inter_eq_right.mpr hSU
    rw [hUS,h0,add_zero,hDeg z hz] at he
    exact he
  have hCeil (z : Fin 67) (hz : z ∈ O) : bareContacts G S z ≤ 2 := by
    have hzH := (mem_sdiff.mp (mem_sdiff.mp hz).1).1
    exact hColumn z (mem_sdiff.mpr ⟨hzH,fun hj => (mem_sdiff.mp hz).2 (mem_inter.mpr ⟨hj,hzH⟩)⟩)
  have hSum : (∑ z ∈ O,bareContacts G S z) = ∑ _z ∈ O,(2 : ℕ) := by
    rw [sum_bareContacts_comm,sum_congr rfl hCross]
    simp [hs,ho]
  have hFull := (sum_eq_sum_iff_of_le hCeil).mp hSum
  obtain ⟨z,hzU,hbad⟩ := rank_twelve_original_few_marks_not_two_regular hG hc hn ha
    (show 1≤M.card by omega) (show M.card≤2 by omega)
  have hzType : bareDegree G z=9 ∧ spokes G H z=7 := by
    by_cases hzS : z ∈ S
    · exact hS z hzS
    have he := hFull z (mem_sdiff.mpr ⟨hzU,hzS⟩)
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < bareContacts G S z by omega)
    obtain ⟨hjS,hb⟩ := mem_filter.mp hj
    obtain ⟨_,_,_,_,htypes,hkeep,_⟩ := one_mark_nine_seven_terminal ctx hH ha h hm hCap
      (mem_inter.mp hjS).2 (hS j hjS).1 (hS j hjS).2
    exact htypes z (hkeep z (mem_sdiff.mp hzU).1 (flipBare hb))
  obtain ⟨hz9,hz7⟩ := hzType
  have he := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) z
  change bareContacts G H z ≠ 2 at hbad
  exact hbad (by omega)

#print axioms rank_twelve_original_one_mark_needs_grade_ten
end Erdos151.Order67.AfterIsolation
