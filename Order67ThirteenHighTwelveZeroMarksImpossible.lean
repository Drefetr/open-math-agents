import Order67ThirteenHighTwelveFiveOmitted
import Order67ThirteenHighTwelveFiveCoreImpossible

/-! Exhaust the two remaining omitted-core orders in the zero-mark case. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

theorem rank_twelve_zero_marks_impossible {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hNo : ∀ S, Safe G S → S.card ≤ 13)
    (ha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun v => 6 ≤ bareDegree G v)
    (∀ v ∈ H, spokes G H v ≤ 7) → False := by
  intro H hSp
  obtain ⟨r,w,hw,B,m,hr,ht,hB,hm,hb,hp⟩ := small_cut_of_original hG hc hNo ha hSp
  have he := cut_possible_omits_five hr ht hB hm hb hp
  subst r
  have he : w = 8 := by omega
  subst w
  exact five_core_actual_impossible B hB m hm hb hp

theorem rank_twelve_exists_eight_spoke_high {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hNo : ∀ S, Safe G S → S.card ≤ 13)
    (ha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun v => 6 ≤ bareDegree G v)
    ∃ v ∈ H, spokes G H v = 8 := by
  intro H
  by_contra! hn
  apply rank_twelve_zero_marks_impossible hG hc hNo ha
  intro v hv
  have hLow (z : Fin 67) (hz : z ∉ H) : bareDegree G z ≤ 5 := by
    by_contra! hh
    exact hz (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have he := bare_low_spokes_le_eight hG hNo hLow v
  have hne := hn v hv
  change spokes G H v ≤ 7
  omega

#print axioms rank_twelve_zero_marks_impossible
#print axioms rank_twelve_exists_eight_spoke_high
end Erdos151.Order67.RankTwelveSupport
