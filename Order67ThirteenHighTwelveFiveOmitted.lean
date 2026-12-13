import Order67ThirteenHighTwelveFourOmitted
import Order67ThirteenHighTwelveFourCoreImpossible

/-! Every genuine maximum in the zero-mark case must omit exactly five of the thirteen highs. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

theorem cut_possible_omits_five {r w : Nat} {hw : r+w=13} {B : SimpleGraph (Fin r)}
    {m : Fin w → Nat} (hr : 2 ≤ r) (ht : r ≤ 5) (hB : B ∈ smallCoreList r)
    (hm : Monotone m) (hb : ∀ j, m j < 2^r) (hp : CutPossible hw B m) : r = 5 := by
  have h4 := cut_possible_omits_four hr hB hm hb hp
  by_contra hn
  have he : r = 4 := by omega
  subst r
  have he : w = 9 := by omega
  subst w
  exact four_core_actual_impossible B hB m hm hb hp

theorem rank_twelve_zero_mark_maximum_omits_five_highs {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hNo : ∀ S, Safe G S → S.card ≤ 13)
    (ha : G.indepNum = 12) {I : Finset (Fin 67)} (hi : G.IsIndepSet I) (hn : I.card = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun v => 6 ≤ bareDegree G v)
    (∀ v ∈ H, spokes G H v ≤ 7) → (H \ I).card = 5 ∧ (I ∩ H).card = 8 := by
  intro H hSp
  obtain ⟨r,w,hw,B,m,he,he',hr,ht,hB,hm,hb,hp⟩ := small_cut_of_given_maximum hG hc hNo ha hi hn hSp
  have h5 := cut_possible_omits_five hr ht hB hm hb hp
  change r = (H \ I).card at he
  change w = (I ∩ H).card at he'
  omega

#print axioms cut_possible_omits_five
#print axioms rank_twelve_zero_mark_maximum_omits_five_highs
end Erdos151.Order67.RankTwelveSupport
