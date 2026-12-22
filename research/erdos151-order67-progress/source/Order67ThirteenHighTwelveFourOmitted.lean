import Order67ThirteenHighTwelveThreeCoreEdges
import Order67ThirteenHighTwelveThreeOmitted
import Order67ThirteenHighTwelveTally3Core0

/-! Exclude the last three-vertex omitted core and apply the exclusion to every original maximum. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph RankTwelveWord
open ElevenHighThirteen (spokes)
open scoped Classical

theorem three_core_actual_impossible (B : SimpleGraph (Fin 3)) (hB : B ∈ smallCoreList 3)
    (m : Fin 10 → Nat) (hm : Monotone m) (hb : ∀ j, m j < 2^3) :
    ¬ CutPossible (by decide : 3+10=13) B m := by
  intro hp
  have hn := three_core_possible_has_no_edges B hB m hm hb hp
  have hWord (i j : Fin 3) : (packedMask 0 i.val).testBit j.val = true ↔ B.Adj i j := by
    simp [packedMask,hn i j]
  have hc := actual_cut_candidate_rows (by decide : 3+10=13) B m hm hb hWord hp
  exact cut_impossible_of_packed_coverage (by decide : 3 ≤ 5) hWord hc
    (fun _ hh => tally_3_0_covered hh) hp

theorem cut_possible_omits_four {r w : Nat} {hw : r+w=13} {B : SimpleGraph (Fin r)}
    {m : Fin w → Nat} (hr : 2 ≤ r) (hB : B ∈ smallCoreList r)
    (hm : Monotone m) (hb : ∀ j, m j < 2^r) (hp : CutPossible hw B m) : 4 ≤ r := by
  have h3 := cut_possible_omits_three hr hm hb hp
  by_contra! hn
  have he : r = 3 := by omega
  subst r
  have hw' : w = 10 := by omega
  subst w
  exact three_core_actual_impossible B hB m hm hb hp

theorem rank_twelve_zero_mark_maximum_omits_four_highs {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hNo : ∀ S, Safe G S → S.card ≤ 13)
    (ha : G.indepNum = 12) {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hn : I.card = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun v => 6 ≤ bareDegree G v)
    (∀ v ∈ H, spokes G H v ≤ 7) → 4 ≤ (H \ I).card ∧ (I ∩ H).card ≤ 9 := by
  intro H hSp
  obtain ⟨r,w,hw,B,m,he,he',hr,_,hB,hm,hb,hp⟩ := small_cut_of_given_maximum hG hc hNo ha hI hn hSp
  have h4 := cut_possible_omits_four hr hB hm hb hp
  change r = (H \ I).card at he
  change w = (I ∩ H).card at he'
  omega

theorem four_to_five_cut_of_original {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hNo : ∀ S, Safe G S → S.card ≤ 13)
    (ha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun v => 6 ≤ bareDegree G v)
    (∀ v ∈ H, spokes G H v ≤ 7) →
    ∃ (r w : Nat) (hw : r+w=13) (B : SimpleGraph (Fin r)) (m : Fin w → Nat),
      4 ≤ r ∧ r ≤ 5 ∧ B ∈ smallCoreList r ∧ Monotone m ∧ (∀ j, m j < 2^r) ∧ CutPossible hw B m := by
  intro H hSp
  obtain ⟨r,w,hw,B,m,hr,ht,hB,hm,hb,hp⟩ := small_cut_of_original hG hc hNo ha hSp
  exact ⟨r,w,hw,B,m,cut_possible_omits_four hr hB hm hb hp,ht,hB,hm,hb,hp⟩

#print axioms three_core_actual_impossible
#print axioms cut_possible_omits_four
#print axioms rank_twelve_zero_mark_maximum_omits_four_highs
#print axioms four_to_five_cut_of_original
end Erdos151.Order67.RankTwelveSupport
