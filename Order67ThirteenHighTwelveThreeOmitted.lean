import Order67ThirteenHighTwelveTwoCoreActualImpossible
import Order67ThirteenHighTwelveSmallCutOriginal

/-! Every original zero-mark maximum omits at least three highs. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

theorem cut_possible_omits_three {r w : ℕ} {hw : r+w=13} {B : SimpleGraph (Fin r)}
    {m : Fin w → ℕ} (hr : 2 ≤ r) (hSort : Monotone m) (hBound : ∀ j, m j < 2^r)
    (hp : CutPossible hw B m) : 3 ≤ r := by
  by_contra! h
  have he : r = 2 := by omega
  subst r
  have he : w = 11 := by omega
  subst w
  exact two_core_actual_impossible B m hSort hBound hp

theorem rank_twelve_zero_mark_maximum_omits_three_highs {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hNo : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 12) {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hn : I.card = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun v => 6 ≤ bareDegree G v)
    (∀ v ∈ H, spokes G H v ≤ 7) → 3 ≤ (H \ I).card ∧ (I ∩ H).card ≤ 10 := by
  intro H hSp
  obtain ⟨r,w,hw,B,m,hR,hW,hr,_,_,hm,hb,hp⟩ :=
    small_cut_of_given_maximum hG hc hNo hAlpha hI hn hSp
  have h3 := cut_possible_omits_three hr hm hb hp
  change r = (H \ I).card at hR
  change w = (I ∩ H).card at hW
  omega

theorem three_to_five_cut_of_original {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hNo : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun v => 6 ≤ bareDegree G v)
    (∀ v ∈ H, spokes G H v ≤ 7) →
    ∃ (r w : ℕ) (hw : r+w=13) (B : SimpleGraph (Fin r)) (m : Fin w → ℕ),
      3 ≤ r ∧ r ≤ 5 ∧ B ∈ smallCoreList r ∧ Monotone m ∧ (∀ j, m j < 2^r) ∧ CutPossible hw B m := by
  intro H hSp
  obtain ⟨r,w,hw,B,m,hr,hR,hB,hm,hb,hp⟩ := small_cut_of_original hG hc hNo hAlpha hSp
  exact ⟨r,w,hw,B,m,cut_possible_omits_three hr hm hb hp,hR,hB,hm,hb,hp⟩

#print axioms cut_possible_omits_three
#print axioms rank_twelve_zero_mark_maximum_omits_three_highs
#print axioms three_to_five_cut_of_original
end Erdos151.Order67.RankTwelveSupport
