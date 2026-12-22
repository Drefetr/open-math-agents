import Order67ThirteenHighTenFiveSharedAnchorTerra

/-! At most ten outside lows can have two bare high-anchor contacts. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ManyHigh (bareRow)
open ElevenHighThirteen (lows)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical

theorem five_high_two_bare_lows_at_most_ten {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {x : Fin 67} (ctx : ManyHigh.Context G H) (ha : G.indepNum=10)
    (hx10 : bareDegree G x=10) (hx5 : bareContacts G H x=5)
    (hCap : ∀ u∈lows H \ bareRow G x, ordinaryContacts G (bareRow G x) u≤2) :
    let J := bareRow G x
    let P := J∩H
    let C := (lows H \ J).filter fun u => 2≤bareContacts G P u
    C.card≤10 := by
  intro J P C
  let f := fun u => P.filter (Bare G u)
  have hPc : P.card=5 := (ManyHigh.bare_row_cut (G:=G) (H:=H) x).2.trans hx5
  have hMap (u : Fin 67) (hu : u∈C) : f u∈P.powersetCard 2 := by
    apply mem_powersetCard.mpr
    constructor
    · exact filter_subset _ _
    · have hu0 := (mem_filter.mp hu).1
      have hTwo := (mem_filter.mp hu).2
      have sub : P.filter (Bare G u)⊆J.filter (G.Adj u) := by
        intro y hy
        obtain ⟨hy,hb⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨(mem_inter.mp hy).1,hb.1⟩
      have cap := (card_le_card sub).trans (hCap u hu0)
      change 2≤(P.filter (Bare G u)).card at hTwo
      change (P.filter (Bare G u)).card=2
      omega
  have hInj : Set.InjOn f C := by
    intro u hu v hv heq
    by_contra hne
    have hFu : (f u).card=2 := (mem_powersetCard.mp (hMap u hu)).2
    obtain ⟨a,b,hab,hset⟩ := card_eq_two.mp hFu
    have haF : a∈f u := by rw [hset]; simp
    have hbF : b∈f u := by rw [hset]; simp
    have haV : a∈f v := heq ▸ haF
    have hbV : b∈f v := heq ▸ hbF
    obtain ⟨haP,huA⟩ := mem_filter.mp haF
    obtain ⟨hbP,huB⟩ := mem_filter.mp hbF
    have hvA := (mem_filter.mp haV).2
    have hvB := (mem_filter.mp hbV).2
    have hu0 := (mem_filter.mp hu).1
    have hv0 := (mem_filter.mp hv).1
    exact five_high_shared_anchor_pair_impossible ctx ha hx10 hx5 haP hbP hab
      (mem_sdiff.mp hu0).1 (mem_sdiff.mp hv0).1 (mem_sdiff.mp hu0).2 (mem_sdiff.mp hv0).2 hne
      (RankTwelveCrossing.flipBare huA) (RankTwelveCrossing.flipBare hvA) huB.1 hvB.1 (hCap u hu0) (hCap v hv0)
  have bound := card_le_card_of_injOn f hMap hInj
  have hc : (P.powersetCard 2).card=10 := by rw [card_powersetCard,hPc]; decide
  omega

#print axioms five_high_two_bare_lows_at_most_ten
end Erdos151.Order67.RankTenJoint
