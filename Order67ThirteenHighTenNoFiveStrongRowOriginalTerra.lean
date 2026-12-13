import Order67ThirteenHighTenNoFiveStrongRowTerra

/-! Original-graph caller for the no-(10,5) ordinary-low score. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ElevenHighThirteen (lows)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical

theorem original_no_five_ten_strong_high_row {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13)
    (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
    (∀ v∈H, bareDegree G v=10 → bareContacts G H v≠5) →
    ∀ y∈H, 1≤bareContacts G H y →
    ordinaryContacts G (lows H) y+2*bareDegree G y≤24 ∧
    (bareDegree G y≤8 → ordinaryContacts G (lows H) y+2*bareDegree G y=24 → 2≤bareContacts G H y) ∧
    (bareDegree G y=9 → ordinaryContacts G (lows H) y+2*bareDegree G y=24 → 3≤bareContacts G H y) ∧
    (bareDegree G y=10 → 6≤bareContacts G H y) ∧
    (bareDegree G y=6 → ordinaryContacts G (lows H) y≤11) ∧
    (bareDegree G y=6 → bareContacts G H y=1 → ordinaryContacts G (lows H) y≤10) := by
  intro H hNo y hy hd
  have hH : H.card=13 := hc
  have hLow (z : Fin 67) (hz : z∉H) : bareDegree G z≤5 := by
    by_contra! hh
    exact hz (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun v _ => bare_low_spokes_le_eight hG hn hLow v⟩
  have hHigh (z : Fin 67) (hz : z∈H) : 6≤bareDegree G z := (mem_filter.mp hz).2
  have cut := original_six_spokes_above_eight hG hc hn (Or.inl ha)
  exact no_five_ten_strong_high_row ctx hH ha cut hHigh hNo hy hd

#print axioms original_no_five_ten_strong_high_row
end Erdos151.Order67.RankTenJoint
