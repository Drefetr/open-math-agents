import Order67Generalisation13DegreeThirteenExclusion

/-! Transport the dominated-root estimate at degrees eight through twelve back to every original root. -/
namespace Erdos151.Order67.G13
open Finset SimpleGraph
open scoped Classical

def DominatedSmallLower : Prop :=
  ∀ (F : Graph) (v : Fin 67), F.CliqueFree 4 → (∀ T, Safe F T → T.card≤13) →
    Dominates F v → 8≤F.degree v → F.degree v≤12 → 12*F.degree v≤contacts F v+63

theorem seven_low_spokes_of_small_lower (lower : DominatedSmallLower) {G : Graph}
    (hG : G.CliqueFree 4) (hc : ∀ T, Safe G T → T.card ≤ 13) (v : Fin 67) :
    (univ.filter fun y => Bare G v y ∧ bareDegree G y≤5).card≤7 := by
  classical
  by_contra! many
  obtain ⟨P,hSub,hSize⟩ := exists_subset_card_eq (show 8≤_ from many)
  have hLow (y : Fin 67) (hy : y∈P) : Bare G v y ∧ bareDegree G y≤5 := (mem_filter.mp (hSub hy)).2
  obtain ⟨F,hF,hcap,hSpokes,hd⟩ := exists_dominating_root_preserving_low hG hc hLow
  have hp : P⊆F.neighborFinset v := fun z hz => (F.mem_neighborFinset _ _).mpr (hSpokes z hz).1.1
  have lo := card_le_card hp
  rw [hSize,F.card_neighborFinset_eq_degree] at lo
  have hi : F.degree v≤13 := by
    simpa using hcap (F.neighborFinset v) (Erdos151.Pack_Clique151Pivot_good_neighborhood F hF v)
  have hn : F.degree v≠13 := fun he => degree_thirteen_eight_low_impossible hF hcap he hSize hSpokes
  have h12 : F.degree v≤12 := by omega
  have hl := lower F v hF hcap hd lo h12
  have hu := contacts_upper_of_eight_low hF hcap hSize hSpokes
  omega

theorem original_rank_twelve_impossible_of_small_lower (lower : DominatedSmallLower) {G : Graph}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13) (ha : G.indepNum=12) : False := by
  obtain ⟨v,P,F,_,_,hF,hs,_,hd,h8,h12,hu⟩ := rank_twelve_dominated_degree_at_most_twelve hG hc hn ha
  have hl := lower F v hF hs hd h8 h12
  omega

#print axioms seven_low_spokes_of_small_lower
#print axioms original_rank_twelve_impossible_of_small_lower
end Erdos151.Order67.G13