import Order67Generalisation13DominatingRootAllDegreesLuna
import Order67Generalisation13PoolLowerAssembly
import Order67Generalisation13SevenSpokeAdapter

/-! The physical contact count closes rank twelve without a grade profile assumption. -/
namespace Erdos151.Order67.G13
open Finset SimpleGraph
open scoped Classical

theorem dominated_small_lower : DominatedSmallLower := by
  intro G v hG cap dom hd _
  obtain ⟨A,hA,ind,cover,priv⟩ := exists_max_addable_pool_private_bound G v hG cap dom
  exact contacts_lower_of_private_pool G v hG cap hd A hA ind cover priv

theorem seven_low_spokes {G : Graph} (hG : G.CliqueFree 4)
    (hc : ∀ T, Safe G T → T.card ≤ 13) (v : Fin 67) :
    (univ.filter fun y => Bare G v y ∧ bareDegree G y≤5).card≤7 :=
  seven_low_spokes_of_small_lower dominated_small_lower hG hc v

theorem rank_twelve_original_impossible {G : Graph} (hG : G.CliqueFree 4)
    (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13) (ha : G.indepNum=12) : False :=
  original_rank_twelve_impossible_of_small_lower dominated_small_lower hG hc hn ha

#print axioms dominated_small_lower
#print axioms seven_low_spokes
#print axioms rank_twelve_original_impossible
end Erdos151.Order67.G13
