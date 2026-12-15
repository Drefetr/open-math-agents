import Order67G11FrontierExact
import Order67G11FrontierRank
import Order67G11TwentyFive

/-! Two extensions of the general cutoff at twenty-five highs.
One bounds the number of vertices with eleven or more bare neighbours.
The other bounds degree plus bare degree at each vertex. This includes
graphs with ordinary independence number at most ten by the local argument. -/
namespace Erdos151.Order67
open SimpleGraph
open scoped Classical

theorem safe_fourteen_of_at_most_twenty_six_high_one_heavy
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 26)
    (he : (G11.Band.heavySet G).card ≤ 1) : ∃ T, 14 ≤ T.card ∧ Safe G T := by
  by_cases small : highCount G ≤ 25
  · exact safe_fourteen_of_at_most_twenty_five_high h4 small
  by_contra miss
  have cap (T) (hT : Safe G T) : T.card ≤ 13 :=
    Nat.le_of_lt_succ (lt_of_not_ge fun b => miss ⟨T,b,hT⟩)
  exact G11.Frontier.exclude26 G h4 cap (by omega) he

theorem transversal_of_at_most_twenty_six_high_one_heavy
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 26)
    (he : (G11.Band.heavySet G).card ≤ 1) : G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) h4 (by decide)).mp
    (safe_fourteen_of_at_most_twenty_six_high_one_heavy h4 hc he)

#check safe_fourteen_of_at_most_twenty_six_high_one_heavy
#check transversal_of_at_most_twenty_six_high_one_heavy
#print axioms safe_fourteen_of_at_most_twenty_six_high_one_heavy
#print axioms transversal_of_at_most_twenty_six_high_one_heavy

theorem safe_fourteen_of_at_most_twenty_nine_high_width
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 29)
    (hw : ∀ v, G.degree v + bareDegree G v ≤ 21) : ∃ T, 14 ≤ T.card ∧ Safe G T := by
  by_cases small : highCount G ≤ 25
  · exact safe_fourteen_of_at_most_twenty_five_high h4 small
  by_contra miss
  have cap (T) (hT : Safe G T) : T.card ≤ 13 :=
    Nat.le_of_lt_succ (lt_of_not_ge fun b => miss ⟨T,b,hT⟩)
  exact G11.Frontier.Rank.exclude29 G h4 cap (by omega) hc hw

theorem transversal_of_at_most_twenty_nine_high_width
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 29)
    (hw : ∀ v, G.degree v + bareDegree G v ≤ 21) : G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) h4 (by decide)).mp
    (safe_fourteen_of_at_most_twenty_nine_high_width h4 hc hw)

#check safe_fourteen_of_at_most_twenty_nine_high_width
#check transversal_of_at_most_twenty_nine_high_width
#print axioms safe_fourteen_of_at_most_twenty_nine_high_width
#print axioms transversal_of_at_most_twenty_nine_high_width

theorem safe_fourteen_of_at_most_twenty_nine_high_local
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 29)
    (hl : ∀ v (I : Finset (Fin 67)), I ⊆ G.neighborFinset v → G.IsIndepSet I → I.card ≤ 10) :
    ∃ T, 14 ≤ T.card ∧ Safe G T := by
  by_contra miss
  have cap (T) (hT : Safe G T) : T.card ≤ 13 :=
    Nat.le_of_lt_succ (lt_of_not_ge fun b => miss ⟨T,b,hT⟩)
  exact miss (safe_fourteen_of_at_most_twenty_nine_high_width h4 hc
    (G11.Frontier.local_width G h4 cap hl))

theorem transversal_of_at_most_twenty_nine_high_local
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 29)
    (hl : ∀ v (I : Finset (Fin 67)), I ⊆ G.neighborFinset v → G.IsIndepSet I → I.card ≤ 10) :
    G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) h4 (by decide)).mp
    (safe_fourteen_of_at_most_twenty_nine_high_local h4 hc hl)

#check safe_fourteen_of_at_most_twenty_nine_high_local
#check transversal_of_at_most_twenty_nine_high_local
#print axioms safe_fourteen_of_at_most_twenty_nine_high_local
#print axioms transversal_of_at_most_twenty_nine_high_local

theorem safe_fourteen_of_at_most_twenty_nine_high_indepNum_ten
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 29)
    (ha : G.indepNum ≤ 10) : ∃ T, 14 ≤ T.card ∧ Safe G T :=
  safe_fourteen_of_at_most_twenty_nine_high_local h4 hc
    (fun _ _ _ ind => ind.card_le_indepNum.trans ha)

theorem transversal_of_at_most_twenty_nine_high_indepNum_ten
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 29)
    (ha : G.indepNum ≤ 10) : G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) h4 (by decide)).mp
    (safe_fourteen_of_at_most_twenty_nine_high_indepNum_ten h4 hc ha)

#check safe_fourteen_of_at_most_twenty_nine_high_indepNum_ten
#check transversal_of_at_most_twenty_nine_high_indepNum_ten
#print axioms safe_fourteen_of_at_most_twenty_nine_high_indepNum_ten
#print axioms transversal_of_at_most_twenty_nine_high_indepNum_ten
end Erdos151.Order67
