import Order67G11NineAtMost
import Order67G11TenExact

/-! Extend the 26-high exclusion to heavy populations at most ten.
Heavy counts at most nine use the Nine certificate family; the exact
ten case uses the Ten certificate family. -/
namespace Erdos151.Order67
open SimpleGraph
open scoped Classical

theorem safe_fourteen_of_at_most_twenty_six_high_ten_heavy
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 26)
    (he : (G11.Band.heavySet G).card ≤ 10) : ∃ T, 14 ≤ T.card ∧ Safe G T := by
  by_cases small : highCount G ≤ 25
  · exact safe_fourteen_of_at_most_twenty_five_high h4 small
  have hc26 : highCount G = 26 := by omega
  by_contra miss
  have cap (T) (hT : Safe G T) : T.card ≤ 13 :=
    Nat.le_of_lt_succ (lt_of_not_ge fun b => miss ⟨T,b,hT⟩)
  by_cases h9 : (G11.Band.heavySet G).card ≤ 9
  · exact G11.Nine.exclude26_le_nine G h4 cap hc26
      (x := (G11.Band.heavySet G).card) rfl h9
  have h10e : (G11.Band.heavySet G).card = 10 := by omega
  exact G11.Ten.exclude26 G h4 cap hc26 h10e

theorem transversal_of_at_most_twenty_six_high_ten_heavy
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 26)
    (he : (G11.Band.heavySet G).card ≤ 10) : G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) h4 (by decide)).mp
    (safe_fourteen_of_at_most_twenty_six_high_ten_heavy h4 hc he)

#print axioms safe_fourteen_of_at_most_twenty_six_high_ten_heavy
#print axioms transversal_of_at_most_twenty_six_high_ten_heavy
end Erdos151.Order67
