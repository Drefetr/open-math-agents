import Order67G11TwentyFive
import Order67G11Seven
import Order67G11ElevenExact

/-! Extend the 26-high exclusion through eleven heavy vertices.
Heavy counts at most seven use the Seven certificate family, counts
eight through eleven use the Eleven certificates. -/
namespace Erdos151.Order67
open SimpleGraph
open scoped Classical

theorem safe_fourteen_of_at_most_twenty_six_high_eleven_heavy
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 26)
    (he : (G11.Band.heavySet G).card ≤ 11) : ∃ T, 14 ≤ T.card ∧ Safe G T := by
  by_cases small : highCount G ≤ 25
  · exact safe_fourteen_of_at_most_twenty_five_high h4 small
  have hc26 : highCount G = 26 := by omega
  by_cases few : (G11.Band.heavySet G).card ≤ 7
  · exact safe_fourteen_of_at_most_twenty_six_high_seven_heavy h4 hc few
  have hlo : 8 ≤ (G11.Band.heavySet G).card := by omega
  by_contra miss
  have cap (T) (hT : Safe G T) : T.card ≤ 13 :=
    Nat.le_of_lt_succ (lt_of_not_ge fun b => miss ⟨T,b,hT⟩)
  let X : ∀ v, Generalisation12.Luna.SharedRoot G v 13 := fun v =>
    Classical.choice (Generalisation12.Luna.shared_root_exists G v 13 h4 cap)
  have hP : G11.Eleven.Checks (G11.Band.heavySet G).card :=
    G11.Eleven.all_checks _ hlo he
  exact G11.Eleven.of_checks G X h4 cap hc26
    (G11.Double.conditions G X h4 cap 26) hP rfl he
    (G11.Frontier.Transfer.Third.included X (fun v => G11Core.stars_of_three (X v)))
    (G11.Frontier.Transfer.colour_split h4 cap X hc26 (by omega))

theorem transversal_of_at_most_twenty_six_high_eleven_heavy
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 26)
    (he : (G11.Band.heavySet G).card ≤ 11) : G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) h4 (by decide)).mp
    (safe_fourteen_of_at_most_twenty_six_high_eleven_heavy h4 hc he)

#print axioms safe_fourteen_of_at_most_twenty_six_high_eleven_heavy
#print axioms transversal_of_at_most_twenty_six_high_eleven_heavy
end Erdos151.Order67
