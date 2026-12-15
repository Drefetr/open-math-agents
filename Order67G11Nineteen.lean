import Order67G11NineteenCases
import Order67G11NineteenTables
import Order67G11NineteenColour
import Order67G11Eighteen
import Order67G11BandPhysical

/-! The order-67 cutoff through nineteen highs. The sign of the high
coefficient is unrestricted, so we use the previous theorem at smaller
high counts and evaluate the last case at exactly nineteen. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open scoped Classical
namespace G11.Nineteen
open Generalisation12.Luna G12 G11Core

theorem priced : Priced childTable 19 13 13 33 := by
  intro b t
  unfold childTable
  generalize hu : t + (if 6 ≤ b then 1 else 0) = u
  rcases u with _ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | u⟩⟩⟩⟩⟩⟩
  · exact ⟨rfl,19,by omega,table19_sound⟩
  · exact ⟨rfl,18,by omega,table18_sound⟩
  · exact ⟨rfl,17,by omega,table17_sound⟩
  · exact ⟨rfl,16,by omega,table16_sound⟩
  · exact ⟨rfl,15,by omega,table15_sound⟩
  · exact ⟨rfl,14,by omega,table14_sound⟩
  · exact ⟨rfl,14,by omega,table14_sound⟩
  · exact ⟨rfl,12,by omega,table12_sound⟩

theorem exclude67 (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4)
    (cap : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 19) : False := by
  obtain ⟨Q,crit⟩ := exists_critical G h4 (marked_noncolourable G h4 cap hc.le)
  let X : ∀ v, SharedRoot G v 13 := fun v => Classical.choice (shared_root_exists G v 13 h4 cap)
  have hx : (Band.heavySet G).card ≤ 19 :=
    (card_le_card (Band.heavy_subset G)).trans hc.le
  have hr : (active Q).card ≤ 67 := by simpa using card_le_univ (active Q)
  obtain ⟨T,ok,neg⟩ := choose_region hx crit.order hr
  exact Band.exclude G X h4 cap hc crit ok priced (small_child G X h4 cap hc.le) neg

#print axioms priced
#print axioms exclude67
end G11.Nineteen

theorem safe_fourteen_of_at_most_nineteen_high
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 19) :
    ∃ T, 14 ≤ T.card ∧ Safe G T := by
  rcases hc.eq_or_lt with h|h
  · by_contra miss
    have cap (T) (hT : Safe G T) : T.card ≤ 13 :=
      Nat.le_of_lt_succ (lt_of_not_ge fun b => miss ⟨T,b,hT⟩)
    exact G11.Nineteen.exclude67 G h4 cap h
  · exact safe_fourteen_of_at_most_eighteen_high h4 (by omega)

theorem transversal_of_at_most_nineteen_high
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 19) :
    G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) h4 (by decide)).mp
    (safe_fourteen_of_at_most_nineteen_high h4 hc)

#check safe_fourteen_of_at_most_nineteen_high
#check transversal_of_at_most_nineteen_high
#print axioms safe_fourteen_of_at_most_nineteen_high
#print axioms transversal_of_at_most_nineteen_high
end Erdos151.Order67
