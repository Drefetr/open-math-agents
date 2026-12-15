import Order67G11TwentyPhysical
import Order67G11TwentyCases
import Order67G11RemovalBound
import Order67G11Nineteen

/-! The order-67 cutoff at twenty highs. Maximise the incidence sum
over critical subgraphs once, then use that actual graph in the two
removal bounds and in whichever of the five cases applies. -/
namespace Erdos151.Order67
open Finset SimpleGraph G11Core
open scoped Classical

namespace G11.Twenty
open Generalisation12.Luna

theorem one_requirement (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4)
    (cap : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 20) :
    ∃ J, Critical G J ∧ (Satisfied G J reqA ∨ Satisfied G J reqB ∨
      Satisfied G J reqC ∨ Satisfied G J reqD ∨ Satisfied G J reqE) := by
  have hd (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
  have present := exists_critical G h4 (marked_noncolourable G h4 cap hc)
  obtain ⟨J,c,_,all,sel⟩ := exists_removal h4 cap (by decide : 1 ≤ 20)
    (fun _ crit => crit.twenty) present
  obtain ⟨hg,gm,ed,he,te⟩ := removal_caps hd hc c
  have h := removal_bound (W := residualW G univ) hg gm ed he te all sel
  refine ⟨J,c,?_⟩
  simpa only [Satisfied,Requirement.evaluate,reqA,reqB,reqC,reqD,reqE,
    Nat.zero_mul,Nat.one_mul,Nat.add_zero,Nat.zero_add] using h

theorem exclude67 (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4)
    (cap : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 20) : False := by
  obtain ⟨J,c,bound⟩ := one_requirement G h4 cap hc
  let X : ∀ v, SharedRoot G v 13 := fun v => Classical.choice (shared_root_exists G v 13 h4 cap)
  have hx : (Band.heavySet G).card ≤ 20 :=
    (card_le_card (Band.heavy_subset G)).trans hc.le
  have close {r : Requirement} (ok : Covered r) (req : Satisfied G J r) : False := by
    obtain ⟨T,valid,neg⟩ := ok _ hx
    exact exclude G X h4 cap hc c valid req neg
  rcases bound with ha|hb|hc'|hd|he
  · exact close coversA ha
  · exact close coversB hb
  · exact close coversC hc'
  · exact close coversD hd
  · exact close coversE he

#print axioms one_requirement
#print axioms exclude67
end G11.Twenty

theorem safe_fourteen_of_at_most_twenty_high
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 20) :
    ∃ T, 14 ≤ T.card ∧ Safe G T := by
  rcases hc.eq_or_lt with h|h
  · by_contra miss
    have cap (T) (hT : Safe G T) : T.card ≤ 13 :=
      Nat.le_of_lt_succ (lt_of_not_ge fun b => miss ⟨T,b,hT⟩)
    exact G11.Twenty.exclude67 G h4 cap h
  · exact safe_fourteen_of_at_most_nineteen_high h4 (by omega)

theorem transversal_of_at_most_twenty_high
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 20) :
    G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) h4 (by decide)).mp
    (safe_fourteen_of_at_most_twenty_high h4 hc)

#check safe_fourteen_of_at_most_twenty_high
#check transversal_of_at_most_twenty_high
#print axioms safe_fourteen_of_at_most_twenty_high
#print axioms transversal_of_at_most_twenty_high
end Erdos151.Order67
