import Order67G11TwentyOnePhysical
import Order67G11TwentyOneCases
import Order67G11PoolBound
import Order67G11RemovalCaps
import Order67G11Twenty

/-! The twenty-one-high cutoff. Choose the retained sets once, use the
union of all critical supports, and apply the deletion inequalities for
those same vertices and the same original labels. -/
namespace Erdos151.Order67
open Finset SimpleGraph G11Core
open scoped Classical

namespace G11.TwentyOne
open Generalisation12.Luna

private theorem excess_cap (G : SimpleGraph (Fin 67)) (hd : ∀ x, G.degree x ≤ 13) :
    poolExcess G ≤ 5*(densePool G univ).card := by
  rw [dense_sum,mul_sum]
  apply sum_le_sum
  intro y _
  have := hd y
  split <;> omega

private theorem budget_cap (G : SimpleGraph (Fin 67)) (hd : ∀ x, G.degree x ≤ 13)
    (hc : Erdos151.Order67.highCount G = 21) : (live G univ).card ≤ 46 := by
  have := live_card_add_le G univ
  have := energy_high G hd
  omega

private theorem alternatives {W t u E δ : Nat}
    (mass : 8*u+E ≤ 9*E) (ed : E ≤ δ) (he : 2 ≤ E) (dt : δ ≤ 5*t)
    (ut : u ≤ t) (eu : E ≤ 5*u) (pop : t ≤ 46)
    (all : PoolLower (TriangleSeven.sevenRow 13) 67 20 0 t u E δ W)
    (sel : 8*u < 140 → PoolLower (TriangleSeven.sevenRow 13) 67 20 2 t u E δ W) :
    reqA.target ≤ reqA.evaluate W (t+E) E u δ ∨
    reqB.target ≤ reqB.evaluate W (t+E) E u δ ∨
    reqC.target ≤ reqC.evaluate W (t+E) E u δ ∨
    reqD.target ≤ reqD.evaluate W (t+E) E u δ ∨
    reqE.target ≤ reqE.evaluate W (t+E) E u δ := by
  have h := pool_bound he (by omega) ut eu ed dt pop all sel
  simpa only [Requirement.evaluate,reqA,reqB,reqC,reqD,reqE,
    Nat.zero_mul,Nat.one_mul,Nat.add_zero,Nat.zero_add] using h

theorem one_requirement (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (h4 : G.CliqueFree 4) (cap : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 21) :
    (live G univ).Nonempty ∧
      (Satisfied G X reqA ∨ Satisfied G X reqB ∨ Satisfied G X reqC ∨
        Satisfied G X reqD ∨ Satisfied G X reqE) := by
  have hd (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
  obtain ⟨Q,c⟩ := exists_critical G h4 (marked_noncolourable G h4 cap hc)
  obtain ⟨v,hv,_⟩ := c.large
  have ne : (live G univ).Nonempty := ⟨v,c.live (subset_univ _) hv⟩
  have size (J) (crit : Critical G J) : 20 ≤ (active J).card := crit.twenty
  have all := pool_lower (TriangleSeven.seven_covered (by decide : 13 ≤ 13)) h4 cap (by decide : 0 < 20) size
    (r := 0) (.inl rfl) (.inl rfl) ne X
  have sel := fun small : 8*(densePool G univ).card < 140 =>
    pool_lower (TriangleSeven.seven_covered (by decide : 13 ≤ 13)) h4 cap (by decide : 0 < 20) size
      (r := 2) (.inr rfl) (.inr small) ne X
  obtain ⟨_,mass,ed,he,dt⟩ := pool_caps G hd ne
  rw [pool_mass_eq] at mass
  have ut := card_le_card (show densePool G univ ⊆ live G univ from sdiff_subset)
  have h := alternatives mass ed he dt ut (excess_cap G hd) (budget_cap G hd hc) all sel
  rw [pool_add] at h
  exact ⟨ne,h⟩

theorem exclude67 (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4)
    (cap : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 21) : False := by
  let X : ∀ v, SharedRoot G v 13 := fun v => Classical.choice (shared_root_exists G v 13 h4 cap)
  obtain ⟨ne,bound⟩ := one_requirement G X h4 cap hc
  have hx : (Band.heavySet G).card ≤ 21 :=
    (card_le_card (Band.heavy_subset G)).trans hc.le
  have close {r : Requirement} (ok : Covered r) (req : Satisfied G X r) : False := by
    obtain ⟨T,valid,neg⟩ := ok _ hx
    exact exclude G X h4 cap hc ne valid req neg
  rcases bound with ha|hb|hc'|hd|he
  · exact close coversA ha
  · exact close coversB hb
  · exact close coversC hc'
  · exact close coversD hd
  · exact close coversE he

#print axioms one_requirement
#print axioms exclude67
end G11.TwentyOne

theorem safe_fourteen_of_at_most_twenty_one_high
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 21) :
    ∃ T, 14 ≤ T.card ∧ Safe G T := by
  rcases hc.eq_or_lt with h|h
  · by_contra miss
    have cap (T) (hT : Safe G T) : T.card ≤ 13 :=
      Nat.le_of_lt_succ (lt_of_not_ge fun b => miss ⟨T,b,hT⟩)
    exact G11.TwentyOne.exclude67 G h4 cap h
  · exact safe_fourteen_of_at_most_twenty_high h4 (by omega)

theorem transversal_of_at_most_twenty_one_high
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 21) :
    G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) h4 (by decide)).mp
    (safe_fourteen_of_at_most_twenty_one_high h4 hc)

#check safe_fourteen_of_at_most_twenty_one_high
#check transversal_of_at_most_twenty_one_high
#print axioms safe_fourteen_of_at_most_twenty_one_high
#print axioms transversal_of_at_most_twenty_one_high
end Erdos151.Order67
