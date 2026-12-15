import Order67G11TwentyFiveReduction
import Order67G11TwentyFiveColour
import Order67G11Spare

/-! The graph reduction for the twenty-five-high theorem, separated
from the twelve finite population checks. -/
namespace Erdos151.Order67.G11.TwentyFive
open Finset SimpleGraph G11Core Generalisation12.Luna
open scoped Classical

theorem preserve_spare {k : Nat} (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4)
    (cap : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13) (hc : Erdos151.Order67.highCount G = k) :
    ∃ J : SimpleGraph (Fin 67), J.CliqueFree 4 ∧ (∀ S, Erdos151.Order67.Safe J S → S.card ≤ 13) ∧
      Erdos151.Order67.highCount J = k ∧ Spare J := by
  obtain ⟨J,sub,four,bare,high,spare⟩ := spare_completion G h4
  refine ⟨J,four,?_,?_,spare⟩
  · intro S safe
    apply cap S
    refine ⟨?_,fun a ha b hb e => safe.2 a ha b hb (bare a b e)⟩
    rintro a ha b hb c hc' ⟨ab,ac,bc⟩
    exact safe.1 a ha b hb c hc' ⟨sub ab,sub ac,sub bc⟩
  · have eq : (univ.filter fun a => 6 ≤ bareDegree J a) =
        (univ.filter fun a => 6 ≤ bareDegree G a) := by
      ext a
      simp only [mem_filter,high]
    exact (congrArg Finset.card eq).trans hc

theorem exclude_of_coverage
    (coverage : ∀ r ∈ alternatives, ∀ x : Nat, x ≤ 25 → ∃ T, Valid T r ∧ population T r x < 0)
    (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4)
    (cap : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 25) : False := by
  obtain ⟨G,h4,cap,hc,spare⟩ := preserve_spare G h4 cap hc
  have noncolour := marked_noncolourable G h4 cap spare hc
  obtain ⟨Q,c⟩ := exists_critical G h4 noncolour
  obtain ⟨v,hv,_⟩ := c.large
  have ne : (live G univ).Nonempty := ⟨v,c.live (subset_univ _) hv⟩
  let X : ∀ v, SharedRoot G v 13 := fun v => Classical.choice (shared_root_exists G v 13 h4 cap)
  obtain ⟨r,hr,req⟩ := one_requirement G X h4 cap hc ne
  have hx : (Band.heavySet G).card ≤ 25 :=
    (card_le_card (Band.heavy_subset G)).trans hc.le
  obtain ⟨T,valid,neg⟩ := coverage r hr _ hx
  exact exclude (K:=standard) G X h4 cap hc (contact_lower G h4 cap spare hc) ne valid
    (ordinary_width G h4 cap) req neg

#print axioms preserve_spare
#print axioms exclude_of_coverage
end Erdos151.Order67.G11.TwentyFive
