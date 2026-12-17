import Order67G11SevenAlternatives
import Order67G11SevenSmall

/-! The critical core supplies the live set used in all five
noncolourable comparisons. The same retained links enter every one. -/
namespace Erdos151.Order67.G11.Seven
open Finset SimpleGraph G12 G11Core Generalisation12.Luna
open Extended (raw_funds)
open scoped Classical

theorem of_checks (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (h4 : G.CliqueFree 4) (cap : ∀ S, Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 26) {x : Nat}
    {m : Fin 67 → Nat} (C : Double.Conditions G X 26 m) (P : Checks x)
    (he : (Band.heavySet G).card = x) (le : x ≤ 7) : False := by
  have base := raw_funds G X h4 cap C
    (clipped G h4 cap (a:=0) (c:=0) (by simp) (by simp))
  have no := P.colour.use h4 cap hc he base (Frontier.Transfer.colour_book h4 cap X hc (by omega))
  have rest := alternatives G X h4 cap hc C P base
  refine exclude h4 cap hc he no reqSmall7 levy (small G X h4 cap hc (by omega)) rest.small ?_
  intro r hr
  simp only [Extended.large,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl
  · exact rest.medium
  · exact rest.next
  · exact rest.last
  · exact P.energy.use base (Nat.zero_le _)

#print axioms of_checks
end Erdos151.Order67.G11.Seven
