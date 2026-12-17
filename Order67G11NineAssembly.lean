import Order67G11NineChecks
import Order67G11NineSmall
import Order67G11ForkMiddle
import Order67G11NineBand

/-! The hit test and the two estimates in the middle band use the
same live set as the active-root gain. -/
namespace Erdos151.Order67.G11.Nine
open Finset SimpleGraph G12 G11Core Generalisation12.Luna RootedColoring
open Frontier.Transfer (psi)
open scoped Classical

theorem zero (G : SimpleGraph (Fin 67)) (r : TwentyFive.Requirement) :
    Eight.assessment G r (tax false) = r := by
  simp [Eight.assessment,Eight.assess,tax]

theorem of_checks (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (h4 : G.CliqueFree 4) (limit : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 26) {x : Nat}
    {m : Fin 67 → Nat} (C : Double.Conditions G X 26 m) (P : Checks x)
    (he : (Band.heavySet G).card = x) (le : x ≤ 9)
    (h3 : Frontier.Transfer.Third.IncludesThree G)
    (book : (∃ c, GoodEdgeColoring (markedGraph (labelOriginal G)) c) →
      3*(12895 + ∑ v, psi (G.degree v) (bareDegree G v)) ≤ 10*Flow.afterLeaves X) : False := by
  have coverage := P.cover (Extended.zTotal G)
  have no := coverage.colour.stop G X h4 limit hc he C book
  obtain ⟨Q,c⟩ := exists_critical G h4 no
  obtain ⟨v,hv,_⟩ := c.large
  have ne : (live G univ).Nonempty := ⟨v,c.live (subset_univ _) hv⟩
  have stop {r : TwentyFive.Requirement} (ok : Covered x (Extended.zTotal G) false r)
      (paid : TwentyFive.Satisfied G X (Seven.unrestricted r)) : False :=
    ok.stop G X h4 limit hc he C ne (by rw [zero]; exact paid)
  by_cases tiny : poolExcess G ≤ 15
  · rcases small G X h4 limit hc (by omega) h3 ne tiny with hit|miss
    · exact coverage.hit.stop G X h4 limit hc he C ne hit
    exact coverage.miss.stop G X h4 limit hc he C ne miss
  obtain ⟨s,hs,req,band⟩ := NineBands.large_requirement_bands G X h4 limit (by omega) ne (by omega)
  have paid : TwentyFive.Satisfied G X (Seven.unrestricted s) := by
    refine ⟨req,?_,?_,?_⟩ <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hs <;>
      rcases hs with rfl|rfl|rfl|rfl <;> simp [Seven.unrestricted,TwentyFive.reqM0,
        TwentyFive.reqN0,TwentyFive.reqL0,TwentyFive.reqE0]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl
  · rcases coverage.medium with std|extra
    · exact stop std paid
    have row := Frontier.Transfer.Fork.middle h4 limit X ne (by omega) (band rfl) req
    exact stop extra ⟨row,by simp [Seven.unrestricted,reqMid9],by simp [Seven.unrestricted,reqMid9],
      by simp [Seven.unrestricted,reqMid9]⟩
  · exact stop coverage.next paid
  · exact stop coverage.last paid
  · exact stop coverage.energy paid

#print axioms of_checks
end Erdos151.Order67.G11.Nine
