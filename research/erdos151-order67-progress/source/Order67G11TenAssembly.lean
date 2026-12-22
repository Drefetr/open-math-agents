import Order67G11TenChecks
import Order67G11TenSmall
import Order67G11ForkMiddle
import Order67G11ForkColour
import Order67G11NineBand

/-! The hit test and the two estimates in the middle band use the
same live set as the active-root gain. -/
namespace Erdos151.Order67.G11.Ten
open Finset SimpleGraph G12 G11Core Generalisation12.Luna RootedColoring
open Frontier.Transfer (psi)
open Nine (tax reqHit9)
open scoped Classical

theorem zero (G : SimpleGraph (Fin 67)) (r : TwentyFive.Requirement) :
    Eight.assessment G r (tax false) = r := by
  simp [Eight.assessment,Eight.assess,tax]

theorem of_checks (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (h4 : G.CliqueFree 4) (limit : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 26) {x : Nat}
    {m : Fin 67 → Nat} (C : Double.Conditions G X 26 m) (P : Checks x)
    (he : (Band.heavySet G).card = x) (le : x ≤ 10)
    (h3 : Frontier.Transfer.Third.IncludesThree G)
    (book : (∃ c, GoodEdgeColoring (markedGraph (labelOriginal G)) c) →
      3*(7666 + ∑ v, psi (G.degree v) (bareDegree G v)) ≤ 6*Flow.afterLeaves X ∨
      3*(12903 + ∑ v, psi (G.degree v) (bareDegree G v)) ≤ 10*Flow.afterLeaves X) : False := by
  have coverage := P.cover (Extended.zTotal G)
  have no : ¬ ∃ c, GoodEdgeColoring (markedGraph (labelOriginal G)) c := by
    intro good
    rcases book good with early|late
    · exact coverage.early.stop G X h4 limit hc he C good early
    exact coverage.late.stop G X h4 limit hc he C good late
  obtain ⟨Q,c⟩ := exists_critical G h4 no
  obtain ⟨v,hv,_⟩ := c.large
  have ne : (live G univ).Nonempty := ⟨v,c.live (subset_univ _) hv⟩
  have stop {r : TwentyFive.Requirement} (ok : Covered x (Extended.zTotal G) false r)
      (paid : TwentyFive.Satisfied G X (Seven.unrestricted r))
      (off : r.target ≠ reqHit9.target) : False :=
    ok.stop G X h4 limit hc he C ne (by rw [zero]; exact paid) (fun e => (off e).elim)
  by_cases tiny : poolExcess G ≤ 15
  · rcases small_cases G X h4 limit hc (by omega) h3 ne tiny with miss|⟨allow,hit⟩|many
    · exact coverage.miss.stop G X h4 limit hc he C ne miss (by simp [reqNoHit10,reqHit9])
    · exact coverage.hit.stop G X h4 limit hc he C ne hit (fun _ => allow)
    exact coverage.many.stop G X h4 limit hc he C ne many (by simp [reqMany10,reqHit9])
  obtain ⟨s,hs,req,band⟩ := NineBands.large_requirement_bands G X h4 limit (by omega) ne (by omega)
  have paid : TwentyFive.Satisfied G X (Seven.unrestricted s) := by
    refine ⟨req,?_,?_,?_⟩ <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hs <;>
      rcases hs with rfl|rfl|rfl|rfl <;> simp [Seven.unrestricted,TwentyFive.reqM0,
        TwentyFive.reqN0,TwentyFive.reqL0,TwentyFive.reqE0]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl
  · by_cases few : (live G univ).card ≤ 31
    · have row := Frontier.Transfer.Fork.early h4 limit X ne (by omega) (band rfl) few req
      exact stop coverage.narrow ⟨row,by simp [Seven.unrestricted,reqNarrow10],
        by simp [Seven.unrestricted,reqNarrow10],by simp [Seven.unrestricted,reqNarrow10]⟩ (by decide)
    have row := Frontier.Transfer.Fork.late X (by omega) req
    exact stop coverage.wide ⟨row,by simp [Seven.unrestricted,reqWide10],
      by simp [Seven.unrestricted,reqWide10],by simp [Seven.unrestricted,reqWide10]⟩ (by decide)
  · exact stop coverage.next paid (by decide)
  · exact stop coverage.last paid (by decide)
  · exact stop coverage.energy paid (by decide)

#print axioms of_checks
end Erdos151.Order67.G11.Ten
