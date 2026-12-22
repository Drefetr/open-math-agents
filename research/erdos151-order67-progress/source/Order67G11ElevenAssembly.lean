import Order67G11ElevenChecks
import Order67G11ElevenSmall
import Order67G11LampMiddle
import Order67G11ForkColour
import Order67G11NineBand
import Order67G11RemovalStep
import Order67G11RemovalCaps

/-! The small and middle-band structural estimates supply the
requirements consumed by the eleven-heavy certificates. -/
namespace Erdos151.Order67.G11.Eleven
open Finset SimpleGraph G12 G11Core Generalisation12.Luna RootedColoring
open Frontier.Transfer (psi)
open TwentyFive (reqN0 reqL0 reqE0)
open scoped Classical

private theorem bound_small {G : SimpleGraph (Fin 67)} {X : ∀ v, SharedRoot G v 13}
    {r : TwentyFive.Requirement} {tax : Eight.Tax}
    (ok : TwentyFive.Satisfied G X (Eight.assessment G r tax)) (k : Nat) :
    Bound G X {Seven.unrestricted r with target :=
      (Seven.unrestricted r).target + Eight.assess G tax} 0 k := by
  refine ⟨?_,?_,?_,?_⟩
  · have hh := ok.amount
    unfold TwentyThree.Satisfied at hh
    simpa [Eight.assessment,Seven.unrestricted,TwentyFive.Requirement.row,
      TwentyThree.Requirement.evaluate] using hh
  · intro h
    have h' : (Eight.assessment G r tax).triCap ≠ 0 := by
      simpa [Eight.assessment,Seven.unrestricted] using h
    simpa [Eight.assessment,Seven.unrestricted] using ok.triangle h'
  · intro h
    simp [Seven.unrestricted] at h
  · intro h
    have h' : (Eight.assessment G r tax).noHit = true := by
      simpa [Eight.assessment,Seven.unrestricted] using h
    exact ok.miss h'

private theorem bound_eval {G : SimpleGraph (Fin 67)} {X : ∀ v, SharedRoot G v 13}
    {r : TwentyFive.Requirement} {c k : Nat}
    (amount : r.target ≤ r.row.evaluate (Flow.afterLeaves X) (poolEnergy G)
      (poolExcess G) (densePool G univ).card (poolShortfall G) + c*k)
    (tri0 : r.triCap = 0) (miss0 : r.noHit = false) :
    Bound G X {Seven.unrestricted r with target :=
      (Seven.unrestricted r).target + Eight.assess G (Nine.tax false)} c k := by
  have htax : Eight.assess G (Nine.tax false) = 0 := by
    simp [Eight.assess,Nine.tax]
  refine ⟨?_,?_,?_,?_⟩
  · simp only [Seven.unrestricted,htax,add_zero,TwentyFive.Requirement.row,
      TwentyThree.Requirement.evaluate]
    simpa [TwentyFive.Requirement.row,TwentyThree.Requirement.evaluate] using amount
  · intro h
    have ht : r.triCap = 0 := tri0
    simp [Seven.unrestricted,ht] at h
  · intro h
    simp [Seven.unrestricted] at h
  · intro h
    simp [Seven.unrestricted,miss0] at h

theorem of_checks (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (h4 : G.CliqueFree 4) (limit : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 26) {x : Nat}
    {m : Fin 67 → Nat} (C : Double.Conditions G X 26 m) (P : Checks x)
    (he : (Band.heavySet G).card = x) (le : x ≤ 11)
    (h3 : Frontier.Transfer.Third.IncludesThree G)
    (book : (∃ c, GoodEdgeColoring (markedGraph (labelOriginal G)) c) →
      3*(7666 + ∑ v, psi (G.degree v) (bareDegree G v)) ≤ 6*Flow.afterLeaves X ∨
      3*(12903 + ∑ v, psi (G.degree v) (bareDegree G v)) ≤ 10*Flow.afterLeaves X) : False := by
  have coverage := P.cover (Extended.zTotal G)
  have no : ¬ ∃ c, GoodEdgeColoring (markedGraph (labelOriginal G)) c := by
    intro good
    rcases book good with early|late
    · exact coverage.earlyCol.stop G X h4 limit hc he C good early
    · exact coverage.lateCol.stop G X h4 limit hc he C good late
  obtain ⟨Q,c⟩ := exists_critical G h4 no
  obtain ⟨v,hv,_⟩ := c.large
  have ne : (live G univ).Nonempty := ⟨v,c.live (subset_univ _) hv⟩
  have hd (z : Fin 67) : G.degree z ≤ 13 := by
    simpa using limit _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 z)
  have small41 : (live G univ).card ≤ 41 := by
    have add := live_card_add_le G univ
    have high := energy_high G hd
    omega
  by_cases tiny : poolExcess G ≤ 15
  · rcases small_cases G X h4 limit hc (by omega) h3 ne tiny with miss | ⟨allRich,hit⟩ | many
    · exact coverage.miss.stop G X h4 limit hc he C ne
        (bound_small miss (coldSet G))
        (by intro e; simp [reqNoHit11,reqHit11] at e)
    · have hb : Bound G X {Seven.unrestricted reqHit11 with target :=
          (Seven.unrestricted reqHit11).target + Eight.assess G (Nine.tax true)}
          (coldCoeff (Seven.unrestricted reqHit11)) (coldSet G) := by
        have h := bound_small hit (coldSet G)
        simpa [coldCoeff,Seven.unrestricted,reqHit11] using h
      exact coverage.hit.stop G X h4 limit hc he C ne hb (fun _ => allRich)
    · exact coverage.many.stop G X h4 limit hc he C ne
        (bound_small many (coldSet G))
        (by intro e; simp [reqMany11,reqHit11] at e)
  · have lo : 15 < poolExcess G := by omega
    obtain ⟨s,hs,req,band⟩ := NineBands.large_requirement_bands G X h4 limit (by omega) ne lo
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl
    · have hi : poolExcess G ≤ 27 := band rfl
      have w := Erdos151.Order67.G11.Frontier.Transfer.Lamp.middle
        (G := G) h4 limit X ne small41 lo hi req
      dsimp only at w
      rcases w with direct | early | late | cold
      · have hb : Bound G X {Seven.unrestricted reqDirect11 with target :=
            (Seven.unrestricted reqDirect11).target + Eight.assess G (Nine.tax false)}
            (coldCoeff (Seven.unrestricted reqDirect11)) (coldSet G) := by
          have h := bound_eval (G := G) (X := X) (r := reqDirect11) (c := 0) (k := coldSet G)
            (by
              simp only [reqDirect11,TwentyFive.Requirement.row,TwentyThree.Requirement.evaluate]
              omega)
            rfl rfl
          simpa [coldCoeff,Seven.unrestricted,reqDirect11] using h
        exact coverage.direct.stop G X h4 limit hc he C ne hb
          (by intro e; simp [reqDirect11,reqHit11] at e)
      · have hb : Bound G X {Seven.unrestricted reqEarly11 with target :=
            (Seven.unrestricted reqEarly11).target + Eight.assess G (Nine.tax false)}
            (coldCoeff (Seven.unrestricted reqEarly11)) (coldSet G) := by
          have h := bound_eval (G := G) (X := X) (r := reqEarly11) (c := 0) (k := coldSet G)
            (by
              simp only [reqEarly11,TwentyFive.Requirement.row,TwentyThree.Requirement.evaluate]
              omega)
            rfl rfl
          simpa [coldCoeff,Seven.unrestricted,reqEarly11] using h
        exact coverage.early.stop G X h4 limit hc he C ne hb
          (by intro e; simp [reqEarly11,reqHit11] at e)
      · have hb : Bound G X {Seven.unrestricted reqLate11 with target :=
            (Seven.unrestricted reqLate11).target + Eight.assess G (Nine.tax false)}
            (coldCoeff (Seven.unrestricted reqLate11)) (coldSet G) := by
          have h := bound_eval (G := G) (X := X) (r := reqLate11) (c := 0) (k := coldSet G)
            (by
              simp only [reqLate11,TwentyFive.Requirement.row,TwentyThree.Requirement.evaluate]
              omega)
            rfl rfl
          simpa [coldCoeff,Seven.unrestricted,reqLate11] using h
        exact coverage.late.stop G X h4 limit hc he C ne hb
          (by intro e; simp [reqLate11,reqHit11] at e)
      · have hK : (∑ v ∈ live G univ,
            Erdos151.Order67.G11.Frontier.Transfer.Lamp.coldWeight (G.degree v)
              (bareDegree G v)) = coldSet G := by
          rw [coldSet]
          apply sum_congr rfl
          intro v _
          rfl
        rw [hK] at cold
        have hb : Bound G X {Seven.unrestricted reqCold11 with target :=
            (Seven.unrestricted reqCold11).target + Eight.assess G (Nine.tax false)}
            (coldCoeff (Seven.unrestricted reqCold11)) (coldSet G) := by
          have h := bound_eval (G := G) (X := X) (r := reqCold11) (c := 24) (k := coldSet G)
            (by
              simp only [reqCold11,TwentyFive.Requirement.row,TwentyThree.Requirement.evaluate]
              omega)
            rfl rfl
          simpa [coldCoeff,Seven.unrestricted,reqCold11] using h
        exact coverage.cold.stop G X h4 limit hc he C ne hb
          (by intro e; simp [reqCold11,reqHit11] at e)
    · have hb : Bound G X {Seven.unrestricted reqN0 with target :=
          (Seven.unrestricted reqN0).target + Eight.assess G (Nine.tax false)}
          (coldCoeff (Seven.unrestricted reqN0)) (coldSet G) := by
        have hh := req
        unfold TwentyThree.Satisfied at hh
        have h := bound_eval (G := G) (X := X) (r := reqN0) (c := 0) (k := coldSet G)
          (amount := by
            simpa [reqN0,TwentyFive.Requirement.row,TwentyThree.Requirement.evaluate] using hh)
          rfl rfl
        simpa [coldCoeff,Seven.unrestricted,reqN0] using h
      exact coverage.next.stop G X h4 limit hc he C ne hb
        (by intro e; simp [reqN0,reqHit11] at e)
    · have hb : Bound G X {Seven.unrestricted reqL0 with target :=
          (Seven.unrestricted reqL0).target + Eight.assess G (Nine.tax false)}
          (coldCoeff (Seven.unrestricted reqL0)) (coldSet G) := by
        have hh := req
        unfold TwentyThree.Satisfied at hh
        have h := bound_eval (G := G) (X := X) (r := reqL0) (c := 0) (k := coldSet G)
          (amount := by
            simpa [reqL0,TwentyFive.Requirement.row,TwentyThree.Requirement.evaluate] using hh)
          rfl rfl
        simpa [coldCoeff,Seven.unrestricted,reqL0] using h
      exact coverage.last.stop G X h4 limit hc he C ne hb
        (by intro e; simp [reqL0,reqHit11] at e)
    · have hb : Bound G X {Seven.unrestricted reqE0 with target :=
          (Seven.unrestricted reqE0).target + Eight.assess G (Nine.tax false)}
          (coldCoeff (Seven.unrestricted reqE0)) (coldSet G) := by
        have hh := req
        unfold TwentyThree.Satisfied at hh
        have h := bound_eval (G := G) (X := X) (r := reqE0) (c := 0) (k := coldSet G)
          (amount := by
            simpa [reqE0,TwentyFive.Requirement.row,TwentyThree.Requirement.evaluate] using hh)
          rfl rfl
        simpa [coldCoeff,Seven.unrestricted,reqE0] using h
      exact coverage.energy.stop G X h4 limit hc he C ne hb
        (by intro e; simp [reqE0,reqHit11] at e)

#print axioms of_checks
end Erdos151.Order67.G11.Eleven
