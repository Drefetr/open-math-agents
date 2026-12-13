import Order67ThirteenHighTwoRanksCutoff
import Order67Generalisation13Undominated
import Order67Generalisation13NineSeven
import Order67Generalisation14SixtyOne

/-! Keep the original contact budget and the same minimal Ramsey core at both surviving ranks. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open scoped Classical

def CriticalContactCuts (G : SimpleGraph (Fin 67)) : Prop :=
  (∀ v, 8≤G.degree v → 12*G.degree v≤G13.contacts G v+63) ∧
  (∀ v, 8≤bareDegree G v →
    (∑ y∈univ.filter (Bare G v), (13-bareDegree G y))+(G.degree v-bareDegree G v)≤63) ∧
  (∀ v, bareDegree G v=9 → 7≤(univ.filter fun y => Bare G v y ∧ bareDegree G y≤5).card →
    G.degree v=9 ∧ G13.Dominates G v) ∧
  (∀ (H : Finset (Fin 67)), (∀ z∉H, bareDegree G z≤5) → ∀ v, bareDegree G v=9 →
    7≤ElevenHighThirteen.spokes G H v → ∃ z∈H, Bare G v z ∧ 10≤bareDegree G z) ∧
    ∃ Q : SimpleGraph (Fin 67), Q≤Residual.nonbareGraph G (Function.Embedding.refl _) ∧ Q.CliqueFree 4 ∧
      G14.NoGoodColour Q ∧ 15≤(G11Core.active Q).card ∧ 61≤Q.edgeFinset.card ∧
      (∀ v∈G11Core.active Q, 8≤Q.degree v ∧ bareDegree G v≤5) ∧
      (∃ v∈G11Core.active Q, 9≤Q.degree v ∧ bareDegree G v≤4) ∧
      (∀ x y, Q.Adj x y → ∃ u v, u≠v ∧ Q.Adj x u ∧ Q.Adj y u ∧ Q.Adj x v ∧ Q.Adj y v) ∧
      ∀ J : SimpleGraph (Fin 67), J≤Q → J.edgeFinset.card<Q.edgeFinset.card →
        ∃ c, RootedColoring.GoodEdgeColoring J c

theorem original_critical_contact_cuts {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4)
    (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13) (ha : G.indepNum=10 ∨ G.indepNum=11) :
    CriticalContactCuts G :=
  ⟨G13.contacts_lower_original hG hn,G13.original_marked_deficit hG hn,
    (fun v hv hs => ⟨G13.original_nine_seven_pure hG hc hn ha v hv hs,
      G13.original_nine_seven_dominates hG hc hn ha v hv hs⟩),fun _ lo _ hv hm => G13.nine_seven_needs_ten hG hn lo hv hm,
    G14.original_counterexample_fifteen_core G hG hc.le hn⟩

#print axioms original_critical_contact_cuts

theorem safe_fourteen_of_thirteen_high_remaining_critical_contacts
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=10 → CounterexampleOrdinaryBounds F → RankTenTightPivotCuts F → RankTenExteriorCuts F → OriginalLowCore F → CriticalContactCuts F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=11 → CounterexampleOrdinaryBounds F → RankElevenOrdinaryCoverageCuts F → OriginalLowCore F → CriticalContactCuts F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hc : highCount G≤13) : ∃ S, 14≤S.card ∧ Safe G S := by
  exact safe_fourteen_of_thirteen_high_remaining_two_ranks
    (fun F hf hh hn ha b c e q => excludeTen F hf hh hn ha b c e q
      (original_critical_contact_cuts hf hh hn (Or.inl ha)))
    (fun F hf hh hn ha b c q => excludeEleven F hf hh hn ha b c q
      (original_critical_contact_cuts hf hh hn (Or.inr ha))) hG hc

theorem transversal_of_thirteen_high_remaining_critical_contacts
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=10 → CounterexampleOrdinaryBounds F → RankTenTightPivotCuts F → RankTenExteriorCuts F → OriginalLowCore F → CriticalContactCuts F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=11 → CounterexampleOrdinaryBounds F → RankElevenOrdinaryCoverageCuts F → OriginalLowCore F → CriticalContactCuts F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hc : highCount G≤13) : G.cliqueTransversalNumber≤53 :=
  (exists_safe_iff_transversal_le (k:=14) hG (by decide)).mp
    (safe_fourteen_of_thirteen_high_remaining_critical_contacts excludeTen excludeEleven hG hc)

#print axioms safe_fourteen_of_thirteen_high_remaining_critical_contacts
#print axioms transversal_of_thirteen_high_remaining_critical_contacts
end Erdos151.Order67
