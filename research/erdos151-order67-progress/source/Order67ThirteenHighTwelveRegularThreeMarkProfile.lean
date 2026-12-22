import Order67ThirteenHighTwelveRegularCycleReservoir
import Order67ThirteenHighTwelveRegularSupportBounds
import Order67ThirteenHighTwelveThreeMarksRegularSeventeenLowEnvelope
import Order67ThirteenHighTwelveTenPrivateTriplesSimultaneous
import Order67ThirteenHighTwelveRegularRootSixteenLowEndpoint

/-! Joint original-graph constraints when the three marks are accompanied by ten (9,7) highs. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open scoped Classical

def SharedSeventeenLows (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) : Prop :=
  ∃ S X D : Finset (Fin 67), S ⊆ H ∧ G.IsIndepSet S ∧ S.card = 8 ∧
      H.filter (fun z => spokes G H z = 8) ⊆ S ∧ X ⊆ H \ S ∧ X.card = 3 ∧
      (∀ x ∈ X, ∃ e : Endpoint G H (bareRow G x), x ∉ e.J ∧
        e.J.card = 12 ∧ e.width = 8 ∧ e.markCount = 3 ∧ e.retainedLow x = 4 ∧
        (∑ y ∈ (H \ e.J).erase x, e.retainedLow y) + e.lowExcess ≤ 1 ∧ e.J ∩ H = S) ∧
      D = (lows H).filter (fun l => bareContacts G S l = 0) ∧ 17 ≤ D.card ∧
      (∀ l ∈ D, ∀ y ∈ S, ¬ G.Adj y l) ∧
      (∀ T ⊆ D, G.IsIndepSet T → T.card ≤ 4) ∧
      ∀ T ⊆ D, Safe G T → T.card ≤ 5

def SimultaneousPrivateTriples (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) : Prop :=
  let U := H \ H.filter (fun z => spokes G H z = 8)
    ∃ F : Fin 67 → Finset (Fin 67),
      (∀ x ∈ U, F x ⊆ highBarePrivateFiber G H x ∧ (F x).card = 3) ∧
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (F x) (F y)) ∧
      (U.biUnion F).card = 30 ∧
      ∀ S : Finset (Fin 67), S ⊆ H → G.IsIndepSet S → S.card = 8 →
        H.filter (fun z => spokes G H z = 8) ⊆ S →
        ∀ x ∈ U \ S, ∀ y ∈ U \ S, x ≠ y →
          (∃ a ∈ F x, ∃ b ∈ F y, Bare G a b) ∧
          (∃ a ∈ F x, ∃ b ∈ F y, ∃ a' ∈ F x, ∃ b' ∈ F y,
            a ≠ a' ∧ b ≠ b' ∧ G.Adj a b ∧ G.Adj a' b')

def RootSixteenLows (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) : Prop :=
  ∀ x ∈ H, spokes G H x ≠ 8 →
    ∃ e : Endpoint G H (bareRow G x), x ∉ e.J ∧ e.J.card = 12 ∧
      e.width = 8 ∧ e.markCount = 3 ∧ e.retainedLow x = 4 ∧
      (∑ y ∈ (H \ e.J).erase x, e.retainedLow y) + e.lowExcess ≤ 1 ∧
      16 ≤ ((lows H).filter fun l => bareContacts G (e.J ∩ H) l = 0).card ∧
      ∀ l ∈ (lows H).filter (fun l => bareContacts G (e.J ∩ H) l = 0),
        ∀ y ∈ e.J ∩ H, ¬ G.Adj y l

def RegularThreeMarkProfile (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) : Prop :=
  RegularThreeMarkCycles G H ∧ RegularThreeMarkLowBounds G H ∧ RootSixteenLows G H ∧
  SharedSeventeenLows G H ∧ SimultaneousPrivateTriples G H

theorem regular_three_mark_profile {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : TwelveHighUpper.eightTenHighs G H = ∅) (h : Conclusion G H)
    (hm : (H.filter fun z => spokes G H z = 8).card = 3)
    (hRows : ∀ z ∈ H, spokes G H z ≠ 8 → bareDegree G z = 9 ∧ spokes G H z = 7) :
    RegularThreeMarkProfile G H :=
  ⟨three_marks_all_nine_seven_cycles_and_reservoir ctx hH hAlpha hP h hm hRows,
    three_marks_regular_support_low_bounds ctx hH hAlpha hP h hm hRows,
    fun _ hx hc => regular_root_sixteen_low_endpoint ctx hH hAlpha hP h hm hRows hx hc,
    three_marks_regular_seventeen_low_envelope ctx hH hAlpha hP h hm hRows,
    ten_private_triples_simultaneous ctx hH hAlpha hP h hm hRows⟩

#print axioms regular_three_mark_profile
end Erdos151.Order67.AfterIsolation
