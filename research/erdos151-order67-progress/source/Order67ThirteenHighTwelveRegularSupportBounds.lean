import Order67ThirteenHighTwelveThreeMarksUniversalFifteenLowReservoir
import Order67ThirteenHighTwelveEightHighDisjointSafeLowBound

/-! Independence and safety bounds on the fifteen-low reservoir of any eligible independent support. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open scoped Classical

def RegularThreeMarkLowBounds (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) : Prop :=
  ∀ S ⊆ H, S.card = 8 → H.filter (fun z => spokes G H z = 8) ⊆ S →
    let D := (lows H).filter fun l => bareContacts G S l = 0
    15 ≤ D.card ∧ (∀ l ∈ D, ∀ z ∈ S, ¬ G.Adj z l) ∧
    (G.IsIndepSet S →
      (∀ T ⊆ D, G.IsIndepSet T → T.card ≤ 4) ∧ (∀ T ⊆ D, Safe G T → T.card ≤ 5))

theorem three_marks_regular_support_low_bounds {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : TwelveHighUpper.eightTenHighs G H = ∅) (h : Conclusion G H)
    (hm : (H.filter fun z => spokes G H z = 8).card = 3)
    (hRows : ∀ z ∈ H, spokes G H z ≠ 8 → bareDegree G z = 9 ∧ spokes G H z = 7) :
    RegularThreeMarkLowBounds G H := by
  intro S hS hSc hM D
  obtain ⟨hCard,hMiss⟩ := three_marks_universal_fifteen_low_reservoir ctx hH hAlpha hP h hm hRows S hS hSc hM
  refine ⟨hCard,hMiss,?_⟩
  intro hInd
  have hDis : Disjoint S D := Finset.disjoint_left.mpr (fun l hs hd =>
    (mem_sdiff.mp (mem_filter.mp hd).1).2 (hS hs))
  constructor
  · intro T hT hTi
    have hUnion : G.IsIndepSet ((S ∪ T : Finset (Fin 67)) : Set (Fin 67)) := by
      intro a ha b hb hab hAdj
      rcases mem_union.mp ha with h1 | h1 <;> rcases mem_union.mp hb with h2 | h2
      · exact hInd h1 h2 hab hAdj
      · exact hMiss b (hT h2) a h1 hAdj
      · exact hMiss a (hT h1) b h2 hAdj.symm
      · exact hTi h1 h2 hab hAdj
    have he := hUnion.card_le_indepNum
    rw [card_union_of_disjoint (hDis.mono_right hT),hSc,hAlpha] at he
    omega
  · intro T hT ht
    exact eight_independent_highs_disjoint_safe_low_bound ctx.no14 S D T hInd hSc hDis hT ht
      (fun z hz l hl => hMiss l hl z hz)

#print axioms three_marks_regular_support_low_bounds
end Erdos151.Order67.AfterIsolation
