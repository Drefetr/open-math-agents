import Order67G11TriangleTwelveClose
import Order67G11TriangleTwelveData

/-! Graph semantics of the improved rows and the scalar bound at order 67. -/
namespace Erdos151.Order67.G11.TriangleTwelve
open Finset SimpleGraph TriangleSeven TriangleFloor
open scoped Classical

set_option maxHeartbeats 1000000
set_option maxRecDepth 32000

private theorem feasible_to_row {n E : Nat} (hf : Feasible 12 n E) :
    ∃ G : SimpleGraph (Fin n), Row G univ 12 n E := by
  obtain ⟨G,tri,cap,edge⟩ := hf
  refine ⟨G,tri,fun T _ h => cap T h,by simp,?_⟩
  rw [← edge,← G.sum_degrees_eq_twice_card_edges]
  apply sum_congr rfl
  intro i _
  have eq : nb G univ i = G.neighborFinset i := by ext j; simp
  rw [dg,eq,card_neighborFinset_eq_degree]

theorem lift57 {E : Nat} (hf : Feasible 12 57 E) : 240 ≤ E := by
  obtain ⟨t,h,e⟩ := seven_covered (by decide : 12 ≤ 13) hf
  change some 239 = some t at h
  have := Option.some.inj h
  by_contra! bad
  obtain ⟨G,row⟩ := feasible_to_row hf
  rw [show E = 239 by omega] at row
  exact impossible57 row

theorem lift58 {E : Nat} (hf : Feasible 12 58 E) : 252 ≤ E := by
  obtain ⟨t,h,e⟩ := seven_covered (by decide : 12 ≤ 13) hf
  change some 251 = some t at h
  have := Option.some.inj h
  by_contra! bad
  obtain ⟨G,row⟩ := feasible_to_row hf
  rw [show E = 251 by omega] at row
  exact impossible58 row

theorem cover12 : Scalar.Covers (Feasible 12) twelve12 := by
  intro n E hf
  by_cases h : 58 = n
  · subst n;exact ⟨252,rfl,lift58 hf⟩
  unfold twelve12
  rw [List.getElem?_set_ne h]
  by_cases g : 57 = n
  · subst n;exact ⟨240,rfl,lift57 hf⟩
  rw [List.getElem?_set_ne g]
  exact seven_covered (by decide : 12 ≤ 13) hf

theorem lift67 {E : Nat} (hf : Feasible 13 67 E) : 326 ≤ E := by
  have h := (lifted_inputs 12 twelve12 cover12).average
    ⟨some 326,6,267⟩ (by decide : 0 < 67) hf (by decide +kernel)
  change 67*267+2*6*E ≤ 67*E at h
  omega

theorem cover13 : Scalar.Covers (Feasible 13) twelve13 := by
  intro n E hf
  by_cases h : 67 = n
  · subst n;exact ⟨326,rfl,lift67 hf⟩
  unfold twelve13
  rw [List.getElem?_set_ne h]
  exact seven_covered (by decide : 13 ≤ 13) hf

theorem twelve_covered {s : Nat} (hs : s ≤ 13) :
    Scalar.Covers (Feasible s) (twelveRow s) := by
  by_cases a : s=13
  · subst s;exact cover13
  by_cases b : s=12
  · subst s;exact cover12
  rw [show twelveRow s = sevenRow s by unfold twelveRow;split <;> first | rfl | omega]
  exact seven_covered hs

theorem twelve67 (G : SimpleGraph (Fin 67)) (ht : G.CliqueFree 3)
    (hc : ∀ T : Finset (Fin 67), G.IsIndepSet T → T.card ≤ 13) :
    326 ≤ G.edgeFinset.card := lift67 ⟨G,ht,hc,rfl⟩

#print axioms lift57
#print axioms lift58
#print axioms twelve_covered
#print axioms twelve67
end Erdos151.Order67.G11.TriangleTwelve
