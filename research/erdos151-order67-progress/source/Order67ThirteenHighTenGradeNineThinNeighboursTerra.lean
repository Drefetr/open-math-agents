import Order67ThirteenHighTenExteriorPivotEndpoint

/-! A thin grade-nine root forces its high bare neighbours to be large. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ManyHigh (bareRow)
open scoped Classical

theorem grade_nine_thin_high_neighbours_large {G : SimpleGraph (Fin 67)}
    {H : Finset (Fin 67)} {y : Fin 67} (ctx : ManyHigh.Context G H)
    (ha : G.indepNum=10) (hy : y∈H) (hy9 : bareDegree G y=9)
    (hThin : bareContacts G H y≤2) :
    let P := H.filter (Bare G y)
    (∀ u∈P, 9≤bareDegree G u) ∧
      (∀ u∈P, ∀ v∈P, u≠v → 19≤bareDegree G u+bareDegree G v) := by
  intro P
  let I := bareRow G y
  have hInd : G.IsIndepSet I := TwelveHighUpper.bare_row_independent y
  have hI9 : I.card=9 := (TwelveHighUpper.bare_row_card y).trans hy9
  have hCut : (I∩H).card≤2 := by
    rw [(ManyHigh.bare_row_cut (G:=G) (H:=H) y).2]
    exact hThin
  have hAdj (z : Fin 67) (hz : z∈I) : G.Adj y z := (mem_filter.mp hz).2.1
  obtain ⟨e,h10,h4,hRet,hSum⟩ := at_most_two_contact_nine_start_terminal ctx ha hy
    (by omega : 7≤bareDegree G y) hInd hI9 hCut Subset.rfl hAdj
  let K := e.J∩H
  have hK : K.card=4 := h4
  change bareDegree G y+30 ≤ ∑ z∈K,bareDegree G z at hSum
  have hScore : 39≤∑ z∈K,bareDegree G z := by omega
  have hSub : P ⊆ K := by
    intro z hz
    have hOld : z∈I∩H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩,(mem_filter.mp hz).1⟩
    exact mem_inter.mpr ⟨hRet hOld,(mem_filter.mp hz).1⟩
  constructor
  · intro u hu
    have huK := hSub hu
    have hOther := sum_le_sum (s:=K.erase u) (g:=fun _ => 10)
      (fun z _ => (bare_degree_le_independence_number G z).trans_eq ha)
    rw [sum_const,smul_eq_mul,card_erase_of_mem huK,hK] at hOther
    have hTotal := sum_erase_add K (bareDegree G) huK
    omega
  · intro u hu v hv huv
    have huK := hSub hu
    have hvK := hSub hv
    have hvE : v∈K.erase u := mem_erase.mpr ⟨Ne.symm huv,hvK⟩
    have hOther := sum_le_sum (s:=(K.erase u).erase v) (g:=fun _ => 10)
      (fun z _ => (bare_degree_le_independence_number G z).trans_eq ha)
    rw [sum_const,smul_eq_mul,card_erase_of_mem hvE,card_erase_of_mem huK,hK] at hOther
    have hTotal := sum_erase_add K (bareDegree G) huK
    have hTotal2 := sum_erase_add (K.erase u) (bareDegree G) hvE
    omega

#print axioms grade_nine_thin_high_neighbours_large
end Erdos151.Order67.RankTenJoint
