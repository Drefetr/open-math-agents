import Order67ThirteenHighTwelveNoEightTenSixIndependent

/-! The three D highs would require twelve distinct non-D high spokes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_no_ten_six
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hwH : w ∈ H) (hw10 : bareDegree G w = 10) (hw6 : spokes G H w = 6) : False := by
  let P := H.filter (fun x => bareDegree G x = 10 ∧ spokes G H x = 6)
  let F := fun x => bareRow G x ∩ H
  have hP3 : P.card = 3 := rank_twelve_no_eight_ten_six_forces_three_ten_six
    c hH hAlpha hSpokes hwH hw10 hw6
  have hPind : G.IsIndepSet P := rank_twelve_no_eight_ten_six_highs_independent
    c hH hAlpha hSpokes hwH hw10 hw6
  have hPsub : P ⊆ H := filter_subset _ _
  have hRows4 : ∀ p ∈ P, (F p).card = 4 := by
    intro p hp
    have hpProf := (mem_filter.mp hp).2
    have hc := (bare_row_cut (G := G) (H := H) p).1
    change (F p).card + spokes G H p = bareDegree G p at hc
    omega
  have hRowsOutside : ∀ p ∈ P, F p ⊆ H \ P := by
    intro p hp x hx
    have hxH := (mem_inter.mp hx).2
    have hpx := (mem_filter.mp (mem_inter.mp hx).1).2
    have hxP : x ∉ P := fun hxP => hPind hp hxP hpx.1.ne hpx.1
    exact mem_sdiff.mpr ⟨ hxH, hxP ⟩
  have hRowsDisjoint : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (F p) (F q) := by
    intro p hp q hq hpq
    have hpH := (mem_filter.mp hp).1
    have hpProf := (mem_filter.mp hp).2
    obtain ⟨ I, hI, hLocal, hI11, hI6, hKeep, hRet, hTotal, hTypes, hTwo ⟩ :=
      rank_twelve_no_eight_ten_six_successor c hH hAlpha hSpokes hpH hpProf.1 hpProf.2
    have hpI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) p)
    have hSelect := rank_twelve_no_eight_ten_six_successor_selects_other_d c hH hAlpha hSpokes
      hpH hpProf.1 hpProf.2 hI hpI hTypes hTwo
    have hqI : q ∈ I := hSelect (mem_erase.mpr ⟨ Ne.symm hpq, hq ⟩)
    apply Finset.disjoint_left.mpr
    intro x hxp hxq
    have hxI : x ∈ I := hKeep hxp
    have hqx := (mem_filter.mp (mem_inter.mp hxq).1).2.1
    exact hI hqI hxI hqx.ne hqx
  obtain ⟨ p, q, r, hpq, hpr, hqr, hPeq ⟩ := card_eq_three.mp hP3
  have hp : p ∈ P := hPeq.symm ▸ (by simp)
  have hq : q ∈ P := hPeq.symm ▸ (by simp)
  have hr : r ∈ P := hPeq.symm ▸ (by simp)
  have hpqD := hRowsDisjoint p hp q hq hpq
  have hprD := hRowsDisjoint p hp r hr hpr
  have hqrD := hRowsDisjoint q hq r hr hqr
  have hUnionDisj : Disjoint (F p ∪ F q) (F r) := disjoint_union_left.mpr ⟨ hprD, hqrD ⟩
  have hUnion12 : ((F p ∪ F q) ∪ F r).card = 12 := by
    rw [card_union_of_disjoint hUnionDisj, card_union_of_disjoint hpqD,
      hRows4 p hp, hRows4 q hq, hRows4 r hr]
  have hSub : (F p ∪ F q) ∪ F r ⊆ H \ P :=
    union_subset (union_subset (hRowsOutside p hp) (hRowsOutside q hq)) (hRowsOutside r hr)
  have hOutside : (H \ P).card = 10 := by rw [card_sdiff_of_subset hPsub, hH, hP3]
  have hh := card_le_card hSub
  omega

#print axioms rank_twelve_no_eight_no_ten_six
end Erdos151.Order67
