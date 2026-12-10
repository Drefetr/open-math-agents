import Order67ThirteenHighTwelveNoEightTenSixCrossings

/-! Every D has at least two A neighbors and all its high neighbors are A or D. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_ten_six_high_neighbor_types
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hwH : w ∈ H) (hw10 : bareDegree G w = 10) (hw6 : spokes G H w = 6) :
    let X := bareRow G w ∩ H
    (∀ x ∈ X, (bareDegree G x = 9 ∧ spokes G H x = 7) ∨
      (bareDegree G x = 10 ∧ spokes G H x = 6)) ∧
    2 ≤ (X.filter (fun x => spokes G H x = 7)).card := by
  obtain ⟨ I, hI, hLocal, hI11, hI6, hKeep, hRet, hTotal, hTypes, hTwo ⟩ :=
    rank_twelve_no_eight_ten_six_successor c hH hAlpha hSpokes hwH hw10 hw6
  let X := bareRow G w ∩ H
  let D := X.filter (fun x => spokes G H x = 6)
  let A := X.filter (fun x => spokes G H x = 7)
  have hR4 : X.card = 4 := by
    have hc := (bare_row_cut (G := G) (H := H) w).1
    change X.card + spokes G H w = bareDegree G w at hc
    omega
  have hType : ∀ x ∈ X, (bareDegree G x = 9 ∧ spokes G H x = 7) ∨
      (bareDegree G x = 10 ∧ spokes G H x = 6) := by
    intro x hx
    exact hTypes x (mem_inter.mpr ⟨ hKeep hx, (mem_inter.mp hx).2 ⟩)
  have hDle : D.card ≤ 2 := by
    have hSub : D ⊆ (I ∩ H).filter (fun x => spokes G H x = 6) := by
      intro x hx
      have hxR := (mem_filter.mp hx).1
      exact mem_filter.mpr ⟨ mem_inter.mpr ⟨ hKeep hxR, (mem_inter.mp hxR).2 ⟩, (mem_filter.mp hx).2 ⟩
    have hh := card_le_card hSub
    omega
  have hPartition : A.card + D.card = X.card := by
    have hSplit := card_filter_add_card_filter_not (s := X) (fun x => spokes G H x = 6)
    have he : X.filter (fun x => ¬ spokes G H x = 6) = A := by
      ext x
      simp only [mem_filter, A]
      constructor
      · rintro ⟨ hx, hn ⟩
        rcases hType x hx with hp | hp
        · exact ⟨ hx, hp.2 ⟩
        · exact False.elim (hn hp.2)
      · rintro ⟨ hx, hx7 ⟩
        exact ⟨ hx, by omega ⟩
    rw [he] at hSplit
    change D.card + A.card = X.card at hSplit
    omega
  change (∀ x ∈ X, (bareDegree G x = 9 ∧ spokes G H x = 7) ∨
      (bareDegree G x = 10 ∧ spokes G H x = 6)) ∧ 2 ≤ A.card
  exact ⟨ hType, by omega ⟩

#print axioms rank_twelve_no_eight_ten_six_high_neighbor_types
end Erdos151.Order67
