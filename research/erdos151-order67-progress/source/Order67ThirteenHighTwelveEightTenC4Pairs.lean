import Order67ThirteenHighTwelveEightTenC4Groups

/-! The four isolates form two groups of two with disjoint exterior neighbor pairs. -/
namespace Erdos151.Order67.RankTwelveCrossing.EightTenC4Frame

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} (f : EightTenC4Frame G H)

open Classical in
structure IsolatePairs where
  left : Finset (Fin 67)
  right : Finset (Fin 67)
  leftMates : Finset (Fin 67)
  rightMates : Finset (Fin 67)
  left_card : left.card = 2
  right_card : right.card = 2
  left_mate_card : leftMates.card = 2
  right_mate_card : rightMates.card = 2
  isolate_cover : left ∪ right = f.isolateSet
  isolates_disjoint : Disjoint left right
  mates_disjoint : Disjoint leftMates rightMates
  left_rows : ∀ v ∈ left, (H \ eightTenHighs G H).filter (Bare G v) = leftMates
  right_rows : ∀ v ∈ right, (H \ eightTenHighs G H).filter (Bare G v) = rightMates

theorem exists_isolate_pairs (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h8 : (eightTenHighs G H).card = 8) : Nonempty f.IsolatePairs := by
  classical
  let P := eightTenHighs G H
  let X := H \ P
  let A := f.isolateSet
  have hA4 : A.card = 4 := by
    change (P \ f.cycleSet).card = _
    rw [card_sdiff_of_subset f.cycle_subset,h8,f.cycle_card]
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < A.card by rw [hA4]; decide)
  have hpP := (mem_sdiff.mp hp).1
  obtain ⟨J,hJ,_,hJ6,hJ4,hJRow,hRet,_,hGrade,hSp,_,hOff⟩ :=
    rank_twelve_eight_ten_isolate_terminal ctx hH hAlpha hpP (f.isolates p hp)
  have hJCol := rank_twelve_eight_ten_isolate_columns hH hpP (f.isolates p hp) hJ hJ6 hJRow hRet hGrade hSp hOff
  let U := A \ J
  let V := A ∩ J
  let B := X.filter (Bare G p)
  have hV : V.card = 2 := by simpa [V,A,inter_comm] using f.isolate_inter_eq_two ctx hH hAlpha hJ hJ4 hJCol
  have hU : U.card = 2 := by
    have h := card_sdiff_add_card_inter A J
    change U.card + V.card = A.card at h
    omega
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < V.card by rw [hV]; decide)
  let C := X.filter (Bare G q)
  have hqA := (mem_inter.mp hq).1
  have hqP := (mem_sdiff.mp hqA).1
  have hB := rank_twelve_eight_ten_isolate_neighbor_pair_card hpP (f.isolates p hp)
  have hC := rank_twelve_eight_ten_isolate_neighbor_pair_card hqP (f.isolates q hqA)
  have hDisj : Disjoint B C := (rank_twelve_eight_ten_isolate_pairs hpP hqP (f.isolates p hp)
    (f.isolates q hqA) hJ hJRow hJCol).1 (mem_inter.mp hq).2
  have hLeft (x : Fin 67) (hx : x ∈ U) : X.filter (Bare G x) = B := by
    obtain ⟨hxA,hxJ⟩ := mem_sdiff.mp hx
    exact ((rank_twelve_eight_ten_isolate_pairs hpP (mem_sdiff.mp hxA).1 (f.isolates p hp)
      (f.isolates x hxA) hJ hJRow hJCol).2 hxJ).symm
  obtain ⟨K,hK,_,hK6,hK4,hKRow,hKRet,_,hKGrade,hKSp,_,hKOff⟩ :=
    rank_twelve_eight_ten_isolate_terminal ctx hH hAlpha hqP (f.isolates q hqA)
  have hKCol := rank_twelve_eight_ten_isolate_columns hH hqP (f.isolates q hqA) hK hK6 hKRow hKRet hKGrade hKSp hKOff
  have hUK : U ⊆ A ∩ K := by
    intro x hx
    have hxA := (mem_sdiff.mp hx).1
    refine mem_inter.mpr ⟨hxA,?_⟩
    by_contra hn
    have hEq : C = X.filter (Bare G x) := (rank_twelve_eight_ten_isolate_pairs hqP (mem_sdiff.mp hxA).1
      (f.isolates q hqA) (f.isolates x hxA) hK hKRow hKCol).2 hn
    have hCB := hEq.trans (hLeft x hx)
    have hB2 : B.card = 2 := hB
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < B.card by omega)
    exact Finset.disjoint_left.mp hDisj hz (hCB.symm ▸ hz)
  have hUK' : U = A ∩ K := by
    apply eq_of_subset_of_card_le hUK
    have h := f.isolate_inter_eq_two ctx hH hAlpha hK hK4 hKCol
    rw [hU,inter_comm]
    exact h.le
  have hRight (x : Fin 67) (hx : x ∈ V) : X.filter (Bare G x) = C := by
    obtain ⟨hxA,hxJ⟩ := mem_inter.mp hx
    have hxNot : x ∉ K := by
      intro hxK
      have hxU : x ∈ U := hUK'.symm ▸ mem_inter.mpr ⟨hxA,hxK⟩
      exact (mem_sdiff.mp hxU).2 hxJ
    exact ((rank_twelve_eight_ten_isolate_pairs hqP (mem_sdiff.mp hxA).1 (f.isolates q hqA)
      (f.isolates x hxA) hK hKRow hKCol).2 hxNot).symm
  have hCover : U ∪ V = A := by
    ext x
    simp only [U,V,mem_union,mem_sdiff,mem_inter]
    tauto
  have hDisjL : Disjoint U V := Finset.disjoint_left.mpr fun x hx hVx => (mem_sdiff.mp hx).2 (mem_inter.mp hVx).2
  exact ⟨⟨U,V,B,C,hU,hV,hB,hC,hCover,hDisjL,hDisj,hLeft,hRight⟩⟩

#print axioms exists_isolate_pairs
end Erdos151.Order67.RankTwelveCrossing.EightTenC4Frame
