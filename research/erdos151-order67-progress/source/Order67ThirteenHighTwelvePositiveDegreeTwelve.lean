import Order67ThirteenHighTwelveNineSevenLocal

/-! Disjoint seven-spoke rows exclude positive-spoke degree-twelve highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow)

open Classical in
/-- Two distinct common seven-spoke bare high neighbors of degree-twelve hubs
have disjoint low bare rows. -/
theorem rank_twelve_common_seven_spoke_rows_disjoint
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u q x y : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (huH : u ∈ H) (hu12 : bareDegree G u = 12)
    (hqH : q ∈ H) (hqu : q ≠ u) (hxH : x ∈ H) (hyH : y ∈ H) (hxy : x ≠ y)
    (hx7 : spokes G H x = 7) (hy7 : spokes G H y = 7)
    (hux : Bare G u x) (hqx : Bare G q x) (huy : Bare G u y) (hqy : Bare G q y) :
    Disjoint ((lows H).filter (Bare G x)) ((lows H).filter (Bare G y)) := by
  classical
  have hx9 := rank_twelve_seven_spokes_two_high_neighbors_degree_nine
    c hH hAlpha hSpokes huH hqH hqu hxH hx7 hux hqx
  have hxq : Bare G x q := ⟨hqx.1.symm, fun ⟨z, hxz, hqz⟩ => hqx.2 ⟨z, hqz, hxz⟩⟩
  have hxu : Bare G x u := ⟨hux.1.symm, fun ⟨z, hxz, huz⟩ => hux.2 ⟨z, huz, hxz⟩⟩
  have hyu : Bare G y u := ⟨huy.1.symm, fun ⟨z, hyz, huz⟩ => huy.2 ⟨z, huz, hyz⟩⟩
  have hyq : Bare G y q := ⟨hqy.1.symm, fun ⟨z, hyz, hqz⟩ => hqy.2 ⟨z, hqz, hyz⟩⟩
  let B := bareRow G x
  have hxB : x ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hyB : y ∉ B := by
    intro hyB
    have hxyAdj := (mem_filter.mp hyB).2.1
    exact hux.2 ⟨y, huy.1.symm, hxyAdj.symm⟩
  have hEx := (rank_twelve_nine_seven_second_neighbor_twelve_concentrated c hH hAlpha hSpokes
    huH hu12 hxH hx9 hx7 hqH hqu hux hxq).2
  have hCenter : bareContacts G B x = 9 := by
    change (B.filter (Bare G x)).card = 9
    have hEq : B.filter (Bare G x) = B := by
      apply filter_eq_self.mpr
      intro z hz
      exact (mem_filter.mp hz).2
    rw [hEq]
    exact (TwelveHighUpper.bare_row_card x).trans hx9
  have hConc : (∑ z ∈ univ \ B, (bareContacts G B z - 2)) = bareContacts G B x - 2 := by
    change (∑ z ∈ univ \ B, (bareContacts G B z - 2)) = 7 at hEx
    omega
  have hCap := bareContacts_le_two_of_concentrated_excess hxB hyB (Ne.symm hxy) hConc
  apply Finset.disjoint_left.mpr
  intro z hzx hzy
  have hzH : z ∉ H := (mem_sdiff.mp (mem_filter.mp hzx).1).2
  have hzu : z ≠ u := fun e => hzH (e ▸ huH)
  have hzq : z ≠ q := fun e => hzH (e ▸ hqH)
  have hzB : z ∈ B := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hzx).2⟩
  have huB : u ∈ B := mem_filter.mpr ⟨mem_univ _, hxu⟩
  have hqB : q ∈ B := mem_filter.mpr ⟨mem_univ _, hxq⟩
  have hSub : ({u, q, z} : Finset (Fin 67)) ⊆ B.filter (Bare G y) := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨huB, hyu⟩
    · exact mem_filter.mpr ⟨hqB, hyq⟩
    · exact mem_filter.mpr ⟨hzB, (mem_filter.mp hzy).2⟩
  have hThree : ({u, q, z} : Finset (Fin 67)).card = 3 := by
    simp [Ne.symm hqu, Ne.symm hzu, Ne.symm hzq]
  have hCount := card_le_card hSub
  rw [hThree] at hCount
  change 3 ≤ bareContacts G B y at hCount
  omega

open Classical in
/-- With no eight-spoke highs, a degree-twelve high cannot have a positive
number of low bare spokes. -/
theorem rank_twelve_degree_twelve_spokes_eq_zero
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (huH : u ∈ H) (hu12 : bareDegree G u = 12) :
    spokes G H u = 0 := by
  classical
  by_contra hNot
  have huPos : 0 < spokes G H u := by omega
  obtain ⟨v, q, hvH, hqH, hqu, huv, hvq, hv9, hv7⟩ :=
    rank_twelve_degree_twelve_positive_spokes_forces_nine_seven c hH hAlpha hSpokes huH hu12 huPos
  let S := (H.filter (Bare G u)).filter fun x => Bare G q x ∧ spokes G H x = 7
  let R (x : Fin 67) := (lows H).filter (Bare G x)
  have hS9 : 9 ≤ S.card := rank_twelve_two_degree_twelve_common_seven_spokes
    c hH hAlpha hSpokes huH hu12 huPos hvH hv9 hv7 hqH hqu huv hvq
  have hRows : ∀ x ∈ S, (R x).card = 7 := by
    intro x hx
    exact (mem_filter.mp hx).2.2
  have hDis : (S : Set (Fin 67)).PairwiseDisjoint R := by
    intro x hx y hy hxy
    have hxS : x ∈ S := hx
    have hyS : y ∈ S := hy
    have hxData := mem_filter.mp hxS
    have hyData := mem_filter.mp hyS
    exact rank_twelve_common_seven_spoke_rows_disjoint c hH hAlpha hSpokes huH hu12 hqH hqu
      (mem_filter.mp hxData.1).1 (mem_filter.mp hyData.1).1 hxy hxData.2.2 hyData.2.2
      (mem_filter.mp hxData.1).2 hxData.2.1 (mem_filter.mp hyData.1).2 hyData.2.1
  have hUnionSub : S.biUnion R ⊆ lows H := by
    intro z hz
    obtain ⟨x, hx, hzR⟩ := mem_biUnion.mp hz
    exact (mem_filter.mp hzR).1
  have hLowCard : (lows H).card = 54 := by
    unfold lows
    rw [card_sdiff_of_subset (subset_univ H), card_univ, Fintype.card_fin, hH]
  have hUnionCap := card_le_card hUnionSub
  rw [card_biUnion hDis] at hUnionCap
  have hSum : (∑ x ∈ S, (R x).card) = 7 * S.card := by
    rw [sum_congr rfl hRows, sum_const, smul_eq_mul]
    omega
  rw [hSum, hLowCard] at hUnionCap
  omega

#print axioms rank_twelve_degree_twelve_spokes_eq_zero
#print axioms rank_twelve_common_seven_spoke_rows_disjoint
end Erdos151.Order67
