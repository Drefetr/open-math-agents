import Order67ThirteenHighTwelveNoEightTenAActiveNonPProfile
import Order67SixLeafAllTIncidence

/-! At ten A, the two non-P external highs cannot both be active. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_ten_a_no_two_active_non_p
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q r v w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA10 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 10)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hqH : q ∈ H) (hqp : q ≠ p)
    (hqNotA : q ∉ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hrH : r ∈ H) (hrp : r ≠ p) (hrq : r ≠ q)
    (hrNotA : r ∉ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7) (hvq : Bare G v q)
    (hwH : w ∈ H) (hw9 : bareDegree G w = 9) (hw7 : spokes G H w = 7) (hwr : Bare G w r) : False := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let F := sixLeafAllTBareGraph G H
  have hqType := rank_twelve_no_eight_ten_a_active_non_p_profile c hH hAlpha hSpokes hA10
    hpH hp10 hqH hqp hqNotA hvH hv9 hv7 hvq
  have hrType := rank_twelve_no_eight_ten_a_active_non_p_profile c hH hAlpha hSpokes hA10
    hpH hp10 hrH hrp hrNotA hwH hw9 hw7 hwr
  have hHighEq (x : Fin 67) : bareContacts G H x = (bareRow G x ∩ H).card := by
    unfold bareContacts bareRow
    congr 1
    ext y; simp only [mem_filter, mem_inter, mem_univ, true_and]; tauto
  have hAcontacts : ∀ x ∈ A, bareContacts G H x = 2 := by
    intro x hx
    have ht := (mem_filter.mp hx).2
    have hc := (bare_row_cut (G := G) (H := H) x).1
    have he := hHighEq x
    omega
  have hp5 := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes hpH hp10 hvH hv9 hv7).2
  have hpContact : bareContacts G H p = 5 := by
    have hc := (bare_row_cut (G := G) (H := H) p).1
    have he := hHighEq p
    omega
  have hqOdd : bareContacts G H q = 1 ∨ bareContacts G H q = 3 := by
    have hc := (bare_row_cut (G := G) (H := H) q).1
    have he := hHighEq q
    rcases hqType with h | h <;> omega
  have hrOdd : bareContacts G H r = 1 ∨ bareContacts G H r = 3 := by
    have hc := (bare_row_cut (G := G) (H := H) r).1
    have he := hHighEq r
    rcases hrType with h | h <;> omega
  have hqNotA' : q ∉ A := hqNotA
  have hpNotA : p ∉ A := by intro h; have := (mem_filter.mp h).2.1; omega
  have hInsert : insert p (insert q (insert r A)) = H := by
    apply eq_of_subset_of_card_le
    . exact insert_subset hpH (insert_subset hqH (insert_subset hrH (filter_subset _ _)))
    . have hrNot : r ∉ A := hrNotA
      have hqNot : q ∉ insert r A := by simp [hqNotA', Ne.symm hrq]
      have hpNot : p ∉ insert q (insert r A) := by simp [hpNotA, Ne.symm hqp, Ne.symm hrp]
      rw [card_insert_of_notMem hpNot, card_insert_of_notMem hqNot, card_insert_of_notMem hrNot]
      change A.card = 10 at hA10
      omega
  have hSumA : (∑ x ∈ A, bareContacts G H x) = 20 := by
    rw [sum_congr rfl hAcontacts, sum_const, smul_eq_mul]
    change A.card = 10 at hA10
    omega
  have hSum : (∑ x ∈ H, bareContacts G H x) = 25 + bareContacts G H q + bareContacts G H r := by
    have hrNot : r ∉ A := hrNotA
    have hqNot : q ∉ insert r A := by simp [hqNotA', Ne.symm hrq]
    have hpNot : p ∉ insert q (insert r A) := by simp [hpNotA, Ne.symm hqp, Ne.symm hrp]
    calc
      _ = ∑ x ∈ insert p (insert q (insert r A)), bareContacts G H x := by rw [hInsert]
      _ = _ := by rw [sum_insert hpNot, sum_insert hqNot, sum_insert hrNot, hpContact, hSumA]; omega
  have hGraphSum := F.sum_degrees_eq_twice_card_edges
  simp_rw [show ∀ x : H, F.degree x = bareContacts G H x.val from
    fun x => six_leaf_all_t_graph_degree G H x] at hGraphSum
  rw [← Finset.sum_subtype H (fun _ => Iff.rfl) (bareContacts G H), hSum] at hGraphSum
  rcases hqOdd with hq | hq <;> rcases hrOdd with hr | hr <;> omega

#print axioms rank_twelve_no_eight_ten_a_no_two_active_non_p
end Erdos151.Order67
