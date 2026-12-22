import Order67ThirteenHighTwelveNoEightElevenAOtherHighActive
import Order67SixLeafAllTIncidence

/-! At ten A, the two non-P external highs cannot both be active. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_eleven_a_external_high_degree_odd
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA11 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 11)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hqH : q ∈ H) (hqp : q ≠ p)
    (hqNotA : q ∉ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7) :
    Odd (bareContacts G H q) := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let F := sixLeafAllTBareGraph G H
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
  have hqNotA' : q ∉ A := hqNotA
  have hpNotA : p ∉ A := by intro h; have := (mem_filter.mp h).2.1; omega
  have hInsert : insert p (insert q A) = H := by
    apply eq_of_subset_of_card_le
    . exact insert_subset hpH (insert_subset hqH (filter_subset _ _))
    . have hpNot : p ∉ insert q A := by simp [hpNotA, Ne.symm hqp]
      rw [card_insert_of_notMem hpNot, card_insert_of_notMem hqNotA']
      change A.card = 11 at hA11
      omega
  have hSumA : (∑ x ∈ A, bareContacts G H x) = 22 := by
    rw [sum_congr rfl hAcontacts, sum_const, smul_eq_mul]
    change A.card = 11 at hA11
    omega
  have hSum : (∑ x ∈ H, bareContacts G H x) = 27 + bareContacts G H q := by
    have hpNot : p ∉ insert q A := by simp [hpNotA, Ne.symm hqp]
    calc
      _ = ∑ x ∈ insert p (insert q A), bareContacts G H x := by rw [hInsert]
      _ = _ := by rw [sum_insert hpNot, sum_insert hqNotA', hpContact, hSumA]; omega
  have hGraphSum := F.sum_degrees_eq_twice_card_edges
  simp_rw [show ∀ x : H, F.degree x = bareContacts G H x.val from
    fun x => six_leaf_all_t_graph_degree G H x] at hGraphSum
  rw [← Finset.sum_subtype H (fun _ => Iff.rfl) (bareContacts G H), hSum] at hGraphSum
  exact ⟨F.edgeFinset.card - 14, by omega⟩

#print axioms rank_twelve_no_eight_eleven_a_external_high_degree_odd
end Erdos151.Order67
