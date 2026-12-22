import Order67ThirteenHighTwelveNoEightElevenAUniqueTen
import Order67SixLeafAllTIncidence

/-! Twelve A highs and a grade-ten high violate high-graph handshaking. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_twelve_a_no_grade_ten
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA12 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 12)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7) : False := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let F := sixLeafAllTBareGraph G H
  have hp5 := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes hpH hp10 hvH hv9 hv7).2
  have hContacts : ∀ x ∈ A, bareContacts G H x = 2 := by
    intro x hx
    have ht := (mem_filter.mp hx).2
    have hc := (bare_row_cut (G := G) (H := H) x).1
    have he : bareContacts G H x = (bareRow G x ∩ H).card := by
      unfold bareContacts bareRow
      congr 1
      ext y; simp only [mem_filter, mem_inter, mem_univ, true_and]; tauto
    omega
  have hpContact : bareContacts G H p = 5 := by
    have hc := (bare_row_cut (G := G) (H := H) p).1
    have he : bareContacts G H p = (bareRow G p ∩ H).card := by
      unfold bareContacts bareRow
      congr 1
      ext y; simp only [mem_filter, mem_inter, mem_univ, true_and]; tauto
    omega
  have hpNotA : p ∉ A := by intro hpA; have := (mem_filter.mp hpA).2.1; omega
  have hA12' : A.card = 12 := hA12
  have hInsert : insert p A = H := by
    apply eq_of_subset_of_card_le
    . exact insert_subset hpH (filter_subset _ _)
    . rw [card_insert_of_notMem hpNotA, hA12', hH]
  have hSumA : (∑ x ∈ A, bareContacts G H x) = 24 := by
    rw [sum_congr rfl hContacts, sum_const, smul_eq_mul, hA12']
  have hSum : (∑ x ∈ H, bareContacts G H x) = 29 := by
    calc
      _ = ∑ x ∈ insert p A, bareContacts G H x := by rw [hInsert]
      _ = 29 := by rw [sum_insert hpNotA, hpContact, hSumA]
  have hGraphSum := F.sum_degrees_eq_twice_card_edges
  simp_rw [show ∀ x : H, F.degree x = bareContacts G H x.val from
    fun x => six_leaf_all_t_graph_degree G H x] at hGraphSum
  rw [← Finset.sum_subtype H (fun _ => Iff.rfl) (bareContacts G H), hSum] at hGraphSum
  omega

#print axioms rank_twelve_no_eight_twelve_a_no_grade_ten
end Erdos151.Order67
