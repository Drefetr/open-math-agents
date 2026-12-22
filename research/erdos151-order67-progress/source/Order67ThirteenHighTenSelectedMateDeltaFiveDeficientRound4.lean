import Order67ThirteenHighTenSelectedMateResidualShortageRound4
/-! At most one omitted non-mark high can be deficient when selected deficit is at least five. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_selected_delta_five_deficient_columns_at_most_one_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hH : H.card = 13) (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v z : Fin 67} (hv : v ∈ H \ K) (hv6 : spokes G H v = 6)
    (hWidth : (K ∩ H).card = 5) (hKeep : 5 ≤ bareContacts G (K \ H) v)
    (hDelta : 5 ≤ ∑ x ∈ K ∩ H, (7 - spokes G H x))
    (hz : z ∈ (H.filter (fun x => spokes G H x = 7)) \ K)
    (hzContact : bareContacts G (K ∩ H) z = 0) :
    ((((H \ K).erase v).erase z).filter (fun x => bareContacts G (K ∩ H) x < 2)).card ≤ 1 := by
  let T := K ∩ H
  let R := ((H \ K).erase v).erase z
  let D := R.filter (fun x => bareContacts G T x < 2)
  have hResidual := thirteen_ten_selected_omitted_mark_residual_shortage_round4
    hG hNo14 hAlpha hLow hH hSpokes hK hK10 hv hv6 hWidth hKeep hz hzContact
  change 5 ≤ (∑ x ∈ T, (7 - spokes G H x)) at hDelta
  change (∑ x ∈ T, (7 - spokes G H x)) + (∑ x ∈ R, (2 - bareContacts G T x)) ≤ 6 at hResidual
  have hEach (x : Fin 67) (hx : x ∈ D) : 1 ≤ 2 - bareContacts G T x := by
    have hh := (mem_filter.mp hx).2
    omega
  have hDsum := sum_le_sum (s := D) (f := fun _ => (1 : ℕ)) hEach
  simp only [sum_const,smul_eq_mul,one_mul] at hDsum
  have hSub := sum_le_sum_of_subset_of_nonneg (f := fun x => 2 - bareContacts G T x)
    (filter_subset (fun x => bareContacts G T x < 2) R) (fun _ _ _ => Nat.zero_le _)
  change (∑ x ∈ D, (2 - bareContacts G T x)) ≤ ∑ x ∈ R, (2 - bareContacts G T x) at hSub
  change D.card ≤ 1
  omega
#print axioms thirteen_ten_selected_delta_five_deficient_columns_at_most_one_round4
end
end Erdos151.Order67.ElevenHighThirteen
