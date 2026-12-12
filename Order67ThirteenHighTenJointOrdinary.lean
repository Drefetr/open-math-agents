import Order67ThirteenHighTenJointCounts
import Order67ThirteenHighNineGradeSevenSpokesFive

/-! Split the ordinary degree budget between high and low destinations. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph
open AtMostFiveHigh (ordinaryContacts)
open ElevenHighThirteen (lows sum_ordinaryContacts_comm)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

theorem ordinary_partition (G : SimpleGraph (Fin 67)) (J H : Finset (Fin 67)) (x : Fin 67) :
    ordinaryContacts G (J \ H) x + ordinaryContacts G (J ∩ H) x = ordinaryContacts G J x := by
  let V := J.filter (G.Adj x)
  have hL : V \ H = (J \ H).filter (G.Adj x) := by
    ext y
    simp only [V,mem_sdiff,mem_filter]
    tauto
  have hH : V ∩ H = (J ∩ H).filter (G.Adj x) := by
    ext y
    simp only [V,mem_inter,mem_filter]
    tauto
  have h := card_sdiff_add_card_inter V H
  rw [hL,hH] at h
  exact h

theorem degree_partition (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) (x : Fin 67) :
    ordinaryContacts G (lows H) x + ordinaryContacts G H x = G.degree x := by
  have h := ordinary_partition G univ H x
  rw [univ_inter] at h
  have he : univ.filter (G.Adj x) = G.neighborFinset x := by ext y; simp
  change ordinaryContacts G (lows H) x + ordinaryContacts G H x = (univ.filter (G.Adj x)).card at h
  rwa [he,G.card_neighborFinset_eq_degree] at h

private theorem ordinary_high_crossing (hI : G.IsIndepSet I) :
    (∑ x ∈ I ∩ H, ordinaryContacts G H x) = ∑ y ∈ H \ I, ordinaryContacts G (I ∩ H) y := by
  rw [← sum_ordinaryContacts_comm (G := G) (I ∩ H) (H \ I)]
  apply sum_congr rfl
  intro x hx
  apply congrArg card
  apply Subset.antisymm _ (filter_subset_filter _ sdiff_subset)
  intro y hy
  obtain ⟨hyH,hxy⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hyH,fun hyI => hI (mem_inter.mp hx).1 hyI hxy.ne hxy⟩,hxy⟩

theorem ordinary_high_crossing_cap (hI : G.IsIndepSet I) (charge : Fin 67 → ℕ)
    (hCharge : ∀ y ∈ H \ I, charge y ≤ ordinaryContacts G (I \ H) y) :
    (∑ x ∈ I ∩ H, ordinaryContacts G H x) + (∑ y ∈ H \ I, charge y) + 2 * (I ∩ H).card ≤
      2 * H.card + ordinaryExcess G I := by
  have hEach (x : Fin 67) (hx : x ∈ H \ I) :
      ordinaryContacts G (I ∩ H) x + charge x ≤ 2 + (ordinaryContacts G I x - 2) := by
    have ht := hCharge x hx
    have hp := ordinary_partition G I H x
    omega
  have hSum := sum_le_sum hEach
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,← ordinary_high_crossing hI] at hSum
  have hSub : H \ I ⊆ univ \ I := sdiff_subset_sdiff_left I (subset_univ H)
  have hExcess := sum_le_sum_of_subset_of_nonneg (f := fun y => ordinaryContacts G I y - 2) hSub
    (fun _ _ _ => Nat.zero_le _)
  change _ ≤ ordinaryExcess G I at hExcess
  have hCard := card_sdiff_add_card_inter H I
  rw [inter_comm H I] at hCard
  omega

theorem low_cost_bound (hG : G.CliqueFree 4) (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I)
    (hDegree : ∀ x ∈ I, G.degree x ≤ 13) (charge : Fin 67 → ℕ)
    (hCharge : ∀ y ∈ H \ I, charge y ≤ ordinaryContacts G (I \ H) y) :
    134 + lowCost G H I + (∑ y ∈ H \ I, charge y) ≤ 17 * I.card + 2 * H.card := by
  let S := I ∩ H
  let L := I \ H
  have hSum := ordinary_local_degree_sum hG hI hLocal
  have hP := sum_le_sum_of_subset_of_nonneg (f := purity G) (show S ⊆ I from inter_subset_left)
    (fun _ _ _ => Nat.zero_le _)
  have hh := ordinary_high_crossing_cap hI charge hCharge
  have hCost (x : Fin 67) (hx : x ∈ S) :
      G.degree x + (15 - ordinaryContacts G (lows H) x + purity G x) =
      15 + purity G x + ordinaryContacts G H x := by
    have hp := degree_partition G H x
    have hd := hDegree x (mem_inter.mp hx).1
    omega
  have hCostSum : (∑ x ∈ S, G.degree x) + lowCost G H I =
      S.card * 15 + (∑ x ∈ S,purity G x) + ∑ x ∈ S, ordinaryContacts G H x := by
    change (∑ x ∈ S, G.degree x) + (∑ x ∈ S, (15 - ordinaryContacts G (lows H) x + purity G x)) = _
    rw [← sum_add_distrib,sum_congr rfl hCost]
    simp only [sum_add_distrib,sum_const,smul_eq_mul]
  have hLow := sum_le_sum (s := L) (fun x hx => hDegree x (mem_sdiff.mp hx).1)
  rw [sum_const,smul_eq_mul] at hLow
  have hSplit := sum_sdiff (f := fun x => G.degree x) (show S ⊆ I from inter_subset_left)
  rw [show S = I ∩ H from rfl,sdiff_inter_self_left] at hSplit
  change (∑ x ∈ L, G.degree x) + (∑ x ∈ S, G.degree x) = _ at hSplit
  have hCard := card_sdiff_add_card_inter I H
  change L.card + S.card = I.card at hCard
  change (∑ x ∈ S, ordinaryContacts G H x) + _ + 2 * S.card ≤ _ at hh
  omega

theorem low_cost_bound_root (hG : G.CliqueFree 4) (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I)
    (hDegree : ∀ x ∈ I, G.degree x ≤ 13) {u : Fin 67} (hu : u ∈ H \ I)
    {q : ℕ} (hq : q ≤ ordinaryContacts G (I \ H) u) :
    134 + lowCost G H I + q ≤ 17 * I.card + 2 * H.card := by
  let charge (y : Fin 67) := if y = u then q else 0
  have hC (y : Fin 67) (_ : y ∈ H \ I) : charge y ≤ ordinaryContacts G (I \ H) y := by
    by_cases h : y = u
    · simpa [charge,h] using hq
    · simp [charge,h]
  have h := low_cost_bound hG hI hLocal hDegree charge hC
  rw [← sum_erase_add _ charge hu] at h
  have hRest : (∑ y ∈ (H \ I).erase u, charge y) = 0 :=
    sum_eq_zero fun y hy => by simp [charge,(mem_erase.mp hy).1]
  rw [hRest,zero_add] at h
  simpa [charge] using h

#print axioms ordinary_partition
#print axioms ordinary_high_crossing_cap
#print axioms low_cost_bound_root
end Erdos151.Order67.RankTenJoint
