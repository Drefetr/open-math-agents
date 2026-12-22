import Order67PEmptyEightMixedIsolates

/-! Counting centre types in the one-isolate case with no internal bare pair. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_eight_one_isolate_no_pair_leaf_profiles
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8)
    (hZ1 : ((H.filter fun y => spokes G H y = 8).filter
      (fun y => bareContacts G H y = 0)).card = 1)
    (hNoPair : ∀ x ∈ H, spokes G H x = 8 → ∀ y ∈ H, spokes G H y = 8 → ¬ Bare G x y) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let n0 := (X.filter (fun x => bareContacts G U x = 0)).card
    let n1 := (X.filter (fun x => bareContacts G U x = 1)).card
    let n2 := (X.filter (fun x => bareContacts G U x = 2)).card
    (n0 = 1 ∧ n1 = 1 ∧ n2 = 3) ∨ (n0 = 0 ∧ n1 = 3 ∧ n2 = 2) := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  let Z := U.filter (fun y => bareContacts G H y = 0)
  let f (x : Fin 67) := bareContacts G U x
  let n0 := (X.filter (fun x => f x = 0)).card
  let n1 := (X.filter (fun x => f x = 1)).card
  let n2 := (X.filter (fun x => f x = 2)).card
  have hU : U.card = 8 := hCount
  have hZ : Z.card = 1 := hZ1
  have hX : X.card = 5 := by
    change (H \ U).card = 5
    rw [card_sdiff_of_subset (show U ⊆ H from filter_subset _ _),hH,hU]
  have hSplit : (U \ Z).card = 7 := by
    rw [card_sdiff_of_subset (show Z ⊆ U from filter_subset _ _),hU,hZ]
  have hCross (x : Fin 67) (hx : x ∈ U) :
      bareContacts G X x = (if x ∈ U \ Z then 1 else 0) := by
    obtain ⟨hxH,hx8⟩ := mem_filter.mp hx
    have hEq : X.filter (Bare G x) = H.filter (Bare G x) := by
      ext y
      simp only [X,mem_filter,mem_sdiff]
      exact ⟨fun ⟨⟨hyH,_⟩,hxy⟩ => ⟨hyH,hxy⟩,
        fun ⟨hyH,hxy⟩ => ⟨⟨hyH,fun hyU => hNoPair x hxH hx8 y hyH
          (mem_filter.mp hyU).2 hxy⟩,hxy⟩⟩
    have hCard : bareContacts G X x = bareContacts G H x := congrArg card hEq
    have hOne := noP_eight_spoke_high_contacts_le_one hG hNo14 hH hLow
      hSpokes hAlpha hP hxH hx8
    by_cases hz : x ∈ Z
    · have h0 := (mem_filter.mp hz).2
      simp only [if_neg (fun h => (mem_sdiff.mp h).2 hz),hCard,h0]
    · have h0 : bareContacts G H x ≠ 0 := fun h => hz (mem_filter.mpr ⟨hx,h⟩)
      simp only [if_pos (mem_sdiff.mpr ⟨hx,hz⟩ : x ∈ U \ Z)]
      omega
  have hTotal : (∑ x ∈ X, f x) = 7 := by
    change (∑ x ∈ X, bareContacts G U x) = 7
    rw [sum_bareContacts_comm, sum_congr rfl hCross, ← sum_filter]
    have hEq : U.filter (fun x => x ∈ U \ Z) = U \ Z := by
      ext x
      simp only [mem_filter,mem_sdiff]
      tauto
    rw [hEq,sum_const,smul_eq_mul,mul_one,hSplit]
  have hCap (x : Fin 67) (hx : x ∈ X) : f x ≤ 2 := by
    obtain ⟨hxH,hxU⟩ := mem_sdiff.mp hx
    exact noP_eight_mixed_one_isolate_at_most_two_leaves hG hNo14 hH hLow
      hSpokes hAlpha hP hCount hZ1 hxH (fun h => hxU (mem_filter.mpr ⟨hxH,h⟩))
  have hWeighted : (∑ x ∈ X, f x) = n1 + 2 * n2 := by
    have hPoint (x : Fin 67) (hx : x ∈ X) :
        f x = (if f x = 1 then 1 else 0) + (if f x = 2 then 2 else 0) := by
      have := hCap x hx
      split <;> split <;> omega
    rw [sum_congr rfl hPoint,sum_add_distrib,← sum_filter,← sum_filter]
    simp [n1,n2,Nat.mul_comm]
  have hCounts : n0 + n1 + n2 = X.card := by
    have hPoint (x : Fin 67) (hx : x ∈ X) :
        (if f x = 0 then (1 : ℕ) else 0) + (if f x = 1 then 1 else 0) +
          (if f x = 2 then 1 else 0) = 1 := by
      have := hCap x hx
      split <;> split <;> split <;> omega
    have hSum := sum_congr rfl hPoint
    rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,← sum_filter] at hSum
    simpa [n0,n1,n2] using hSum
  change (n0 = 1 ∧ n1 = 1 ∧ n2 = 3) ∨ (n0 = 0 ∧ n1 = 3 ∧ n2 = 2)
  omega

#print axioms noP_eight_one_isolate_no_pair_leaf_profiles

end Erdos151.Order67.ThirteenHighThirteen
