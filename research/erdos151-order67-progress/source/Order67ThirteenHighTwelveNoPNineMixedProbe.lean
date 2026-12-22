import Order67ThirteenHighTwelveNoPLargeMixedProbe

/-! At count nine, a mixed probe allows at most one unit of crossing shortage. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
noncomputable def nineMixedShortage (G : SimpleGraph (Fin 67)) (H J : Finset (Fin 67)) (x : Fin 67) : ℕ :=
  (if spokes G H x = 8 then 1 else 2) - bareContacts G (J ∩ H) x

open Classical in
structure NineMixedProbe (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) (u v : Fin 67) where
  anchors : Finset (Fin 67)
  indep : G.IsIndepSet anchors
  card : anchors.card = 12
  width : (anchors ∩ H).card = 7
  exterior : anchors ∩ (H \ H.filter (fun x => spokes G H x = 8)) = {v}
  selected_eight : (anchors ∩ H.filter (fun x => spokes G H x = 8)).card = 6
  retained : bareContacts G (anchors \ H) u = 5
  omits : u ∉ anchors
  budget : (7 - spokes G H v) + bareRemainingExcess G H anchors u +
    (∑ y ∈ (H \ anchors).erase u, nineMixedShortage G H anchors y) ≤ 1

namespace NineMixedProbe

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}

open Classical in
theorem exists_probe
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h9 : (H.filter fun x => spokes G H x = 8).card = 9)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hvH : v ∈ H) (hv8 : spokes G H v ≠ 8)
    (huv : G.Adj u v) : Nonempty (NineMixedProbe G H u v) := by
  obtain ⟨J,hJ,hJ12,hJ7,hX,hK,hRet,huJ,hBudget⟩ :=
    rank_twelve_no_p_large_mixed_probe ctx hH hAlpha hP (Nat.le_of_eq h9.symm) huH hu8 hvH hv8 huv
  have hEq : (∑ y ∈ (H \ J).erase u, nineMixedShortage G H J y) =
      ∑ y ∈ (H \ J).erase u,
        (2 - bareContacts G (J ∩ H) y - if y ∈ H.filter (fun x => spokes G H x = 8) then 1 else 0) := by
    apply sum_congr rfl
    intro y hy
    have hyH := (mem_sdiff.mp (mem_of_mem_erase hy)).1
    by_cases h : spokes G H y = 8
    · have hyU : y ∈ H.filter (fun x => spokes G H x = 8) := mem_filter.mpr ⟨hyH,h⟩
      simp only [nineMixedShortage,if_pos h,if_pos hyU]
      omega
    · simp [nineMixedShortage,h]
  change (H.filter (fun x => spokes G H x = 8)).card + 2 + (7 - spokes G H v) + bareRemainingExcess G H J u + _ ≤ 12 at hBudget
  rw [h9,← hEq] at hBudget
  exact ⟨⟨J,hJ,hJ12,hJ7,hX,hK,hRet,huJ,by omega⟩⟩

variable (K : NineMixedProbe G H u v)

theorem exterior_selected : v ∈ K.anchors :=
  (mem_inter.mp (K.exterior.symm ▸ mem_singleton_self v)).1

theorem other_exterior_omitted {x : Fin 67} (hx : x ∈ H) (hx8 : spokes G H x ≠ 8) (hv : x ≠ v) :
    x ∉ K.anchors := by
  intro hxJ
  have hxX : x ∈ K.anchors ∩ (H \ H.filter (fun t => spokes G H t = 8)) :=
    mem_inter.mpr ⟨hxJ,mem_sdiff.mpr ⟨hx,fun h => hx8 (mem_filter.mp h).2⟩⟩
  exact hv (mem_singleton.mp (K.exterior ▸ hxX))

open Classical in
theorem shortage_le_one {x : Fin 67} (hx : x ∈ (H \ K.anchors).erase u) :
    nineMixedShortage G H K.anchors x ≤ 1 := by
  have h := single_le_sum (s := (H \ K.anchors).erase u) (f := nineMixedShortage G H K.anchors)
    (fun _ _ => Nat.zero_le _) hx
  have hb := K.budget
  omega

open Classical in
theorem shortage_consumes_budget {x : Fin 67} (hx : x ∈ (H \ K.anchors).erase u)
    (hShort : 0 < nineMixedShortage G H K.anchors x) :
    spokes G H v ≥ 7 ∧ bareRemainingExcess G H K.anchors u = 0 ∧
      ∀ y ∈ (H \ K.anchors).erase u, y ≠ x → nineMixedShortage G H K.anchors y = 0 := by
  let D := (H \ K.anchors).erase u
  let q := nineMixedShortage G H K.anchors
  have hb := K.budget
  change _ + _ + (∑ y ∈ D, q y) ≤ 1 at hb
  have hSum := sum_erase_add D q hx
  change 0 < q x at hShort
  refine ⟨by omega,by omega,?_⟩
  intro y hy hNe
  have h := single_le_sum (s := D.erase x) (f := q) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hNe,hy⟩)
  change q y = 0
  omega

open Classical in
theorem no_two_short_columns {x y : Fin 67} (hx : x ∈ (H \ K.anchors).erase u)
    (hy : y ∈ (H \ K.anchors).erase u) (hNe : y ≠ x)
    (hxShort : 0 < nineMixedShortage G H K.anchors x)
    (hyShort : 0 < nineMixedShortage G H K.anchors y) : False :=
  (Nat.ne_of_gt hyShort) ((K.shortage_consumes_budget hx hxShort).2.2 y hy hNe)

open Classical in
theorem zero_high_contacts_short {x : Fin 67} (hx : bareContacts G H x = 0) :
    0 < nineMixedShortage G H K.anchors x := by
  have h := card_le_card (filter_subset_filter (Bare G x) (show K.anchors ∩ H ⊆ H from inter_subset_right))
  change bareContacts G (K.anchors ∩ H) x ≤ bareContacts G H x at h
  unfold nineMixedShortage
  split <;> omega

#print axioms exists_probe
#print axioms shortage_consumes_budget
end NineMixedProbe
end Erdos151.Order67
