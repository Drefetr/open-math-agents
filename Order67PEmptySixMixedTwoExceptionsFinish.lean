import Order67PEmptySixMixedTwoExceptions
import Order67PEmptySixMixedInactive

/-! Four distinct active centers and four retained spokes exclude two exceptional hubs. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_six_bare_mixed_two_exceptions_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ H) (hv8 : spokes G H v ≠ 8) (huv : Bare G u v) :
    let U := H.filter fun y => spokes G H y = 8
    (U.filter (fun y => bareDegree G y = 8)).card ≠ 2 := by
  intro U hE
  let X := H \ U
  let E := U.filter fun y => bareDegree G y = 8
  let V := U \ E
  let A := X.filter fun y => spokes G H y = 6
  have hU6 : U.card = 6 := hCount
  have hE2 : E.card = 2 := hE
  have hV4 : V.card = 4 := by
    dsimp [V]
    rw [card_sdiff_of_subset (filter_subset _ _),hU6,hE2]
  obtain ⟨J,q,_,hPair,_,_,hUI,_,hqL,_,_,hq10,hq6,_⟩ :=
    noP_six_bare_mixed_two_exception_profile hG hNo14 hH hLow hSpokes hAlpha hP hCount
      hu hu8 hv hv8 huv hE
  change J ∩ X = {v,q} at hPair
  have hqH := (mem_sdiff.mp (mem_inter.mp
    (hPair.symm ▸ (by simp : q ∈ ({v,q} : Finset (Fin 67))))).2).1
  have hParent (x : Fin 67) (hx : x ∈ V) :
      ∃ p ∈ A, U.filter (Bare G p) = {x} := by
    obtain ⟨hxU,hxE⟩ := mem_sdiff.mp hx
    obtain ⟨hxH,hx8⟩ := mem_filter.mp hxU
    have hxNe : bareDegree G x ≠ 8 := fun h => hxE (mem_filter.mpr ⟨hxU,h⟩)
    obtain ⟨hCut,hEq⟩ := ManyHigh.bare_row_cut (G := G) (H := H) x
    have hxPos : 0 < bareContacts G H x := by omega
    obtain ⟨p,hp⟩ := card_pos.mp hxPos
    obtain ⟨hpH,hxp⟩ := mem_filter.mp hp
    have hpU : p ∉ U := fun h => hUI hxU h hxp.1.ne hxp.1
    have hp8 : spokes G H p ≠ 8 := fun h => hpU (mem_filter.mpr ⟨hpH,h⟩)
    obtain ⟨K,r,_,_,_,_,_,hpL,_,_,hp6,_,_,_⟩ :=
      noP_six_bare_mixed_two_exception_profile hG hNo14 hH hLow hSpokes hAlpha hP hCount
        hxH hx8 hpH hp8 hxp hE
    exact ⟨p,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hpH,hpU⟩,hp6⟩,hpL⟩
  let f : Fin 67 → Fin 67 := fun x => if hx : x ∈ V then (hParent x hx).choose else u
  have hf (x : Fin 67) (hx : x ∈ V) : f x ∈ A ∧ U.filter (Bare G (f x)) = {x} := by
    simpa only [f,dif_pos hx] using (hParent x hx).choose_spec
  have hInj : Set.InjOn f (V : Set (Fin 67)) := by
    intro x hx y hy he
    have hX := (hf x hx).2
    have hY := (hf y hy).2
    rw [he,hY] at hX
    exact (singleton_inj.mp hX).symm
  have hAct : V.card ≤ A.card := card_le_card_of_injOn f (fun x hx => (hf x hx).1) hInj
  let N := H.filter (Bare G q)
  have hN4 : N.card = 4 := by
    obtain ⟨hCut,hEq⟩ := ManyHigh.bare_row_cut (G := G) (H := H) q
    change bareContacts G H q = 4
    omega
  have hNU : U.filter (Bare G q) = ∅ := card_eq_zero.mp hqL
  have hNS : N ⊆ X := by
    intro x hx
    obtain ⟨hxH,hqx⟩ := mem_filter.mp hx
    refine mem_sdiff.mpr ⟨hxH,fun hxU => ?_⟩
    have hh : x ∈ U.filter (Bare G q) := mem_filter.mpr ⟨hxU,hqx⟩
    simp [hNU] at hh
  have hSeven := noP_six_mixed_inactive_ten_six_high_spokes hG hNo14 hH hLow hSpokes hAlpha hP hCount
    hu hu8 hv hv8 huv.1 hqH hq6 hq10 hqL
  have hDis : Disjoint A N := by
    apply Finset.disjoint_left.mpr
    intro x hxA hxN
    obtain ⟨hxH,hqx⟩ := mem_filter.mp hxN
    have h7 := hSeven x (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hqx⟩,hxH⟩)
    have h6 := (mem_filter.mp hxA).2
    omega
  have hX7 : X.card = 7 := by
    dsimp [X]
    rw [card_sdiff_of_subset (filter_subset _ _),hH,hU6]
  have hCap := card_le_card (union_subset (filter_subset _ _) hNS : A ∪ N ⊆ X)
  rw [card_union_of_disjoint hDis,hN4,hX7] at hCap
  omega

#print axioms noP_six_bare_mixed_two_exceptions_impossible
end Erdos151.Order67.ThirteenHighThirteen
