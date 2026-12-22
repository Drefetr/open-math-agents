import Order67PEmptyEightTightCompanion

/-! Two internal bare pairs are impossible in the eight-hub case. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_eight_two_pairs_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    2 * 2 + (∑ x ∈ X, bareContacts G U x) = 8 → False := by
  intro U X hInc
  let F := X.filter fun x => bareContacts G U x = 0
  let Q := X \ F
  have hUH : U ⊆ H := filter_subset _ _
  have hRows (p : Fin 67) (hp : p ∈ X) (hpPos : 0 < bareContacts G U p) :
      bareContacts G U p = 1 ∧ ∃ q ∈ F, ¬ G.Adj p q ∧ bareDegree G q = 9 ∧ spokes G H q = 7 := by
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (U.filter (Bare G p)).card from hpPos)
    obtain ⟨huU,hpu⟩ := mem_filter.mp hu
    have hup : Bare G u p := ⟨hpu.1.symm,fun ⟨z,hz₁,hz₂⟩ => hpu.2 ⟨z,hz₂,hz₁⟩⟩
    obtain ⟨hLeaf,q,J,hqp,hqX,hq0,hJX,_,_,hJ,_,_,_,_,_,hType,_⟩ :=
      noP_eight_tight_leaf_companion hG hNo14 hH hLow hSpokes hAlpha hP hCount
        (m := 2) hInc huU hp hup (show 3 ≤ 2 + bareContacts G U p by omega)
    change bareContacts G U p + 2 = 3 at hLeaf
    change J ∩ X = {p,q} at hJX
    have hpJ := (mem_inter.mp (show p ∈ J ∩ X from hJX.symm ▸ mem_insert_self _ _)).1
    have hqJ := (mem_inter.mp
      (show q ∈ J ∩ X from hJX.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
    have ⟨hq9,hq7⟩ := hType q (mem_inter.mpr ⟨hqJ,(mem_sdiff.mp hqX).1⟩)
    exact ⟨by omega,q,mem_filter.mpr ⟨hqX,hq0⟩,hJ hpJ hqJ hqp.symm,hq9,hq7 (mem_sdiff.mp hqX).2⟩
  have hQ4 : Q.card = 4 := by
    have hRow (x : Fin 67) (hx : x ∈ X) :
        bareContacts G U x = if x ∈ Q then 1 else 0 := by
      by_cases h : bareContacts G U x = 0
      · rw [if_neg (fun hxQ => (mem_sdiff.mp hxQ).2 (mem_filter.mpr ⟨hx,h⟩)),h]
      · have hxQ : x ∈ Q := mem_sdiff.mpr ⟨hx,fun he => h (mem_filter.mp he).2⟩
        rw [if_pos hxQ]
        exact (hRows x hx (Nat.pos_of_ne_zero h)).1
    have hh : (∑ x ∈ X, bareContacts G U x) = Q.card := by
      calc
        _ = ∑ x ∈ X, (if x ∈ Q then 1 else 0) := sum_congr rfl hRow
        _ = _ := by
          rw [←sum_filter]
          have he : X.filter (fun x => x ∈ Q) = Q := by ext x; simp [Q]
          rw [he]
          simp
    omega
  have hX5 : X.card = 5 := by rw [card_sdiff_of_subset hUH,hH,hCount]
  have hF1 : F.card = 1 := by
    have hh := card_sdiff_add_card_eq_card (filter_subset (fun x => bareContacts G U x = 0) X)
    change Q.card + F.card = X.card at hh
    omega
  obtain ⟨z,hzEq⟩ := card_eq_one.mp hF1
  have hzF : z ∈ F := hzEq.symm ▸ mem_singleton_self _
  obtain ⟨hzX,hz0⟩ := mem_filter.mp hzF
  have hzH := (mem_sdiff.mp hzX).1
  have hNot (p : Fin 67) (hp : p ∈ Q) : ¬ G.Adj p z ∧ bareDegree G z = 9 ∧ spokes G H z = 7 := by
    obtain ⟨hpX,hpF⟩ := mem_sdiff.mp hp
    have hpPos := Nat.pos_of_ne_zero (fun h => hpF (mem_filter.mpr ⟨hpX,h⟩))
    obtain ⟨_,q,hqF,hn,h9,h7⟩ := hRows p hpX hpPos
    rw [hzEq] at hqF
    exact (mem_singleton.mp hqF) ▸ ⟨hn,h9,h7⟩
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < Q.card by omega)
  obtain ⟨_,hz9,hz7⟩ := hNot p hp
  have hZero : H.filter (Bare G z) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hxH,hzx⟩ := mem_filter.mp hx
    by_cases hxU : x ∈ U
    · have hp : 0 < bareContacts G U z := card_pos.mpr ⟨x,mem_filter.mpr ⟨hxU,hzx⟩⟩
      omega
    · have hxX : x ∈ X := mem_sdiff.mpr ⟨hxH,hxU⟩
      by_cases hxF : x ∈ F
      · rw [hzEq] at hxF
        exact hzx.1.ne (mem_singleton.mp hxF).symm
      · exact (hNot x (mem_sdiff.mpr ⟨hxX,hxF⟩)).1 hzx.1.symm
  obtain ⟨hh,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) z
  rw [he] at hh
  have h0 : bareContacts G H z = 0 := by simp [bareContacts,hZero]
  omega

#print axioms noP_eight_two_pairs_impossible
end Erdos151.Order67.ThirteenHighThirteen
