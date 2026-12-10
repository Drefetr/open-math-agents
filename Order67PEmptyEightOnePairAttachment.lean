import Order67PEmptyEightOnePairInactive

/-! In the one-pair branch the unique inactive center attaches to both singles. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_eight_one_pair_inactive_attachment
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    2 + (∑ x ∈ X, bareContacts G U x) = 8 →
    (∃ p ∈ X, bareContacts G U p = 2) →
    ∃ z ∈ X, X.filter (fun p => bareContacts G U p = 0) = {z} ∧
      bareDegree G z = 9 ∧ spokes G H z = 7 ∧
      (∀ p ∈ X, bareContacts G U p = 2 →
        bareDegree G p = 9 ∧ spokes G H p = 7 ∧ H.filter (Bare G p) = U.filter (Bare G p)) ∧
      (∀ p ∈ X, bareContacts G U p = 1 → Bare G z p) := by
  intro U X hInc hDouble
  let F := X.filter fun p => bareContacts G U p = 0
  have hF1 : F.card = 1 :=
    noP_eight_one_pair_inactive_unique hG hNo14 hH hLow hSpokes hAlpha hP hCount hInc hDouble
  obtain ⟨z,hzEq⟩ := card_eq_one.mp hF1
  obtain ⟨hzX,hz0⟩ := mem_filter.mp (show z ∈ F from hzEq.symm ▸ mem_singleton_self _)
  have hSym {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
    ⟨h.1.symm,fun ⟨w,hw₁,hw₂⟩ => h.2 ⟨w,hw₂,hw₁⟩⟩
  have hD (p : Fin 67) (hpX : p ∈ X) (hp2 : bareContacts G U p = 2) :
      ∃ u ∈ U, ∃ J : Finset (Fin 67), J ∩ X = {p,z} ∧
        bareDegree G z = 9 ∧ spokes G H z = 7 ∧ bareDegree G p = 9 ∧ spokes G H p = 7 ∧
        H.filter (Bare G p) = U.filter (Bare G p) ∧
        (∀ y ∈ (H \ J).erase u, (if y ∈ U then 1 else 2) ≤ bareContacts G (J ∩ H) y) := by
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (U.filter (Bare G p)).card by
      change 0 < bareContacts G U p
      omega)
    obtain ⟨huU,hpu⟩ := mem_filter.mp hu
    obtain ⟨_,q,J,hqp,hqX,hq0,hJX,_,_,_,_,_,_,_,_,hType,hCut⟩ :=
      noP_eight_tight_leaf_companion hG hNo14 hH hLow hSpokes hAlpha hP hCount
        (m := 1) hInc huU hpX (hSym hpu) (show 3 ≤ 1 + bareContacts G U p by omega)
    change J ∩ X = {p,q} at hJX
    have hqF : q ∈ F := mem_filter.mpr ⟨hqX,hq0⟩
    rw [hzEq] at hqF
    have hqz := mem_singleton.mp hqF
    subst q
    have hpJX : p ∈ J ∩ X := hJX.symm ▸ mem_insert_self _ _
    have hzJX : z ∈ J ∩ X := hJX.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    have ⟨hpH,hpU⟩ := mem_sdiff.mp hpX
    have ⟨hzH,hzU⟩ := mem_sdiff.mp hzX
    obtain ⟨hp9,hp7⟩ := hType p (mem_inter.mpr ⟨(mem_inter.mp hpJX).1,hpH⟩)
    obtain ⟨hz9,hz7⟩ := hType z (mem_inter.mpr ⟨(mem_inter.mp hzJX).1,hzH⟩)
    refine ⟨u,huU,J,hJX,hz9,hz7 hzU,hp9,hp7 hpU,?_,hCut⟩
    symm
    apply eq_of_subset_of_card_le (filter_subset_filter _ (filter_subset _ _))
    obtain ⟨he,he'⟩ := ManyHigh.bare_row_cut (G := G) (H := H) p
    rw [he'] at he
    have hp7' := hp7 hpU
    change bareContacts G H p ≤ bareContacts G U p
    omega
  obtain ⟨p,hp,hp2⟩ := hDouble
  obtain ⟨u,hu,J,hJX,hz9,hz7,_,_,hRow,hCut⟩ := hD p hp hp2
  refine ⟨z,hzX,hzEq,hz9,hz7,?_,?_⟩
  · intro a ha ha2
    obtain ⟨_,_,_,_,_,_,ha9,ha7,haRow,_⟩ := hD a ha ha2
    exact ⟨ha9,ha7,haRow⟩
  · intro a ha ha1
    obtain ⟨haH,haU⟩ := mem_sdiff.mp ha
    have hap : a ≠ p := fun h => by rw [h,hp2] at ha1; omega
    have haz : a ≠ z := fun h => by rw [h,hz0] at ha1; omega
    have haJ : a ∉ J := by
      intro h
      have hh : a ∈ J ∩ X := mem_inter.mpr ⟨h,ha⟩
      rw [hJX] at hh
      exact (mem_insert.mp hh).elim hap (fun he => haz (mem_singleton.mp he))
    have hau : a ≠ u := fun h => haU (h.symm ▸ hu)
    have haCut := hCut a (mem_erase.mpr ⟨hau,mem_sdiff.mpr ⟨haH,haJ⟩⟩)
    rw [if_neg haU] at haCut
    have haBareP : ¬ Bare G a p := by
      intro h
      have he : a ∈ H.filter (Bare G p) := mem_filter.mpr ⟨haH,hSym h⟩
      rw [hRow] at he
      exact haU (mem_filter.mp he).1
    by_contra hn
    have hSub : (J ∩ H).filter (Bare G a) ⊆ U.filter (Bare G a) := by
      intro x hx
      obtain ⟨⟨hxJ,hxH⟩,hax⟩ := (mem_filter.mp hx).imp_left mem_inter.mp
      by_cases hxU : x ∈ U
      · exact mem_filter.mpr ⟨hxU,hax⟩
      · have he : x ∈ J ∩ X := mem_inter.mpr ⟨hxJ,mem_sdiff.mpr ⟨hxH,hxU⟩⟩
        rw [hJX] at he
        rcases mem_insert.mp he with he | he
        · exact (haBareP (he ▸ hax)).elim
        · exact (hn (hSym ((mem_singleton.mp he) ▸ hax))).elim
    have hh := card_le_card hSub
    change bareContacts G (J ∩ H) a ≤ bareContacts G U a at hh
    omega

#print axioms noP_eight_one_pair_inactive_attachment
end Erdos151.Order67.ThirteenHighThirteen
