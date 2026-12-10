import Order67PEmptyEightOnePairAttachment

/-! Both single centers have grade nine and seven spokes in the one-pair branch. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_eight_one_pair_single_grade
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q z : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    p ∈ X → q ∈ X → z ∈ X → p ≠ q →
    bareContacts G U p = 1 → bareContacts G U q = 1 → bareContacts G U z = 0 →
    Bare G z p → Bare G z q → bareDegree G p = 9 ∧ spokes G H p = 7 := by
  intro U X hp hq hz hpq hp1 hq1 hz0 hzp hzq
  have hSym {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm,fun ⟨w,hw₁,hw₂⟩ => h.2 ⟨w,hw₂,hw₁⟩⟩
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (U.filter (Bare G p)).card by
    change 0 < bareContacts G U p
    omega)
  obtain ⟨huU,hpu⟩ := mem_filter.mp hu
  obtain ⟨huH,hu8⟩ := mem_filter.mp huU
  obtain ⟨hpH,hpU⟩ := mem_sdiff.mp hp
  have hp8 : spokes G H p ≠ 8 := fun h => hpU (mem_filter.mpr ⟨hpH,h⟩)
  have hGrade := (noP_eight_mixed_grade_caps hG hNo14 hH hLow hSpokes hAlpha hP hCount
    huH hu8 hpH hp8 hpu.1.symm).2
  obtain ⟨J,hJ,_,hpJ,huJ,hn,ht,_,hBudget,hRaw,hCases⟩ :=
    noP_eight_bare_mixed_leaf_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount
      huH hu8 hpH hp8 (hSym hpu)
  rcases hCases with h5 | h6
  · have hd0 := (noP_eight_mixed_five_saturates h5.1 hBudget).1
    have h := noP_eight_mixed_five_selected_high_grades hLow hSpokes hGrade hn ht hRaw hd0 p
      (mem_inter.mpr ⟨hpJ,hpH⟩)
    exact ⟨h.1,h.2 hp8⟩
  let S := J ∩ H
  let W := (H \ J).erase u
  let d := ∑ x ∈ S, (7 - spokes G H x)
  let g := fun x => 2 - bareContacts G S x - (if x ∈ U then 1 else 0)
  have hk : (J ∩ U).card = 6 := h6.1
  have hSU : S \ U = {p} := by
    have hh := card_sdiff_add_card_inter S U
    have he : S ∩ U = J ∩ U := by ext x; simp [S,U]
    rw [he,hk,show S.card = 7 from ht] at hh
    have hpS : p ∈ S \ U := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hpJ,hpH⟩,hpU⟩
    symm
    exact eq_of_subset_of_card_le (singleton_subset_iff.mpr hpS) (by rw [card_singleton]; omega)
  have hOut (x : Fin 67) (hx : x ∈ X) (hxp : x ≠ p) : x ∈ W := by
    obtain ⟨hxH,hxU⟩ := mem_sdiff.mp hx
    refine mem_erase.mpr ⟨fun h => hxU (h.symm ▸ huU),mem_sdiff.mpr ⟨hxH,?_⟩⟩
    intro hxJ
    have h : x ∈ S \ U := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hxJ,hxH⟩,hxU⟩
    rw [hSU] at h
    exact hxp (mem_singleton.mp h)
  have hEq (x : Fin 67) : bareContacts G S x = bareContacts G {p} x + bareContacts G (S ∩ U) x := by
    have h := bareContacts_partition (G := G) (I := S) (H := U) x
    rw [hSU] at h
    exact h.symm
  have hMono (x : Fin 67) : bareContacts G (S ∩ U) x ≤ bareContacts G U x :=
    card_le_card (filter_subset_filter _ inter_subset_right)
  have hqCap : bareContacts G S q ≤ 1 := by
    have hn : ¬ Bare G q p := fun h => hzp.2 ⟨q,hzq.1.symm,h.1⟩
    have h0 : bareContacts G {p} q = 0 := by simp [bareContacts,filter_singleton,hn]
    have hh := hEq q
    have hm := hMono q
    omega
  have hzCap : bareContacts G S z ≤ 1 := by
    have h1 : bareContacts G {p} z ≤ 1 := by
      change (({p} : Finset (Fin 67)).filter (Bare G z)).card ≤ 1
      simpa using card_le_card (filter_subset (Bare G z) ({p} : Finset (Fin 67)))
    have hh := hEq z
    have hm := hMono z
    omega
  have hSub : ({q,z} : Finset (Fin 67)) ⊆ W :=
    insert_subset (hOut q hq hpq.symm) (singleton_subset_iff.mpr (hOut z hz hzp.1.ne))
  have hShort := sum_le_sum_of_subset_of_nonneg (f := g) hSub (fun _ _ _ => Nat.zero_le _)
  rw [sum_pair hzq.1.ne.symm] at hShort
  have hGq : g q = 2 - bareContacts G S q := by simp [g,(mem_sdiff.mp hq).2]
  have hGz : g z = 2 - bareContacts G S z := by simp [g,(mem_sdiff.mp hz).2]
  rw [hGq,hGz] at hShort
  change d + bareRemainingExcess G H J u + (∑ y ∈ W, g y) + 10 ≤ 2 * (J ∩ U).card at hBudget
  have hd0 : d = 0 := by omega
  have hdP := single_le_sum (s := S) (f := fun x => 7 - spokes G H x)
    (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨hpJ,hpH⟩)
  change 7 - spokes G H p ≤ d at hdP
  have hpC := hSpokes p hpH
  have hp7 : spokes G H p = 7 := by omega
  have hbHi := hGrade p hpH hp7.ge
  have huZ : u ≠ z := fun he => (mem_sdiff.mp hz).2 (he ▸ huU)
  have hSubH : ({u,z} : Finset (Fin 67)) ⊆ H.filter (Bare G p) :=
    insert_subset (mem_filter.mpr ⟨huH,hpu⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,hSym hzp⟩))
  have hh := card_le_card hSubH
  rw [card_pair huZ] at hh
  change 2 ≤ bareContacts G H p at hh
  obtain ⟨he,he'⟩ := ManyHigh.bare_row_cut (G := G) (H := H) p
  rw [he'] at he
  exact ⟨by omega,hp7⟩

#print axioms noP_eight_one_pair_single_grade
end Erdos151.Order67.ThirteenHighThirteen
