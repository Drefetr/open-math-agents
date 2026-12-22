import Order67PEmptyEightZeroPairNonbareNamedRest
import Order67PEmptyEightZeroPairNonbareFirstRoot
import Order67PEmptyEightZeroPairNonbareFinish

/-! Exclusion of the nonbare singleton-centre profile. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_eight_zero_pair_nonbare_singles_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {D E : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    (∀ u ∈ U, bareContacts G H u = 1) →
    (∀ u ∈ U, ∀ v ∈ U, ¬Bare G u v) →
    D ∈ X → E ∈ X → D ≠ E → ¬Bare G D E →
    bareContacts G U D = 1 → bareContacts G U E = 1 →
    (∀ p ∈ X, p ≠ D → p ≠ E → bareContacts G U p = 2) → False := by
  intro U X hOne hNo hD hE hDE hNonbare hD1 hE1 hDouble
  let F := fun p => U.filter (Bare G p)
  have hUH : U ⊆ H := filter_subset _ _
  have hSym {s t : Fin 67} (h : Bare G s t) : Bare G t s :=
    ⟨h.1.symm,fun ⟨z,hzt,hzs⟩ => h.2 ⟨z,hzs,hzt⟩⟩
  obtain ⟨d,hdF⟩ := card_eq_one.mp (show (F D).card = 1 from hD1)
  obtain ⟨e,heF⟩ := card_eq_one.mp (show (F E).card = 1 from hE1)
  obtain ⟨hdU,hDd⟩ := mem_filter.mp (show d ∈ F D from hdF.symm ▸ mem_singleton_self _)
  obtain ⟨heU,hEe⟩ := mem_filter.mp (show e ∈ F E from heF.symm ▸ mem_singleton_self _)
  have hLeafE : H.filter (Bare G e) = {E} := by
    have hSub : {E} ⊆ H.filter (Bare G e) :=
      singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_sdiff.mp hE).1,hSym hEe⟩)
    exact (eq_of_subset_of_card_le hSub (by rw [card_singleton]; exact (hOne e heU).le)).symm
  obtain ⟨hDH,hDU⟩ := mem_sdiff.mp hD
  obtain ⟨hEH,hEU⟩ := mem_sdiff.mp hE
  have hNoPair (s : Fin 67) (hs : s ∈ U) (t : Fin 67) (ht : t ∈ U) (_ : s ≠ t) : ¬Bare G s t :=
    hNo s hs t ht
  obtain ⟨J,a,x,A,L,hJ,_,_,hdOmit,_,_,_,_,hDec,hda,hde,hdx,hae,hax,hex,hAvoid,
      hEx,heJ,hxJ,hL,hAH,hAU,_,hAa,hAx,_⟩ :=
    zero_pair_nonbare_first_d_root_construct hG hNo14 hH hLow hSpokes hAlpha hP rfl hCount
      hNoPair hOne hDH hDU hdU hDd hdF hEH hEU heU hEe hDE heF hLeafE hNonbare hDouble
  change U = ({d,a,e,x} : Finset (Fin 67)) ∪ L at hDec
  have hAX : A ∈ X := mem_sdiff.mpr ⟨hAH,hAU⟩
  have hxU : x ∈ U := hDec.symm ▸ (by simp : x ∈ ({d,a,e,x} : Finset (Fin 67)) ∪ L)
  have haU : a ∈ U := hDec.symm ▸ (by simp : a ∈ ({d,a,e,x} : Finset (Fin 67)) ∪ L)
  have hxa : x ≠ a := fun h => hax h.symm
  have hAD : A ≠ D := by
    intro h
    have hm : a ∈ F D := mem_filter.mpr ⟨haU,h ▸ hAa⟩
    rw [hdF] at hm
    exact hda (mem_singleton.mp hm).symm
  have hAE : A ≠ E := by
    intro h
    have hm : a ∈ F E := mem_filter.mpr ⟨haU,h ▸ hAa⟩
    rw [heF] at hm
    exact hae (mem_singleton.mp hm)
  obtain ⟨B,C,b₁,b₂,c₁,c₂,hX,hCenters,hUProfile,hCoreB,hCoreC,hCoreD,_,hBb₁,hBb₂,hCc₁,hCc₂⟩ :=
    zero_pair_named_remaining_doubles hUH hH hCount hOne hNo hAX hD hE hAD hAE hDE
      (mem_filter.mpr ⟨hxU,hAx⟩) (mem_filter.mpr ⟨haU,hAa⟩)
      (mem_filter.mpr ⟨hdU,hDd⟩) (mem_filter.mpr ⟨heU,hEe⟩) hxa hDouble
  have hxA : x ∈ H.filter (Bare G A) := mem_filter.mpr ⟨hUH hxU,hAx⟩
  have haA : a ∈ H.filter (Bare G A) := mem_filter.mpr ⟨hUH haU,hAa⟩
  have hDX : D ≠ x := fun h => hDU (h.symm ▸ hxU)
  have hDA : D ≠ a := fun h => hDU (h.symm ▸ haU)
  have hEX : E ≠ x := fun h => hEU (h.symm ▸ hxU)
  have hEA : E ≠ a := fun h => hEU (h.symm ▸ haU)
  refine zero_pair_nonbare_single_centers_finish hG hNo14 hH hLow hSpokes hAlpha hP hDec hCount
    hda hde hdx hae hax hex hAvoid ⟨hEx,heJ,hxJ,hL⟩ (hUH hdU) hdOmit hJ hAx hAa hAH hAU ?_
  intro Jx hJx hLoc hAJ hxOmit hn ht hRet hSlack
  exact zero_pair_nonbare_22211_second_root_k5_excluded hNonbare hG hNo14 hH hLow hSpokes hAlpha hP hCount
    rfl hX hUProfile hxa hCoreB hCoreC hCoreD hCenters hOne hNoPair hAx hAa
    hBb₁ hBb₂ hCc₁ hCc₂ hDd hEe hdF heF hAU hDH hDU hAD.symm hDE hEH hEU hAE.symm hDE.symm
    hxA haA hxa hDX hDA hEX hEA ⟨hJx,hLoc,hAJ,hxOmit,hn,ht,hRet,hSlack⟩

#print axioms noP_eight_zero_pair_nonbare_singles_impossible
end Erdos151.Order67.ThirteenHighThirteen
