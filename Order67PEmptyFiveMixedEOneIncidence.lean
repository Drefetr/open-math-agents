import Order67PEmptyFiveMixedEOneArithmetic
import Order67PEmptyFiveMixedEOneTopology

/-! The discarded-spoke obstruction for the five-hub one-exceptional case. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_five_mixed_one_exceptional_low_caps_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 5) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    (∃ u ∈ U, ∃ p ∈ X, Bare G u p) →
    (U.filter (fun x => bareDegree G x = 8)).card = 1 →
    (∀ u ∈ U, ∀ p ∈ X, Bare G u p →
      ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ p ∈ J ∧ u ∉ J ∧
        (J ∩ U).card = 4 ∧ bareContacts G (J \ H) u = 5 ∧
        ∀ y ∉ H, y ∉ J → bareContacts G J y ≤ 2) →
    False := by
  intro U X hMixed he hTerm
  have hU5 : U.card = 5 := hCount
  obtain ⟨z,hzU,_,_,hLeaves,_⟩ := noP_five_mixed_one_exceptional_topology hG hNo14 hH hLow
    hSpokes hAlpha hP hCount hMixed he
  have hKeep {u : Fin 67} {J : Finset (Fin 67)} (hu : u ∈ U) (huJ : u ∉ J)
      (hJU : (J ∩ U).card = 4) : U.erase u ⊆ J := by
    have hh : J ∩ U = U.erase u := by
      apply eq_of_subset_of_card_le
      · exact fun x hx => mem_erase.mpr
          ⟨fun he => huJ (he ▸ (mem_inter.mp hx).1),(mem_inter.mp hx).2⟩
      · rw [card_erase_of_mem hu,hU5,hJU]
    exact hh ▸ inter_subset_left
  have hCap (d : Fin 67) (hd : d ∉ H) : (U.filter (fun w => Bare G w d)).card ≤ 2 := by
    by_contra! hn
    let A := U.filter fun w => Bare G w d
    have hThree : 3 ≤ A.card := hn
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (A.erase a).card by rw [card_erase_of_mem ha]; omega)
    obtain ⟨c,hc⟩ := card_pos.mp (show 0 < ((A.erase a).erase b).card by
      rw [card_erase_of_mem hb,card_erase_of_mem ha]
      omega)
    let B := ({a,b,c} : Finset (Fin 67))
    have hba := ne_of_mem_erase hb
    have hcb := ne_of_mem_erase hc
    have hca := ne_of_mem_erase (mem_of_mem_erase hc)
    have hB3 : B.card = 3 := by
      rw [card_insert_of_notMem (by simp [hba.symm,hca.symm]),card_pair hcb.symm]
    have hBA : B ⊆ A := insert_subset ha (insert_subset (mem_of_mem_erase hb)
      (singleton_subset_iff.mpr (mem_of_mem_erase (mem_of_mem_erase hc))))
    have hBU : B ⊆ U := hBA.trans (filter_subset _ _)
    have hO : 0 < ((U \ B).erase z).card := by
      have hh : (U \ B).card = 2 := by rw [card_sdiff_of_subset hBU,hU5,hB3]
      by_cases h : z ∈ U \ B
      · rw [card_erase_of_mem h,hh]
        decide
      · rw [erase_eq_of_notMem h,hh]
        decide
    obtain ⟨s,hs⟩ := card_pos.mp hO
    obtain ⟨hsz,hsU,hsB⟩ := (mem_erase.mp hs).imp_right mem_sdiff.mp
    obtain ⟨p,hp,hsp,_⟩ := (hLeaves s hsU hsz).2.2
    obtain ⟨J,hJ,_,hsJ,hJU,_,hNoExcess⟩ := hTerm s hsU p hp hsp
    have hBJ (x : Fin 67) (hx : x ∈ B) : x ∈ J :=
      hKeep hsU hsJ hJU (mem_erase.mpr ⟨fun h => hsB (h ▸ hx),hBU hx⟩)
    have hBareSym {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
      ⟨h.1.symm,fun ⟨v,hv₁,hv₂⟩ => h.2 ⟨v,hv₂,hv₁⟩⟩
    have haB : a ∈ B := mem_insert_self _ _
    have hdJ : d ∉ J := fun h =>
      hJ (hBJ a haB) h (mem_filter.mp ha).2.1.ne (mem_filter.mp ha).2.1
    have hBrow : B ⊆ J.filter (Bare G d) := fun x hx =>
      mem_filter.mpr ⟨hBJ x hx,hBareSym (mem_filter.mp (hBA hx)).2⟩
    have hh := card_le_card hBrow
    rw [hB3] at hh
    change 3 ≤ bareContacts G J d at hh
    have he := hNoExcess d hd hdJ
    omega
  obtain ⟨u,hu,p,hp,hup⟩ := hMixed
  obtain ⟨J,hJ,hpJ,huJ,hJU,hRet,_⟩ := hTerm u hu p hp hup
  have ⟨huH,hu8⟩ := mem_filter.mp hu
  have hpH := (mem_sdiff.mp hp).1
  let C := (lows H).filter (Bare G u)
  let D := C \ J
  have hC8 : C.card = 8 := hu8
  have hD3 : D.card = 3 := by
    have hh := card_sdiff_add_card_inter C J
    have he : C ∩ J = (J \ H).filter (Bare G u) := by
      ext x
      simp only [C,lows,mem_inter,mem_filter,mem_sdiff,mem_univ,true_and]
      tauto
    rw [he,hC8] at hh
    change D.card + bareContacts G (J \ H) u = 8 at hh
    omega
  refine eOne_five_leaf_incidence_impossible U D u (Bare G) hU5 hu hD3 ?_ ?_ ?_
  · exact fun d hd => (mem_filter.mp (mem_sdiff.mp hd).1).2
  · intro w hw hwu
    have hwJ := hKeep hu huJ hJU (mem_erase.mpr ⟨hwu,hw⟩)
    have hwH := (mem_filter.mp hw).1
    have hwp : w ≠ p := fun he => (mem_sdiff.mp hp).2 (he ▸ hw)
    have hMeet : ∃ d ∈ C, G.Adj w d := by
      by_contra! hMiss
      have hClique := noP_highs_missing_eight_low_spokes_form_clique hG hNo14 hH
        hLow hSpokes hAlpha hP huH hu8
      have hpM : p ∈ H.filter (fun x => x ≠ u ∧ ∀ d ∈ C, ¬ G.Adj x d) :=
        mem_filter.mpr ⟨hpH,hup.1.ne.symm,fun d hd h => hup.2 ⟨d,(mem_filter.mp hd).2.1.symm,h.symm⟩⟩
      have hwM : w ∈ H.filter (fun x => x ≠ u ∧ ∀ d ∈ C, ¬ G.Adj x d) :=
        mem_filter.mpr ⟨hwH,hwu,hMiss⟩
      exact hJ hwJ hpJ hwp (hClique w hwM p hpM hwp)
    obtain ⟨d,hdC,hwd⟩ := hMeet
    have hdH : d ∉ H := (mem_sdiff.mp (mem_filter.mp hdC).1).2
    have hdJ : d ∉ J := fun h => hJ hwJ h hwd.ne hwd
    exact ⟨d,mem_sdiff.mpr ⟨hdC,hdJ⟩,
      noP_eight_spoke_low_purity hG hNo14 hH hLow hSpokes hAlpha hP
        w hwH (mem_filter.mp hw).2 d hdH hwd⟩
  · exact fun d hd => hCap d (mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp hd).1).1).2

#print axioms noP_five_mixed_one_exceptional_low_caps_impossible
end Erdos151.Order67.ThirteenHighThirteen
