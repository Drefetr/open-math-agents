import Order67PEmptyEightMixedMatching
import Order67PEmptyEightMixedFourStars

/-! In a four-double-star topology, the leaf terminal omits exactly its pair. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_eight_four_star_terminal_omits_just_its_pair
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8)
    (hOne : ∀ u ∈ H, spokes G H u = 8 → bareContacts G H u = 1)
    (hNoPair : ∀ a ∈ H, spokes G H a = 8 → ∀ b ∈ H,
      spokes G H b = 8 → ¬ Bare G a b)
    (hProfile : ∀ x ∈ H \ H.filter (fun y => spokes G H y = 8),
      bareContacts G (H.filter (fun y => spokes G H y = 8)) x = 0 ∨
      bareContacts G (H.filter (fun y => spokes G H y = 8)) x = 2)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ H) (hv8 : spokes G H v ≠ 8)
    (huv : Bare G u v)
    (hvDegree : bareContacts G (H.filter (fun y => spokes G H y = 8)) v = 2) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧
      v ∈ J ∧ u ∉ J ∧ J.card = 12 ∧
      bareContacts G (J \ H) u = 5 ∧ (J ∩ H).card = 7 ∧
      (J ∩ H.filter (fun y => spokes G H y = 8)).card = 6 ∧
      H.filter (fun y => spokes G H y = 8) \ J =
        (H.filter (fun y => spokes G H y = 8)).filter (Bare G v) := by
  let U := H.filter (fun y => spokes G H y = 8)
  let X := H \ U
  have bareSymm {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm,by
      rintro ⟨z,hzb,hza⟩
      exact h.2 ⟨z,hza,hzb⟩⟩
  have hUcard : U.card = 8 := hCount
  have hUH : U ⊆ H := filter_subset _ _
  have huU : u ∈ U := mem_filter.mpr ⟨hu,hu8⟩
  have hvX : v ∈ X := mem_sdiff.mpr ⟨hv,fun h => hv8 (mem_filter.mp h).2⟩
  have hOneU : ∀ a ∈ U, bareContacts G H a = 1 := fun a ha =>
    hOne a (mem_filter.mp ha).1 (mem_filter.mp ha).2
  obtain ⟨J,hJ,hLocal,hvJ,huJ,hJcard,hJH,hRet,hSlack,_,hCases⟩ :=
    noP_eight_bare_mixed_leaf_terminal hG hNo14 hH hLow hSpokes hAlpha hP
      hCount hu hu8 hv hv8 huv
  have hUomitCount : (U \ J).card = 8 - (J ∩ U).card := by
    have h := card_sdiff_add_card_inter U J
    rw [inter_comm U J,hUcard] at h
    omega
  have hPair : U.filter (Bare G v) ⊆ U \ J := by
    intro x hx
    obtain ⟨hxU,hxv⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨hxU,fun hxJ => hJ hvJ hxJ hxv.1.ne hxv.1⟩
  have hPairCard : (U.filter (Bare G v)).card = 2 := by
    change bareContacts G U v = 2
    exact hvDegree
  have hUzero (a : Fin 67) (ha : a ∈ U) : bareContacts G U a = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro b hb
    exact hNoPair a (mem_filter.mp ha).1 (mem_filter.mp ha).2 b
      (mem_filter.mp (mem_filter.mp hb).1).1
      (mem_filter.mp (mem_filter.mp hb).1).2 (mem_filter.mp hb).2
  have hUniqueHigh (a : Fin 67) (ha : a ∈ U) {b c : Fin 67}
      (hb : b ∈ H) (hc : c ∈ H)
      (hab : Bare G a b) (hac : Bare G a c) : b = c := by
    have hCard : (H.filter (Bare G a)).card = 1 := by
      simpa [bareContacts] using hOneU a ha
    have hbMem : b ∈ H.filter (Bare G a) := mem_filter.mpr ⟨hb,hab⟩
    have hcMem : c ∈ H.filter (Bare G a) := mem_filter.mpr ⟨hc,hac⟩
    have hSub : ({b,c} : Finset (Fin 67)) ⊆ H.filter (Bare G a) := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hbMem
      · exact hcMem
    by_contra hne
    have hpair : ({b,c} : Finset (Fin 67)).card = 2 := by
      rw [card_pair hne]
    have hle := card_le_card hSub
    rw [hpair,hCard] at hle
    omega
  rcases hCases with ⟨hk5,_⟩ | ⟨hk6,_,_,_⟩
  · have hSat := noP_eight_mixed_five_saturates hk5 hSlack
    have hOmit3 : (U \ J).card = 3 := by rw [hUomitCount,hk5]
    have huV : u ∈ U.filter (Bare G v) := mem_filter.mpr ⟨huU,bareSymm huv⟩
    have hwExists : ∃ w ∈ U.filter (Bare G v), w ≠ u := by
      have hEraseCard : ((U.filter (Bare G v)).erase u).card = 1 := by
        simp [card_erase_of_mem huV,hPairCard]
      obtain ⟨w,hw⟩ := card_pos.mp (by omega : 0 < ((U.filter (Bare G v)).erase u).card)
      exact ⟨w,(mem_erase.mp hw).2,(mem_erase.mp hw).1⟩
    obtain ⟨w,hwPair,hwu⟩ := hwExists
    have hwOmit : w ∈ U \ J := by
      have hwU := (mem_filter.mp hwPair).1
      have hwv := (mem_filter.mp hwPair).2
      exact mem_sdiff.mpr ⟨hwU,fun hwJ => hJ hvJ hwJ hwv.1.ne hwv.1⟩
    have hExtra : ∃ q ∈ U \ J, q ∉ U.filter (Bare G v) := by
      by_contra! hn
      have hSub : U \ J ⊆ U.filter (Bare G v) := fun q hq =>
        mem_filter.mpr ⟨(mem_sdiff.mp hq).1,(mem_filter.mp (hn q hq)).2⟩
      have hle := card_le_card hSub
      rw [hOmit3,hPairCard] at hle
      omega
    obtain ⟨q,hqO,hqNotPair⟩ := hExtra
    have hqNeU : q ≠ u := by
      intro heq
      subst q
      exact hqNotPair huV
    have hqNeW : q ≠ w := by
      intro heq
      subst q
      exact hqNotPair hwPair
    have hqU : q ∈ U := (mem_sdiff.mp hqO).1
    have hqW : q ∈ (H \ J).erase u := mem_erase.mpr
      ⟨hqNeU,mem_sdiff.mpr ⟨hUH hqU,(mem_sdiff.mp hqO).2⟩⟩
    have hqCross := hSat.2 q hqW
    have hqOne : 1 ≤ bareContacts G (J ∩ H) q := by
      have hq8 := (mem_filter.mp hqU).2
      rw [if_pos hq8] at hqCross
      exact hqCross
    have hqSelectedPos : 0 < bareContacts G (J ∩ H) q := by omega
    have hqSelectedFilterPos :
        0 < ((J ∩ H).filter (Bare G q)).card := by
      simpa [bareContacts] using hqSelectedPos
    obtain ⟨z,hz⟩ := card_pos.mp hqSelectedFilterPos
    have hzJH := mem_inter.mp (mem_filter.mp hz).1
    have hqz : Bare G q z := (mem_filter.mp hz).2
    have hXone : bareContacts G X q = 1 := by
      have hPart := bareContacts_partition (G := G) (I := H) (H := U) q
      rw [inter_eq_right.mpr hUH] at hPart
      have hXeq : X = H \ U := rfl
      rw [← hXeq] at hPart
      change bareContacts G X q + bareContacts G U q = bareContacts G H q at hPart
      rw [hUzero q hqU,hOneU q hqU] at hPart
      omega
    have hXpos : 0 < bareContacts G X q := by omega
    have hXfilterPos : 0 < (X.filter (Bare G q)).card := by
      simpa [bareContacts] using hXpos
    obtain ⟨y,hy⟩ := card_pos.mp hXfilterPos
    have hyX : y ∈ X := (mem_filter.mp hy).1
    have hqy : Bare G q y := (mem_filter.mp hy).2
    have hyH : y ∈ H := (mem_sdiff.mp hyX).1
    have hyEqZ : y = z := by
      have hRev : Bare G q z := hqz
      exact hUniqueHigh q hqU hyH hzJH.2 hqy hRev
    have hyJ : y ∈ J := by rw [hyEqZ]; exact hzJH.1
    have hyNeV : y ≠ v := by
      intro heq
      have hqv : Bare G q v := by simpa [heq] using hqy
      exact hqNotPair (mem_filter.mpr ⟨hqU,bareSymm hqv⟩)
    have hYdeg : bareContacts G U y = 2 := by
      rcases hProfile y hyX with hzero | htwo
      · have hpos : 0 < bareContacts G U y :=
          card_pos.mpr ⟨q,mem_filter.mpr ⟨hqU,bareSymm hqy⟩⟩
        rw [hzero] at hpos
        exact False.elim (Nat.not_lt_zero _ hpos)
      · exact htwo
    have hSecond : ∃ q' ∈ U.filter (Bare G y), q' ≠ q := by
      have hCard : (U.filter (Bare G y)).card = 2 := by
        simpa [bareContacts] using hYdeg
      have hqMem : q ∈ U.filter (Bare G y) := mem_filter.mpr ⟨hqU,bareSymm hqy⟩
      have hErase : ((U.filter (Bare G y)).erase q).card = 1 := by
        rw [card_erase_of_mem hqMem,hCard]
      obtain ⟨q',hq'⟩ := card_pos.mp (by omega : 0 < ((U.filter (Bare G y)).erase q).card)
      exact ⟨q',(mem_erase.mp hq').2,(mem_erase.mp hq').1⟩
    obtain ⟨q',hq'Pair,hq'q⟩ := hSecond
    have hq'NotJ : q' ∉ J := by
      intro hq'J
      have hBare := (mem_filter.mp hq'Pair).2
      exact hJ hyJ hq'J hBare.1.ne hBare.1
    have hq'NePair : q' ∉ U.filter (Bare G v) := by
      intro hmem
      have hBareV := (mem_filter.mp hmem).2
      have hq'High := (mem_filter.mp hq'Pair).2
      have hq'H := (mem_filter.mp hq'Pair).1
      have hq'Verify := hUniqueHigh q' hq'H hv hyH (bareSymm hBareV) (bareSymm hq'High)
      exact hyNeV (hq'Verify.symm)
    have hq'NeU : q' ≠ u := by
      intro heq
      subst q'
      have hEq := hUniqueHigh u huU hv hyH huv (bareSymm (mem_filter.mp hq'Pair).2)
      exact hyNeV hEq.symm
    have hq'NeW : q' ≠ w := by
      intro heq
      subst q'
      have hEq := hUniqueHigh w (mem_filter.mp hwPair).1 hv hyH
        (bareSymm (mem_filter.mp hwPair).2) (bareSymm (mem_filter.mp hq'Pair).2)
      exact hyNeV hEq.symm
    have hQuadCard : ({u,w,q,q'} : Finset (Fin 67)).card = 4 := by
      have hqTail : ({q,q'} : Finset (Fin 67)).card = 2 := by
        rw [card_pair hq'q.symm]
      have hwOutside : w ∉ ({q,q'} : Finset (Fin 67)) := by
        simp only [mem_insert,mem_singleton]
        intro heq
        rcases heq with heq | heq
        · exact hqNeW heq.symm
        · exact hq'NeW heq.symm
      have huOutside : u ∉ ({w,q,q'} : Finset (Fin 67)) := by
        simp only [mem_insert,mem_singleton]
        intro heq
        rcases heq with heq | heq
        · exact hwu heq.symm
        · rcases heq with heq | heq
          · exact hqNeU heq.symm
          · exact hq'NeU heq.symm
      have hTail : ({w,q,q'} : Finset (Fin 67)).card = 3 := by
        rw [card_insert_of_notMem hwOutside,hqTail]
      rw [card_insert_of_notMem huOutside,hTail]
    have hQuadSub : ({u,w,q,q'} : Finset (Fin 67)) ⊆ U \ J := by
      intro a ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl | ha
      · exact mem_sdiff.mpr ⟨huU,huJ⟩
      · rcases ha with rfl | ha
        · exact hwOmit
        · rcases ha with rfl | ha
          · exact hqO
          · obtain rfl := ha
            exact mem_sdiff.mpr ⟨(mem_filter.mp hq'Pair).1,hq'NotJ⟩
    have hle := card_le_card hQuadSub
    rw [hQuadCard,hOmit3] at hle
    omega
  · have hK : (J ∩ U).card = 6 := hk6
    have hOmit2 : (U \ J).card = 2 := by rw [hUomitCount,hk6]
    have hEq : U \ J = U.filter (Bare G v) :=
      (eq_of_subset_of_card_le hPair (by rw [hPairCard,hOmit2])).symm
    exact ⟨J,hJ,hLocal,hvJ,huJ,hJcard,hRet,hJH,hK,hEq⟩

#print axioms noP_eight_four_star_terminal_omits_just_its_pair

end Erdos151.Order67.ThirteenHighThirteen
