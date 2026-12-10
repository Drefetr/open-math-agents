import Order67PEmptyEightOnePairIncidence

/-! No internal-pair profile survives in the eight-hub case. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_eight_one_pair_remaining_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    2 + (∑ x ∈ X, bareContacts G U x) = 8 →
    (X.filter (fun p => bareContacts G U p = 1)).card = 2 →
    (X.filter (fun p => bareContacts G U p = 2)).card = 2 → False := by
  intro U X hInc hS2 hD2
  let S := X.filter fun p => bareContacts G U p = 1
  let D := X.filter fun p => bareContacts G U p = 2
  change S.card = 2 at hS2
  change D.card = 2 at hD2
  obtain ⟨A,B,hAB,hDE⟩ := card_eq_two.mp hD2
  obtain ⟨C,E,hCE,hSE⟩ := card_eq_two.mp hS2
  obtain ⟨hAX,hA2⟩ := mem_filter.mp (show A ∈ D from hDE.symm ▸ mem_insert_self _ _)
  obtain ⟨hBX,hB2⟩ := mem_filter.mp (show B ∈ D from hDE.symm ▸ mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨hCX,hC1⟩ := mem_filter.mp (show C ∈ S from hSE.symm ▸ mem_insert_self _ _)
  obtain ⟨hEX,hE1⟩ := mem_filter.mp (show E ∈ S from hSE.symm ▸ mem_insert_of_mem (mem_singleton_self _))
  have hSome : ∃ p ∈ X, bareContacts G U p = 2 := ⟨A,hAX,hA2⟩
  obtain ⟨z,hzX,hzEq,_,_,hDrows,hAttach⟩ :=
    noP_eight_one_pair_inactive_attachment hG hNo14 hH hLow hSpokes hAlpha hP hCount hInc hSome
  have hz0 := (mem_filter.mp (show z ∈ X.filter (fun p => bareContacts G U p = 0) from
    hzEq.symm ▸ mem_singleton_self _)).2
  obtain ⟨hPure,_⟩ := noP_eight_one_pair_all_highs_pure hG hNo14 hH hLow hSpokes hAlpha hP hCount
    hInc hS2 hSome
  have hSym {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
    ⟨h.1.symm,fun ⟨v,hv₁,hv₂⟩ => h.2 ⟨v,hv₂,hv₁⟩⟩
  have hUH : U ⊆ H := filter_subset _ _
  have hOne (u : Fin 67) (hu : u ∈ U) : bareContacts G H u = 1 :=
    noP_eight_all_hubs_have_one_bare_high_contact hG hNo14 hH hLow hSpokes hAlpha hP hCount
      u (hUH hu) (mem_filter.mp hu).2
  let P := U.filter fun u => bareContacts G U u = 1
  have hP2 : P.card = 2 := noP_eight_paired_hubs_card hH hCount hOne (m := 1) hInc
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (U.filter (Bare G A)).card from by change 0 < bareContacts G U A; omega)
  obtain ⟨huU,hAu⟩ := mem_filter.mp hu
  obtain ⟨v,w,hvw,hV⟩ := card_eq_two.mp (show (U.filter (Bare G B)).card = 2 from hB2)
  obtain ⟨hvU,hBv⟩ := mem_filter.mp
    (show v ∈ U.filter (Bare G B) from hV.symm ▸ mem_insert_self _ _)
  obtain ⟨hwU,hBw⟩ := mem_filter.mp
    (show w ∈ U.filter (Bare G B) from hV.symm ▸ mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (U.filter (Bare G C)).card from by change 0 < bareContacts G U C; omega)
  obtain ⟨hcU,hCc⟩ := mem_filter.mp hc
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (U.filter (Bare G E)).card from by change 0 < bareContacts G U E; omega)
  obtain ⟨heU,hEe⟩ := mem_filter.mp he
  have hNe (p q : Fin 67) (h : bareContacts G U p ≠ bareContacts G U q) : p ≠ q :=
    fun he => h (congrArg (bareContacts G U) he)
  have hAC : A ≠ C := hNe A C (by omega)
  have hAE : A ≠ E := hNe A E (by omega)
  have hAz : A ≠ z := hNe A z (by omega)
  have hBC : B ≠ C := hNe B C (by omega)
  have hBE : B ≠ E := hNe B E (by omega)
  have hBz : B ≠ z := hNe B z (by omega)
  have hCz : C ≠ z := hNe C z (by omega)
  have hEz : E ≠ z := hNe E z (by omega)
  have hLeafNe {r s p q : Fin 67} (hr : r ∈ U) (hp : p ∈ X) (hq : q ∈ X)
      (hrp : Bare G r p) (hsq : Bare G s q) (hpq : p ≠ q) : r ≠ s := by
    intro he
    have hAdj : G.Adj r q := he.symm ▸ hsq.1
    have heq := noP_eight_spoke_bare_high_mate_unique_ordinary hG hNo14 hH hLow hSpokes hAlpha hP
      (hUH hr) (mem_filter.mp hr).2 (mem_sdiff.mp hp).1 hrp q (mem_sdiff.mp hq).1 hAdj
    exact hpq heq.symm
  have huv := hLeafNe huU hAX hBX (hSym hAu) (hSym hBv) hAB
  have huw := hLeafNe huU hAX hBX (hSym hAu) (hSym hBw) hAB
  have huc := hLeafNe huU hAX hCX (hSym hAu) (hSym hCc) hAC
  have hue := hLeafNe huU hAX hEX (hSym hAu) (hSym hEe) hAE
  have hvc := hLeafNe hvU hBX hCX (hSym hBv) (hSym hCc) hBC
  have hve := hLeafNe hvU hBX hEX (hSym hBv) (hSym hEe) hBE
  have hwc := hLeafNe hwU hBX hCX (hSym hBw) (hSym hCc) hBC
  have hwe := hLeafNe hwU hBX hEX (hSym hBw) (hSym hEe) hBE
  have hce := hLeafNe hcU hCX hEX (hSym hCc) (hSym hEe) hCE
  have hDis {p q : Fin 67} (hp : p ∈ X) (hq : q ∈ U) : p ≠ q :=
    fun he => (mem_sdiff.mp hp).2 (he.symm ▸ hq)
  let f : Fin 8 → Fin 67 := ![B,C,E,z,v,w,c,e]
  have hf : Function.Injective f := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals simp [f,hBC,hBE,hBz,hCE,hCz,hEz,hvw,hvc,hve,hwc,hwe,hce,
      (hDis hBX hvU),(hDis hBX hwU),(hDis hBX hcU),(hDis hBX heU),
      (hDis hCX hvU),(hDis hCX hwU),(hDis hCX hcU),(hDis hCX heU),
      (hDis hEX hvU),(hDis hEX hwU),(hDis hEX hcU),(hDis hEX heU),
      (hDis hzX hvU),(hDis hzX hwU),(hDis hzX hcU),(hDis hzX heU),eq_comm]
  have hfH : ∀ i, f i ∈ H := by
    intro i
    fin_cases i
    all_goals simp [f,(mem_sdiff.mp hBX).1,(mem_sdiff.mp hCX).1,(mem_sdiff.mp hEX).1,
      (mem_sdiff.mp hzX).1,hUH hvU,hUH hwU,hUH hcU,hUH heU]
  have hfU : ∀ i, f i ≠ u := by
    intro i
    fin_cases i
    all_goals simp [f,hDis hBX huU,hDis hCX huU,hDis hEX huU,hDis hzX huU,
      huv.symm,huw.symm,huc.symm,hue.symm]
  have hfA : ∀ i, f i ≠ A := by
    intro i
    fin_cases i
    all_goals simp [f,hAB.symm,hAC.symm,hAE.symm,hAz.symm,
      (hDis hAX hvU).symm,(hDis hAX hwU).symm,(hDis hAX hcU).symm,(hDis hAX heU).symm]
  have hNoX (p : Fin 67) (hp : p ∈ X) : ¬ G.Adj A p := by
    intro h
    have hb := (hPure A (mem_sdiff.mp hAX).1).2 p h
    have hpRow : p ∈ H.filter (Bare G A) := mem_filter.mpr ⟨(mem_sdiff.mp hp).1,hb⟩
    rw [(hDrows A hAX hA2).2.2] at hpRow
    exact (mem_sdiff.mp hp).2 (mem_filter.mp hpRow).1
  have hNoLeaf {x q : Fin 67} (hx : x ∈ U) (hq : q ∈ X) (hqx : Bare G q x) (hqa : q ≠ A) :
      ¬ G.Adj A x := by
    intro h
    exact hqa (noP_eight_spoke_bare_high_mate_unique_ordinary hG hNo14 hH hLow hSpokes hAlpha hP
      (hUH hx) (mem_filter.mp hx).2 (mem_sdiff.mp hq).1 (hSym hqx) A (mem_sdiff.mp hAX).1 h.symm).symm
  have hMiss : ∀ i, ¬ G.Adj A (f i) := by
    intro i
    fin_cases i
    · exact hNoX B hBX
    · exact hNoX C hCX
    · exact hNoX E hEX
    · exact hNoX z hzX
    · exact hNoLeaf hvU hBX hBv hAB.symm
    · exact hNoLeaf hwU hBX hBw hAB.symm
    · exact hNoLeaf hcU hCX hCc hAC.symm
    · exact hNoLeaf heU hEX hEe hAE.symm
  have hDT (r p : Fin 67) (hrU : r ∈ U) (hpX : p ∈ X) (hp2 : bareContacts G U p = 2) (hrp : Bare G r p) :
      ∃ J : Finset (Fin 67), J ∩ X = {p,z} ∧ G.IsIndepSet J ∧
        bareContacts G (J \ H) r = 5 ∧
        (∀ x ∈ (H \ J).erase r, (if x ∈ U then 1 else 2) ≤ bareContacts G (J ∩ H) x) ∧
        (∀ x, x ≠ r → bareContacts G J x ≤ 2) ∧
        ∀ x ∈ U, ∀ y ∈ X, y ≠ p → Bare G x y → x ∈ J := by
    obtain ⟨_,q,J,_,hqX,hq0,hJX,hk,_,hJ,hLoc,hn,ht,hrJ,hRet,_,hCut⟩ :=
      noP_eight_tight_leaf_companion hG hNo14 hH hLow hSpokes hAlpha hP hCount
        (m := 1) hInc hrU hpX hrp (show 3 ≤ 1 + bareContacts G U p by omega)
    have hqF : q ∈ X.filter (fun p => bareContacts G U p = 0) := mem_filter.mpr ⟨hqX,hq0⟩
    have hZF : X.filter (fun p => bareContacts G U p = 0) = {z} := hzEq
    rw [hZF] at hqF
    have hqz := mem_singleton.mp hqF
    subst q
    have hpJ : p ∈ J := (mem_inter.mp (show p ∈ J ∩ X from hJX.symm ▸ mem_insert_self _ _)).1
    have hCap := noP_eight_grade_nine_leaf_terminal_no_offroot hG hNo14 hLow
      (fun y hy => (hPure y hy).1.le) hJ hLoc hn ht hrJ (mem_inter.mpr ⟨hpJ,(mem_sdiff.mp hpX).1⟩) hrp hRet.ge
    have hNum : (U \ J).card = 1 + bareContacts G U p := by
      have hh := card_sdiff_add_card_inter U J
      rw [inter_comm U J,show U.card = 8 from hCount,show (J ∩ U).card = 5 from hk] at hh
      omega
    exact ⟨J,hJX,hJ,hRet,hCut,hCap,
      noP_eight_tight_hub_omissions_include_other_leaves hUH hOne hJ hpJ hpX (m := 1) hP2 hNum⟩
  have hST (r p : Fin 67) (hrU : r ∈ U) (hpX : p ∈ X) (hp1 : bareContacts G U p = 1) (hrp : Bare G r p) :
      ∃ J : Finset (Fin 67), p ∈ J ∧
        (∀ x, x ≠ r → bareContacts G J x ≤ 2) ∧
        ∀ x ∈ U, ∀ y ∈ X, bareContacts G U y = 2 → Bare G x y → x ∈ J := by
    have hpH := (mem_sdiff.mp hpX).1
    have hp8 : spokes G H p ≠ 8 := fun h => (mem_sdiff.mp hpX).2 (mem_filter.mpr ⟨hpH,h⟩)
    obtain ⟨J,hJ,hLoc,hpJ,hrJ,hn,ht,hRet,hBudget,_,hCases⟩ :=
      noP_eight_bare_mixed_leaf_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount
        (hUH hrU) (mem_filter.mp hrU).2 hpH hp8 hrp
    have hCap := noP_eight_grade_nine_leaf_terminal_no_offroot hG hNo14 hLow
      (fun y hy => (hPure y hy).1.le) hJ hLoc hn ht hrJ (mem_inter.mpr ⟨hpJ,hpH⟩) hrp hRet.ge
    have hk : (J ∩ U).card = 5 ∨ (J ∩ U).card = 6 := hCases.imp And.left And.left
    refine ⟨J,hpJ,hCap,?_⟩
    intro x hx y hy hy2 hxy
    exact noP_eight_one_pair_single_keeps_double_leaves hCount hP2 hOne hpX hpJ hp1 hrp hy hy2 hJ hk hBudget x hx hxy
  obtain ⟨J,hJX,hJ,hRet,hCut,hCap,hKeep⟩ := hDT u A huU hAX hA2 (hSym hAu)
  obtain ⟨Jb,hJbX,_,_,_,hCapB,hKeepB⟩ := hDT v B hvU hBX hB2 (hSym hBv)
  obtain ⟨Jc,hCJ,hCapC,hKeepC⟩ := hST c C hcU hCX hC1 (hSym hCc)
  obtain ⟨Je,hEJ,hCapE,hKeepE⟩ := hST e E heU hEX hE1 (hSym hEe)
  have hTargetCut (x : Fin 67) (hx : x ∈ X) (hxA : x ≠ A) (hxz : x ≠ z) :
      2 ≤ bareContacts G (J ∩ H) x := by
    have hxJ : x ∉ J := by
      intro h
      have hh : x ∈ J ∩ X := mem_inter.mpr ⟨h,hx⟩
      rw [hJX] at hh
      exact (mem_insert.mp hh).elim hxA (fun he => hxz (mem_singleton.mp he))
    have hh := hCut x (mem_erase.mpr ⟨hDis hx huU,mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,hxJ⟩⟩)
    rwa [if_neg (mem_sdiff.mp hx).2] at hh
  have hSel (i : Fin 8) (hi : i ∈ ({3,4,5,6,7} : Finset (Fin 8))) : f i ∈ J := by
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact (mem_inter.mp (show z ∈ J ∩ X from hJX.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
    · exact hKeep v hvU B hBX hAB.symm (hSym hBv)
    · exact hKeep w hwU B hBX hAB.symm (hSym hBw)
    · exact hKeep c hcU C hCX hAC.symm (hSym hCc)
    · exact hKeep e heU E hEX hAE.symm (hSym hEe)
  have hCross (i : Fin 8) (hi : i ∈ ({0,1,2} : Finset (Fin 8))) :
      2 ≤ bareContacts G (J ∩ H) (f i) := by
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact hTargetCut B hBX hAB.symm hBz
    · exact hTargetCut C hCX hAC.symm hCz
    · exact hTargetCut E hEX hAE.symm hEz
  have hSelB (i : Fin 8) (hi : i ∈ ({0,3,6,7} : Finset (Fin 8))) : f i ∈ Jb := by
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact (mem_inter.mp (show B ∈ Jb ∩ X from hJbX.symm ▸ mem_insert_self _ _)).1
    · exact (mem_inter.mp (show z ∈ Jb ∩ X from hJbX.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
    · exact hKeepB c hcU C hCX hBC.symm (hSym hCc)
    · exact hKeepB e heU E hEX hBE.symm (hSym hEe)
  have hSelC (i : Fin 8) (hi : i ∈ ({1,4,5} : Finset (Fin 8))) : f i ∈ Jc := by
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact hCJ
    · exact hKeepC v hvU B hBX hB2 (hSym hBv)
    · exact hKeepC w hwU B hBX hB2 (hSym hBw)
  have hSelE (i : Fin 8) (hi : i ∈ ({2,4,5} : Finset (Fin 8))) : f i ∈ Je := by
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact hEJ
    · exact hKeepE v hvU B hBX hB2 (hSym hBv)
    · exact hKeepE w hwU B hBX hB2 (hSym hBw)
  exact noP_eight_one_pair_named_incidence hG hNo14 hH hLow hSpokes hAlpha hP
    (hUH huU) (mem_filter.mp huU).2 (mem_sdiff.mp hAX).1 (hUH hvU) (hUH hcU) (hUH heU)
    (hSym hAu) hJ hRet hf hfH hfU hfA hMiss (fun x hx => (hPure x hx).2)
    hSel hCross hSelB hSelC hSelE (hKeepB u huU A hAX hAB (hSym hAu))
    (hKeepC u huU A hAX hA2 (hSym hAu)) (hKeepE u huU A hAX hA2 (hSym hAu))
    hCap hCapB hCapC hCapE hBv hBw (hSym (hAttach C hCX hC1)) (hSym (hAttach E hEX hE1)) hCc hEe

#print axioms noP_eight_one_pair_remaining_impossible

open Classical in
theorem noP_eight_one_pair_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let N0 := X.filter fun x => bareContacts G U x = 0
    let N1 := X.filter fun x => bareContacts G U x = 1
    let N2 := X.filter fun x => bareContacts G U x = 2
    2 + (∑ x ∈ X, bareContacts G U x) = 8 →
    ((N0.card = 2 ∧ N1.card = 0 ∧ N2.card = 3) ∨
     (N0.card = 1 ∧ N1.card = 2 ∧ N2.card = 2) ∨
     (N0.card = 0 ∧ N1.card = 4 ∧ N2.card = 1)) → False := by
  intro U X N0 N1 N2 hInc hProfiles
  have hD : ∃ p ∈ X, bareContacts G U p = 2 := by
    have hp : 0 < N2.card := by rcases hProfiles with h | h | h <;> omega
    obtain ⟨p,hp⟩ := card_pos.mp hp
    exact ⟨p,(mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  have h1 : N0.card = 1 :=
    noP_eight_one_pair_inactive_unique hG hNo14 hH hLow hSpokes hAlpha hP hCount hInc hD
  have hPair : N1.card = 2 ∧ N2.card = 2 := by rcases hProfiles with h | h | h <;> omega
  exact noP_eight_one_pair_remaining_impossible hG hNo14 hH hLow hSpokes hAlpha hP hCount hInc hPair.1 hPair.2

#print axioms noP_eight_one_pair_impossible
end Erdos151.Order67.ThirteenHighThirteen
