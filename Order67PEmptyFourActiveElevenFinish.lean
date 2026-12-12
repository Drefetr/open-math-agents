import Order67PEmptyFourActiveElevenOneLeaf
import Order67PEmptyFourSixInactiveConflict
import Order67PEmptySevenMixedPair

/-! No grade-eleven high can be the parent of a mixed bare leaf. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_four_no_active_eleven
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8) (hv : v ∈ H) (huv : Bare G u v)
    (hv11 : bareDegree G v = 11) :
    False := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  let K := X.filter fun x => ∀ y ∈ U, ¬ G.Adj x y
  obtain ⟨hv5,hAll9,J,hJ,_,hvJ,huJ,hn,ht,hr,hk,hOthers,hCut,_⟩ :=
    noP_four_active_eleven_leaf_profile hG hNo14 hH hLow hSpokes hAlpha hP hCount hu hu8 hv huv hv11
  let S := J ∩ H
  let T := J ∩ U
  have hvOne := noP_four_active_eleven_one_leaf hG hNo14 hH hLow hSpokes hAlpha hP hCount hu hu8 hv huv hv11
  change bareContacts G U v = 1 at hvOne
  have hU4 : U.card = 4 := hCount
  have hk2 : T.card = 2 := hk
  have huU : u ∈ U := mem_filter.mpr ⟨hu,hu8⟩
  have hv8 : spokes G H v ≠ 8 := by
    intro h
    have hh := noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP hv h
    omega
  have hvX : v ∈ X := mem_sdiff.mpr ⟨hv,fun h => hv8 (mem_filter.mp h).2⟩
  have hvT : v ∈ J ∩ X := mem_inter.mpr ⟨hvJ,hvX⟩
  have hSymm {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm,fun ⟨w,hw1,hw2⟩ => h.2 ⟨w,hw2,hw1⟩⟩
  obtain ⟨hUInd,f,hf⟩ := noP_four_grade_nine_hub_parents hG hNo14 hH hLow hSpokes hAlpha hP hCount
  have hF (l : Fin 67) (hl : l ∈ U) := hf l hl (hAll9 l hl)
  have hfu : f u = v := (hF u huU).2.2 v hv huv.1 |>.symm
  let O := (U \ J).erase u
  have hO1 : O.card = 1 := by
    have hh := card_sdiff_add_card_inter U J
    rw [inter_comm U J,hU4,show (J ∩ U).card = 2 from hk2] at hh
    change ((U \ J).erase u).card = 1
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨huU,huJ⟩)]
    omega
  obtain ⟨z,hOz⟩ := card_eq_one.mp hO1
  have hzO : z ∈ O := hOz.symm ▸ mem_singleton_self _
  obtain ⟨hzu,hzU,hzJ⟩ := (mem_erase.mp hzO).imp_right mem_sdiff.mp
  have hOeq : U \ J = {u,z} := by
    rw [←insert_erase (mem_sdiff.mpr ⟨huU,huJ⟩)]
    change insert u O = _
    rw [hOz]
  let a := f z
  obtain ⟨haX,hza,hzaUnique⟩ := hF z hzU
  change a ∈ X at haX
  have haH := (mem_sdiff.mp haX).1
  have haJ : a ∈ J := by
    have hh := hCut z (mem_erase.mpr ⟨hzu,mem_sdiff.mpr ⟨(mem_filter.mp hzU).1,hzJ⟩⟩)
    rw [if_pos hzU] at hh
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((J ∩ H).filter (Bare G z)).card by
      change 0 < bareContacts G (J ∩ H) z; omega)
    obtain ⟨⟨hxJ,hxH⟩,hzx⟩ := (mem_filter.mp hx).imp_left mem_inter.mp
    change f z ∈ J
    exact (hzaUnique x hxH hzx.1) ▸ hxJ
  have hav : a ≠ v := by
    intro he
    have hzv : Bare G z v := he ▸ hza
    have hSub : ({u,z} : Finset (Fin 67)) ⊆ U.filter (Bare G v) :=
      insert_subset (mem_filter.mpr ⟨huU,hSymm huv⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨hzU,hSymm hzv⟩))
    have hh := card_le_card hSub
    rw [card_pair hzu.symm] at hh
    change 2 ≤ bareContacts G U v at hh
    omega
  have haT : a ∈ J ∩ X := mem_inter.mpr ⟨haJ,haX⟩
  obtain ⟨ha10,ha7⟩ := hOthers a (mem_erase.mpr ⟨hav,haT⟩)
  have hX3 : (J ∩ X).card = 3 := by
    have hh := card_sdiff_add_card_inter S U
    have he : S ∩ U = T := by ext x; simp only [S,T,U,mem_inter,mem_filter]; tauto
    have he' : S \ U = J ∩ X := by ext x; simp [S,X,and_assoc]
    rw [he,he',hk2,show S.card = 5 from ht] at hh
    omega
  obtain ⟨b,hbEq⟩ := card_eq_one.mp (show (((J ∩ X).erase v).erase a).card = 1 by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hav,haT⟩),card_erase_of_mem hvT,hX3])
  have hbE : b ∈ ((J ∩ X).erase v).erase a := hbEq.symm ▸ mem_singleton_self _
  obtain ⟨hba,hbv,hbT⟩ := (mem_erase.mp hbE).imp_right mem_erase.mp
  obtain ⟨hbJ,hbX⟩ := mem_inter.mp hbT
  have hbH := (mem_sdiff.mp hbX).1
  obtain ⟨hb10,hb7⟩ := hOthers b (mem_erase.mpr ⟨hbv,hbT⟩)
  have hXeq : J ∩ X = {v,a,b} := by
    rw [←insert_erase hvT,←insert_erase (mem_erase.mpr ⟨hav,haT⟩),hbEq]
  obtain ⟨l₁,l₂,hl,hLeq⟩ := card_eq_two.mp hk2
  have hl₁T : l₁ ∈ T := hLeq.symm ▸ mem_insert_self _ _
  have hl₂T : l₂ ∈ T := hLeq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have hUeq : U = {u,z,l₁,l₂} := by
    have hSplit : U = (U \ J) ∪ T := by ext x; simp only [T,mem_union,mem_sdiff,mem_inter]; tauto
    rw [hSplit,hOeq,hLeq]
    ext x
    simp only [mem_union,mem_insert,mem_singleton]
    tauto
  let q₁ := f l₁
  let q₂ := f l₂
  have hl₁U := (mem_inter.mp hl₁T).2
  have hl₂U := (mem_inter.mp hl₂T).2
  have hq₁X : q₁ ∈ X := (hF l₁ hl₁U).1
  have hq₂X : q₂ ∈ X := (hF l₂ hl₂U).1
  have hq₁J : q₁ ∉ J := fun h => hJ (mem_inter.mp hl₁T).1 h
    (hF l₁ hl₁U).2.1.1.ne (hF l₁ hl₁U).2.1.1
  have hq₂J : q₂ ∉ J := fun h => hJ (mem_inter.mp hl₂T).1 h
    (hF l₂ hl₂U).2.1.1.ne (hF l₂ hl₂U).2.1.1
  have hActive (x : Fin 67) (hx : x ∈ H) (l : Fin 67) (hlU : l ∈ U) (hxl : G.Adj x l) :
      x ∈ ({v,a,q₁,q₂} : Finset (Fin 67)) := by
    have hEq : x = f l := (hF l hlU).2.2 x hx hxl.symm
    rw [hUeq] at hlU
    simp only [mem_insert,mem_singleton] at hlU
    rcases hlU with he | he | he | he
    · rw [hEq,he,hfu]; simp
    · rw [hEq,he]; change a ∈ _; simp
    · rw [hEq,he]; change q₁ ∈ _; simp
    · rw [hEq,he]; change q₂ ∈ _; simp
  have hAct (x : Fin 67) (hx : x ∈ ({v,a,q₁,q₂} : Finset (Fin 67))) :
      x ∈ X ∧ ∃ l ∈ U, G.Adj x l := by
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with he | he | he | he
    · exact ⟨he ▸ hvX,u,huU,he ▸ huv.1.symm⟩
    · exact ⟨he ▸ haX,z,hzU,he ▸ hza.1.symm⟩
    · exact ⟨he ▸ hq₁X,l₁,hl₁U,he ▸ (hF l₁ hl₁U).2.1.1.symm⟩
    · exact ⟨he ▸ hq₂X,l₂,hl₂U,he ▸ (hF l₂ hl₂U).2.1.1.symm⟩
  have hKX : K ⊆ X := filter_subset _ _
  have hXK : X \ K = {v,a,q₁,q₂} := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxX,hxK⟩ := mem_sdiff.mp hx
      have hn : ¬ (∀ l ∈ U, ¬ G.Adj x l) := fun h => hxK (mem_filter.mpr ⟨hxX,h⟩)
      push Not at hn
      obtain ⟨l,hlU,hxl⟩ := hn
      exact hActive x (mem_sdiff.mp hxX).1 l hlU hxl
    · intro hx
      obtain ⟨hxX,l,hlU,hxl⟩ := hAct x hx
      exact mem_sdiff.mpr ⟨hxX,fun he => (mem_filter.mp he).2 l hlU hxl⟩
  have hbK : b ∈ K := by
    apply mem_filter.mpr
    refine ⟨hbX,?_⟩
    intro l hlU hbl
    have hh := hActive b hbH l hlU hbl
    simp only [mem_insert,mem_singleton] at hh
    rcases hh with he | he | he | he
    · exact hbv he
    · exact hba he
    · exact hq₁J (he ▸ hbJ)
    · exact hq₂J (he ▸ hbJ)
  have hX9 : X.card = 9 := by
    change (H \ U).card = 9
    rw [card_sdiff_of_subset (filter_subset _ _),hH,hU4]
  have hKPart := card_sdiff_add_card_eq_card hKX
  rw [hXK,hX9] at hKPart
  have hvq₁ : v ≠ q₁ := fun h => hq₁J (h ▸ hvJ)
  have hvq₂ : v ≠ q₂ := fun h => hq₂J (h ▸ hvJ)
  have haq₁ : a ≠ q₁ := fun h => hq₁J (h ▸ haJ)
  have haq₂ : a ≠ q₂ := fun h => hq₂J (h ▸ haJ)
  by_cases hq : q₁ = q₂
  swap
  · have hFour : ({v,a,q₁,q₂} : Finset (Fin 67)).card = 4 := by
      simp [hav.symm,hvq₁,hvq₂,haq₁,haq₂,hq]
    have hK5 : K.card = 5 := by omega
    exact noP_four_five_inactive_no_type_a hG hNo14 hH hLow hSpokes hAlpha hP hCount hK5.le a haH ha10 ha7
  have hK6 : K.card = 6 := by
    have hThree : ({v,a,q₁,q₂} : Finset (Fin 67)).card = 3 := by
      rw [←hq]
      simp [hav.symm,hvq₁,haq₁]
    omega
  have hqH := (mem_sdiff.mp hq₁X).1
  have hqU := (mem_sdiff.mp hq₁X).2
  have hqW : q₁ ∈ (H \ J).erase u :=
    mem_erase.mpr ⟨fun h => hqU (h ▸ huU),mem_sdiff.mpr ⟨hqH,hq₁J⟩⟩
  have hVQ : ¬ Bare G v q₁ := by
    intro hvq
    have hRow := hCut q₁ hqW
    rw [if_neg hqU] at hRow
    have hsub : insert v T ⊆ S.filter (Bare G q₁) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨mem_inter.mpr ⟨hvJ,hv⟩,hSymm hvq⟩
      · obtain ⟨hxJ,hxU⟩ := mem_inter.mp hx
        have hxQ : Bare G x q₁ := by
          rw [hLeq] at hx
          simp only [mem_insert,mem_singleton] at hx
          rcases hx with he | he
          · exact he ▸ (hF l₁ hl₁U).2.1
          · exact he ▸ hq.symm ▸ (hF l₂ hl₂U).2.1
        exact mem_filter.mpr ⟨mem_inter.mpr ⟨hxJ,(mem_filter.mp hxU).1⟩,hSymm hxQ⟩
    have hh := card_le_card hsub
    rw [card_insert_of_notMem (fun h => (mem_sdiff.mp hvX).2 (mem_inter.mp h).2),hk2] at hh
    change 2 + 1 ≤ bareContacts G S q₁ at hh
    change bareContacts G S q₁ = 2 at hRow
    omega
  let N := H.filter (Bare G v)
  have hN6 : N.card = 6 := by
    obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) v
    change bareContacts G H v = 6
    omega
  have hVU : (N ∩ U).card = 1 := by
    have he : N ∩ U = U.filter (Bare G v) := by
      ext x; simp only [N,U,mem_filter,mem_inter]; tauto
    rw [he]
    exact hvOne
  have hNrow : N \ U = K.erase b := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨⟨hxH,hvx⟩,hxU⟩ := (mem_sdiff.mp hx).imp_left mem_filter.mp
      have hxJ : x ∉ J := fun he => hJ hvJ he hvx.1.ne hvx.1
      have hxX : x ∈ X := mem_sdiff.mpr ⟨hxH,hxU⟩
      have hxK : x ∈ K := by
        by_contra h
        have hxA : x ∈ X \ K := mem_sdiff.mpr ⟨hxX,h⟩
        rw [hXK] at hxA
        simp only [mem_insert,mem_singleton] at hxA
        rcases hxA with he | he | he | he
        · exact hxJ (he ▸ hvJ)
        · exact hxJ (he ▸ haJ)
        · exact hVQ (he ▸ hvx)
        · exact hVQ (he.trans hq.symm ▸ hvx)
      exact mem_erase.mpr ⟨fun he => hxJ (he ▸ hbJ),hxK⟩
    · have hh := card_sdiff_add_card_inter N U
      rw [hVU,hN6] at hh
      rw [card_erase_of_mem hbK,hK6]
      omega
  have hSpokesV (x : Fin 67) (hx : x ∈ K) (hxb : x ≠ b) : Bare G v x := by
    have hxN : x ∈ N \ U := hNrow.symm ▸ mem_erase.mpr ⟨hxb,hx⟩
    exact (mem_filter.mp (mem_sdiff.mp hxN).1).2
  apply noP_four_six_inactive_saturated_parent_impossible hG hNo14 hH hLow hSpokes hAlpha hP hCount
    hK6 hbK hb10 hb7 huU (hSymm huv) hv hSpokesV
  intro x hx hxb hx10 hx7
  have hxX := (mem_filter.mp hx).1
  have hxH := (mem_sdiff.mp hxX).1
  have hxU := (mem_sdiff.mp hxX).2
  have hxInactive := (mem_filter.mp hx).2
  have hxJ : x ∉ J := by
    intro hxJ
    have h := (mem_inter.mpr ⟨hxJ,hxX⟩ : x ∈ J ∩ X)
    rw [hXeq] at h
    simp only [mem_insert,mem_singleton] at h
    rcases h with he | he | he
    · exact hxInactive u huU (he ▸ huv.1.symm)
    · exact hxInactive z hzU (he ▸ hza.1.symm)
    · exact hxb he
  have hxa : ¬ Bare G x a :=
    fun h => (noP_four_ten_seven_row_avoids_active_highs hG hNo14 hH hLow hSpokes hAlpha hP hCount
      hxH hx7 hx10).2 a haH h z hzU hza.1.symm
  by_contra hbx
  have hSub : S.filter (Bare G x) ⊆ {v} := by
    intro y hy
    obtain ⟨⟨hyJ,hyH⟩,hxy⟩ := (mem_filter.mp hy).imp_left mem_inter.mp
    by_cases hyU : y ∈ U
    · exact (hxInactive y hyU hxy.1).elim
    have hyX : y ∈ J ∩ X := mem_inter.mpr ⟨hyJ,mem_sdiff.mpr ⟨hyH,hyU⟩⟩
    rw [hXeq] at hyX
    simp only [mem_insert,mem_singleton] at hyX
    rcases hyX with he | he | he
    · exact mem_singleton.mpr he
    · exact (hxa (he ▸ hxy)).elim
    · exact (hbx (hSymm (he ▸ hxy))).elim
  have hh := card_le_card hSub
  rw [card_singleton] at hh
  change bareContacts G S x ≤ 1 at hh
  have hxu : x ≠ u := fun h => hxU (h ▸ huU)
  have he := hCut x (mem_erase.mpr ⟨hxu,mem_sdiff.mpr ⟨hxH,hxJ⟩⟩)
  rw [if_neg hxU] at he
  change bareContacts G S x = 2 at he
  omega

#print axioms noP_four_no_active_eleven
end Erdos151.Order67.ThirteenHighThirteen
