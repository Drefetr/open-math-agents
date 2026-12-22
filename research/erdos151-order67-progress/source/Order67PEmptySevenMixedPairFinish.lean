import Order67PEmptySevenMixedPair

/-! Uniform low contact cap under the remaining seven-hub bare pair. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_seven_mixed_pair_low_contacts_le_two
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 7)
    {p q : Fin 67} (hp : p ∈ H) (hp8 : spokes G H p = 8)
    (hq : q ∈ H) (hq8 : spokes G H q = 8) (hpq : Bare G p q) :
    let U := H.filter fun y => spokes G H y = 8
    let F := U.filter fun x => 0 < bareContacts G (H \ U) x
    Disjoint F ({p,q} : Finset (Fin 67)) ∧ 4 ≤ F.card ∧
      (F.card = 4 → ∃ a ∈ U, bareContacts G H a = 0) ∧
      ∀ a ∉ H, bareContacts G F a ≤ 2 := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  let F := U.filter fun x => 0 < bareContacts G X x
  let Z := U.filter fun x => bareContacts G H x = 0
  have hU7 : U.card = 7 := hCount
  have hpU : p ∈ U := mem_filter.mpr ⟨hp,hp8⟩
  have hqU : q ∈ U := mem_filter.mpr ⟨hq,hq8⟩
  obtain ⟨hZ,hPair⟩ := noP_seven_mixed_isolates_and_pairs hG hNo14 hH hLow hSpokes
    hAlpha hP hCount
  change Z.card ≤ 1 at hZ
  have hFpair : Disjoint F ({p,q} : Finset (Fin 67)) := Finset.disjoint_left.mpr fun a ha hb => by
    obtain ⟨b,hbLeaf⟩ := card_pos.mp (mem_filter.mp ha).2
    obtain ⟨hbX,hab⟩ := mem_filter.mp hbLeaf
    obtain ⟨hbH,hbU⟩ := mem_sdiff.mp hbX
    rcases mem_insert.mp hb with h | h
    · subst a
      have he := noP_eight_spoke_bare_high_mate_unique_ordinary hG hNo14 hH hLow
        hSpokes hAlpha hP hp hp8 hq hpq b hbH hab.1
      exact hbU (he ▸ hqU)
    · have he : a = q := mem_singleton.mp h
      subst a
      have hqp : Bare G q p := ⟨hpq.1.symm,fun ⟨c,hcp,hcq⟩ => hpq.2 ⟨c,hcq,hcp⟩⟩
      have he := noP_eight_spoke_bare_high_mate_unique_ordinary hG hNo14 hH hLow
        hSpokes hAlpha hP hq hq8 hp hqp b hbH hab.1
      exact hbU (he ▸ hpU)
  have hCover : U \ F ⊆ Z ∪ ({p,q} : Finset (Fin 67)) := by
    intro a ha
    obtain ⟨haU,haF⟩ := mem_sdiff.mp ha
    by_cases hz : bareContacts G H a = 0
    · exact mem_union_left _ (mem_filter.mpr ⟨haU,hz⟩)
    · obtain ⟨b,hb⟩ := card_pos.mp (by omega : 0 < bareContacts G H a)
      obtain ⟨hbH,hab⟩ := mem_filter.mp hb
      have hbU : b ∈ U := by
        by_contra hn
        exact haF (mem_filter.mpr ⟨haU,card_pos.mpr
          ⟨b,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hbH,hn⟩,hab⟩⟩⟩)
      have hEq := hPair a haU b hbU hab p hpU q hqU hpq
      exact mem_union_right _ (hEq ▸ mem_insert_self a {b})
  have hComp := (card_le_card hCover).trans (card_union_le _ _)
  rw [card_pair hpq.1.ne] at hComp
  have hPart := card_sdiff_of_subset (show F ⊆ U from filter_subset _ _)
  rw [hU7] at hPart
  have hF4 : 4 ≤ F.card := by omega
  refine ⟨hFpair,hF4,?_,?_⟩
  · intro h4
    change F.card = 4 at h4
    obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < Z.card)
    exact ⟨a,(mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
  intro a ha
  by_contra! hn
  change 2 < bareContacts G F a at hn
  obtain ⟨T,hT,hT3⟩ := exists_subset_card_eq (show 3 ≤ bareContacts G F a by omega)
  have hTF : T ⊆ F := hT.trans (filter_subset _ _)
  obtain ⟨u,hu⟩ := card_pos.mp (by rw [card_sdiff_of_subset hTF,hT3]; omega : 0 < (F \ T).card)
  obtain ⟨huF,huT⟩ := mem_sdiff.mp hu
  obtain ⟨huU,huPos⟩ := mem_filter.mp huF
  obtain ⟨v,hv⟩ := card_pos.mp huPos
  obtain ⟨hvX,huv⟩ := mem_filter.mp hv
  obtain ⟨huH,hu8⟩ := mem_filter.mp huU
  obtain ⟨hvH,hvU⟩ := mem_sdiff.mp hvX
  have hv8 : spokes G H v ≠ 8 := fun he => hvU (mem_filter.mpr ⟨hvH,he⟩)
  obtain ⟨J,z,t,_,_,_,_,_,_,_,_,_,htPair,_,hO,_,_,hCap⟩ :=
    noP_seven_mixed_pair_leaf_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount
      huH hu8 hvH hv8 huv hp hp8 hq hq8 hpq
  have hIn : T ⊆ J.filter (Bare G a) := by
    intro b hb
    obtain ⟨hbF,hab⟩ := mem_filter.mp (hT hb)
    refine mem_filter.mpr ⟨?_,hab⟩
    by_contra hbJ
    have ho : b ∈ U \ J := mem_sdiff.mpr ⟨(mem_filter.mp hbF).1,hbJ⟩
    rw [hO] at ho
    rcases mem_insert.mp ho with he | he
    · exact huT (he ▸ hb)
    · have heq : b = t := mem_singleton.mp he
      exact (Finset.disjoint_left.mp hFpair) hbF (heq.symm ▸ htPair)
  have h := card_le_card hIn
  change T.card ≤ bareContacts G J a at h
  have := hCap a ha
  omega

#print axioms noP_seven_mixed_pair_low_contacts_le_two

open Classical in
theorem noP_seven_mixed_no_internal_bare_pair
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 7)
    {p q : Fin 67} (hp : p ∈ H) (hp8 : spokes G H p = 8)
    (hq : q ∈ H) (hq8 : spokes G H q = 8) : ¬ Bare G p q := by
  intro hpq
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  let F := U.filter fun x => 0 < bareContacts G X x
  obtain ⟨hDis,hF4,hIsolate,hCap⟩ := noP_seven_mixed_pair_low_contacts_le_two
    hG hNo14 hH hLow hSpokes hAlpha hP hCount hp hp8 hq hq8 hpq
  change 4 ≤ F.card at hF4
  have hDU : F ⊆ U := filter_subset _ _
  have hUH : U ⊆ H := filter_subset _ _
  have hRev {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm,fun ⟨c,hcb,hca⟩ => h.2 ⟨c,hca,hcb⟩⟩
  have hTerminal (a : Fin 67) (ha : a ∈ F) :
      ∃ (J : Finset (Fin 67)) (v : Fin 67), G.IsIndepSet J ∧ v ∈ X ∧
        Bare G a v ∧ v ∈ J ∧ a ∉ J ∧ bareContacts G (J \ H) a = 5 ∧
        (∀ b ∈ U, b ≠ a → b ∉ ({p,q} : Finset (Fin 67)) → b ∈ J) ∧
        (∀ b ∉ H, bareContacts G J b ≤ 2) := by
    obtain ⟨haU,haPos⟩ := mem_filter.mp ha
    obtain ⟨v,hv⟩ := card_pos.mp haPos
    obtain ⟨hvX,hav⟩ := mem_filter.mp hv
    obtain ⟨hvH,hvU⟩ := mem_sdiff.mp hvX
    have hv8 : spokes G H v ≠ 8 := fun he => hvU (mem_filter.mpr ⟨hvH,he⟩)
    obtain ⟨J,z,t,hJ,_,_,_,hr,hvJ,_,_,_,htPair,_,hO,_,_,hLowCap⟩ :=
      noP_seven_mixed_pair_leaf_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount
        (hUH haU) (mem_filter.mp haU).2 hvH hv8 hav hp hp8 hq hq8 hpq
    have haJ : a ∉ J := fun h => hJ h hvJ hav.1.ne hav.1
    refine ⟨J,v,hJ,hvX,hav,hvJ,haJ,hr,?_,hLowCap⟩
    intro b hb hba hbPair
    by_contra hbJ
    have ho : b ∈ U \ J := mem_sdiff.mpr ⟨hb,hbJ⟩
    rw [hO] at ho
    rcases mem_insert.mp ho with he | he
    · exact hba he
    · have hbt : b = t := mem_singleton.mp he
      exact hbPair (hbt.symm ▸ htPair)
  obtain ⟨u,huF⟩ := card_pos.mp (by omega : 0 < F.card)
  obtain ⟨J,v,hJ,hvX,huv,hvJ,huJ,hr,hRet,_⟩ := hTerminal u huF
  have huH := hUH (hDU huF)
  have hu8 := (mem_filter.mp (hDU huF)).2
  have hvH := (mem_sdiff.mp hvX).1
  let C := (lows H).filter (Bare G u)
  let D := C \ J
  let R := F.erase u
  have hR : R.card + 1 = F.card := by
    change (F.erase u).card + 1 = F.card
    rw [card_erase_of_mem huF]
    omega
  have hD : D.card = 3 := by
    have hh := card_sdiff_add_card_inter C J
    have he : C ∩ J = (J \ H).filter (Bare G u) := by
      ext b
      simp only [C,lows,mem_inter,mem_filter,mem_sdiff,mem_univ,true_and]
      tauto
    rw [he] at hh
    change D.card + bareContacts G (J \ H) u = C.card at hh
    have hC8 : C.card = 8 := hu8
    omega
  have hMiss (b : Fin 67) (hb : b ∈ C) : ¬ G.Adj v b :=
    fun h => huv.2 ⟨b,(mem_filter.mp hb).2.1.symm,h.symm⟩
  have hMeet (a : Fin 67) (ha : a ∈ U) (haJ : a ∈ J) :
      0 < bareContacts G D a := by
    have hne : a ≠ v := fun he => (mem_sdiff.mp hvX).2 (he ▸ ha)
    obtain ⟨b,hb,hab⟩ : ∃ b ∈ C, G.Adj a b := by
      by_contra! hn
      have hClique := noP_highs_missing_eight_low_spokes_form_clique
        hG hNo14 hH hLow hSpokes hAlpha hP huH hu8
      exact hJ haJ hvJ hne (hClique a (mem_filter.mpr ⟨hUH ha,
        fun he => huJ (he ▸ haJ),hn⟩) v (mem_filter.mpr ⟨hvH,huv.1.ne.symm,hMiss⟩) hne)
    have hbH := (mem_sdiff.mp (mem_filter.mp hb).1).2
    have hbD : b ∈ D := mem_sdiff.mpr ⟨hb,fun he => hJ haJ he hab.ne hab⟩
    exact card_pos.mpr ⟨b,mem_filter.mpr ⟨hbD,noP_eight_spoke_low_purity hG hNo14
      hH hLow hSpokes hAlpha hP a (hUH ha) (mem_filter.mp ha).2 b hbH hab⟩⟩
  have hRcontact (a : Fin 67) (ha : a ∈ R) : 1 ≤ bareContacts G D a := by
    obtain ⟨hau,haF⟩ := mem_erase.mp ha
    exact hMeet a (hDU haF) (hRet a (hDU haF) hau ((Finset.disjoint_left.mp hDis) haF))
  have hDCap (b : Fin 67) (hb : b ∈ D) : bareContacts G R b ≤ 1 := by
    obtain ⟨hbL,hub⟩ := mem_filter.mp (mem_sdiff.mp hb).1
    have hbH := (mem_sdiff.mp hbL).2
    have hh : insert u (R.filter (Bare G b)) ⊆ F.filter (Bare G b) := by
      apply insert_subset (mem_filter.mpr ⟨huF,hRev hub⟩)
      exact filter_subset_filter _ (erase_subset _ _)
    have h := card_le_card hh
    have hn : u ∉ R.filter (Bare G b) := fun he =>
      (mem_erase.mp (mem_filter.mp he).1).1 rfl
    rw [card_insert_of_notMem hn] at h
    change bareContacts G R b + 1 ≤ bareContacts G F b at h
    have hc := hCap b hbH
    change bareContacts G F b ≤ 2 at hc
    omega
  have hDemand := sum_le_sum hRcontact
  rw [sum_const,smul_eq_mul,mul_one,sum_bareContacts_comm] at hDemand
  have hSupply := sum_le_sum hDCap
  rw [sum_const,smul_eq_mul,mul_one,hD] at hSupply
  have h4 : F.card = 4 := by omega
  obtain ⟨s,hsU,hs0⟩ := hIsolate h4
  have hsF : s ∉ F := by
    intro h
    have hh : bareContacts G X s ≤ bareContacts G H s :=
      card_le_card (filter_subset_filter _ sdiff_subset)
    have hp := (mem_filter.mp h).2
    change 0 < bareContacts G X s at hp
    omega
  have hsPair : s ∉ ({p,q} : Finset (Fin 67)) := by
    intro h
    rcases mem_insert.mp h with he | he
    · subst s
      have hpPos : 0 < bareContacts G H p := card_pos.mpr ⟨q,mem_filter.mpr ⟨hq,hpq⟩⟩
      omega
    · have heq : s = q := mem_singleton.mp he
      subst s
      have hqPos : 0 < bareContacts G H q := card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,hRev hpq⟩⟩
      omega
  have hsu : s ≠ u := fun he => hsF (he ▸ huF)
  obtain ⟨b,hb⟩ := card_pos.mp (hMeet s hsU (hRet s hsU hsu hsPair))
  obtain ⟨hbD,hsb⟩ := mem_filter.mp hb
  have hbH := (mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp hbD).1).1).2
  have hub := (mem_filter.mp (mem_sdiff.mp hbD).1).2
  have hbContact : 0 < bareContacts G R b := by
    have hh := sum_erase_add D (fun x => bareContacts G R x) hbD
    have hc := sum_le_sum (s := D.erase b) (fun x hx => hDCap x (mem_erase.mp hx).2)
    rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hbD,hD] at hc
    omega
  obtain ⟨a,ha⟩ := card_pos.mp hbContact
  obtain ⟨haR,hba⟩ := mem_filter.mp ha
  obtain ⟨hau,haF⟩ := mem_erase.mp haR
  obtain ⟨w,hw⟩ := card_pos.mp (by
    rw [card_erase_of_mem haR,show R.card = 3 by omega]; decide : 0 < (R.erase a).card)
  obtain ⟨hwa,hwR⟩ := mem_erase.mp hw
  obtain ⟨hwu,hwF⟩ := mem_erase.mp hwR
  obtain ⟨K,_,_,_,_,_,_,_,hRetK,hCapK⟩ := hTerminal w hwF
  have huK := hRetK u (hDU huF) hwu.symm ((Finset.disjoint_left.mp hDis) huF)
  have haK := hRetK a (hDU haF) hwa.symm ((Finset.disjoint_left.mp hDis) haF)
  have hsK := hRetK s hsU (fun he => hsF (he ▸ hwF)) hsPair
  have hsA : s ≠ a := fun he => hsF (he ▸ haF)
  have hSub : ({s,a,u} : Finset (Fin 67)) ⊆ K.filter (Bare G b) :=
    insert_subset (mem_filter.mpr ⟨hsK,hRev hsb⟩) (insert_subset (mem_filter.mpr ⟨haK,hba⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨huK,hRev hub⟩)))
  have hh := card_le_card hSub
  have h3 : ({s,a,u} : Finset (Fin 67)).card = 3 := by simp [hsA,hsu,hau]
  rw [h3] at hh
  change 3 ≤ bareContacts G K b at hh
  have := hCapK b hbH
  omega

#print axioms noP_seven_mixed_no_internal_bare_pair

end Erdos151.Order67.ThirteenHighThirteen
