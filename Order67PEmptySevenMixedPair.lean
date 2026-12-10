import Order67PEmptySevenMixedLeafTerminal

/-! The terminal geometry forced by a bare pair among the seven eight-spoke highs. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open TwelveHighUpper (eightTenHighs)

private theorem pair_bare_symm {G : SimpleGraph (Fin 67)} {a b : Fin 67} (h : Bare G a b) :
    Bare G b a := ⟨h.1.symm,fun ⟨c,hcb,hca⟩ => h.2 ⟨c,hca,hcb⟩⟩

open Classical in
theorem noP_eight_spoke_bare_high_mate_unique_ordinary
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ H) (huv : Bare G u v) :
    ∀ w ∈ H, G.Adj u w → w = v := by
  intro w hw huw
  by_contra hwv
  let C := (lows H).filter (Bare G u)
  have hMiss (a : Fin 67) (hua : G.Adj u a) :
      ∀ x ∈ C, ¬ G.Adj a x :=
    fun x hx hax => (mem_filter.mp hx).2.2 ⟨a,hua.symm,hax⟩
  have hClique := noP_highs_missing_eight_low_spokes_form_clique
    hG hNo14 hH hLow hSpokes hAlpha hP hu hu8
  have hwvAdj := hClique w (mem_filter.mpr ⟨hw,huw.ne.symm,hMiss w huw⟩)
    v (mem_filter.mpr ⟨hv,huv.1.ne.symm,hMiss v huv.1⟩) hwv
  exact huv.2 ⟨w,huw.symm,hwvAdj⟩

#print axioms noP_eight_spoke_bare_high_mate_unique_ordinary

open Classical in
theorem noP_seven_mixed_pair_leaf_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 7)
    {u v p q : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ H) (hv8 : spokes G H v ≠ 8) (huv : Bare G u v)
    (hp : p ∈ H) (hp8 : spokes G H p = 8)
    (hq : q ∈ H) (hq8 : spokes G H q = 8) (hpq : Bare G p q) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    ∃ (J : Finset (Fin 67)) (z t : Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧
      J.card = 12 ∧ (J ∩ H).card = 7 ∧ bareContacts G (J \ H) u = 5 ∧
      v ∈ J ∧ z ∈ X ∧ z ≠ v ∧ (J ∩ X) = {v,z} ∧
      t ∈ ({p,q} : Finset (Fin 67)) ∧ t ≠ u ∧ U \ J = {u,t} ∧
      U.filter (Bare G v) = {u} ∧ U.filter (Bare G z) = ∅ ∧
      (∀ a ∉ H, bareContacts G J a ≤ 2) := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  have hU7 : U.card = 7 := hCount
  have hUH : U ⊆ H := filter_subset _ _
  have huU : u ∈ U := mem_filter.mpr ⟨hu,hu8⟩
  have hpU : p ∈ U := mem_filter.mpr ⟨hp,hp8⟩
  have hqU : q ∈ U := mem_filter.mpr ⟨hq,hq8⟩
  have hvU : v ∉ U := fun h => hv8 (mem_filter.mp h).2
  have hvX : v ∈ X := mem_sdiff.mpr ⟨hv,hvU⟩
  have hUnique (a b c : Fin 67) (ha : a ∈ U) (hb : b ∈ H) (hc : c ∈ H)
      (hab : Bare G a b) (hac : Bare G a c) : b = c := by
    by_contra hn
    have hs : ({b,c} : Finset (Fin 67)) ⊆ H.filter (Bare G a) :=
      insert_subset (mem_filter.mpr ⟨hb,hab⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hc,hac⟩))
    have hh := card_le_card hs
    rw [card_pair hn] at hh
    change 2 ≤ bareContacts G H a at hh
    have := noP_eight_spoke_high_contacts_le_one hG hNo14 hH hLow hSpokes hAlpha
      hP (hUH ha) (mem_filter.mp ha).2
    omega
  have hpu : p ≠ u := by
    intro he
    subst p
    exact hvU ((hUnique u q v huU hq hv hpq huv) ▸ hqU)
  have hqu : q ≠ u := by
    intro he
    subst q
    exact hvU ((hUnique u p v huU hp hv (pair_bare_symm hpq) huv) ▸ hpU)
  obtain ⟨J,hJ,hLoc,hvJ,huJ,h12,hWidth,hr,hSlack,_,h89,hk,_,hDefRaw,_⟩ :=
    noP_seven_bare_mixed_leaf_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount
      hu hu8 hv hv8 huv
  obtain ⟨t,htPair,htU,htu,htJ⟩ :
      ∃ t ∈ ({p,q} : Finset (Fin 67)), t ∈ U ∧ t ≠ u ∧ t ∉ J := by
    by_cases hpJ : p ∈ J
    · exact ⟨q,by simp,hqU,hqu,fun h => hJ hpJ h hpq.1.ne hpq.1⟩
    · exact ⟨p,by simp,hpU,hpu,hpJ⟩
  have hOsub : ({u,t} : Finset (Fin 67)) ⊆ U \ J :=
    insert_subset (mem_sdiff.mpr ⟨huU,huJ⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨htU,htJ⟩))
  have hO2 := card_le_card hOsub
  rw [card_pair htu.symm] at hO2
  have hPart := card_sdiff_add_card_inter U J
  rw [inter_comm U J,hU7] at hPart
  change (J ∩ U).card = 5 ∨ (J ∩ U).card = 6 at hk
  have hk5 : (J ∩ U).card = 5 := by omega
  have hO : U \ J = {u,t} :=
    (eq_of_subset_of_card_le hOsub (by rw [card_pair htu.symm]; omega)).symm
  have hX2 : (J ∩ X).card = 2 := by
    have hh := card_sdiff_add_card_inter (J ∩ H) U
    have h1 : J ∩ H ∩ U = J ∩ U := by
      ext a
      simp only [mem_inter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hUH h.2⟩,h.2⟩⟩
    have h2 : (J ∩ H) \ U = J ∩ X := by
      ext a
      simp [X,and_assoc]
    rw [h1,h2,hk5,hWidth] at hh
    omega
  have hvSel : v ∈ J ∩ X := mem_inter.mpr ⟨hvJ,hvX⟩
  obtain ⟨z,hzSel⟩ := card_pos.mp (by rw [card_erase_of_mem hvSel,hX2]; decide :
    0 < ((J ∩ X).erase v).card)
  obtain ⟨hzv,hzSel⟩ := mem_erase.mp hzSel
  obtain ⟨hzJ,hzX⟩ := mem_inter.mp hzSel
  have hzH := (mem_sdiff.mp hzX).1
  have hSel : J ∩ X = {v,z} := by
    have hs : ({v,z} : Finset (Fin 67)) ⊆ J ∩ X := insert_subset hvSel (singleton_subset_iff.mpr hzSel)
    exact (eq_of_subset_of_card_le hs (by rw [card_pair hzv.symm,hX2])).symm
  have hNoPairToX (b : Fin 67) (hb : b ∈ X) : ¬ Bare G b t := by
    intro hbt
    rcases mem_insert.mp htPair with he | he
    · subst t
      exact (mem_sdiff.mp hb).2 ((hUnique p q b hpU hq (mem_sdiff.mp hb).1 hpq
        (pair_bare_symm hbt)) ▸ hqU)
    · have heq : t = q := mem_singleton.mp he
      subst t
      exact (mem_sdiff.mp hb).2 ((hUnique q p b hqU hp (mem_sdiff.mp hb).1
        (pair_bare_symm hpq) (pair_bare_symm hbt)) ▸ hpU)
  have hLeafSub (b : Fin 67) (hb : b ∈ J ∩ X) : U.filter (Bare G b) ⊆ {u} := by
    intro a ha
    obtain ⟨haU,hba⟩ := mem_filter.mp ha
    have hOut : a ∈ U \ J := mem_sdiff.mpr ⟨haU,fun h => hJ (mem_inter.mp hb).1 h hba.1.ne hba.1⟩
    rw [hO] at hOut
    rcases mem_insert.mp hOut with he | he
    · exact mem_singleton.mpr he
    · obtain rfl := mem_singleton.mp he
      exact False.elim (hNoPairToX b (mem_inter.mp hb).2 hba)
  have hvLeaf : U.filter (Bare G v) = {u} := Subset.antisymm (hLeafSub v hvSel)
    (singleton_subset_iff.mpr (mem_filter.mpr ⟨huU,pair_bare_symm huv⟩))
  have hzLeaf : U.filter (Bare G z) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    have he := mem_singleton.mp (hLeafSub z hzSel ha)
    subst a
    exact hzv (hUnique u z v huU hzH hv (pair_bare_symm (mem_filter.mp ha).2) huv)
  have hRem : bareRemainingExcess G H J u = 0 := by
    by_cases h88 : (∑ a ∈ J, bareDegree G a) ≤ 88
    · have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLoc h12
      let O : Finset (Fin 67) := univ \ J
      let e (a : Fin 67) := bareContacts G J a - 2
      have hPart := sum_erase_add O e (show u ∈ O from mem_sdiff.mpr ⟨mem_univ _,huJ⟩)
      have hRaw := bareDegree_sum_eq_effective_add_excess hJ
      change _ = effective G J + ∑ a ∈ O, e a at hRaw
      have hCross := bareContacts_partition (G := G) (I := J) (H := H) u
      have hHigh : 1 ≤ bareContacts G (J ∩ H) u :=
        card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_inter.mpr ⟨hvJ,hv⟩,huv⟩⟩
      change (∑ a ∈ O.erase u, e a) + (bareContacts G J u - 2) = _ at hPart
      have he : (∑ a ∈ O.erase u, e a) = 0 := by omega
      unfold bareRemainingExcess
      change (∑ a ∈ O.erase u, e a) - _ = 0
      rw [he,Nat.zero_sub]
    · have hh := hDefRaw hk5
      change _ + bareRemainingExcess G H J u + _ + 9 ≤ 2 * (J ∩ U).card at hSlack
      rw [hk5] at hSlack
      omega
  have hCap (a : Fin 67) (ha : a ∉ H) : bareContacts G J a ≤ 2 := by
    let e (b : Fin 67) := bareContacts G J b - 2
    have hh := low_excess_le_remaining_at_high (u := u) hJ hu
    change (∑ b ∈ lows H, e b) ≤ _ at hh
    have hPoint := single_le_sum (f := e) (fun _ _ => Nat.zero_le _)
      (show a ∈ lows H from mem_sdiff.mpr ⟨mem_univ _,ha⟩)
    change bareContacts G J a - 2 ≤ _ at hPoint
    omega
  exact ⟨J,z,t,hJ,hLoc,h12,hWidth,hr,hvJ,hzX,hzv,hSel,htPair,htu,hO,hvLeaf,hzLeaf,hCap⟩

#print axioms noP_seven_mixed_pair_leaf_terminal

end Erdos151.Order67.ThirteenHighThirteen
