import Order67PEmptySevenMixedIsolateAllSinglesGraph

/-! Exclusion of the all-single exceptional seven-hub profile. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
private theorem index_pair_first {A : Type*} (e : Fin 6 ≃ A) {p q : A} (hpq : p ≠ q) :
    ∃ f : Fin 6 ≃ A, f 0 = p ∧ f 1 = q := by
  let e' := e.trans (Equiv.swap (e 0) p)
  have hp : e' 0 = p := Equiv.swap_apply_left _ _
  have hq : e' 1 ≠ p := fun he => (by decide : (1 : Fin 6) ≠ 0)
    (e'.injective (he.trans hp.symm))
  let f := e'.trans (Equiv.swap (e' 1) q)
  refine ⟨f,?_,Equiv.swap_apply_left _ _⟩
  change Equiv.swap (e' 1) q (e' 0) = p
  rw [hp,Equiv.swap_apply_of_ne_of_ne hq.symm hpq]

open Classical in
theorem noP_seven_mixed_isolate_all_singles_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 7) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    (∀ x ∈ X, bareContacts G U x = 1) →
    ∀ z ∈ U, bareContacts G H z = 0 → False := by
  intro U X hSingle z hz hz0
  have hUH : U ⊆ H := filter_subset _ _
  have hXH : X ⊆ H := sdiff_subset
  have hU7 : U.card = 7 := hCount
  have hX6 : X.card = 6 := by
    change (H \ U).card = 6
    rw [card_sdiff_of_subset hUH,hH,hU7]
  let A := {x // x ∈ X}
  have hRev {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm,fun ⟨c,hcb,hca⟩ => h.2 ⟨c,hca,hcb⟩⟩
  have hLeaves (a : A) : ∃ u ∈ U, Bare G u a.val := by
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < bareContacts G U a.val by
      rw [hSingle a.val a.property]; decide)
    exact ⟨u,(mem_filter.mp hu).1,hRev (mem_filter.mp hu).2⟩
  choose u huU huBare using hLeaves
  have huInj : Function.Injective u := by
    intro a b hab
    apply Subtype.ext
    exact (noP_eight_spoke_bare_high_mate_unique_ordinary hG hNo14 hH hLow hSpokes hAlpha hP
      (hUH (huU a)) (mem_filter.mp (huU a)).2 (hXH a.property) (huBare a)
      b.val (hXH b.property) (hab.symm ▸ huBare b).1).symm
  have huz (a : A) : u a ≠ z := fun he => by
    have hh : 0 < bareContacts G H z := card_pos.mpr
      ⟨a.val,mem_filter.mpr ⟨hXH a.property,he ▸ huBare a⟩⟩
    omega
  have hCover : ∀ v ∈ U, v ≠ z → ∃ a : A, u a = v := by
    let V := (univ : Finset A).map ⟨u,huInj⟩
    have hV : V = U.erase z := by
      apply eq_of_subset_of_card_le
      · intro v hv
        obtain ⟨a,_,rfl⟩ := mem_map.mp hv
        exact mem_erase.mpr ⟨huz a,huU a⟩
      · rw [card_erase_of_mem hz,hU7]
        change 7 - 1 ≤ ((univ : Finset A).map ⟨u,huInj⟩).card
        rw [card_map,card_univ]
        simpa [A] using hX6.ge
    intro v hv hne
    have hh : v ∈ V := hV.symm ▸ mem_erase.mpr ⟨hne,hv⟩
    obtain ⟨a,_,ha⟩ := mem_map.mp hh
    exact ⟨a,ha⟩
  let Pair := fun a b : A => a ≠ b ∧ ¬ G.Adj a.val b.val ∧
    ((bareContacts G X a.val = 3 ∧ bareContacts G X b.val = 1) ∨
      (bareContacts G X a.val = 1 ∧ bareContacts G X b.val = 3)) ∧
    ∀ c : A, c ≠ a → c ≠ b →
      bareContacts G ({a.val,b.val} : Finset (Fin 67)) c.val = 1
  have hTerm (a : A) := noP_seven_mixed_isolate_all_single_terminal hG hNo14 hH hLow
    hSpokes hAlpha hP hCount hSingle z hz hz0 (u a) (huU a) a.val a.property (huBare a)
  have hFivePair (a : A) (J : Finset (Fin 67))
      (hJ : G.IsIndepSet J) (haJ : a.val ∈ J) (h5 : (J ∩ U).card = 5)
      (hFive : ∃ p q, p ≠ q ∧ J ∩ X = {p,q} ∧
        bareContacts G X p = 3 ∧ bareContacts G X q = 1 ∧
        ∀ y ∈ X \ J, bareContacts G ({p,q} : Finset (Fin 67)) y = 1) :
      ∃ b : A, Pair a b ∧ U \ J = {u a,u b} := by
    obtain ⟨p,q,hpq,hPQ,hp3,hq1,hCross⟩ := hFive
    have hp := mem_inter.mp (hPQ ▸ (by simp : p ∈ ({p,q} : Finset (Fin 67))))
    have hq := mem_inter.mp (hPQ ▸ (by simp : q ∈ ({p,q} : Finset (Fin 67))))
    have hMake (c d : A) (hne : c ≠ d) (hc : c.val ∈ J) (hd : d.val ∈ J)
        (hCD : J ∩ X = {c.val,d.val})
        (hD : (bareContacts G X c.val = 3 ∧ bareContacts G X d.val = 1) ∨
          (bareContacts G X c.val = 1 ∧ bareContacts G X d.val = 3)) :
        Pair c d ∧ U \ J = {u c,u d} := by
      have hne' : c.val ≠ d.val := fun he => hne (Subtype.ext he)
      refine ⟨⟨hne,hJ hc hd hne',hD,?_⟩,?_⟩
      · intro x hxc hxd
        have hxJ : x.val ∉ J := fun hx => by
          have he : x.val ∈ ({c.val,d.val} : Finset (Fin 67)) :=
            hCD ▸ mem_inter.mpr ⟨hx,x.property⟩
          rcases mem_insert.mp he with he | he
          · exact hxc (Subtype.ext he)
          · exact hxd (Subtype.ext (mem_singleton.mp he))
        have he : ({c.val,d.val} : Finset (Fin 67)) = {p,q} := hCD.symm.trans hPQ
        rw [he]
        exact hCross x.val (mem_sdiff.mpr ⟨x.property,hxJ⟩)
      · have hOut (x : A) (hx : x.val ∈ J) : u x ∈ U \ J :=
          mem_sdiff.mpr ⟨huU x,fun he => hJ he hx (huBare x).1.ne (huBare x).1⟩
        symm
        apply eq_of_subset_of_card_le
        · intro x hx
          rcases mem_insert.mp hx with he | he
          · exact he.symm ▸ hOut c hc
          · exact (mem_singleton.mp he).symm ▸ hOut d hd
        · rw [card_pair (fun he => hne (huInj he))]
          have hPart := card_sdiff_add_card_inter U J
          rw [inter_comm U J,hU7,h5] at hPart
          omega
    have haPQ : a.val ∈ ({p,q} : Finset (Fin 67)) := hPQ ▸ mem_inter.mpr ⟨haJ,a.property⟩
    rcases mem_insert.mp haPQ with he | he
    · let b : A := ⟨q,hq.2⟩
      refine ⟨b,hMake a b (fun hb => hpq (he.symm.trans (congrArg Subtype.val hb))) haJ hq.1 ?_ ?_⟩
      · simpa [he,b] using hPQ
      · exact Or.inl ⟨he.symm ▸ hp3,hq1⟩
    · have heq := mem_singleton.mp he
      let b : A := ⟨p,hp.2⟩
      refine ⟨b,hMake a b (fun hb => hpq ((congrArg Subtype.val hb).symm.trans heq))
        haJ hp.1 ?_ ?_⟩
      · simpa [heq,b,pair_comm] using hPQ
      · exact Or.inr ⟨heq.symm ▸ hq1,hp3⟩
  let e : Fin 6 ≃ A := (Finset.equivFinOfCardEq hX6).symm
  by_cases hAll : ∀ a : A, ∃ b : A, Pair a b
  · apply six_center_bare_graph_obstruction e
    left
    intro i
    obtain ⟨b,hb⟩ := hAll (e i)
    obtain ⟨j,rfl⟩ := e.surjective b
    obtain ⟨hne,hAdj,hD,hCross⟩ := hb
    exact ⟨j,fun he => hne (congrArg e he),hAdj,hD,
      fun k hi hj => hCross (e k) (fun he => hi (e.injective he)) (fun he => hj (e.injective he))⟩
  push Not at hAll
  obtain ⟨p,hp⟩ := hAll
  obtain ⟨I,hI,_,hpI,huI,hzI,_,_,hFive,hCap,hCase⟩ := hTerm p
  rcases hCase with ⟨h6,_,_⟩ | ⟨h5,hp5⟩
  swap
  · obtain ⟨b,hb,_⟩ := hFivePair p I hI hpI h5 hp5
    exact hp b hb
  obtain ⟨v,hv,hvu,hvz,hHit⟩ := noP_seven_mixed_isolate_six_hub_hitting_pair
    hG hNo14 hH hLow hSpokes hAlpha hP (huU p) p.property (huBare p)
      huI hpI hI (mem_inter.mpr ⟨hzI,hz⟩) h6 hFive hCap
  obtain ⟨q,hq⟩ := hCover v hv hvz
  have hqp : q ≠ p := fun he => hvu (hq.symm.trans (congrArg u he))
  obtain ⟨f,hf0,hf1⟩ := index_pair_first e hqp.symm
  have hIndex (i : Fin 6) : f i = p ∨ f i = q → i = 0 ∨ i = 1 := by
    rintro (h | h)
    · exact Or.inl (f.injective (h.trans hf0.symm))
    · exact Or.inr (f.injective (h.trans hf1.symm))
  apply six_center_bare_graph_obstruction f
  right
  intro i
  obtain ⟨J,hJ,_,haJ,_,hzJ,_,_,_,hCapJ,hCaseJ⟩ := hTerm (f i)
  have hMiss := hHit J hzJ (fun a ha => hCapJ a (fun he => ha (he.symm ▸ hUH (huU (f i)))))
  rw [← hq] at hMiss
  have hRoot (a : A) (ha : u a ∉ J) : u a ∈ U \ J := mem_sdiff.mpr ⟨huU a,ha⟩
  rcases hCaseJ with ⟨_,hOut,hD⟩ | ⟨h5,hJ5⟩
  · left
    refine ⟨hIndex i ?_,hD⟩
    rcases hMiss with hpMiss | hqMiss
    · exact Or.inl (huInj (mem_singleton.mp (hOut ▸ hRoot p hpMiss))).symm
    · exact Or.inr (huInj (mem_singleton.mp (hOut ▸ hRoot q hqMiss))).symm
  · obtain ⟨b,hb,hOut⟩ := hFivePair (f i) J hJ haJ h5 hJ5
    obtain ⟨j,rfl⟩ := f.surjective b
    obtain ⟨hne,hAdj,hD,hCross⟩ := hb
    right
    refine ⟨j,⟨fun he => hne (congrArg f he),hAdj,hD,
      fun k hi hj => hCross (f k) (fun he => hi (f.injective he)) (fun he => hj (f.injective he))⟩,?_⟩
    have hCases (a : A) (ha : u a ∉ J) : a = f i ∨ a = f j := by
      have he : u a ∈ ({u (f i),u (f j)} : Finset (Fin 67)) := hOut ▸ hRoot a ha
      rcases mem_insert.mp he with he | he
      · exact Or.inl (huInj he)
      · exact Or.inr (huInj (mem_singleton.mp he))
    rcases hMiss with hpMiss | hqMiss
    · rcases hCases p hpMiss with he | he
      · exact (hIndex i (Or.inl he.symm)).elim Or.inl (fun h => Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (hIndex j (Or.inl he.symm)))
    · rcases hCases q hqMiss with he | he
      · exact (hIndex i (Or.inr he.symm)).elim Or.inl (fun h => Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (hIndex j (Or.inr he.symm)))

#print axioms noP_seven_mixed_isolate_all_singles_impossible
end Erdos151.Order67.ThirteenHighThirteen
