import Order67PEmptySevenMixedPair

/-! Uniform low contact cap under the remaining seven-hub bare pair. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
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
    4 ≤ F.card ∧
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
  refine ⟨hF4,?_,?_⟩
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

end Erdos151.Order67.ThirteenHighThirteen
