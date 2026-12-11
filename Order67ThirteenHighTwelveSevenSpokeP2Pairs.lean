import Order67ThirteenHighTwelveSevenSpokeP2Frame
import Order67ThirteenHighTwelveEightTenIsolatePairs
import Order67ThirteenHighTwelveEightTenIsolateSides

/-! A P2+5I isolate terminal omits exactly one other isolate, and that partner
has the same exterior pair. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open ManyHigh (bare_row_cut)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)
open Erdos151.Order67

open Classical in
theorem seven_ten_p2_isolate_unique_pair
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) {k : ℕ}
    (F : SevenTenP2Frame G H k) (p : {d : Fin k // d ≠ F.edgeComponent}) :
    ∃! q : {d : Fin k // d ≠ F.edgeComponent},
      q.val ≠ p.val ∧
      (H \ eightTenHighs G H).filter (Bare G (F.isolates p)) =
        (H \ eightTenHighs G H).filter (Bare G (F.isolates q)) := by
  let P := eightTenHighs G H
  let E := univ.map F.edge
  let I := univ.map F.isolates
  let pair (i : {d : Fin k // d ≠ F.edgeComponent}) := (H \ P).filter (Bare G (F.isolates i))
  have hP : P ⊆ H := filter_subset _ _
  have hvP : F.isolates p ∈ P := F.isolates_subset (mem_map.mpr ⟨p,mem_univ _,rfl⟩)
  have hvIso : bareContacts G P (F.isolates p) = 0 := F.isolates_zero p
  obtain ⟨J,hJ,hJ12,hJ6,hPCount,hRow,hRet,hDef,hGrade,hSp,hEx,hOff⟩ :=
    rank_twelve_eight_ten_isolate_terminal ctx hH hAlpha hvP hvIso
  have hColumns : ∀ w ∈ H \ J, bareContacts G (J ∩ H) w = 2 :=
    rank_twelve_eight_ten_isolate_columns hH hvP hvIso hJ hJ6 hRow hRet hGrade hSp hOff
  have hpNotJ : F.isolates p ∉ J :=
    omitted_of_positive_low_contacts hJ (by rw [hRet]; decide)
  have hEcard : E.card = 2 := by simp [E]
  have hSelectedEdge : (J ∩ E).card = 1 := by
    have hAtMost : (J ∩ E).card ≤ 1 := by
      by_contra hgt
      have hEqCard : (J ∩ E).card = 2 := by
        have hle := card_le_card (show J ∩ E ⊆ E from inter_subset_right)
        rw [hEcard] at hle
        omega
      have hEq : J ∩ E = E := eq_of_subset_of_card_le inter_subset_right (by omega)
      have h0E : F.edge 0 ∈ E := mem_map.mpr ⟨0,mem_univ _,rfl⟩
      have h1E : F.edge 1 ∈ E := mem_map.mpr ⟨1,mem_univ _,rfl⟩
      have h0J : F.edge 0 ∈ J := (mem_inter.mp (hEq.symm ▸ h0E)).1
      have h1J : F.edge 1 ∈ J := (mem_inter.mp (hEq.symm ▸ h1E)).1
      exact hJ h0J h1J (by
        intro he
        exact (by decide : (0 : Fin 2) ≠ 1) (F.edge.injective he)) F.edge_bare.1
    have hAtLeast : 0 < (J ∩ E).card := by
      by_contra hNot
      have hZero : (J ∩ E).card = 0 := Nat.eq_zero_of_not_pos hNot
      have h0NotJ : F.edge 0 ∉ J := by
        intro h0
        have hpos : 0 < (J ∩ E).card := card_pos.mpr ⟨F.edge 0,mem_inter.mpr ⟨h0,mem_map.mpr ⟨0,mem_univ _,rfl⟩⟩⟩
        omega
      have h1NotJ : F.edge 1 ∉ J := by
        intro h1
        have hpos : 0 < (J ∩ E).card := card_pos.mpr ⟨F.edge 1,mem_inter.mpr ⟨h1,mem_map.mpr ⟨1,mem_univ _,rfl⟩⟩⟩
        omega
      have h0P : F.edge 0 ∈ P := F.edge_subset (mem_map.mpr ⟨0,mem_univ _,rfl⟩)
      have h1H : F.edge 1 ∈ H := hP (F.edge_subset (mem_map.mpr ⟨1,mem_univ _,rfl⟩))
      have h1Sel : F.edge 1 ∈ J :=
        rank_twelve_eight_ten_omitted_family_bare_neighbors_selected h0P (by rw [hColumns (F.edge 0) (mem_sdiff.mpr ⟨hP h0P,h0NotJ⟩)])
          (mem_filter.mpr ⟨h1H,F.edge_bare⟩)
      exact h1NotJ h1Sel
    omega
  have hPParts : J ∩ P = (J ∩ E) ∪ (J ∩ I) := by
    change J ∩ (eightTenHighs G H) = _
    rw [F.exhaustive]
    ext x
    simp [E,I]
    tauto
  have hJI : Disjoint (J ∩ E) (J ∩ I) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.disjoint_left.mp F.disjoint (mem_inter.mp hx).2 (mem_inter.mp hy).2)
  have hICard : (J ∩ I).card = 3 := by
    have hCount : (J ∩ P).card = 4 := by simpa [P] using hPCount
    rw [hPParts,card_union_of_disjoint hJI,hSelectedEdge] at hCount
    omega
  let Qsel : Finset {d : Fin k // d ≠ F.edgeComponent} := univ.filter (fun i => F.isolates i ∈ J)
  have hQmap : Qsel.map F.isolates = J ∩ I := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
      exact mem_inter.mpr ⟨(mem_filter.mp hi).2,mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩
    · intro hx
      obtain ⟨hxJ,hxI⟩ := mem_inter.mp hx
      obtain ⟨i,_,rfl⟩ := mem_map.mp hxI
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hxJ⟩,rfl⟩
  have hQselCard : Qsel.card = 3 := by
    calc
      Qsel.card = (Qsel.map F.isolates).card := by simp
      _ = (J ∩ I).card := by rw [hQmap]
      _ = 3 := hICard
  have hIsoIndexCard : Fintype.card {d : Fin k // d ≠ F.edgeComponent} = 5 := by
    simpa using F.isolates_card
  let Qomit : Finset {d : Fin k // d ≠ F.edgeComponent} := univ \ Qsel
  have hQomitCard : Qomit.card = 2 := by
    have h := card_sdiff_add_card_inter (univ : Finset {d : Fin k // d ≠ F.edgeComponent}) Qsel
    simp [Qomit,hQselCard,hIsoIndexCard] at h
    omega
  have hpOmit : p ∈ Qomit := by
    simp [Qomit,Qsel,hpNotJ]
  have hEraseCard : (Qomit.erase p).card = 1 := by
    rw [card_erase_of_mem hpOmit,hQomitCard]
  obtain ⟨q,hQeq⟩ := card_eq_one.mp hEraseCard
  have hqOmit : q ∈ Qomit := mem_of_mem_erase (hQeq ▸ mem_singleton_self q)
  have hqNe : q ≠ p := ne_of_mem_erase (hQeq ▸ mem_singleton_self q)
  have hqNeVal : q.val ≠ p.val := fun he => hqNe (Subtype.ext he)
  have hIsoQ : bareContacts G P (F.isolates q) = 0 := F.isolates_zero q
  have hqP : F.isolates q ∈ P := F.isolates_subset (mem_map.mpr ⟨q,mem_univ _,rfl⟩)
  have hPairQ : pair p = pair q := by
    have hPair := rank_twelve_eight_ten_isolate_pairs hvP hqP hvIso hIsoQ hJ hRow hColumns
    have hqNotJ : F.isolates q ∉ J := by simpa [Qomit,Qsel] using hqOmit
    simpa [pair,P] using hPair.2 hqNotJ
  refine ⟨q,⟨hqNeVal,hPairQ⟩,?_⟩
  intro z hz
  have hzP : F.isolates z ∈ P := F.isolates_subset (mem_map.mpr ⟨z,mem_univ _,rfl⟩)
  have hzIso : bareContacts G P (F.isolates z) = 0 := F.isolates_zero z
  have hPair := rank_twelve_eight_ten_isolate_pairs hvP hzP hvIso hzIso hJ hRow hColumns
  have hzNotJ : F.isolates z ∉ J := by
    by_contra hzJ
    have hDisj := hPair.1 hzJ
    obtain ⟨x,hx⟩ := card_pos.mp (rank_twelve_eight_ten_isolate_neighbor_pair_card hvP hvIso ▸ (by decide : 0 < 2))
    exact Finset.disjoint_left.mp hDisj hx (hz.2 ▸ hx)
  have hzOmit : z ∈ Qomit := by simpa [Qomit,Qsel,hzNotJ]
  have hzne : z ≠ p := by
    intro he
    exact hz.1 (congrArg Subtype.val he)
  have hzErase : z ∈ Qomit.erase p := mem_erase.mpr ⟨hzne,hzOmit⟩
  have hzEqQ : z = q := by
    have : z ∈ ({q} : Finset {d : Fin k // d ≠ F.edgeComponent}) := hQeq ▸ hzErase
    exact mem_singleton.mp this
  exact hzEqQ

open Classical in
theorem seven_ten_p2_five_isolates_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) {k : ℕ}
    (F : SevenTenP2Frame G H k) : False := by
  let Iso := {d : Fin k // d ≠ F.edgeComponent}
  let A : Finset Iso := univ
  let pair (x : Iso) := (H \ eightTenHighs G H).filter (Bare G (F.isolates x))
  have hA : A.card = 5 := by
    change (univ : Finset Iso).card = 5
    rw [← card_map F.isolates]
    exact F.isolates_card
  apply seven_ten_no_unique_symmetric_partner_on_five A hA (fun x y => pair x = pair y)
    (by intro x y hxy; exact hxy.symm)
  intro x hx
  obtain ⟨q,hq,huniq⟩ := seven_ten_p2_isolate_unique_pair ctx hH hAlpha F x
  have hqNe : q ≠ x := by
    intro he
    exact hq.1 (congrArg Subtype.val he)
  refine ⟨q,⟨mem_univ _,hqNe,hq.2⟩,?_⟩
  intro z hz
  have hzVal : z.val ≠ x.val := by
    intro he
    exact hz.2.1 (Subtype.ext he)
  have hzPair : pair x = pair z := by simpa [pair] using hz.2.2
  exact huniq z ⟨hzVal,hzPair⟩
end Erdos151.Order67.RankTwelveCrossing
