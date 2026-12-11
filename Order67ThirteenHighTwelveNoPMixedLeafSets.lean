import Order67ThirteenHighTwelveNoEightTenNeighborClique

/-! Each eight-spoke leaf belongs to at most one exterior center. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)

open Classical in
noncomputable def noPMixedLeaves (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) (p : Fin 67) : Finset (Fin 67) :=
  (H.filter fun x => spokes G H x = 8).filter (Bare G p)

open Classical in
theorem no_p_mixed_leaves_disjoint
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅) :
    (H : Set (Fin 67)).PairwiseDisjoint (noPMixedLeaves G H) := by
  intro p hp q hq hpq
  apply Finset.disjoint_left.mpr
  intro x hxP hxQ
  obtain ⟨hxU,hpx⟩ := mem_filter.mp hxP
  obtain ⟨hxH,hx8⟩ := mem_filter.mp hxU
  exact hpq (rank_twelve_no_eight_ten_eight_spoke_bare_mate_unique ctx hH hAlpha hP hxH hx8 hp hq
    (flipBare hpx) (mem_filter.mp hxQ).2.1.symm)

open Classical in
theorem no_p_mixed_leaf_pure
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p t : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hp : p ∈ H) (ht : t ∈ noPMixedLeaves G H p) : PureAt G t := by
  obtain ⟨htU,hpt⟩ := mem_filter.mp ht
  obtain ⟨htH,ht8⟩ := mem_filter.mp htU
  intro x htx
  by_cases hx : x ∈ H
  · have he := rank_twelve_no_eight_ten_eight_spoke_bare_mate_unique ctx hH hAlpha hP htH ht8 hp hx
      (flipBare hpt) htx
    exact he ▸ flipBare hpt
  · exact rank_twelve_no_eight_ten_eight_spoke_low_purity ctx hH hAlpha hP ht8 hx htx

#print axioms no_p_mixed_leaves_disjoint
#print axioms no_p_mixed_leaf_pure

open Classical in
theorem no_p_mixed_leaf_union_contacts
    {G : SimpleGraph (Fin 67)} {H X : Finset (Fin 67)} {l : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (hX : X ⊆ H) : bareContacts G (X.biUnion (noPMixedLeaves G H)) l =
      ∑ p ∈ X, bareContacts G (noPMixedLeaves G H p) l := by
  let L := noPMixedLeaves G H
  let V := X.biUnion L
  have hFilt : V.filter (Bare G l) = X.biUnion (fun p => (L p).filter (Bare G l)) := by
    ext t
    simp only [V,mem_biUnion,mem_filter]
    constructor
    · rintro ⟨⟨p,hp,ht⟩,hlt⟩
      exact ⟨p,hp,ht,hlt⟩
    · rintro ⟨p,hp,ht,hlt⟩
      exact ⟨⟨p,hp,ht⟩,hlt⟩
  have hD : (X : Set (Fin 67)).PairwiseDisjoint (fun p => (L p).filter (Bare G l)) := by
    intro p hp q hq hn
    exact (no_p_mixed_leaves_disjoint ctx hH hAlpha hP (hX hp) (hX hq) hn).mono (filter_subset _ _) (filter_subset _ _)
  change (V.filter (Bare G l)).card = _
  rw [hFilt,card_biUnion hD]
  rfl

open Classical in
theorem no_p_mixed_leaf_union_erase_contacts
    {G : SimpleGraph (Fin 67)} {H X : Finset (Fin 67)} {l p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (hX : X ⊆ H) (hp : p ∈ X) :
    bareContacts G ((X.erase p).biUnion (noPMixedLeaves G H)) l + bareContacts G (noPMixedLeaves G H p) l =
      bareContacts G (X.biUnion (noPMixedLeaves G H)) l := by
  rw [no_p_mixed_leaf_union_contacts ctx hH hAlpha hP ((erase_subset _ _).trans hX),
    no_p_mixed_leaf_union_contacts ctx hH hAlpha hP hX]
  exact sum_erase_add X (fun x => bareContacts G (noPMixedLeaves G H x) l) hp

end Erdos151.Order67
