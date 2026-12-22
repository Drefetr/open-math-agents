import Order67ThirteenHighTenEightNeighbourExactRow

namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ManyHigh (bareRow)
open scoped Classical

private theorem exact_columns_of_rooted_charge {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    {x : Fin 67} (hx : x ∈ H \ J) (hFull : bareContacts G J x=10)
    (hP : bareContacts G (J ∩ H) x=8) (hE : bareHighExcess G H J=12)
    (hO : (∑ z ∈ univ \ J,(bareContacts G J z - 2))=14) :
    ∀ y ∈ (univ \ J).erase x, bareContacts G J y - 2 =
      if y ∈ H then bareContacts G (J ∩ H) y - 2 else 0 := by
  let U := univ \ J
  let A := H \ J
  let f (y : Fin 67) := bareContacts G J y - 2
  let g (y : Fin 67) := bareContacts G (J ∩ H) y - 2
  have hxU : x ∈ U := mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩
  have hSubset : A.erase x ⊆ U.erase x := erase_subset_erase x (sdiff_subset_sdiff_left J (subset_univ H))
  have hTotalF := sum_erase_add U f hxU
  have hTotalG := sum_erase_add A g hx
  change (∑ y ∈ U,f y) = 14 at hO
  change (∑ y ∈ A,g y) = 12 at hE
  have hxF : f x = 8 := by simp [f,hFull]
  have hxG : g x = 6 := by simp [g,hP]
  have hp (y : Fin 67) (hy : y ∈ U.erase x) :
      (if y ∈ A.erase x then g y else 0) ≤ f y := by
    split
    · exact Nat.sub_le_sub_right (card_le_card (filter_subset_filter (Bare G y) inter_subset_left)) 2
    · exact Nat.zero_le _
  have hSum : (∑ y ∈ U.erase x, (if y ∈ A.erase x then g y else 0)) = ∑ y ∈ U.erase x,f y := by
    rw [← sum_filter]
    have hs : (U.erase x).filter (fun y => y ∈ A.erase x) = A.erase x := by
      ext y
      exact ⟨fun hy => (mem_filter.mp hy).2,fun hy => mem_filter.mpr ⟨hSubset hy,hy⟩⟩
    rw [hs]
    omega
  intro y hy
  have he := ((sum_eq_sum_iff_of_le hp).mp hSum y hy).symm
  have hiff : y ∈ A.erase x ↔ y ∈ H := by
    have hne := (mem_erase.mp hy).1
    have hJ := (mem_sdiff.mp (mem_erase.mp hy).2).2
    simp [A,hne,hJ]
  simpa only [hiff] using he

theorem rank_ten_original_eight_neighbours_exact_columns {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    ∀ x, bareDegree G x=10 → bareContacts G H x=8 →
      let J := bareRow G x
      bareHighExcess G H J=12 →
      (∀ y ∉ H, y ∉ J → bareContacts G J y ≤ 2) ∧
      (∀ y ∈ (H \ J).erase x, 2 ≤ bareContacts G (J ∩ H) y →
        bareContacts G J y = bareContacts G (J ∩ H) y) := by
  intro H x hx10 hx8 J hE
  have hxH : x ∈ H := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have hx : x ∈ H \ J := mem_sdiff.mpr ⟨hxH,fun hv => (mem_filter.mp hv).2.1.ne rfl⟩
  have hFull : bareContacts G J x=10 := by
    have hAll (z : Fin 67) (hz : z ∈ J) : Bare G x z := (mem_filter.mp hz).2
    change (J.filter (Bare G x)).card=10
    rw [filter_eq_self.mpr hAll]
    exact (TwelveHighUpper.bare_row_card x).trans hx10
  have hP : bareContacts G (J ∩ H) x=8 := by
    have hh : J ∩ H = H.filter (Bare G x) := by ext z; simp [J,bareRow,and_comm]
    have hall (z : Fin 67) (hz : z ∈ J ∩ H) : Bare G x z := (mem_filter.mp (mem_inter.mp hz).1).2
    change ((J ∩ H).filter (Bare G x)).card=8
    rw [filter_eq_self.mpr hall,hh]
    exact hx8
  have ht := (rank_ten_original_eight_neighbours_exact_row hG hc hn ha x hx10 hx8 hE).2.2.1
  have hCol := exact_columns_of_rooted_charge hx hFull hP hE ht
  constructor
  · intro y hyH hyJ
    have hh := hCol y (mem_erase.mpr ⟨fun hy => hyH (hy ▸ hxH),mem_sdiff.mpr ⟨mem_univ _,hyJ⟩⟩)
    rw [if_neg hyH] at hh
    omega
  · intro y hy h2
    obtain ⟨hne,hyH,hyJ⟩ := mem_erase.mp hy |>.imp_right mem_sdiff.mp
    have ht := hCol y (mem_erase.mpr ⟨hne,mem_sdiff.mpr ⟨mem_univ _,hyJ⟩⟩)
    rw [if_pos hyH] at ht
    have hle : bareContacts G (J ∩ H) y ≤ bareContacts G J y := card_le_card (filter_subset_filter _ inter_subset_left)
    omega

#print axioms rank_ten_original_eight_neighbours_exact_columns
end Erdos151.Order67.RankTenJoint
