import Order67ThirteenHighElevenSlackConsequences

/-! The equality case of the rank-eleven incidence budget. -/
namespace Erdos151.Order67.ElevenSlack
open Finset SimpleGraph G13
open ElevenHighThirteen (spokes effective)
open ManyHigh (bare_row_cut)
open scoped Classical
variable {G : Graph} {H J : Finset (Fin 67)}

theorem tight_four (c : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=11)
    (cut : SixSpokesAboveEight G) (ind : G.IsIndepSet J) (size : J.card=11)
    (width : (J∩H).card=4) : False := by
  let I := J∩H
  have ic : I.card=4 := width
  have hi : I⊆H := inter_subset_right
  have ii : G.IsIndepSet I := ind.mono inter_subset_left
  have lim := maximum_budget c hH ha cut ind size
  unfold excess loss at lim
  have two (y) (hy : y∈H \ I) : bareContacts G I y=2 := by
    obtain ⟨yh,yn⟩ := mem_sdiff.mp hy
    have yj : y∉J := fun h => yn (mem_inter.mpr ⟨h,yh⟩)
    have l := single_le_sum (s:=H \ J) (f:=fun v => 2-bareContacts G I v)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨yh,yj⟩)
    have u := single_le_sum (s:=univ \ J) (f:=fun v => bareContacts G J v-2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ y,yj⟩)
    have mono : bareContacts G I y≤bareContacts G J y := card_le_card (filter_subset_filter _ inter_subset_left)
    dsimp only [I] at *
    omega
  have row (x) (hx : x∈I) : bareContacts G H x+15=2*bareDegree G x := by
    have b := grade_budget c hH ha cut (hi hx)
    have t := single_le_sum (s:=I) (f:=fun v => 15-(bareDegree G v+spokes G H v))
      (fun _ _ => Nat.zero_le _) hx
    have := bare_row_cut (G:=G) (H:=H) x
    dsimp only [I] at *
    omega
  have total : (∑ x∈I,bareContacts G H x)=18 := by
    have eq (x) (hx : x∈I) : bareContacts G H x=bareContacts G (H \ I) x := by
      apply congrArg Finset.card
      exact Subset.antisymm (fun y hy => mem_filter.mpr ⟨FourHigh.row_subset ii hx hy,(mem_filter.mp hy).2⟩)
        (filter_subset_filter _ sdiff_subset)
    have part := card_sdiff_add_card_inter H I
    rw [inter_eq_right.mpr hi] at part
    rw [sum_congr rfl eq,sum_bareContacts_comm,sum_congr rfl two,sum_const,smul_eq_mul]
    omega
  have cap (x) (hx : x∈I) : bareContacts G H x≤5 := by
    have := rank_eleven_high_bare_degree_le_ten_round4 c hH ha (hi hx)
    have := row x hx
    omega
  obtain ⟨w,hw,lt⟩ : ∃ w∈I, bareContacts G H w<5 := by
    by_contra! ge
    have h := sum_le_sum ge
    rw [sum_const,smul_eq_mul,ic] at h
    omega
  have fin (z) (hz : z∈I) :
      (∑ x∈I.erase z, bareContacts G H x)+bareContacts G H z=18 := (sum_erase_add I _ hz).trans total
  have wc := row w hw
  have r := sum_le_sum (s:=I.erase w) (fun y hy => cap y (mem_erase.mp hy).2)
  have card : (I.erase w).card=3 := by rw [card_erase_of_mem hw,ic]
  rw [sum_const,smul_eq_mul,card] at r
  have f := fin w hw
  have dw : bareContacts G H w=3 := by omega
  apply FourHigh.exclude_four_pattern c hH ha cut ii hi ic hw dw _ two
  intro x hx
  have b := sum_le_sum (s:=(I.erase w).erase x) (fun y hy => cap y (mem_erase.mp (mem_erase.mp hy).2).2)
  rw [sum_const,smul_eq_mul,card_erase_of_mem hx,card] at b
  have := sum_erase_add (I.erase w) (bareContacts G H) hx
  have := row x (mem_erase.mp hx).2
  have := cap x (mem_erase.mp hx).2
  omega

#print axioms tight_four
end Erdos151.Order67.ElevenSlack
