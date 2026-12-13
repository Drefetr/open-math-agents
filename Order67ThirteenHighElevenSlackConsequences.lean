import Order67ThirteenHighElevenSlack
import Order67ElevenAnchorVerifiedFloor

/-! Counting contacts at a maximum row and at a local row of a grade-ten vertex. -/
namespace Erdos151.Order67.ElevenSlack
open Finset SimpleGraph G13
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open scoped Classical
variable {G : Graph} {H J : Finset (Fin 67)}

noncomputable def excess (G : Graph) (J : Finset (Fin 67)) :=
  ∑ y∈univ \ J, (bareContacts G J y-2)

noncomputable def loss (G : Graph) (H J : Finset (Fin 67)) :=
  2*(∑ y∈J \ H, (5-bareDegree G y))+
    (∑ x∈J∩H, (15-(bareDegree G x+spokes G H x)))+
    (∑ y∈H \ J, (2-bareContacts G (J∩H) y))

theorem maximum_budget (c : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=11)
    (cut : SixSpokesAboveEight G) (ind : G.IsIndepSet J) (size : J.card=11) :
    12+excess G J+loss G H J≤3*(J∩H).card := by
  have loc := ordinary_local_of_maximum_independent ind (size.trans ha.symm)
  have floor : 74≤effective G J := effective_floor_at_local_eleven c.fourFree c.no14 ind loc size
  have lim := capacity c hH ha cut ind
  dsimp only at lim
  have sub : H \ J ⊆ univ \ J := fun y hy => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hy).2⟩
  have co : (∑ y∈H \ J, (bareContacts G (J∩H) y-2))≤excess G J := by
    apply le_trans _ (sum_le_sum_of_subset (f:=fun y => bareContacts G J y-2) sub)
    exact sum_le_sum fun y _ => Nat.sub_le_sub_right (card_le_card (filter_subset_filter _ inter_subset_left)) 2
  unfold loss excess
  unfold excess at co
  omega

theorem ten_five_budget (c : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=11)
    (cut : SixSpokesAboveEight G) {x} (hx : x∈H) (g : bareDegree G x=10) (s : spokes G H x=5) :
    excess G (bareRow G x)+loss G H (bareRow G x)≤10 := by
  let A := bareRow G x
  have ai : G.IsIndepSet A := TwelveHighUpper.bare_row_independent x
  have ac : A.card=10 := (TwelveHighUpper.bare_row_card x).trans g
  have cutx := bare_row_cut (G:=G) (H:=H) x
  have pc : (A∩H).card=5 := by dsimp [A]; omega
  have loc := ((rank_eleven_six_spoke_ten c hH ha cut hx g).2.1 s).1
  have floor : 63≤effective G A := effective_floor_at_local_ten c.fourFree c.no14 ai loc ac
  have lim := capacity c hH ha cut ai
  dsimp only at lim
  have mx : x∈H \ A := mem_sdiff.mpr ⟨hx,fun h => (mem_filter.mp h).2.1.ne rfl⟩
  have sub : H \ A ⊆ univ \ A := fun y hy => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hy).2⟩
  have full : bareContacts G A x=10 := by
    have e : A.filter (Bare G x)=A := filter_eq_self.mpr fun z hz => (mem_filter.mp hz).2
    unfold bareContacts
    rw [e,ac]
  have part : bareContacts G (A∩H) x=5 := by
    have e : (A∩H).filter (Bare G x)=A∩H := filter_eq_self.mpr fun z hz => (mem_filter.mp (mem_inter.mp hz).1).2
    unfold bareContacts
    rw [e,pc]
  have co : (∑ y∈H \ A, (bareContacts G (A∩H) y-2))+5≤excess G A := by
    apply le_trans _ (sum_le_sum_of_subset (f:=fun y => bareContacts G A y-2) sub)
    rw [←sum_erase_add _ (fun y => bareContacts G (A∩H) y-2) mx,
      ←sum_erase_add _ (fun y => bareContacts G A y-2) mx,part,full,add_assoc]
    exact Nat.add_le_add_right (sum_le_sum fun y _ =>
      Nat.sub_le_sub_right (card_le_card (filter_subset_filter _ inter_subset_left)) 2) _
  change excess G A+loss G H A≤10
  unfold loss excess
  unfold excess at co
  omega

#print axioms maximum_budget
#print axioms ten_five_budget
end Erdos151.Order67.ElevenSlack
