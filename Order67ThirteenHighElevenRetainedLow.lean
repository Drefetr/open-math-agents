import Order67ThirteenHighElevenCrossBudget

/-! Retention of low spokes in arbitrary independent tens and elevens. -/
namespace Erdos151.Order67.ElevenSlack
open Finset SimpleGraph G13
open ElevenHighThirteen (effective)
open scoped Classical
variable {G : Graph} {H J : Finset (Fin 67)} {x : Fin 67}

theorem retained_cost (c : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=11)
    (cut : SixSpokesAboveEight G) (ind : G.IsIndepSet J) (hx : x∈H) :
    2*effective G J+bareContacts G J x+4*bareContacts G (J \ H) x≤13*J.card+28 := by
  have bound := cross_budget c hH ha cut ind
  have part := card_sdiff_add_card_inter J H
  by_cases xin : x∈J
  · have z : bareContacts G J x=0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨h,b⟩ := mem_filter.mp hy
      exact ind xin h b.1.ne b.1
    have := bareContacts_partition (G:=G) (I:=J) (H:=H) x
    omega
  have a := single_le_sum (s:=univ \ J) (f:=fun y => bareContacts G J y-2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ x,xin⟩)
  have b := single_le_sum (s:=H \ J) (f:=bareContacts G (J \ H))
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨hx,xin⟩)
  have l : bareContacts G (J \ H) x≤(J \ H).card := card_le_card (filter_subset _ _)
  unfold crossLoss excess at bound
  omega

theorem eleven_low_cap (c : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=11)
    (cut : SixSpokesAboveEight G) (ind : G.IsIndepSet J) (size : J.card=11) (hx : x∈H) :
    bareContacts G (J \ H) x≤4 := by
  have b := retained_cost c hH ha cut ind hx
  have loc := ordinary_local_of_maximum_independent ind (size.trans ha.symm)
  have floor : 74≤effective G J := effective_floor_at_local_eleven c.fourFree c.no14 ind loc size
  have := bareContacts_partition (G:=G) (I:=J) (H:=H) x
  omega

theorem ten_low_cap (c : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=11)
    (cut : SixSpokesAboveEight G) (ind : G.IsIndepSet J) (size : J.card=10) (hx : x∈H) :
    bareContacts G (J \ H) x≤6 ∧ (6≤bareContacts G (J \ H) x → OrdinaryLocal G J) := by
  by_cases localJ : OrdinaryLocal G J
  · have b := retained_cost c hH ha cut ind hx
    have floor : 63≤effective G J := effective_floor_at_local_ten c.fourFree c.no14 ind localJ size
    have := bareContacts_partition (G:=G) (I:=J) (H:=H) x
    exact ⟨by omega,fun _ => localJ⟩
  obtain ⟨T,ti,st⟩ := exists_ordinary_enlargement_step ind localJ
  have cap := eleven_low_cap c hH ha cut ti (by rw [st.size,size]) hx
  let L := (J \ H).filter (Bare G x)
  have sub : L⊆J := (filter_subset _ _).trans sdiff_subset
  have lost := (card_le_card (sdiff_subset_sdiff_left T sub)).trans st.lost
  have part := card_sdiff_add_card_inter L T
  have keep : (L∩T).card≤bareContacts G (T \ H) x := by
    apply card_le_card
    intro y hy
    obtain ⟨yl,yt⟩ := mem_inter.mp hy
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨yt,(mem_sdiff.mp (mem_filter.mp yl).1).2⟩,(mem_filter.mp yl).2⟩
  change L.card≤6 ∧ (6≤L.card → OrdinaryLocal G J)
  omega

#print axioms retained_cost
#print axioms eleven_low_cap
#print axioms ten_low_cap
end Erdos151.Order67.ElevenSlack
