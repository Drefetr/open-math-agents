import Order67ThirteenHighTenNineOrdinaryColumn
import Order67ThirteenHighTenNinePure
import Order67ThirteenHighTenNineLowClique
import Order67ThirteenHighTenNoGradeTen

/-! A grade-nine root cannot have just three high contacts at independence ten. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ManyHigh (bareRow)
open ElevenHighThirteen (lows spokes sum_ordinaryContacts_comm)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical
variable {G : Graph} {H J : Finset (Fin 67)} {x : Fin 67}

theorem NineRow.impossible (r : NineRow G H J x) (hH : H.card=13) (cut : SixSpokesAboveEight G)
    (high : ∀ z∈H,5≤bareDegree G z) (rows : PrivateDegreeRows G H) (dx : bareContacts G H x=3) : False := by
  obtain ⟨mark,sp⟩ := r.mark_spokes hH cut dx
  obtain ⟨total,few,_⟩ := r.balance hH cut rows dx
  have pure := r.pair_pure hH cut high rows dx
  have slots := r.slot_sum hH mark (r.rich hH cut rows dx).1
  have narrow := sum_le_sum (s:=J \ H) (fun i hi => r.low_clique hi few)
  have loc := ordinary_local_of_maximum_independent r.ind (r.size.trans r.rank.symm)
  have slack := general_slack r.ctx hH loc r.size r.width mark
    (nine_three_no_private r.ctx r.rank r.cap r.xh r.xj r.keep r.ind r.size r.width)
  have pos (i) (il : i∈J \ H) : 0<(privateLows G H J i).card := by
    have := single_le_sum (s:=J \ H) (f:=fun v => 2-(privateLows G H J v).card)
      (fun _ _ => Nat.zero_le _) il
    omega
  let O := lows H \ J
  let m := fun v => (otherAt G H J v).card
  have hc (a) (aj : a∈J∩H) : m a≤4 := r.other_high aj pure
  have upper := sum_le_sum hc
  rw [sum_const,smul_eq_mul,r.width] at upper
  have lower := sum_le_sum (s:=J \ H) (fun b hb => r.other_low hb (pos b hb))
  rw [←mul_sum] at lower
  change (∑ b∈J \ H,m b)≤_ at lower
  have split := sum_sdiff (f:=m) (show J∩H⊆J from inter_subset_left)
  rw [sdiff_inter_self_left] at split
  have col := sum_le_sum (s:=O) (fun u hu => r.other_column few pure hu)
  rw [sum_add_distrib,←mul_sum,←sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow] at col
  have sw : (∑ u∈O,ordinaryContacts G (J∩H) u)=∑ a∈J∩H,ordinaryContacts G (lows H) a := by
    rw [sum_ordinaryContacts_comm (G:=G) O (J∩H)]
    refine sum_congr rfl ?_
    intro a aj
    unfold ordinaryContacts
    congr 1
    ext z
    simp only [O,mem_filter,mem_sdiff]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
      ⟨⟨h.1,fun zj => r.ind (mem_inter.mp aj).1 zj h.2.ne h.2⟩,h.2⟩⟩
  rw [sw,total] at col
  change 32≤(∑ b∈J,m b)+2*(∑ u∈lows H \ J,(ordinaryContacts G J u-2)) at col
  omega

theorem rank_ten_original_nine_at_least_four {G : Graph}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ S, Safe G S → S.card≤13) (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun v => 6≤bareDegree G v
    ∀ x, bareDegree G x=9 → 4≤bareContacts G H x := by
  intro H x gx
  have hH : H.card=13 := hc
  have low (v : Fin 67) (hv : v∉H) : bareDegree G v≤5 := by
    by_contra! h
    exact hv (mem_filter.mpr ⟨mem_univ _,h⟩)
  have c : ManyHigh.Context G H := ⟨hG,hn,by omega,low,fun v _ => bare_low_spokes_le_eight hG hn low v⟩
  have xh : x∈H := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have high (v : Fin 67) (hv : v∈H) : 5≤bareDegree G v := (by decide : 5≤6).trans (mem_filter.mp hv).2
  have cut := original_six_spokes_above_eight hG hc hn (Or.inl ha)
  obtain ⟨rows,cap⟩ := rank_ten_original_no_grade_ten hG hc hn ha
  have := grade_budget c hH ha cut xh
  have := ManyHigh.bare_row_cut (G:=G) (H:=H) x
  by_contra! small
  have dx : bareContacts G H x=3 := by omega
  obtain ⟨e,size,width,_,out,keep,_⟩ := nine_three_endpoint c ha cap xh gx dx
  have r : NineRow G H e.J x := ⟨c,ha,cap,xh,out,keep,e.independent,size,width⟩
  exact r.impossible hH cut high rows dx

#print axioms NineRow.impossible
#print axioms rank_ten_original_nine_at_least_four
end Erdos151.Order67.TenSlack
