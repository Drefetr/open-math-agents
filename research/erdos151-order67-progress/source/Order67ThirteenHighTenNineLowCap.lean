import Order67ThirteenHighTenFourNineSeedStructureLuna
import Order67ThirteenHighTenFourPlusEightOriginalTerra

/-! A grade-nine high has at most six ordinary low neighbours. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13 RankTenJoint
open ManyHigh (bareRow bare_row_cut)
open ElevenHighThirteen (lows spokes)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical

theorem rank_ten_original_nine_low_cap {G : Graph}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ S, Safe G S → S.card≤13) (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun v => 6≤bareDegree G v
    ∀ u∈H, bareDegree G u=9 → ordinaryContacts G (lows H) u≤6 := by
  intro H u uh gu
  have hH : H.card=13 := hc
  have low (v : Fin 67) (hv : v∉H) : bareDegree G v≤5 := by
    by_contra! h
    exact hv (mem_filter.mpr ⟨mem_univ _,h⟩)
  have c : ManyHigh.Context G H := ⟨hG,hn,by omega,low,fun v _ => bare_low_spokes_le_eight hG hn low v⟩
  have high (v : Fin 67) (hv : v∈H) : 5≤bareDegree G v := (by decide : 5≤6).trans (mem_filter.mp hv).2
  have cut := original_six_spokes_above_eight hG hc hn (Or.inl ha)
  have sp := grade_budget c hH ha cut uh
  have part := bare_row_cut (G:=G) (H:=H) u
  by_cases pu : PureAt G u
  · rw [RankTenLowDegreeLuna.pure_low_contacts_eq_spokes pu]
    omega
  have d : 4≤bareContacts G H u := by
    by_contra! small
    exact pu (grade_nine_pure_of_at_most_three_high_bare_contacts c ha high gu (by omega))
  have lim := (initial_high_caps c hH ha uh).2.2.2.2
  simp [gu,purity,pu] at lim
  by_contra! large
  have du : bareContacts G H u=4 := by omega
  let P := H.filter (Bare G u)
  have pc : P.card=4 := du
  have sub : P⊆bareRow G u := fun v h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  have pi : G.IsIndepSet P := (TwelveHighUpper.bare_row_independent u).mono sub
  have out : u∈H \ P := mem_sdiff.mpr ⟨uh,fun h => (mem_filter.mp h).2.1.ne rfl⟩
  obtain ⟨ten,col⟩ := four_nine_seed_saturates c hH ha cut uh gu du (by omega)
  have thin : ∀ v∈H \ insert u P,bareContacts G H v≤4 :=
    four_plus_eight_original_exterior_degree_le_four hG hc hn ha P u (filter_subset _ _) pc pi out
      (fun v hv => ⟨(ten v hv).1,(ten v hv).2.2⟩) (fun _ h => (mem_filter.mp h).2) col
  obtain ⟨x,xp⟩ := card_pos.mp (show 0<P.card by omega)
  obtain ⟨gx,_,dx⟩ := ten x xp
  have pos := (rank_ten_original_five_profile hG hc hn ha x gx dx).2.2.2.2.1
  obtain ⟨v,hv⟩ := card_pos.mp pos
  obtain ⟨m,gv⟩ := mem_filter.mp hv
  obtain ⟨vh,xv⟩ := mem_filter.mp m
  have vo : v∈H \ insert u P := by
    refine mem_sdiff.mpr ⟨vh,fun h => ?_⟩
    rcases mem_insert.mp h with e|vp
    · subst v; omega
    exact pi xp vp xv.1.ne xv.1
  have := (initial_high_caps c hH ha vh).2.2.1 (Nat.lt_succ_of_le (thin v vo))
  omega

#print axioms rank_ten_original_nine_low_cap
end Erdos151.Order67.TenSlack
