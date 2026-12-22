import Order67Generalisation13UniversalContacts
import Order67ThirteenHighElevenBareDegreeTenRound4

namespace Erdos151.Order67.G13
open Finset SimpleGraph
open scoped Classical

theorem original_marked_deficit {G : Graph} (hG : G.CliqueFree 4)
    (hc : ∀ T, Safe G T → T.card≤13) (v : Fin 67) (hv : 8≤bareDegree G v) :
    (∑ y∈univ.filter (Bare G v), (13-bareDegree G y)) + (G.degree v-bareDegree G v) ≤63 := by
  classical
  let P := univ.filter (Bare G v)
  have hP (y : Fin 67) (hy : y∈P) : Bare G v y := (mem_filter.mp hy).2
  let S := G.neighborFinset v
  let row (y : Fin 67) := ((outside G v).filter (Eligible G v y)).card
  have hSub : P ⊆ S := fun y hy => (G.mem_neighborFinset _ _).mpr (hP y hy).1
  have hNot (x : Fin 67) (hx : x ∈ outside G v) : x ≠ v := (mem_filter.mp hx).2.1
  have hRow (y : Fin 67) (hy : y ∈ S \ P) : row y ≤ 11 := by
    have vy := (G.mem_neighborFinset _ _).mp (mem_sdiff.mp hy).1
    have marked : ∃ z, G.Adj z v ∧ G.Adj z y := by
      by_contra miss
      exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨mem_univ _,vy,miss⟩)
    obtain ⟨z,zv,zy⟩ := marked
    have hv : v ∈ G.neighborFinset y := (G.mem_neighborFinset _ _).mpr vy.symm
    have hz : z ∈ (G.neighborFinset y).erase v := mem_erase.mpr ⟨zv.ne,(G.mem_neighborFinset _ _).mpr zy.symm⟩
    have hs : (outside G v).filter (Eligible G v y) ⊆ ((G.neighborFinset y).erase v).erase z := by
      intro x hx
      obtain ⟨ho,he⟩ := mem_filter.mp hx
      exact mem_erase.mpr ⟨fun e => (mem_filter.mp ho).2.2 (e.symm ▸ zv.symm),
        mem_erase.mpr ⟨hNot x ho,(G.mem_neighborFinset _ _).mpr he.1⟩⟩
    have h := card_le_card hs
    rw [card_erase_of_mem hz,card_erase_of_mem hv] at h
    have hDeg := hc (G.neighborFinset y) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG y)
    dsimp [row]
    omega
  have hSmall (y : Fin 67) (hy : y ∈ P) : row y + (13-bareDegree G y) ≤ 12 := by
    have hb := hP y hy
    have hb' : Bare G y v := ⟨hb.1.symm,fun ⟨z,hzy,hzv⟩ => hb.2 ⟨z,hzv,hzy⟩⟩
    let B := univ.filter (Bare G y)
    have hv : v ∈ B := mem_filter.mpr ⟨mem_univ _,hb'⟩
    have hs : (outside G v).filter (Eligible G v y) ⊆ B.erase v := by
      intro x hx
      obtain ⟨ho,he⟩ := mem_filter.mp hx
      exact mem_erase.mpr ⟨hNot x ho,mem_filter.mpr ⟨mem_univ _,he.2 hb⟩⟩
    have h := card_le_card hs
    rw [card_erase_of_mem hv] at h
    have hp : 0<B.card := card_pos.mpr ⟨v,hv⟩
    have bd : B.card≤13 := by
      apply le_trans _ (hc _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG y))
      exact card_le_card (fun z hz => (G.mem_neighborFinset _ _).mpr (mem_filter.mp hz).2.1)
    change row y≤B.card-1 at h
    change row y + (13-B.card) ≤ 12
    omega
  have h1 := sum_le_sum (s := P) hSmall
  have h2 := sum_le_sum hRow
  have hSplit := sum_sdiff hSub (f := row)
  have hCard := card_sdiff_add_card_eq_card hSub
  have hCnt : contacts G v = ∑ y ∈ S, row y := contacts_by_neighbor G v
  have hDeg : S.card = G.degree v := G.card_neighborFinset_eq_degree v
  rw [sum_add_distrib,sum_const,smul_eq_mul] at h1
  rw [sum_const,smul_eq_mul] at h2
  change 8≤P.card at hv
  have lo := contacts_lower_original hG hc v (by omega)
  change (∑ y∈P,(13-bareDegree G y)) + (G.degree v-P.card)≤63
  omega


theorem original_spokes_and_marks {G : Graph} (hG : G.CliqueFree 4)
    (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13) (ha : G.indepNum=10 ∨ G.indepNum=11)
    (v : Fin 67) (hv : 8≤bareDegree G v) :
    3*bareDegree G v+5*(univ.filter fun y => Bare G v y ∧ bareDegree G y≤5).card+(G.degree v-bareDegree G v)≤63 := by
  classical
  let P := univ.filter (Bare G v)
  let L := univ.filter fun y => Bare G v y ∧ bareDegree G y≤5
  have sub : L⊆P := fun y hy => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2.1⟩
  have cap (z : Fin 67) : bareDegree G z≤10 := by
    rcases ha with h|h
    · exact (bare_degree_le_independence_number G z).trans_eq h
    · exact thirteen_high_rank_eleven_bare_degree_le_ten_round4 hG hc hn h z
  let f (y : Fin 67) := 13-bareDegree G y
  have low := sum_le_sum (s:=L) (f:=fun _ => 8) (g:=f) (fun y hy => by
    have hl := (mem_filter.mp hy).2.2
    dsimp [f]
    omega)
  have rest := sum_le_sum (s:=P \ L) (f:=fun _ => 3) (g:=f) (fun y _ => by
    have := cap y
    dsimp [f]
    omega)
  have split := sum_sdiff sub (f:=f)
  have cards := card_sdiff_add_card_eq_card sub
  have total : (∑ y∈P,f y)+(G.degree v-P.card)≤63 := original_marked_deficit hG hn v hv
  simp only [sum_const,smul_eq_mul] at low rest
  change 3*P.card+5*L.card+(G.degree v-P.card)≤63
  omega

theorem original_nine_seven_pure {G : Graph} (hG : G.CliqueFree 4)
    (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13) (ha : G.indepNum=10 ∨ G.indepNum=11)
    (v : Fin 67) (hv : bareDegree G v=9) (hs : 7≤(univ.filter fun y => Bare G v y ∧ bareDegree G y≤5).card) :
    G.degree v=9 := by
  classical
  have bound := original_spokes_and_marks hG hc hn ha v (by omega)
  let B := univ.filter (Bare G v)
  let S := G.neighborFinset v
  have sub : B⊆S := fun y hy => (G.mem_neighborFinset _ _).mpr (mem_filter.mp hy).2.1
  have size : S.card=G.degree v := G.card_neighborFinset_eq_degree v
  have b : B.card=9 := hv
  have card := card_sdiff_add_card_eq_card sub
  by_contra ne
  have one : (S \ B).card=1 := by omega
  obtain ⟨y,hy⟩ := card_eq_one.mp one
  have only (z : Fin 67) (hz : z∈S) (bad : ¬ Bare G v z) : z=y :=
    mem_singleton.mp (hy ▸ (show z∈S \ B from mem_sdiff.mpr ⟨hz,fun h => bad (mem_filter.mp h).2⟩))
  have yy : y∈S \ B := hy.symm ▸ mem_singleton_self y
  have vy := (G.mem_neighborFinset _ _).mp (mem_sdiff.mp yy).1
  have marked : ∃ z, G.Adj z v ∧ G.Adj z y := by
    by_contra no
    exact (mem_sdiff.mp yy).2 (mem_filter.mpr ⟨mem_univ _,vy,no⟩)
  obtain ⟨z,zv,zy⟩ := marked
  exact zy.ne (only z ((G.mem_neighborFinset _ _).mpr zv.symm) (fun hb => hb.2 ⟨y,vy.symm,zy.symm⟩))

#print axioms original_marked_deficit
#print axioms original_spokes_and_marks
#print axioms original_nine_seven_pure
end Erdos151.Order67.G13
