import Order67Generalisation13Undominated
import Order67Generalisation13Saturation

/-! An undominated outsider can contribute only its original bare degree on insertion. -/
namespace Erdos151.Order67.G13
open Finset SimpleGraph
open scoped Classical

theorem saturated_missing_contact_gain {G : Graph} (hG : G.CliqueFree 4)
    (hc : ∀ T, Safe G T → T.card≤13) (v : Fin 67) (h8 : 8≤G.degree v)
    (sat : SaturatedBelowFourteen G) (high : 8≤bareDegree G v) (hd : ¬Dominates G v) :
    12*G.degree v≤contacts G v+56 := by
  classical
  unfold Dominates at hd
  push Not at hd
  obtain ⟨x,hx,hm⟩ := hd
  obtain ⟨hxv,hvx⟩ := (mem_filter.mp hx).2
  have hCom : ¬ ∃ w, G.Adj v w ∧ G.Adj x w := fun ⟨w,hvw,hxw⟩ => hm w hvw hxw
  obtain ⟨F,hF,hSafe,hBare,hNew,hAdj⟩ := add_bare_edge_with_adjacencies hG hxv.symm hvx hCom
  have cap (T) (hs : Safe F T) := hc T (hSafe T hs)
  have old {a b : Fin 67} (h : G.Adj a b) : F.Adj a b := (hAdj a b).mpr (Or.inl h)
  have ins : F.neighborFinset v=insert x (G.neighborFinset v) := by
    ext z
    simp [hAdj,hxv.symm,or_comm]
  have nx : x∉G.neighborFinset v := fun h => hvx ((G.mem_neighborFinset _ _).mp h)
  have deg : F.degree v=G.degree v+1 := by
    rw [← F.card_neighborFinset_eq_degree,ins,card_insert_of_notMem nx,G.card_neighborFinset_eq_degree]
  have bd : F.degree v≤13 := by simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood F hF v)
  have recBound := contacts_lower_original hF cap v (by omega)
  let row (J : Graph) (y : Fin 67) := ((outside J v).filter (Eligible J v y)).card
  have cost : row F x≤5 := by
    have hit := (sat v x hxv.symm hvx hCom).resolve_left (by omega)
    apply le_trans _ hit.le
    apply card_le_card
    intro z hz
    obtain ⟨ho,he⟩ := mem_filter.mp hz
    have zv := (mem_filter.mp ho).2.1
    have fbare := he.2 hNew
    have xz : G.Adj x z := ((hAdj _ _).mp he.1).resolve_right
      (fun e => e.elim (fun h => hxv h.1) (fun h => zv h.2))
    exact mem_filter.mpr ⟨mem_univ _,xz,fun ⟨w,wx,wz⟩ => fbare.2 ⟨w,old wx,old wz⟩⟩
  have mono (y : Fin 67) (hy : y∈G.neighborFinset v) : row F y≤row G y := by
    have vy := (G.mem_neighborFinset _ _).mp hy
    have yx : y≠x := fun e => nx (e ▸ hy)
    apply card_le_card
    intro z hz
    obtain ⟨ho,he⟩ := mem_filter.mp hz
    have out : z∈outside G v := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ho).2.1,
      fun h => (mem_filter.mp ho).2.2 (old h)⟩
    have yz : G.Adj y z := ((hAdj _ _).mp he.1).resolve_right
      (fun e => e.elim (fun h => vy.ne h.1.symm) (fun h => yx h.1))
    exact mem_filter.mpr ⟨out,yz,fun hb => ⟨yz,fun ⟨w,hw,hw'⟩ =>
      (he.2 (hBare _ _ hb)).2 ⟨w,old hw,old hw'⟩⟩⟩
  have compare := sum_le_sum mono
  rw [contacts_by_neighbor,ins,sum_insert nx] at recBound
  rw [contacts_by_neighbor]
  dsimp [row] at compare cost
  omega

theorem marked_contact_budget {G : Graph} (hG : G.CliqueFree 4)
    (hc : ∀ T, Safe G T → T.card≤13) (v : Fin 67) (hv : 8≤bareDegree G v) :
    contacts G v+(∑ y∈univ.filter (Bare G v), (13-bareDegree G y))+
      (G.degree v-bareDegree G v) ≤12*G.degree v := by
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
  change contacts G v+(∑ y∈P,(13-bareDegree G y))+(G.degree v-P.card)≤12*G.degree v
  omega

theorem saturated_missing_marked_deficit {G : Graph} (hG : G.CliqueFree 4)
    (hc : ∀ T, Safe G T → T.card≤13) (v : Fin 67) (hv : 8≤bareDegree G v)
    (sat : SaturatedBelowFourteen G) (miss : ¬Dominates G v) :
    (∑ y∈univ.filter (Bare G v), (13-bareDegree G y)) + (G.degree v-bareDegree G v) ≤56 := by
  have sub : (univ.filter (Bare G v)) ⊆ G.neighborFinset v :=
    fun y hy => (G.mem_neighborFinset _ _).mpr (mem_filter.mp hy).2.1
  have size : bareDegree G v≤G.degree v := (card_le_card sub).trans_eq (G.card_neighborFinset_eq_degree v)
  have lo := saturated_missing_contact_gain hG hc v (by omega) sat hv miss
  have hi := marked_contact_budget hG hc v hv
  omega

theorem saturated_missing_spokes_and_marks {G : Graph} (hG : G.CliqueFree 4)
    (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13) (ha : G.indepNum=10 ∨ G.indepNum=11)
    (sat : SaturatedBelowFourteen G) (v : Fin 67) (hv : 8≤bareDegree G v) :
    ¬Dominates G v → 3*bareDegree G v+5*(univ.filter fun y => Bare G v y ∧ bareDegree G y≤5).card+(G.degree v-bareDegree G v)≤56 := by
  classical
  intro miss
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
  have total : (∑ y∈P,f y)+(G.degree v-P.card)≤56 := saturated_missing_marked_deficit hG hn v hv sat miss
  simp only [sum_const,smul_eq_mul] at low rest
  change 3*P.card+5*L.card+(G.degree v-P.card)≤56
  omega



theorem saturated_seven_dominates {G : Graph} (hG : G.CliqueFree 4)
    (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13) (ha : G.indepNum=10 ∨ G.indepNum=11)
    (sat : SaturatedBelowFourteen G) (v : Fin 67) (hv : 8≤bareDegree G v)
    (hs : 7≤(univ.filter fun y => Bare G v y ∧ bareDegree G y≤5).card) :
    Dominates G v := by
  by_contra miss
  have := saturated_missing_spokes_and_marks hG hc hn ha sat v hv miss
  omega

#print axioms saturated_missing_contact_gain
#print axioms marked_contact_budget
#print axioms saturated_missing_marked_deficit
#print axioms saturated_missing_spokes_and_marks
#print axioms saturated_seven_dominates
end Erdos151.Order67.G13
