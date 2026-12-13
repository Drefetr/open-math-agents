import Order67ThirteenHighTenSevenSeed

/-! A grade-seven pivot with enough marked lows reaches a width-four maximum. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph
open ElevenHighThirteen (effective spokes lows)
open ManyHigh (bareRow bare_row_cut)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}

theorem retained_raw (c : ManyHigh.Context G H) (ha : G.indepNum=10)
    (ind : G.IsIndepSet J) {m : ℕ} (floor : m≤effective G J) (keep : 6≤bareContacts G J u) :
    m+bareContacts G J u≤5*J.card+5*(J∩H).card+2 := by
  have uj : u∉J := by
    intro h
    have z : bareContacts G J u=0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨ty,b⟩ := mem_filter.mp hy
      exact ind h ty b.1.ne b.1
    omega
  have a := single_le_sum (s:=univ \ J) (f:=fun y => bareContacts G J y-2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,uj⟩)
  have raw := bareDegree_sum_eq_effective_add_excess ind
  change (∑ y∈J,bareDegree G y)=effective G J+∑ y∈univ \ J,(bareContacts G J y-2) at raw
  have up := c.raw_partition_bound J
  have high := sum_le_sum (s:=J∩H) (fun y _ => (bare_degree_le_independence_number G y).trans_eq ha)
  rw [sum_const,smul_eq_mul] at high
  have := card_sdiff_add_card_inter J H
  omega

theorem seven_exchange (c : ManyHigh.Context G H) (ha : G.indepNum=10) (hd : bareContacts G H u=2)
    (hg : bareDegree G u=7) (hl : 8≤ordinaryContacts G (lows H) u) :
    ∃ T : Finset (Fin 67), G.IsIndepSet T ∧ T.card=10 ∧ (T∩H).card=4 ∧
      (bareRow G u∩H)⊆T ∧ 6≤bareContacts G T u := by
  obtain ⟨J,ji,js,jw,sub⟩ := seven_seed c hd hg hl
  have ac := (TwelveHighUpper.bare_row_card u (G:=G)).trans hg
  have non : ¬ OrdinaryLocal G J := by
    intro loc
    have floor : 52≤effective G J := effective_floor_at_local_nine c.fourFree c.no14 ji loc js
    have keep : (bareRow G u).card≤bareContacts G J u :=
      card_le_card (fun z hz => mem_filter.mpr ⟨sub hz,(mem_filter.mp hz).2⟩)
    have := retained_raw c ha ji floor (u:=u) (by omega)
    omega
  obtain ⟨T,ti,st⟩ := exists_ordinary_enlargement_step ji non
  have ts : T.card=10 := by rw [st.size,js]
  have width := AtMostFiveHigh.step_high_bound (H:=H) st
  have lost := (card_le_card (sdiff_subset_sdiff_left T sub)).trans st.lost
  have part := card_sdiff_add_card_inter (bareRow G u) T
  have kt : (bareRow G u∩T).card≤bareContacts G T u := card_le_card fun z hz =>
    mem_filter.mpr ⟨(mem_inter.mp hz).2,(mem_filter.mp (mem_inter.mp hz).1).2⟩
  have six : 6≤bareContacts G T u := by omega
  have floor : 63≤effective G T :=
    effective_floor_at_local_ten c.fourFree c.no14 ti (ordinary_local_of_maximum_independent ti (ts.trans ha.symm)) ts
  have := retained_raw c ha ti floor six
  have four : (T∩H).card=4 := by omega
  refine ⟨T,ti,ts,four,?_,six⟩
  have a := card_sdiff_add_card_inter T J
  have b := card_sdiff_add_card_inter J T
  rw [inter_comm J T] at b
  have e := st.lost
  have sm : (T∩H) \ (J∩H) ⊆ T \ J := by
    intro z hz
    obtain ⟨p,n⟩ := mem_sdiff.mp hz
    exact mem_sdiff.mpr ⟨(mem_inter.mp p).1,fun h => n (mem_inter.mpr ⟨h,(mem_inter.mp p).2⟩)⟩
  have := card_le_card sm
  have := card_sdiff_add_card_inter (T∩H) (J∩H)
  have eq : T∩H∩(J∩H)=J∩H := eq_of_subset_of_card_le inter_subset_right (by omega)
  intro z hz
  have zmem : z∈J∩H := mem_inter.mpr ⟨sub (mem_inter.mp hz).1,(mem_inter.mp hz).2⟩
  rw [←eq] at zmem
  exact (mem_inter.mp (mem_inter.mp zmem).1).1

#print axioms retained_raw
#print axioms seven_exchange
end Erdos151.Order67.TenSlack
