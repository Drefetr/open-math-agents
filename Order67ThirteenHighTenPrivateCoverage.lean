import Order67ThirteenHighTenPrivateFibre

/-! Every exterior low pays twice by ordinary incidence and the private correction. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ManyHigh (bareRow)
open ElevenHighThirteen (lows sum_ordinaryContacts_comm)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical
variable {G : Graph} {H J : Finset (Fin 67)} {x : Fin 67}

theorem fibre_coverage (H : Finset (Fin 67)) (loc : OrdinaryLocal G J) :
    2*((lows H) \ J).card≤(∑ v∈J,(ordinaryContacts G (lows H) v+(privateLows G H J v).card)) := by
  let O := lows H \ J
  let R := OrdinaryPrivateAt G J
  have pay (v) (hv : v∈O) : 2≤ordinaryContacts G J v+(J.bipartiteBelow R v).card := by
    obtain ⟨vl,vj⟩ := mem_sdiff.mp hv
    obtain ⟨a,aj,va⟩ := loc.1 v vj
    have pos : 0<ordinaryContacts G J v := card_pos.mpr ⟨a,mem_filter.mpr ⟨aj,va⟩⟩
    by_cases b : 2≤ordinaryContacts G J v
    · omega
    have lone (z) (hz : z∈J) (ne : z≠a) (vz : G.Adj v z) : False :=
      ne (card_le_one.mp (show (J.filter (G.Adj v)).card≤1 from Nat.le_of_lt_succ (Nat.lt_of_not_ge b))
        z (mem_filter.mpr ⟨hz,vz⟩) a (mem_filter.mpr ⟨aj,va⟩))
    have one : 0<(J.bipartiteBelow R v).card :=
      card_pos.mpr ⟨a,(mem_bipartiteBelow R).mpr ⟨aj,vj,va,lone⟩⟩
    omega
  have r := sum_le_sum pay
  rw [sum_const,smul_eq_mul,sum_add_distrib,←sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow] at r
  have sub := sum_le_sum_of_subset (f:=ordinaryContacts G J) (show O⊆lows H from sdiff_subset)
  rw [sum_add_distrib,sum_ordinaryContacts_comm (G:=G) J (lows H)]
  rw [mul_comm] at r
  exact r.trans (Nat.add_le_add_right sub _)

theorem high_fibre_coverage (c : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=10)
    (xh : x∈H) (gx : bareDegree G x=10) :
    let J := bareRow G x
    16*(J∩H).card≤52+∑ v∈J∩H,(ordinaryContacts G (lows H) v+(privateLows G H J v).card) := by
  intro J
  have ji : G.IsIndepSet J := TwelveHighUpper.bare_row_independent x
  have sz : J.card=10 := (TwelveHighUpper.bare_row_card x).trans gx
  have loc := ordinary_local_of_maximum_independent ji (sz.trans ha.symm)
  have lc := fibre_coverage H loc
  have hl : (lows H).card=54 := by
    unfold lows
    rw [card_sdiff_of_subset (subset_univ H),hH,card_univ,Fintype.card_fin]
  have e : lows H∩J=J \ H := by ext z; simp [lows,and_comm]
  have rem := card_sdiff_add_card_inter (lows H) J
  rw [e] at rem
  let f := fun v => ordinaryContacts G (lows H) v+(privateLows G H J v).card
  have pt (v) (hv : v∈J \ H) : f v≤14 := by
    have xv : Bare G x v := (mem_filter.mp (mem_sdiff.mp hv).1).2
    have a : 0<ordinaryContacts G H v := card_pos.mpr ⟨x,mem_filter.mpr ⟨xh,xv.1.symm⟩⟩
    have deg := degree_le_thirteen_of_no_safe_fourteen c.fourFree
      (fun ⟨S,hS,hSafe⟩ => (by omega : ¬ S.card≤13) (c.no14 S hSafe)) v
    have := RankTenJoint.degree_partition G H v
    have := fibre_cap H c.fourFree loc (mem_sdiff.mp hv).1
    unfold f
    omega
  have lo := sum_le_sum pt
  rw [sum_const,smul_eq_mul] at lo
  have split := sum_sdiff (f:=f) (show J∩H⊆J from inter_subset_left)
  rw [sdiff_inter_self_left] at split
  have := card_sdiff_add_card_inter J H
  change 16*(J∩H).card≤52+∑ v∈J∩H,f v
  change 2*(lows H \ J).card≤∑ v∈J,f v at lc
  omega

#print axioms fibre_coverage
#print axioms high_fibre_coverage
end Erdos151.Order67.TenSlack
