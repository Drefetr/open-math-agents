import Order67ThirteenHighTenFiveLowPrivate

/-! A five-high pivot requires twenty-eight ordinary contacts from selected highs to lows. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ManyHigh (bareRow bare_row_cut)
open ElevenHighThirteen (lows)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical
variable {G : Graph} {H : Finset (Fin 67)} {x : Fin 67}

theorem five_low_coverage (c : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=10)
    (cut : SixSpokesAboveEight G) (xh : x∈H) (gx : bareDegree G x=10)
    (dx : bareContacts G H x=5) :
    28≤∑ v∈H.filter (Bare G x),ordinaryContacts G (lows H) v := by
  let J := bareRow G x
  have eq : J∩H=H.filter (Bare G x) := by ext z; simp [J,bareRow,and_comm]
  have ji : G.IsIndepSet J := TwelveHighUpper.bare_row_independent x
  have sz : J.card=10 := (TwelveHighUpper.bare_row_card x).trans gx
  have loc := ordinary_local_of_maximum_independent ji (sz.trans ha.symm)
  have pc : (J∩H).card=5 := by rw [eq]; exact dx
  have n : (J \ H).card=5 := by have := card_sdiff_add_card_inter J H; omega
  have miss (a) (h : a∈J∩H) := five_private c hH ha cut xh gx dx
    (mem_inter.mp h).2 (mem_filter.mp (mem_inter.mp h).1).2
  have lc := low_private_count (H:=H) c.fourFree loc miss
  have hl : (lows H).card=54 := by
    unfold lows
    rw [card_sdiff_of_subset (subset_univ H),hH,card_univ,Fintype.card_fin]
  have rem : (lows H \ J).card=49 := by
    have e : lows H∩J=J \ H := by ext z; simp [lows,and_comm]
    have p := card_sdiff_add_card_inter (lows H) J
    rw [e] at p
    omega
  have pt (v) (hv : v∈J \ H) : ordinaryContacts G (lows H) v≤12 := by
    have xv : Bare G x v := (mem_filter.mp (mem_sdiff.mp hv).1).2
    have a : 0<ordinaryContacts G H v := card_pos.mpr ⟨x,mem_filter.mpr ⟨xh,xv.1.symm⟩⟩
    have deg := degree_le_thirteen_of_no_safe_fourteen c.fourFree
      (fun ⟨S,hS,hSafe⟩ => (by omega : ¬ S.card≤13) (c.no14 S hSafe)) v
    have := RankTenJoint.degree_partition G H v
    omega
  have lo := sum_le_sum pt
  rw [sum_const,smul_eq_mul] at lo
  have split := sum_sdiff (f:=ordinaryContacts G (lows H)) (show J∩H⊆J from inter_subset_left)
  rw [sdiff_inter_self_left,eq] at split
  omega

#print axioms five_low_coverage
end Erdos151.Order67.TenSlack
