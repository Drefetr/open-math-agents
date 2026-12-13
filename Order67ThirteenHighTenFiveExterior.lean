import Order67ThirteenHighTenFiveProfile

/-! Outside the centre, only one vertex can see three members of the row. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ManyHigh (bareRow)
open ElevenHighThirteen (effective)
open scoped Classical

theorem rank_ten_original_five_exterior {G : Graph}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ S, Safe G S → S.card≤13) (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
    ∀ x, bareDegree G x=10 → bareContacts G H x=5 →
    let J := bareRow G x
    let P := J∩H
    let O := (univ \ J).erase x
    let r := (∑ v∈O,(bareContacts G J v-2))+(∑ v∈J \ H,(5-bareDegree G v))
    46+r≤(∑ v∈P,bareDegree G v) ∧ r≤1 ∧
    (∀ v∈O,bareContacts G J v≤3) ∧ (O.filter fun v => 3≤bareContacts G J v).card≤1 := by
  intro H x gx dx J P O r
  have eq : J∩H=H.filter (Bare G x) := by ext z; simp [J,bareRow,and_comm]
  have ji : G.IsIndepSet J := TwelveHighUpper.bare_row_independent x
  have sz : J.card=10 := (TwelveHighUpper.bare_row_card x).trans gx
  have pc : (J∩H).card=5 := by rw [eq]; exact dx
  have n : (J \ H).card=5 := by have := card_sdiff_add_card_inter J H; omega
  have floor : 63≤effective G J :=
    effective_floor_at_local_ten hG hn ji (ordinary_local_of_maximum_independent ji (sz.trans ha.symm)) sz
  have raw := bareDegree_sum_eq_effective_add_excess ji
  change (∑ v∈J,bareDegree G v)=effective G J+∑ v∈univ \ J,(bareContacts G J v-2) at raw
  have xo : x∈univ \ J := mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_filter.mp h).2.1.ne rfl⟩
  have full : bareContacts G J x=10 := by
    unfold bareContacts
    rw [filter_eq_self.mpr (show ∀ v∈J, Bare G x v from fun _ h => (mem_filter.mp h).2),sz]
  rw [←sum_erase_add _ _ xo,full] at raw
  have split := sum_sdiff (f:=bareDegree G) (show J∩H⊆J from inter_subset_left)
  rw [sdiff_inter_self_left] at split
  have low (v) (hv : v∈J \ H) : bareDegree G v+(5-bareDegree G v)=5 := by
    have h : ¬6≤bareDegree G v := fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
    omega
  have l := sum_congr rfl low
  rw [sum_const,smul_eq_mul,n,sum_add_distrib] at l
  have ub : (∑ v∈J∩H,bareDegree G v)≤47 := by
    rw [eq]
    exact (rank_ten_original_five_profile hG hc hn ha x gx dx).2.1
  have small : (∑ v∈O,(bareContacts G J v-2))≤1 := by unfold O; omega
  refine ⟨by unfold r O P; omega,by unfold r O; omega,?_,?_⟩
  · intro v hv
    have := single_le_sum (s:=O) (f:=fun v => bareContacts G J v-2) (fun _ _ => Nat.zero_le _) hv
    omega
  · have s := sum_le_sum (s:=O) (fun v _ =>
      (show (if 3≤bareContacts G J v then 1 else 0)≤bareContacts G J v-2 by split <;> omega))
    rw [←sum_filter,sum_const,smul_eq_mul,mul_one] at s
    exact s.trans small

#print axioms rank_ten_original_five_exterior
end Erdos151.Order67.TenSlack
