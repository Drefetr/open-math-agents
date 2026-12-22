import Order67ThirteenHighTenFiveProfile
import Order67ThirteenHighTenFourCap

/-! A ten retaining eight contacts has high-grade sum at least 39 at width four. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ManyHigh (bareRow bare_row_cut)
open ElevenHighThirteen (effective lows)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical
variable {G : Graph} {H T : Finset (Fin 67)} {x u : Fin 67}

theorem four_retained_high (c : ManyHigh.Context G H) (ha : G.indepNum=10)
    (ind : G.IsIndepSet T) (ts : T.card=10) (four : (T∩H).card=4)
    (xt : x∉T) : 31+bareContacts G T x≤∑ v∈T∩H,bareDegree G v := by
  have floor : 63≤effective G T := effective_floor_at_local_ten c.fourFree c.no14 ind
    (ordinary_local_of_maximum_independent ind (ts.trans ha.symm)) ts
  have raw := bareDegree_sum_eq_effective_add_excess ind
  change (∑ v∈T,bareDegree G v)=effective G T+∑ v∈univ \ T,(bareContacts G T v-2) at raw
  have split := sum_sdiff (f:=bareDegree G) (show T∩H⊆T from inter_subset_left)
  rw [sdiff_inter_self_left] at split
  have low := sum_le_sum (s:=T \ H) (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  rw [sum_const,smul_eq_mul] at low
  have := card_sdiff_add_card_inter T H
  have := single_le_sum (s:=univ \ T) (f:=fun v => bareContacts G T v-2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,xt⟩)
  omega

theorem four_nine_tens (c : ManyHigh.Context G H) (ha : G.indepNum=10)
    (gu : bareDegree G u=9) (du : bareContacts G H u=4) (lu : 6≤ordinaryContacts G (lows H) u) :
    ∀ z∈H.filter (Bare G u),bareDegree G z=10 := by
  obtain ⟨J,ji,js,four,sub⟩ := four_seed c du (Or.inr ⟨gu,lu⟩)
  have cnt : 9≤bareContacts G J u := by
    rw [←gu,←TwelveHighUpper.bare_row_card]
    exact card_le_card fun z hz => mem_filter.mpr ⟨sub hz,(mem_filter.mp hz).2⟩
  have uj : u∉J := by
    intro h
    have zero : bareContacts G J u=0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun z hz =>
      ji h (mem_filter.mp hz).1 (mem_filter.mp hz).2.1.ne (mem_filter.mp hz).2.1)
    omega
  have pay := four_retained_high c ha ji js four uj
  intro z hz
  obtain ⟨zh,uz⟩ := mem_filter.mp hz
  have m : z∈J∩H := mem_inter.mpr ⟨sub (mem_filter.mpr ⟨mem_univ _,uz⟩),zh⟩
  have few := sum_le_sum (s:=(J∩H).erase z) (fun v _ => (bare_degree_le_independence_number G v).trans_eq ha)
  rw [sum_const,smul_eq_mul,card_erase_of_mem m,four] at few
  have := sum_erase_add (J∩H) (bareDegree G) m
  have := (bare_degree_le_independence_number G z).trans_eq ha
  omega

#print axioms four_retained_high
#print axioms four_nine_tens
end Erdos151.Order67.TenSlack
