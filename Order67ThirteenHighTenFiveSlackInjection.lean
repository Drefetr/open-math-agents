import Order67ThirteenHighTenMixedDouble
import Order67ThirteenHighTenPrivateFibre
import Order67ThirteenHighTenFiveAnchorFourTerra

/-! A spoke beyond the first four needs a deficient private fibre or a third ordinary contact. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ManyHigh (bareRow)
open ElevenHighThirteen (lows spokes)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical
variable {G : Graph} {H : Finset (Fin 67)} {x a : Fin 67}

theorem five_spoke_injection (c : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=10)
    (cut : SixSpokesAboveEight G) (xh : x∈H) (gx : bareDegree G x=10) (dx : bareContacts G H x=5)
    (aj : a∈bareRow G x∩H) (cost : (∑ z∈bareRow G x∩H,bareDegree G z)≤38+bareDegree G a) :
    let J := bareRow G x
    spokes G H a≤4+(∑ i∈J \ H,(2-(privateLows G H J i).card))+
      ∑ u∈lows H \ J,(ordinaryContacts G J u-2) := by
  intro J
  let S := (lows H).filter (Bare G a)
  let C := S.filter fun u => ordinaryContacts G J u≤2
  let L := (J \ H).filter fun i => (privateLows G H J i).card<2
  let R := (J∩H).erase a
  have ji : G.IsIndepSet J := TwelveHighUpper.bare_row_independent x
  obtain ⟨aJ,ah⟩ := mem_inter.mp aj
  have xa : Bare G x a := (mem_filter.mp aJ).2
  have out (u) (hu : u∈S) : u∈lows H \ J :=
    mem_sdiff.mpr ⟨(mem_filter.mp hu).1,fun h =>
      ji aJ h (mem_filter.mp hu).2.1.ne (mem_filter.mp hu).2.1⟩
  have pick (u) (hu : u∈C) : ∃ z∈J.erase a,G.Adj u z := by
    have m := out u (mem_filter.mp hu).1
    exact five_private c hH ha cut xh gx dx ah xa u (mem_sdiff.mp (mem_sdiff.mp m).1).2 (mem_sdiff.mp m).2
  choose! f hf edge using pick
  have mapf (u) (hu : u∈C) : f u∈R∪L := by
    obtain ⟨fa,fj⟩ := mem_erase.mp (hf u hu)
    by_cases fh : f u∈H
    · exact mem_union.mpr (Or.inl (mem_erase.mpr ⟨fa,mem_inter.mpr ⟨fj,fh⟩⟩))
    have fl : f u∈J \ H := mem_sdiff.mpr ⟨fj,fh⟩
    refine mem_union.mpr (Or.inr (mem_filter.mpr ⟨fl,?_⟩))
    by_contra! big
    obtain ⟨T,sub,sz⟩ := exists_subset_card_eq big
    obtain ⟨p,q,pq,e⟩ := card_eq_two.mp sz
    obtain ⟨pl,hp⟩ := mem_private_lows (sub (show p∈T by rw [e]; simp))
    obtain ⟨ql,hq⟩ := mem_private_lows (sub (show q∈T by rw [e]; simp))
    obtain ⟨su,only⟩ := mem_filter.mp hu
    exact mixed_swap c ha gx dx rfl aj fl cost (mem_sdiff.mp (out u su)).2
      (mem_sdiff.mp (mem_filter.mp su).1).2 (mem_filter.mp su).2.1.symm (edge u hu) only
      ⟨p,q,hp,hq,pq,(mem_sdiff.mp pl).2,(mem_sdiff.mp ql).2⟩
  have inj : Set.InjOn f C := by
    intro u hu v hv eq
    by_contra ne
    obtain ⟨su,cu⟩ := mem_filter.mp hu
    obtain ⟨sv,cv⟩ := mem_filter.mp hv
    obtain ⟨ul,au⟩ := mem_filter.mp su
    obtain ⟨vl,av⟩ := mem_filter.mp sv
    have uj := (mem_sdiff.mp (out u su)).2
    have vj := (mem_sdiff.mp (out v sv)).2
    obtain ⟨fa,fj⟩ := mem_erase.mp (hf u hu)
    have vf : G.Adj v (f u) := eq.symm ▸ edge v hv
    by_cases fh : f u∈H
    · exact RankTenJoint.five_high_shared_anchor_pair_impossible c ha gx dx aj
        (mem_inter.mpr ⟨fj,fh⟩) fa.symm ul vl uj vj ne au av (edge u hu) vf cu cv
    exact mixed_double c ha gx dx rfl aj (mem_sdiff.mpr ⟨fj,fh⟩) cost
      uj (mem_sdiff.mp ul).2 au.1.symm (edge u hu) cu vj (mem_sdiff.mp vl).2 av.1.symm vf cv
      (Ne.symm ne) (fun uv => av.2 ⟨u,au.1.symm,uv⟩)
  have bound := (card_le_card_of_injOn f mapf inj).trans (card_union_le R L)
  have rc : R.card=4 := by
    have pc : (J∩H).card=5 := (ManyHigh.bare_row_cut (G:=G) (H:=H) x).2.trans dx
    unfold R
    rw [card_erase_of_mem aj,pc]
  have ls : L.card≤∑ i∈J \ H,(2-(privateLows G H J i).card) := by
    have small := sum_le_sum (s:=L) (fun i hi =>
      (show 1≤2-(privateLows G H J i).card by have := (mem_filter.mp hi).2; omega))
    rw [sum_const,smul_eq_mul,mul_one] at small
    exact small.trans (sum_le_sum_of_subset (filter_subset _ _))
  have rem : (S \ C).card≤∑ u∈lows H \ J,(ordinaryContacts G J u-2) := by
    have small := sum_le_sum (s:=S \ C) (fun i hi =>
      (show 1≤ordinaryContacts G J i-2 by
        obtain ⟨m,n⟩ := mem_sdiff.mp hi
        have h : ¬ordinaryContacts G J i≤2 := fun h => n (mem_filter.mpr ⟨m,h⟩)
        omega))
    rw [sum_const,smul_eq_mul,mul_one] at small
    exact small.trans (sum_le_sum_of_subset (fun i hi => out i (mem_sdiff.mp hi).1))
  rw [card_sdiff_of_subset (show C⊆S from filter_subset _ _)] at rem
  change S.card≤_
  omega

#print axioms five_spoke_injection
end Erdos151.Order67.TenSlack
