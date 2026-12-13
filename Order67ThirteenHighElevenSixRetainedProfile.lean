import Order67ThirteenHighElevenSevenEnlarge

/-! Seven retained contacts, six low, leave one unit of row slack. -/
namespace Erdos151.Order67.ElevenSlack
open Finset SimpleGraph G13
open ElevenHighThirteen (effective spokes)
open scoped Classical
variable {G : Graph} {H T : Finset (Fin 67)} {x : Fin 67}

theorem six_retained_profile (c : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=11)
    (ind : G.IsIndepSet T) (loc : OrdinaryLocal G T) (ts : T.card=10) (four : (T∩H).card=4)
    (hx : x∈H) (six : bareContacts G (T \ H) x=6) (keep : 7≤bareContacts G T x)
    (cap : excess G T+crossLoss G H T≤12) :
    (∀ y∈T∩H, 8≤bareDegree G y ∧ 14≤bareDegree G y+spokes G H y) ∧
    (∀ z∈T \ H,bareDegree G z=5) ∧
    (∑ y∈T∩H, (10-bareDegree G y))≤2 := by
  have xt : x∉T := by
    intro h
    have zt : bareContacts G T x=0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨ty,b⟩ := mem_filter.mp hy
      exact ind h ty b.1.ne b.1
    omega
  have floor : 63≤effective G T := effective_floor_at_local_ten c.fourFree c.no14 ind loc ts
  have a := single_le_sum (s:=univ \ T) (f:=fun y => bareContacts G T y-2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ x,xt⟩)
  have b := single_le_sum (s:=H \ T) (f:=bareContacts G (T \ H))
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨hx,xt⟩)
  unfold excess crossLoss at cap
  have upper := c.raw_partition_bound T
  have raw := bareDegree_sum_eq_effective_add_excess ind
  change (∑ y∈T,bareDegree G y)=effective G T+∑ y∈univ \ T,(bareContacts G T y-2) at raw
  have part := card_sdiff_add_card_inter T H
  have row (y) (hy : y∈T∩H) : (10-bareDegree G y)+bareDegree G y=10 :=
    Nat.sub_add_cancel (rank_eleven_high_bare_degree_le_ten_round4 c hH ha (mem_inter.mp hy).2)
  have h := sum_congr rfl row
  rw [sum_add_distrib,sum_const,smul_eq_mul,four] at h
  refine ⟨?_,?_,by omega⟩
  · intro y hy
    have := single_le_sum (s:=T∩H) (f:=fun v => 10-bareDegree G v) (fun _ _ => Nat.zero_le _) hy
    have := single_le_sum (s:=T∩H) (f:=fun v => 15-(bareDegree G v+spokes G H v)) (fun _ _ => Nat.zero_le _) hy
    omega
  · intro z hz
    have := single_le_sum (s:=T \ H) (f:=fun v => 5-bareDegree G v) (fun _ _ => Nat.zero_le _) hz
    have := c.lowGrade z (mem_sdiff.mp hz).2
    omega

#print axioms six_retained_profile
end Erdos151.Order67.ElevenSlack
