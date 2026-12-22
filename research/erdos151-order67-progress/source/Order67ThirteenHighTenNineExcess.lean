import Order67ThirteenHighTenNineRich

/-! With grade sum 44 the marked vertex takes the entire excess budget. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ElevenHighThirteen (lows effective spokes)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical
variable {G : Graph} {H J : Finset (Fin 67)} {x : Fin 67}

theorem NineRow.no_excess (r : NineRow G H J x) (score : (∑ v∈J∩H,bareDegree G v)=44) :
    ∀ u∈lows H \ J,bareContacts G (J∩H) u≤2 := by
  have loc := ordinary_local_of_maximum_independent r.ind (r.size.trans r.rank.symm)
  have floor : 63≤effective G J := effective_floor_at_local_ten r.ctx.fourFree r.ctx.no14 r.ind loc r.size
  have eq := bareDegree_sum_eq_effective_add_excess r.ind
  change (∑ v∈J,bareDegree G v)=effective G J+∑ z∈univ \ J,(bareContacts G J z-2) at eq
  have raw := r.ctx.raw_partition_bound J
  have := card_sdiff_add_card_inter J H
  have sz := r.size
  have w := r.width
  have keep := r.keep
  have xm : x∈univ \ J := mem_sdiff.mpr ⟨mem_univ _,r.xj⟩
  have cut := sum_erase_add (univ \ J) (fun z => bareContacts G J z-2) xm
  intro u hu
  obtain ⟨ul,uj⟩ := mem_sdiff.mp hu
  have ux : u≠x := fun h => (mem_sdiff.mp ul).2 (h.symm ▸ r.xh)
  have small := single_le_sum (s:=(univ \ J).erase x) (f:=fun z => bareContacts G J z-2)
    (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨ux,mem_sdiff.mpr ⟨mem_univ _,uj⟩⟩)
  have sub : bareContacts G (J∩H) u≤bareContacts G J u := card_le_card (fun _ h =>
    mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩)
  omega

theorem NineRow.mark_spokes (r : NineRow G H J x) (hH : H.card=13) (cut : SixSpokesAboveEight G)
    (dx : bareContacts G H x=3) :
    (∀ v∈J \ H, ∃ y∈H,G.Adj v y) ∧ 27≤∑ v∈J∩H,spokes G H v := by
  have width := r.width
  have sz := r.size
  have n := card_sdiff_add_card_inter J H
  have part := bareContacts_partition (G:=G) (I:=J) (H:=H) x
  have ub : bareContacts G (J∩H) x≤bareContacts G H x :=
    card_le_card (filter_subset_filter _ inter_subset_right)
  have low : bareContacts G (J \ H) x≤(J \ H).card := card_le_card (filter_subset _ _)
  have keep := r.keep
  have full : bareContacts G (J \ H) x=5 := by omega
  have all : (J \ H).filter (Bare G x)=J \ H :=
    eq_of_subset_of_card_le (filter_subset _ _) (show (J \ H).card≤bareContacts G (J \ H) x by omega)
  have mark (v) (hv : v∈J \ H) : ∃ y∈H, G.Adj v y := by
    have m : v∈(J \ H).filter (Bare G x) := by rw [all]; exact hv
    exact ⟨x,r.xh,(mem_filter.mp m).2.1.symm⟩
  have loss := maximum_spoke_loss r.ctx hH (Or.inl r.rank) cut r.ind (r.size.trans r.rank.symm)
  unfold spokeLoss at loss
  have paid := single_le_sum (s:=H \ J) (f:=bareContacts G (J \ H))
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨r.xh,r.xj⟩)
  have small := sum_le_sum (s:=J∩H) (fun v _ => (by omega : 7≤ spokes G H v+(7-spokes G H v)))
  rw [sum_const,smul_eq_mul,width,sum_add_distrib] at small
  exact ⟨mark,by omega⟩

#print axioms NineRow.no_excess
#print axioms NineRow.mark_spokes
end Erdos151.Order67.TenSlack
