import Order67ThirteenHighTenCrossBudget

/-! The eight-high centre and six pivot contacts leave at most one excess elsewhere. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ElevenHighThirteen (effective spokes)
open ElevenSlack (excess crossLoss)
open scoped Classical
variable {G : Graph} {H T : Finset (Fin 67)} {x u : Fin 67}

theorem narrow (c : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=10)
    (cut : SixSpokesAboveEight G) (ind : G.IsIndepSet T) (ts : T.card=10) (four : (T∩H).card=4)
    (xh : x∈H) (xt : x∈T) (gx : bareDegree G x=10) (dx : bareContacts G H x=8)
    (uh : u∈H) (ut : u∉T) (du : bareContacts G H u=2) (keep : 6≤bareContacts G T u) :
    excess G T≤5 := by
  have floor : 63≤effective G T := effective_floor_at_local_ten c.fourFree c.no14 ind
    (ordinary_local_of_maximum_independent ind (ts.trans ha.symm)) ts
  have b := cross_budget c hH ha cut ind
  unfold crossLoss at b
  have a := single_le_sum (s:=T∩H) (f:=fun v => 15-(bareDegree G v+spokes G H v))
    (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨xt,xh⟩)
  have r := single_le_sum (s:=H \ T) (f:=bareContacts G (T \ H))
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨uh,ut⟩)
  have := ManyHigh.bare_row_cut (G:=G) (H:=H) x
  have mono : bareContacts G (T∩H) u≤bareContacts G H u :=
    card_le_card (filter_subset_filter _ inter_subset_right)
  have := bareContacts_partition (G:=G) (I:=T) (H:=H) u
  omega

theorem column_sum (hH : H.card=13) (ind : G.IsIndepSet T) (four : (T∩H).card=4)
    (xt : x∈T) (dx : bareContacts G H x=8)
    (up : Bare G x u) (uh : u∈H) (du : bareContacts G H u=2)
    (keep : 6≤bareContacts G T u) (lim : excess G T≤5) :
    (∑ v∈H.filter (Bare G x), (bareContacts G H v-3))≤1 := by
  let P := H.filter (Bare G x)
  let K := T∩H
  have pc : P.card=8 := dx
  have sub : P⊆univ \ T := by
    intro y hy
    have a := (mem_filter.mp hy).2.1
    exact mem_sdiff.mpr ⟨mem_univ _,fun h => ind xt h a.ne a⟩
  have ph : P⊆H := filter_subset _ _
  have kh : K⊆H := inter_subset_right
  have dis : Disjoint P K := disjoint_left.mpr fun y hy hk =>
    (mem_sdiff.mp (sub hy)).2 (mem_inter.mp hk).1
  have cov : P∪K⊆H := union_subset ph kh
  have sz := card_sdiff_add_card_eq_card cov
  rw [card_union_of_disjoint dis,pc,show K.card=4 from four] at sz
  have pi : G.IsIndepSet P := (TwelveHighUpper.bare_row_independent (G:=G) x).mono
    (show P⊆ManyHigh.bareRow G x from fun y hy => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩)
  have pt (v) (hv : v∈P) : bareContacts G H v-3 ≤ bareContacts G T v-2 := by
    have incl : H.filter (Bare G v) ⊆ T.filter (Bare G v) ∪ (H \ (P∪K)) := by
      intro z hz
      obtain ⟨zh,a⟩ := mem_filter.mp hz
      by_cases zt : z∈T
      · exact mem_union_left _ (mem_filter.mpr ⟨zt,a⟩)
      refine mem_union_right _ (mem_sdiff.mpr ⟨zh,?_⟩)
      intro h
      rcases mem_union.mp h with p|k
      · exact pi hv p a.1.ne a.1
      · exact zt (mem_inter.mp k).1
    have := (card_le_card incl).trans (card_union_le _ _)
    unfold bareContacts
    omega
  have pu : u∈P := mem_filter.mpr ⟨uh,up⟩
  have total := sum_le_sum_of_subset (f:=fun v => bareContacts G T v-2) sub
  have small := sum_le_sum (s:=P.erase u) (fun v hv => pt v (mem_erase.mp hv).2)
  rw [←sum_erase_add _ (fun v => bareContacts G T v-2) pu] at total
  change (∑ v∈P, (bareContacts G H v-3))≤1
  rw [←sum_erase_add _ _ pu,du]
  unfold excess at lim
  omega

#print axioms narrow
#print axioms column_sum
end Erdos151.Order67.TenSlack
