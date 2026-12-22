import Order67G11TenRootClip
import Order67G11BandPoint
import Order67G11PureTwelve
import Order67G11CoreCharge

/-! A new bare anchor costs at most twenty clipped contact units. -/
namespace Erdos151.Order67.G11.Frontier.Transfer
open Finset SimpleGraph G12 PureAnchor
open scoped Classical

variable {G F : SimpleGraph (Fin 67)} {x z : Fin 67}

private theorem transfer
    (out : outsiderSet F x ⊆ outsiderSet G x)
    (back : ∀ v ∈ outsiderSet F x, ∀ a, Bare F v a → Bare G v a)
    (nbr : F.neighborFinset x = insert z (G.neighborFinset x))
    (pure : F.degree x = bareDegree F x) :
    (∑ v ∈ outsiderSet F x, contactLambda2 F x v) ≤
      (∑ v ∈ outsiderSet G x, contactLambda2 G x v) + 2 * bareDegree G z := by
  have point (v) (hv : v ∈ outsiderSet F x) :
      contactLambda2 F x v ≤ contactLambda2 G x v + (if Bare G z v then 2 else 0) := by
    have bound : ((G.neighborFinset x).filter (Bare F v)).card ≤ contactB G x v := by
      apply card_le_card
      intro a ha
      exact mem_filter.mpr ⟨(mem_filter.mp ha).1,back v hv a (mem_filter.mp ha).2⟩
    rw [Ten.pure_cost pure]
    unfold contactLambda2
    unfold contactB at *
    rw [nbr,filter_insert]
    split
    next e =>
      have h := back v hv z e
      have flip : Bare G z v := ⟨h.1.symm,fun ⟨w,p,q⟩ => h.2 ⟨w,q,p⟩⟩
      rw [if_pos flip]
      have := card_insert_le z ((G.neighborFinset x).filter (Bare F v))
      omega
    split <;> omega
  have total := sum_le_sum point
  rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_comm] at total
  exact total.trans (Nat.add_le_add (sum_le_sum_of_subset out)
    (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ (subset_univ _)))))

theorem insert_spoke (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (hz : z ∈ outsiderSet G x)
    (none : ¬ ∃ y, G.Adj x y ∧ G.Adj z y) :
    ∃ F : SimpleGraph (Fin 67), F.CliqueFree 4 ∧ (∀ U, Safe F U → U.card ≤ 13) ∧
      F.degree x = bareDegree F x ∧ F.degree x = G.degree x + 1 ∧
      (∑ v ∈ outsiderSet F x, contactLambda2 F x v) + clipSlack F x ≤
        (∑ v ∈ outsiderSet G x, contactLambda2 G x v) + clipSlack G x + 20 := by
  obtain ⟨_,zx,xz⟩ := mem_filter.mp hz
  obtain ⟨F,hF,safe,keep,new,adj⟩ := add_bare_edge_with_adjacencies h4 zx.symm xz none
  have sub : G ≤ F := fun a b h => (adj a b).mpr (Or.inl h)
  have capF (U) (h : Safe F U) := cap U (safe U h)
  have nbr : F.neighborFinset x = insert z (G.neighborFinset x) := by
    ext u
    simp [adj,zx.symm,or_comm]
  have deg : F.degree x = G.degree x + 1 := by
    rw [← F.card_neighborFinset_eq_degree,nbr,card_insert_of_notMem
      (fun h => xz ((G.mem_neighborFinset _ _).mp h)),G.card_neighborFinset_eq_degree]
  have fp : F.degree x = bareDegree F x := by
    rw [bareDegree_eq_neighborFilter,← F.card_neighborFinset_eq_degree]
    congr 1
    symm
    apply filter_eq_self.mpr
    intro u hu
    rw [nbr] at hu
    exact (mem_insert.mp hu).elim (fun eq => eq.symm ▸ new) (fun h => keep _ _ (spoke pure h))
  refine ⟨F,hF,capF,fp,deg,?_⟩
  have room : bareDegree G z ≤ 12 := by
    have le : G.degree z + 1 ≤ 13 := by
      have dz : F.degree z ≤ 13 := by
        simpa using capF _ (Erdos151.Pack_Clique151Pivot_good_neighborhood F hF z)
      have eq : F.neighborFinset z = insert x (G.neighborFinset z) := by
        ext u
        simp [adj,zx,or_comm]
      rw [← F.card_neighborFinset_eq_degree,eq,card_insert_of_notMem
        (fun h => xz ((G.mem_neighborFinset _ _).mp h).symm),G.card_neighborFinset_eq_degree] at dz
      exact dz
    have := Generalisation12.Luna.original_partition G z
    omega
  have out : outsiderSet F x ⊆ outsiderSet G x := by
    intro v hv
    obtain ⟨mem,vx,no⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem,vx,fun e => no (sub e)⟩
  have gone : z ∉ outsiderSet F x := fun h => (mem_filter.mp h).2.2 new.1
  have back (v) (hv : v ∈ outsiderSet F x) (a) (e : Bare F v a) : Bare G v a := by
    have vx := (mem_filter.mp hv).2.1
    have vz : v ≠ z := by rintro rfl; exact gone hv
    have old := (adj v a).mp e.1
    refine ⟨old.resolve_right (fun h => h.elim (fun p => vx p.1) (fun p => vz p.1)),?_⟩
    rintro ⟨w,p,q⟩
    exact e.2 ⟨w,sub p,sub q⟩
  have vsub : outsiderSet F x ∩ highSet F ⊆ outsiderSet G x ∩ highSet G := by
    intro v hv
    obtain ⟨vo,hi⟩ := mem_inter.mp hv
    have le : bareDegree F v ≤ bareDegree G v := by
      apply card_le_card
      intro u hu
      exact mem_filter.mpr ⟨mem_univ _,back v vo u (mem_filter.mp hu).2⟩
    exact mem_inter.mpr ⟨out vo,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans le⟩⟩
  have mo (v) : contactB G x v ≤ contactB F x v := by
    apply card_le_card
    intro y hy
    obtain ⟨sy,byv⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨nbr.symm ▸ mem_insert_of_mem sy, keep _ _ byv⟩
  have up : clipSlack F x ≤ ∑ v ∈ outsiderSet F x ∩ highSet F, (4-contactLambda2 G x v) := by
    apply sum_le_sum
    intro v _
    rw [Ten.pure_cost pure,Ten.pure_cost fp]
    have := mo v
    omega
  have pay := transfer out back nbr fp
  by_cases high : 11 ≤ bareDegree G z
  · have sub' : insert z (outsiderSet F x ∩ highSet F) ⊆ outsiderSet G x ∩ highSet G :=
      insert_subset (mem_inter.mpr ⟨hz,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩) vsub
    have lim := sum_le_sum_of_subset (f:=fun v => 4-contactLambda2 G x v) sub'
    have bz : contactB G x z = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro u hu
      obtain ⟨xu,zu⟩ := mem_filter.mp hu
      exact none ⟨u,(G.mem_neighborFinset _ _).mp xu,zu.1⟩
    rw [sum_insert (fun h => gone (mem_inter.mp h).1),Ten.pure_cost pure,bz] at lim
    unfold clipSlack
    unfold clipSlack at up
    omega
  have l : clipSlack F x ≤ clipSlack G x := up.trans (sum_le_sum_of_subset vsub)
  omega

#print axioms insert_spoke
end Erdos151.Order67.G11.Frontier.Transfer
