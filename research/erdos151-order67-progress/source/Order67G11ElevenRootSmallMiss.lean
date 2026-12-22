import Order67G11TenRootInsert

/-! An outsider with no common neighbor allows inserting a twelfth
bare spoke. The new graph need not be complete on its high pairs. -/
namespace Erdos151.Order67.G11.PureAnchor.Eleven
open Finset SimpleGraph G12
open scoped Classical
variable {G F : SimpleGraph (Fin 67)} {x z : Fin 67}

private theorem floor_twelve (h4 : G.CliqueFree 4)
    (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 12) :
    160 ≤ ∑ v ∈ outsiderSet G x, contactLambda2 G x v := by
  have num : (outsiderSet G x).card = 54 := by
    have eq : outsiderSet G x = univ \ insert x (G.neighborFinset x) := by
      ext z
      simp [outsiderSet]
    rw [eq,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
      card_insert_of_notMem (by simp),card_neighborFinset_eq_degree,d]
  have total : (∑ y ∈ S G x, m G x y) + (∑ y ∈ S G x, (P G x y).card) = 24 := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _y ∈ S G x, r G x :=
        sum_congr rfl fun _ hy => Nat.sub_add_cancel (card_P pure cap hy)
      _ = 24 := by rw [sum_const,smul_eq_mul,card_S,r,d]
  have := lambda_lower G x
  have := card_Z_twelve h4 pure cap d
  by_cases three : (Z G x).card = 3
  · have := twelve_three h4 pure cap d three
    omega
  omega

private theorem bare_back (sub : G ≤ F)
    (adj : ∀ a b, F.Adj a b ↔ G.Adj a b ∨ (a = x ∧ b = z) ∨ (a = z ∧ b = x))
    {v a} (vx : v ≠ x) (vz : v ≠ z) (e : Bare F v a) : Bare G v a := by
  have old := (adj v a).mp e.1
  refine ⟨old.resolve_right (fun h => h.elim (fun p => vx p.1) (fun p => vz p.1)),?_⟩
  rintro ⟨w,p,q⟩
  exact e.2 ⟨w,sub p,sub q⟩

private theorem bare_flip {v a} (e : Bare G v a) : Bare G a v :=
  ⟨e.1.symm,fun ⟨w,p,q⟩ => e.2 ⟨w,q,p⟩⟩

private theorem transfer (sub : G ≤ F) (new : F.Adj x z)
    (adj : ∀ a b, F.Adj a b ↔ G.Adj a b ∨ (a = x ∧ b = z) ∨ (a = z ∧ b = x))
    (nbr : F.neighborFinset x = insert z (G.neighborFinset x))
    (pure : F.degree x = bareDegree F x) :
    (∑ v ∈ outsiderSet F x, contactLambda2 F x v) ≤
      (∑ v ∈ outsiderSet G x, contactLambda2 G x v) + 2 * bareDegree G z := by
  have out : outsiderSet F x ⊆ outsiderSet G x := by
    intro v hv
    obtain ⟨mem,vx,no⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem,vx,fun e => no (sub e)⟩
  have point (v) (hv : v ∈ outsiderSet F x) :
      contactLambda2 F x v ≤ contactLambda2 G x v + (if Bare G z v then 2 else 0) := by
    obtain ⟨_,vx,no⟩ := mem_filter.mp hv
    have back {a} : Bare F v a → Bare G v a := bare_back sub adj vx (show v ≠ z by rintro rfl; exact no new)
    have bound : ((G.neighborFinset x).filter (Bare F v)).card ≤ contactB G x v := by
      apply card_le_card
      intro a ha
      exact mem_filter.mpr ⟨(mem_filter.mp ha).1,back (mem_filter.mp ha).2⟩
    rw [Ten.pure_cost pure]
    unfold contactLambda2
    unfold contactB at *
    rw [nbr,filter_insert]
    split
    next e =>
      rw [if_pos (bare_flip (back e))]
      have := card_insert_le z ((G.neighborFinset x).filter (Bare F v))
      omega
    split <;> omega
  have total := sum_le_sum point
  rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_comm] at total
  exact total.trans (Nat.add_le_add (sum_le_sum_of_subset out)
    (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ (subset_univ _)))))

theorem undominated (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (spare : Spare G) (pure : G.degree x = bareDegree G x) (d : G.degree x = 11)
    (hz : z ∈ outsiderSet G x) (none : ¬ ∃ y, G.Adj x y ∧ G.Adj z y) :
    150 ≤ ∑ v ∈ outsiderSet G x, contactLambda2 G x v := by
  obtain ⟨_,zx,xz⟩ := mem_filter.mp hz
  have high : 6 ≤ bareDegree G x := by omega
  have low : bareDegree G z < 6 := lt_of_not_ge (fun h => none (spare x z high h zx.symm xz))
  obtain ⟨F,hF,safe,keep,new,adj⟩ := add_bare_edge_with_adjacencies h4 zx.symm xz none
  have sub : G ≤ F := fun a b h => (adj a b).mpr (Or.inl h)
  have capF (U) (h : Safe F U) := cap U (safe U h)
  have nbr : F.neighborFinset x = insert z (G.neighborFinset x) := by
    ext u
    simp [adj,zx.symm,or_comm]
  have deg : F.degree x = 12 := by
    rw [← F.card_neighborFinset_eq_degree,nbr,card_insert_of_notMem
      (fun h => xz ((G.mem_neighborFinset _ _).mp h)),G.card_neighborFinset_eq_degree,d]
  have fp : F.degree x = bareDegree F x := by
    rw [bareDegree_eq_neighborFilter,← F.card_neighborFinset_eq_degree]
    congr 1
    symm
    apply filter_eq_self.mpr
    intro u hu
    rw [nbr] at hu
    exact (mem_insert.mp hu).elim (fun eq => eq.symm ▸ new) (fun h => keep _ _ (spoke pure h))
  have upper := transfer sub new.1 adj nbr fp
  have lower := floor_twelve hF capF fp deg
  omega

#print axioms undominated
end Erdos151.Order67.G11.PureAnchor.Eleven
