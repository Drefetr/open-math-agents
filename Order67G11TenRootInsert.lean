import Order67G11TenRootLocal

/-! Adding a bare spoke at a pure root changes only its new anchor's
contribution to contact. The new endpoint was low before insertion. -/
namespace Erdos151.Order67.G11.PureAnchor.Ten
open Finset SimpleGraph G12
open scoped Classical

variable {G F : SimpleGraph (Fin 67)} {x z : Fin 67}

theorem pure_cost (pure : G.degree x = bareDegree G x) (v : Fin 67) :
    contactLambda2 G x v = min 4 (2 * contactB G x v) := by
  have h : contactU G x v = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨u,w,p,yw⟩ := mem_filter.mp hy
    exact (spoke pure ((G.mem_neighborFinset _ _).mpr (mem_filter.mp u).2.1)).2
      ⟨w,(mem_filter.mp p).2.1.symm,yw.symm⟩
  rw [contactLambda2,h,add_zero]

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
    rw [pure_cost pure]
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
    (spare : Spare G) (pure : G.degree x = bareDegree G x) (d : G.degree x = 10)
    (hz : z ∈ outsiderSet G x) (none : ¬ ∃ y, G.Adj x y ∧ G.Adj z y) :
    136 ≤ ∑ v ∈ outsiderSet G x, contactLambda2 G x v := by
  obtain ⟨_,zx,xz⟩ := mem_filter.mp hz
  have high : 6 ≤ bareDegree G x := by omega
  have low : bareDegree G z < 6 := lt_of_not_ge (fun h => none (spare x z high h zx.symm xz))
  obtain ⟨F,hF,safe,keep,new,adj⟩ := add_bare_edge_with_adjacencies h4 zx.symm xz none
  have sub : G ≤ F := fun a b h => (adj a b).mpr (Or.inl h)
  have capF (U) (h : Safe F U) := cap U (safe U h)
  have nbr : F.neighborFinset x = insert z (G.neighborFinset x) := by
    ext u
    simp [adj,zx.symm,or_comm]
  have deg : F.degree x = 11 := by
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
  have near : Near F x := by
    intro v hv xv no
    have vz : v ≠ z := by rintro rfl; exact no new.1
    have le : bareDegree F v ≤ bareDegree G v := by
      apply card_le_card
      intro y h
      exact mem_filter.mpr ⟨mem_univ _,bare_back sub adj xv.symm vz (mem_filter.mp h).2⟩
    obtain ⟨y,xy,vy⟩ := spare x v high (hv.trans le) xv (fun e => no (sub e))
    exact ⟨y,sub xy,sub vy⟩
  have upper := transfer sub new.1 adj nbr fp
  have lower := eleven_near hF capF near fp deg
  omega

#print axioms undominated
end Erdos151.Order67.G11.PureAnchor.Ten
