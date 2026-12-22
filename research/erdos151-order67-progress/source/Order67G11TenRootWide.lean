import Order67G11TenRootShort

/-! With thirteen zeros, an undominated zero cannot have bare degree
eleven. It has four neighbours among the zeros, at most three via bare
edges, and its degree is at most twelve. -/
namespace Erdos151.Order67.G11.PureAnchor.Ten
open Finset SimpleGraph G12 Erdos151.Order67.G11.PureAnchor.Small
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {x y z : Fin 67}

theorem zero_nbrs (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 10)
    (lo : 13 ≤ (Z G x).card) (hz : z ∈ Z G x) : 4 ≤ rZ G x z := by
  have top : h G x z ≤ 8 := by
    apply card_le_eight_of_triangle_free_on (G := Gᶜ) ramseyThreeFourOnNine (by simpa using h4)
    intro T hs tri
    have sub : T ⊆ link G x z := coe_subset.mp hs
    have ind : G.IsIndepSet T := by simpa only [isClique_compl] using tri.1
    have all : G.IsIndepSet (insert z T : Finset (Fin 67)) := by
      intro i hi j hj ne a
      rcases mem_insert.mp hi with eq|hi' <;> rcases mem_insert.mp hj with eq'|hj' <;> subst_vars
      · exact ne rfl
      · exact (mem_link.mp (sub hj')).2.2 a
      · exact (mem_link.mp (sub hi')).2.2 a.symm
      exact ind hi' hj' ne a
    have inZ := insert_subset hz (sub.trans (link_subset G x z))
    have ok := safe_union_of_independent (independent pure) all
      (fun a ha u hu => zero_contact ha (inZ hu))
    have lim := cap _ ok
    rw [card_union_of_disjoint ((disjoint_Z G x).mono_right inZ),card_S,d,
      card_insert_of_notMem (fun e => (mem_link.mp (sub e)).1 rfl),tri.2] at lim
    omega
  have := split_degree hz
  omega

theorem light_miss (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 10)
    (lo : 13 ≤ (Z G x).card) (hz : z ∈ Z G x)
    (none : ¬∃ y, G.Adj x y ∧ G.Adj z y) : bareDegree G z ≤ 10 := by
  have size : G.degree z ≤ 12 := by
    have miss (y) (hy : y ∈ G.neighborFinset z) : ¬G.Adj x y :=
      fun e => none ⟨y,e,(G.mem_neighborFinset _ _).mp hy⟩
    have safe := Erdos151.Order67.safe_insert (v:=x) (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 z)
      (fun y hy b => miss y hy b.1) (fun y hy _ _ e => miss y hy e.1)
    have out : x ∉ G.neighborFinset z :=
      fun h => (mem_filter.mp (mem_filter.mp hz).1).2.2 ((G.mem_neighborFinset _ _).mp h).symm
    have := cap _ safe
    rw [card_insert_of_notMem out,card_neighborFinset_eq_degree] at this
    omega
  let T := (Z G x).filter (Bare G z)
  have ind : G.IsIndepSet T := fun i hi j hj _ e =>
    (mem_filter.mp hi).2.2 ⟨j,(mem_filter.mp hj).2.1.symm,e.symm⟩
  have sub : T ⊆ Z G x := filter_subset _ _
  have lim := cap _ (safe_union_of_independent (independent pure) ind
    (fun _ ha _ ht => zero_contact ha (sub ht)))
  rw [card_union_of_disjoint ((disjoint_Z G x).mono_right sub),card_S,d] at lim
  have le : rZ G x z ≤ T.card + (markedNbrs G z).card := by
    apply le_trans _ (card_union_le T (markedNbrs G z))
    apply card_le_card
    intro y hy
    obtain ⟨hy,zy⟩ := mem_filter.mp hy
    by_cases b : Bare G z y
    · exact mem_union_left _ (mem_filter.mpr ⟨hy,b⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,zy,b⟩)
  have := Generalisation12.Luna.original_partition G z
  have := zero_nbrs h4 cap pure d lo hz
  have notone : (markedNbrs G z).card ≠ 1 := by
    intro e
    obtain ⟨y,ey⟩ := card_eq_one.mp e
    have mark : y ∈ markedNbrs G z := ey.symm ▸ mem_singleton_self _
    obtain ⟨zy,nb⟩ := (mem_filter.mp mark).2
    apply nb
    refine ⟨zy,?_⟩
    rintro ⟨p,pz,py⟩
    have bare : p ∈ markedNbrs G z := mem_filter.mpr ⟨mem_univ _,pz.symm,not_bare_of_common zy py.symm⟩
    rw [ey,mem_singleton] at bare
    exact py.ne bare
  omega

end Erdos151.Order67.G11.PureAnchor.Ten
