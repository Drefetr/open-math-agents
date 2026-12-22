import Order67G11ThreeChoice

/-! Each outsider uses its bare contacts together with the chosen
vertices covering all its common edges. -/
namespace Erdos151.Order67.G11.Three
open Finset SimpleGraph G12 Four
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {v x y i j : Fin 67} {W : Fin 67 → Fin 67 → Prop}

private structure Choice (G : SimpleGraph (Fin 67)) (v : Fin 67) (W : Fin 67 → Fin 67 → Prop)
    (x : Fin 67) (D : Finset (Fin 67)) : Prop where
  sub : D ⊆ G.neighborFinset v
  role : ∀ i ∈ D, Bare G x i ∨ Picks G v W x i
  safe : Safe G (insert x (G.neighborFinset v \ D))
  small : 2*D.card ≤ 2*contactB G v x + contactU G v x

private theorem choose_ends (h4 : G.CliqueFree 4) (s : (region G v).card ≤ 4)
    (ori : Orientation G v W) (x : Fin 67) : ∃ D, Choice G v W x D := by
  let B := (G.neighborFinset v).filter (Bare G x)
  obtain ⟨T,role,cover,size⟩ := plan_exists h4 s ori x
  have safe := Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v
  have num : B.card = contactB G v x := rfl
  refine ⟨B ∪ T,union_subset (filter_subset _ _) (fun _ hi => active_neighbor (role _ hi).1),?_,?_,?_⟩
  · intro i hi
    rcases mem_union.mp hi with h|h
    · exact Or.inl (mem_filter.mp h).2
    · exact Or.inr (role i h)
  · apply safe_insert (safe_subset safe sdiff_subset)
    · intro j hj e
      exact (mem_sdiff.mp hj).2 (mem_union_left _ (mem_filter.mpr ⟨(mem_sdiff.mp hj).1,e⟩))
    rintro a ha b hb ⟨xa,xb,ab⟩
    have left : a ∈ commonNeighbours G v x :=
      mem_filter.mpr ⟨mem_univ _,(G.mem_neighborFinset _ _).mp (mem_sdiff.mp ha).1,xa⟩
    have right : b ∈ commonNeighbours G v x :=
      mem_filter.mpr ⟨mem_univ _,(G.mem_neighborFinset _ _).mp (mem_sdiff.mp hb).1,xb⟩
    obtain ⟨l,r⟩ := nonisolated_of_adj_common left right ab
    rcases cover a l b r ab with h|h
    · exact (mem_sdiff.mp ha).2 (mem_union_right _ h)
    · exact (mem_sdiff.mp hb).2 (mem_union_right _ h)
  have := card_union_le B T
  omega

private theorem end_adj (h : Bare G x i ∨ Picks G v W x i) : G.Adj x i :=
  h.elim And.left (fun p => active_adj p.1)

private theorem end_apart (h4 : G.CliqueFree 4) (ori : Orientation G v W)
    (s : (region G v).card ≤ 4)
    (l : Bare G x i ∨ Picks G v W x i) (r : Bare G y i ∨ Picks G v W y i) :
    ¬ G.Adj x y := by
  have xi := end_adj l
  have yi := end_adj r
  rcases l with bare|p
  · exact fun xy => bare.2 ⟨y,xy.symm,yi⟩
  rcases r with bare|q
  · exact fun xy => bare.2 ⟨x,xy,xi⟩
  exact p.apart h4 ori s q

theorem exists_assignment_four (G : SimpleGraph (Fin 67)) (v : Fin 67)
    (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (d : G.degree v = 13) (b : 9 ≤ bareDegree G v) :
    ∃ ends, Assignment G v ends := by
  have size : (region G v).card ≤ 4 := by
    rw [region,nonbare_filter_card,G.card_neighborFinset_eq_degree,← bareDegree_eq_neighborFilter,d]
    omega
  obtain ⟨W,ori⟩ := orientation h4 size
  choose ends good using choose_ends h4 size ori
  refine ⟨ends,fun x _ => (good x).sub,?_,fun x _ _ hi => end_adj ((good x).role _ hi),
    fun x _ => (good x).safe,?_,fun x _ => (good x).small⟩
  · intro x hx
    have lim := cap _ (good x).safe
    have miss : x ∉ G.neighborFinset v \ ends x :=
      fun h => (mem_coverOutsiders.mp hx).2 ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp h).1)
    rw [card_insert_of_notMem miss,card_sdiff_of_subset (good x).sub,
      G.card_neighborFinset_eq_degree,d] at lim
    omega
  rintro x _ y _ ⟨i,hi⟩
  exact end_apart h4 ori size ((good x).role i (mem_inter.mp hi).1)
    ((good y).role i (mem_inter.mp hi).2)

#print axioms exists_assignment_four
end Erdos151.Order67.G11.Three
