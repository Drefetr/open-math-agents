import Order67G11RepairPair

namespace Erdos151.Order67.G11.Repair
open Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical

variable (G : SimpleGraph (Fin 67)) (X : ∀ y, SharedRoot G y 13)
  (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
  (v : Fin 67) (d : G.degree v = 13)
  (raw : 2*(∑ y ∈ univ.filter (Bare G v),(bareDegree G y-1)) +
    ∑ y ∈ markedNbrs G v, markedPrice G X y v ≤ 186 + 2*excess G v)

noncomputable def reverseCharge (x : Fin 67) : Nat :=
  if 5 ≤ G.degree x - bareDegree G x then 2*contactB G x v + contactU G x v - 4 else 0

include h4 cap d raw in
theorem pair_payment {i x y : Fin 67} (hi : i ∈ G.neighborFinset v)
    (hx : x ∈ repairGroup G v i) (hy : y ∈ repairGroup G v i) (ne : x ≠ y) :
    contactB G v x = 0 ∧ 2 ≤ contactU G v x ∧ contactU G v x ≤ reverseCharge G v x := by
  obtain ⟨a,b,ab,ba,bb,xy,xa,ya,xb,yb⟩ := support_twice G X h4 cap v d raw hi hx hy ne
  have s := Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v
  have xi := meets_of_mem_repairGroup G v i x s hi hx
  have yi := meets_of_mem_repairGroup G v i y s hi hy
  have b0 : contactB G v x = 0 := by
    unfold contactB
    rw [card_eq_zero,eq_empty_iff_forall_notMem]
    intro j hj
    obtain ⟨hj,n⟩ := mem_filter.mp hj
    by_cases e : j = i
    · subst j; exact not_bare_of_common xy yi n
    exact (mem_repairGroup.mp hx).2.2.2 x (mem_insert_self _ _) j (mem_insert_of_mem (mem_erase.mpr ⟨e,hj⟩)) n
  have u : 2 ≤ contactU G v x := by
    by_contra l
    have val := contactU_ne_one G v x
    have no := (addable_iff_zero_contacts G v x s (mem_repairGroup.mp hx).1).mpr ⟨b0,by omega⟩
    exact (mem_repairGroup.mp hx).2.1 (mem_filter.mpr ⟨(mem_repairGroup.mp hx).1,no⟩)
  have rev : 2 ≤ contactB G x v := by
    unfold contactB
    have sub : {a,b} ⊆ (G.neighborFinset x).filter (Bare G v) := by
      exact insert_subset_iff.mpr ⟨mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr xa,ba⟩,
        singleton_subset_iff.mpr (mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr xb,bb⟩)⟩
    simpa [ab] using card_le_card sub
  have revU : contactU G v x = contactU G x v := by
    have common : commonNeighbours G v x = commonNeighbours G x v := by
      ext j
      simp [commonNeighbours,and_comm]
    simp only [contactU_eq_target_card,contactUTarget,common]
  have many : 5 ≤ G.degree x - bareDegree G x := by
    let U := contactUTarget G v x
    have sub : U ⊆ markedNbrs G x := by
      intro z hz
      exact low_marked_flip G (contactU_witness_marked (mem_filter.mp hz).1 (mem_filter.mp hz).2).2
    have other : {a,b,y} ⊆ markedNbrs G x := by
      refine insert_subset_iff.mpr ⟨mem_filter.mpr ⟨mem_univ _,xa,not_bare_of_common xy ya⟩,?_⟩
      refine insert_subset_iff.mpr ⟨mem_filter.mpr ⟨mem_univ _,xb,not_bare_of_common xy yb⟩,?_⟩
      exact singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,xy,not_bare_of_common xi yi.symm⟩)
    have dis : Disjoint U {a,b,y} := by
      rw [Finset.disjoint_left]
      intro z hz h
      have mk := (mem_filter.mp (contactU_witness_marked
        (mem_filter.mp hz).1 (mem_filter.mp hz).2).1).2
      rcases mem_insert.mp h with e|h
      · subst z; exact mk.2 (low_bare_flip G ba)
      rcases mem_insert.mp h with e|h
      · subst z; exact mk.2 (low_bare_flip G bb)
      · have := mem_singleton.mp h
        subst z
        exact out G v hy ((G.mem_neighborFinset _ _).mpr mk.1.symm)
    have cnt := card_le_card (union_subset sub other)
    rw [card_union_of_disjoint dis,show ( {a,b,y} : Finset (Fin 67)).card = 3 by
      simp [ab,ya.ne.symm,yb.ne.symm]] at cnt
    change contactU G v x + 3 ≤ _ at cnt
    have := original_partition G x
    omega
  refine ⟨b0,u,?_⟩
  rw [reverseCharge,if_pos many]
  omega

include h4 cap d raw in
theorem other_repair {i x : Fin 67} (hi : i ∈ G.neighborFinset v)
    (hx : x ∈ repairGroup G v i) (mark : ¬Bare G x i) :
    ∃ y ∈ repairGroup G v i, x ≠ y := by
  by_contra! no
  have eq := (paid G h4 cap v d ((charged G X v).trans raw)).2.1 i hi
  have sub : repairGroup G v i = {x} := by
    ext z
    exact ⟨fun h => mem_singleton.mpr (no z h).symm, fun h => (mem_singleton.mp h).symm ▸ hx⟩
  simp [sub,mark] at eq

include h4 cap d raw in
private theorem cheap_pair {i x y : Fin 67} (hi : i ∈ G.neighborFinset v)
    (hx : x ∈ repairGroup G v i) (hy : y ∈ repairGroup G v i) (ne : x ≠ y)
    (cheap : contactU G v x = 2) :
    6 ≤ ∑ z ∈ coverOutsiders G v, reverseCharge G v z := by
  have pay := pair_payment G X h4 cap v d raw hi hx hy ne
  have pay' := pair_payment G X h4 cap v d raw hi hy hx ne.symm
  have s := Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v
  obtain ⟨outx,no,_⟩ := mem_repairGroup.mp hx
  obtain ⟨u,hu,w,hw,uw,ad,su,sw⟩ :=
    exists_two_repairs_of_contactU_eq_two G v x h4 s outx pay.1 cheap
  have xi := meets_of_mem_repairGroup G v i x s hi hx
  have yi := meets_of_mem_repairGroup G v i y s hi hy
  have xu := mem_repairGroup_of_safe outx no su
  have xw := mem_repairGroup_of_safe outx no sw
  have xu' := meets_of_mem_repairGroup G v u x s hu xu
  have xw' := meets_of_mem_repairGroup G v w x s hw xw
  obtain ⟨j,hj,ij,xj⟩ : ∃ j ∈ G.neighborFinset v, G.Adj i j ∧ x ∈ repairGroup G v j := by
    by_cases eq : u = i
    · subst u; exact ⟨w,hw,ad,xw⟩
    by_cases eq' : w = i
    · subst w; exact ⟨u,hu,ad.symm,xu⟩
    exact False.elim ((mem_repairGroup.mp hx).2.2.1 x (mem_insert_self _ _)
      u (mem_insert_of_mem (mem_erase.mpr ⟨eq,hu⟩)) w
      (mem_insert_of_mem (mem_erase.mpr ⟨eq',hw⟩)) ⟨xu',xw',ad⟩)
  obtain ⟨z,hz,xz⟩ := other_repair G X h4 cap v d raw hj xj (not_bare_of_common xi ij)
  have payz := pair_payment G X h4 cap v d raw hj hz xj xz.symm
  have yz : y ≠ z := by
    intro e
    subst z
    obtain ⟨_,_,xy,_⟩ := joint_support G h4 cap v d hi hx hy ne
    have yj := meets_of_mem_repairGroup G v j y s hj hz
    have xj' := meets_of_mem_repairGroup G v j x s hj xj
    exact no_triangle_in_neighborSet G x h4 ((G.mem_neighborFinset _ _).mpr xy)
      ((G.mem_neighborFinset _ _).mpr xi) ((G.mem_neighborFinset _ _).mpr xj') ⟨yi,yj,ij⟩
  have sub : {x,y,z} ⊆ coverOutsiders G v := insert_subset_iff.mpr ⟨outx,insert_subset_iff.mpr
    ⟨(mem_repairGroup.mp hy).1,singleton_subset_iff.mpr (mem_repairGroup.mp hz).1⟩⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := reverseCharge G v) sub (by intros; omega))
  rw [sum_insert (by simp [ne,xz]),sum_insert (by simp [yz]),sum_singleton]
  omega

include h4 cap d raw in
theorem split_repairs :
    (∀ i ∈ G.neighborFinset v, ∃ p ∈ repairGroup G v i, Bare G p i) ∨
    6 ≤ ∑ x ∈ coverOutsiders G v, reverseCharge G v x := by
  by_cases all : ∀ i ∈ G.neighborFinset v, ∃ p ∈ repairGroup G v i, Bare G p i
  · exact Or.inl all
  right
  push Not at all
  obtain ⟨i,hi,none⟩ := all
  obtain ⟨x,hx⟩ : (repairGroup G v i).Nonempty := by
    have eq := (paid G h4 cap v d ((charged G X v).trans raw)).2.1 i hi
    by_contra h
    simp [not_nonempty_iff_eq_empty.mp h] at eq
  obtain ⟨y,hy,ne⟩ := other_repair G X h4 cap v d raw hi hx (none x hx)
  by_cases a : contactU G v x = 2
  · exact cheap_pair G X h4 cap v d raw hi hx hy ne a
  by_cases b : contactU G v y = 2
  · exact cheap_pair G X h4 cap v d raw hi hy hx ne.symm b
  have pay := pair_payment G X h4 cap v d raw hi hx hy ne
  have pay' := pair_payment G X h4 cap v d raw hi hy hx ne.symm
  have sub : {x,y} ⊆ coverOutsiders G v := insert_subset_iff.mpr
    ⟨(mem_repairGroup.mp hx).1,singleton_subset_iff.mpr (mem_repairGroup.mp hy).1⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := reverseCharge G v) sub (by intros; omega))
  rw [sum_insert (by simp [ne]),sum_singleton]
  omega

#print axioms split_repairs

end Erdos151.Order67.G11.Repair
