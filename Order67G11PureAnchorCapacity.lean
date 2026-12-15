import Order67G11PureAnchorProtect

/-! Each full group claims a distinct neighbour of an outsider. At
equality, sharing that neighbour forces an edge between the outsiders
and makes their sets of adjacent anchors incomparable. -/
namespace Erdos151.Order67.G11.PureAnchor
open Finset SimpleGraph G12
open scoped Classical
local notation "V" => Fin 67

variable {G : SimpleGraph V} {x y z w : V}

theorem private_capacity (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (x z : V) :
    rZ G x z + (A G x z).card +
      (∑ y ∈ full G x, ((P G x y).filter (G.Adj z)).card) ≤ 13 := by
  let F := fun y => (P G x y).filter (G.Adj z)
  let U := (Z G x).filter (G.Adj z)
  have dis : Disjoint U (A G x z) :=
    (disjoint_Z G x).symm.mono (filter_subset _ _) (filter_subset _ _)
  have dis' : Disjoint (U ∪ A G x z) ((full G x).biUnion F) := by
    refine disjoint_left.mpr ?_
    intro p hp h
    obtain ⟨y,hy,f⟩ := mem_biUnion.mp h
    have py := (mem_filter.mp f).1
    rcases mem_union.mp hp with u|a
    · exact disjoint_left.mp (P_disjoint_Z (mem_filter.mp hy).1) py (mem_filter.mp u).1
    exact disjoint_left.mp (disjoint_P G x y) (mem_filter.mp a).1 py
  have sub : U ∪ A G x z ∪ ((full G x).biUnion F) ⊆ G.neighborFinset z := by
    intro p hp
    apply (G.mem_neighborFinset _ _).mpr
    rcases mem_union.mp hp with u|f
    · rcases mem_union.mp u with z'|a
      · exact (mem_filter.mp z').2
      exact (mem_filter.mp a).2.symm
    obtain ⟨y,_,h⟩ := mem_biUnion.mp f
    exact (mem_filter.mp h).2
  have bound := (card_le_card sub).trans
    (cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 z))
  rw [card_union_of_disjoint dis',card_union_of_disjoint dis,
    count_private G x F (fun _ _ => filter_subset _ _)] at bound
  exact bound

theorem has_contact (pure : G.degree x = bareDegree G x)
    (cap : ∀ U, Safe G U → U.card ≤ 13) (hz : z ∈ Z G x) (hy : y ∈ full G x) :
    1 ≤ ((P G x y).filter (G.Adj z)).card := by
  obtain ⟨p,hp,zp,_⟩ := protect pure cap hz hy
  exact card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,zp⟩⟩

theorem capacity (h4 : G.CliqueFree 4) (pure : G.degree x = bareDegree G x)
    (cap : ∀ U, Safe G U → U.card ≤ 13) (hz : z ∈ Z G x) : loadZ G x z ≤ 13 := by
  apply le_trans _ (private_capacity h4 cap x z)
  apply Nat.add_le_add_left
  simpa using sum_le_sum (fun y hy => has_contact pure cap hz hy)

theorem unique_contact (h4 : G.CliqueFree 4) (pure : G.degree x = bareDegree G x)
    (cap : ∀ U, Safe G U → U.card ≤ 13) (hz : z ∈ Z G x) (hy : y ∈ full G x)
    (tight : 13 ≤ loadZ G x z) : ((P G x y).filter (G.Adj z)).card = 1 := by
  have ub := private_capacity h4 cap x z
  rw [← add_sum_erase _ _ hy] at ub
  have rest := sum_le_sum (s := (full G x).erase y)
    (fun a ha => has_contact pure cap hz (mem_of_mem_erase ha))
  rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hy] at rest
  have := has_contact pure cap hz hy
  unfold loadZ at tight
  omega

private theorem contact_only (h4 : G.CliqueFree 4) (pure : G.degree x = bareDegree G x)
    (cap : ∀ U, Safe G U → U.card ≤ 13) (hz : z ∈ Z G x) (hy : y ∈ full G x)
    (tight : 13 ≤ loadZ G x z) {p q : V} (hp : p ∈ P G x y) (zp : G.Adj z p)
    (hq : q ∈ P G x y) (zq : G.Adj z q) : q = p := by
  obtain ⟨u,e⟩ := card_eq_one.mp (unique_contact h4 pure cap hz hy tight)
  have p' : p ∈ (P G x y).filter (G.Adj z) := mem_filter.mpr ⟨hp,zp⟩
  have q' : q ∈ (P G x y).filter (G.Adj z) := mem_filter.mpr ⟨hq,zq⟩
  rw [e,mem_singleton] at p' q'
  exact q'.trans p'.symm

theorem shared_contact (h4 : G.CliqueFree 4) (pure : G.degree x = bareDegree G x)
    (cap : ∀ U, Safe G U → U.card ≤ 13) (d : G.degree x = 11)
    (hz : z ∈ Z G x) (hw : w ∈ Z G x) (ne : z ≠ w) (hy : y ∈ full G x)
    (tz : 13 ≤ loadZ G x z) (tw : 13 ≤ loadZ G x w) {p : V}
    (hp : p ∈ P G x y) (zp : G.Adj z p) (wp : G.Adj w p) :
    G.Adj z w ∧ ¬ A G x z ⊆ A G x w := by
  have sy : y ∈ S G x := (mem_filter.mp hy).1
  have zw : G.Adj z w := by
    by_contra no
    let B := (P G x y).erase p ∪ ({z,w} : Finset V)
    have zz (a) (ha : a ∈ (P G x y).erase p) : ¬ G.Adj z a :=
      fun za => (mem_erase.mp ha).1
        (contact_only h4 pure cap hz hy tz hp zp (mem_of_mem_erase ha) za)
    have ww (a) (ha : a ∈ (P G x y).erase p) : ¬ G.Adj w a :=
      fun wa => (mem_erase.mp ha).1
        (contact_only h4 pure cap hw hy tw hp wp (mem_of_mem_erase ha) wa)
    have ind : G.IsIndepSet B := by
      intro a ha b hb diff e
      change a ∈ B at ha
      change b ∈ B at hb
      simp only [B,mem_union,mem_insert,mem_singleton] at ha hb
      rcases ha with h|rfl|rfl <;> rcases hb with g|rfl|rfl
      · exact private_independent G x y (mem_of_mem_erase h) (mem_of_mem_erase g) diff e
      · exact zz _ h e.symm
      · exact ww _ h e.symm
      · exact zz _ g e
      · exact e.ne rfl
      · exact no e
      · exact ww _ g e
      · exact no e.symm
      · exact e.ne rfl
    have free : Safe G ((S G x).erase y ∪ B) := by
      refine safe_union_of_independent ?_ ind ?_
      · intro a ha b hb
        exact independent pure (mem_of_mem_erase ha) (mem_of_mem_erase hb)
      intro a ha b hb
      simp only [B,mem_union,mem_insert,mem_singleton] at hb
      rcases hb with h|rfl|rfl
      · exact (private_contact (mem_of_mem_erase h)).2 a ha
      · exact zero_contact (mem_of_mem_erase ha) hz
      · exact zero_contact (mem_of_mem_erase ha) hw
    have sub : ({z,w} : Finset V) ⊆ Z G x := insert_subset_iff.mpr ⟨hz,singleton_subset_iff.mpr hw⟩
    have dis : Disjoint ((S G x).erase y) B :=
      disjoint_union_right.mpr ⟨(disjoint_P G x y).mono (erase_subset _ _) (erase_subset _ _),
        (disjoint_Z G x).mono (erase_subset _ _) sub⟩
    have num := cap _ free
    rw [card_union_of_disjoint dis] at num
    unfold B at num
    rw [card_union_of_disjoint ((P_disjoint_Z sy).mono (erase_subset p _) sub),
      card_erase_of_mem hp,card_erase_of_mem sy,full_size pure cap hy,r,card_S,d] at num
    simp [ne] at num
  refine ⟨zw,fun incl => ?_⟩
  obtain ⟨q,hq,zq,h⟩ := protect pure cap hz hy
  obtain rfl := contact_only h4 pure cap hz hy tz hp zp hq zq
  rcases h with bare|⟨a,ha,za,pa⟩
  · exact bare.2 ⟨w,zw.symm,wp⟩
  have aw := (mem_filter.mp (incl (mem_filter.mpr ⟨mem_of_mem_erase ha,za.symm⟩))).2
  apply h4 _ ((G.is3Clique_triple_iff.mpr ⟨zw,zp,wp⟩).insert (a := a) ?_)
  intro b hb
  simp only [mem_insert,mem_singleton] at hb
  rcases hb with rfl|rfl|rfl
  · exact za.symm
  · exact aw
  · exact pa.symm

#print axioms private_capacity
#print axioms capacity
#print axioms unique_contact
#print axioms shared_contact
end Erdos151.Order67.G11.PureAnchor
