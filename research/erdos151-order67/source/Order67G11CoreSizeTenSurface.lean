import Order67G11CoreSizeTwenty

/-! A ten-position obstruction is used only through a lower bound on
internal degrees, with one extra unit for a vertex that must be light. -/
namespace Erdos151.Order67.G11Core.Ten
open Finset SimpleGraph
open scoped Classical

abbrev U := Fin 10

def Peer (A : SimpleGraph U) (i j : U) : Prop :=
  i ≠ j ∧ ¬ A.Adj i j ∧ 6 ≤ (A.neighborFinset i ∩ A.neighborFinset j).card

noncomputable def bonus (A : SimpleGraph U) (i : U) : Nat :=
  if A.degree i = 0 ∨ 2 ≤ (univ.filter (Peer A i)).card then 1 else 0

structure Obstruction (A : SimpleGraph U) : Prop where
  low : ∀ i j, i ≠ j → 5 ≤ A.degree i ∨ 5 ≤ A.degree j
  total : 64 ≤ ∑ i, (A.degree i + bonus A i)

variable {n : Nat} {G Q : SimpleGraph (Fin n)}

noncomputable def rem (Q : SimpleGraph (Fin n)) (v : Fin n) := active Q \ insert v (Q.neighborFinset v)

noncomputable def pad (Q : SimpleGraph (Fin n)) (v : Fin n) :=
  if 10 ≤ Q.degree v then insert v (rem Q v) else rem Q v

def Covered (Q : SimpleGraph (Fin n)) : Prop :=
  ∀ v, 9 ≤ Q.degree v → ∃ f : U → Fin n, Function.Injective f ∧
    univ.image f = pad Q v ∧ Obstruction (Q.comap f)

theorem rem_pad (Q : SimpleGraph (Fin n)) (v : Fin n) : rem Q v ⊆ pad Q v := by
  unfold pad
  split
  · exact subset_insert _ _
  · exact Subset.rfl

theorem pad_sub (Q : SimpleGraph (Fin n)) (v : Fin n) : pad Q v ⊆ insert v (rem Q v) := by
  unfold pad
  split
  · exact Subset.rfl
  · exact subset_insert _ _

theorem pad_miss {v x : Fin n} (h : x ∈ pad Q v) : ¬ Q.Adj v x := by
  rcases mem_insert.mp (pad_sub Q v h) with rfl|a
  · exact Q.loopless.irrefl _
  · exact fun e => (mem_sdiff.mp a).2 (mem_insert_of_mem ((Q.mem_neighborFinset _ _).mpr e))

theorem pad_card (core : Critical G Q) (order : (active Q).card = 20)
    {v : Fin n} (d : 9 ≤ Q.degree v) : (pad Q v).card = 10 := by
  have hv : v ∈ active Q := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have ss : insert v (Q.neighborFinset v) ⊆ active Q :=
    insert_subset hv (fun x h => active_of_adj ((Q.mem_neighborFinset _ _).mp h))
  have size : (rem Q v).card = 20 - (Q.degree v + 1) := by
    unfold rem
    rw [card_sdiff_of_subset ss,card_insert_of_notMem (Q.notMem_neighborFinset_self v),
      Q.card_neighborFinset_eq_degree,order]
  have := core.degree_add_ten v
  unfold pad
  split
  · rw [card_insert_of_notMem (by simp [rem])]
    omega
  · omega

theorem Covered.low {v x y : Fin n} (cover : Covered Q) (d : 9 ≤ Q.degree v)
    (hx : x ∈ rem Q v) (hy : y ∈ rem Q v) (ne : x ≠ y) :
    5 ≤ ((pad Q v).filter (Q.Adj x)).card ∨ 5 ≤ ((pad Q v).filter (Q.Adj y)).card := by
  obtain ⟨f,inj,im,ob⟩ := cover v d
  obtain ⟨i,_,rfl⟩ := mem_image.mp (im.symm ▸ rem_pad Q v hx : x ∈ univ.image f)
  obtain ⟨j,_,rfl⟩ := mem_image.mp (im.symm ▸ rem_pad Q v hy : y ∈ univ.image f)
  have up (a : U) : (Q.comap f).degree a ≤ ((pad Q v).filter (Q.Adj (f a))).card := by
    rw [← card_neighborFinset_eq_degree,← card_image_of_injective _ inj]
    apply card_le_card
    intro w hw
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hw
    exact mem_filter.mpr ⟨im ▸ mem_image.mpr ⟨k,mem_univ _,rfl⟩,
      ((Q.comap f).mem_neighborFinset _ _).mp hk⟩
  exact (ob.low i j (ne ∘ congrArg f)).imp (fun h => h.trans (up _)) (fun h => h.trans (up _))

theorem peer_light (core : Critical G Q) (order : (active Q).card = 20)
    (cover : Covered Q) {f : U → Fin n} (inj : Function.Injective f) {i : U}
    (h : 2 ≤ (univ.filter (Peer (Q.comap f) i)).card) : Q.degree (f i) ≤ 8 := by
  by_contra! heavy
  let A := Q.comap f
  have aux (j : U) (p : Peer A i j) :
      f j ∈ rem Q (f i) ∧ ((pad Q (f i)).filter (Q.Adj (f j))).card ≤ 4 := by
    let C := (A.neighborFinset i ∩ A.neighborFinset j).image f
    let E := (pad Q (f i)).filter (Q.Adj (f j))
    have big : 6 ≤ C.card := by unfold C; rw [card_image_of_injective _ inj]; exact p.2.2
    have sub : C ⊆ Q.neighborFinset (f j) ∩ Q.neighborFinset (f i) := by
      intro x hx
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
      obtain ⟨a,b⟩ := mem_inter.mp hk
      exact mem_inter.mpr ⟨(Q.mem_neighborFinset _ _).mpr ((A.mem_neighborFinset _ _).mp b),
        (Q.mem_neighborFinset _ _).mpr ((A.mem_neighborFinset _ _).mp a)⟩
    have sep : Disjoint C E := disjoint_left.mpr fun x hx he =>
      pad_miss (mem_filter.mp he).1 ((Q.mem_neighborFinset _ _).mp (mem_inter.mp (sub hx)).2)
    have sum := card_le_card (show C ∪ E ⊆ Q.neighborFinset (f j) from
      union_subset (sub.trans inter_subset_left)
        (fun x hx => (Q.mem_neighborFinset _ _).mpr (mem_filter.mp hx).2))
    rw [card_union_of_disjoint sep,card_neighborFinset_eq_degree] at sum
    have := core.degree_add_ten (f j)
    refine ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,?_⟩,by change E.card ≤ 4; omega⟩
    intro hm
    rcases mem_insert.mp hm with h|h
    · exact p.1 (inj h.symm)
    · exact p.2.1 ((Q.mem_neighborFinset _ _).mp h)
  obtain ⟨j,hj,k,hk,ne⟩ := one_lt_card.mp h
  obtain ⟨x,a⟩ := aux j (mem_filter.mp hj).2
  obtain ⟨y,b⟩ := aux k (mem_filter.mp hk).2
  have := cover.low heavy x y (inj.ne ne)
  omega

end Erdos151.Order67.G11Core.Ten
