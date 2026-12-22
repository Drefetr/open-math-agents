import Order67G11FuelWedge

namespace Erdos151.Order67.G11.PrivatePath
open Finset SimpleGraph G12
open scoped Classical
local notation "V" => Fin 67

variable {G : SimpleGraph V} {v : V} {p : V → V} {X : Finset V} {ends : V → Finset V}
    {i j k x y z : V}
local notation "S" => G.neighborFinset v

namespace Assignment
variable (h : Assignment G v p X ends)
include h

private theorem room_marked (hi : i ∈ S) (m : ¬Bare G v i) :
    (reserve G X ends i).card ≤ 10 - (row G v p X ends i).d - loss G v p X i := by
  have vi := (G.mem_neighborFinset _ _).mp hi
  obtain ⟨a,av,ai⟩ : ∃ a, G.Adj a v ∧ G.Adj a i := by
    by_contra bad
    exact m ⟨vi,bad⟩
  have as : a ∈ S := (G.mem_neighborFinset _ _).mpr av.symm
  let L := (skipped G v p X).filter (Bare G i)
  let B := mates X ends i ∪ reserve G X ends i
  have bx : B ⊆ X := union_subset (filter_subset _ _) (filter_subset _ _)
  have dis : Disjoint (mates X ends i) (reserve G X ends i) :=
    disjoint_left.mpr fun _ u w => (mem_filter.mp w).2.1 (mem_filter.mp u).2
  have dl : Disjoint B L := disjoint_left.mpr fun _ h₁ h₂ =>
    (mem_sdiff.mp (mem_filter.mp h₂).1).2 (bx h₁)
  have off : B ∪ L ⊆ coverOutsiders G v \ (S).image p :=
    union_subset (bx.trans h.rest) ((filter_subset _ _).trans sdiff_subset)
  have na : a ∉ B ∪ L := fun t =>
    (mem_coverOutsiders.mp (mem_sdiff.mp (off t)).1).2 av.symm
  have nv : v ∉ B ∪ L := fun t =>
    (mem_coverOutsiders.mp (mem_sdiff.mp (off t)).1).1 rfl
  have np : p i ∉ B ∪ L := fun t => (mem_sdiff.mp (off t)).2 (mem_image_of_mem _ hi)
  have sub : insert v (insert a (insert (p i) (B ∪ L))) ⊆ G.neighborFinset i := by
    intro y hy
    rw [G.mem_neighborFinset]
    simp only [B,mem_insert,mem_union] at hy
    rcases hy with rfl | rfl | rfl | (q | q) | q
    · exact vi.symm
    · exact ai.symm
    · exact (h.priv _ hi).2.1.symm
    · exact (h.touch_adj (mem_filter.mp q).1 (mem_filter.mp q).2).symm
    · exact (mem_filter.mp q).2.2
    · exact (mem_filter.mp q).2.1
  have vz : p i ≠ v := (mem_coverOutsiders.mp (h.priv_out hi)).1
  have az : p i ≠ a := fun e => h.priv_off hi (e.symm ▸ as)
  have count := (card_le_card sub).trans ((G.card_neighborFinset_eq_degree _).le.trans (h.hd _))
  rw [card_insert_of_notMem (by simp [av.ne.symm,vz.symm,nv]),
    card_insert_of_notMem (by simp [az.symm,na]),card_insert_of_notMem np,
    card_union_of_disjoint dl,card_union_of_disjoint dis] at count
  change _ ≤ 10 - (mates X ends i).card - L.card
  omega

private theorem room_bare (hi : i ∈ S) :
    (reserve G X ends i).card + ((S).filter fun j => Bare G v i ∧ G.Adj i (p j) ∧ i ≠ j).card ≤
      13 - bareDegree G i := by
  let T := (S).filter fun j => Bare G v i ∧ G.Adj i (p j) ∧ i ≠ j
  have sp : T ⊆ S := filter_subset _ _
  have sub : T.image p ⊆ markedNbrs G i := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    obtain ⟨js,_,ij,n⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_univ _,ij,fun e =>
      (h.priv_safe js).2 _ (mem_insert_self _ _) i
        (mem_insert_of_mem (mem_erase.mpr ⟨n,hi⟩)) (rev e)⟩
  have res : reserve G X ends i ⊆ markedNbrs G i := by
    intro x hx
    obtain ⟨xx,n,ix⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_univ _,ix,fun b =>
      (h.repair _ xx).2 i (mem_insert_of_mem (mem_sdiff.mpr ⟨hi,n⟩)) x (mem_insert_self _ _) b⟩
  have dis : Disjoint (reserve G X ends i) (T.image p) := by
    refine disjoint_left.mpr fun x hx q => ?_
    exact (mem_sdiff.mp (h.rest (mem_filter.mp hx).1)).2 (image_mono p sp q)
  have le := card_le_card (union_subset res sub)
  rw [card_union_of_disjoint dis,card_image_of_injOn (h.priv_inj.mono sp)] at le
  exact le.trans (by have := Generalisation12.Luna.original_partition G i; have := h.hd i; omega)

theorem reserve_total :
    (∑ i ∈ S, chords G id (reserve G X ends i)) + 6*(∑ i ∈ S, (row G v p X ends i).r) ≤
      2*∑ i ∈ S, Fuel.yy (row G v p X ends i) (loss G v p X i) := by
  let f (a : V) := ((S).filter fun j => Bare G v a ∧ G.Adj a (p j) ∧ a ≠ j).card
  have flip : (∑ i ∈ S, (row G v p X ends i).r) = ∑ i ∈ S, f i := by
    simp only [row,hid,f,card_filter]
    rw [sum_comm]
  rw [flip,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have b := h.bare_sum hi
  have size := h.hd i
  have m := chords_mantel h.h4 id i (reserve G X ends i) fun _ hx => (mem_filter.mp hx).2.2
  have sub : bareDegree G i - loss G v p X i + loss G v p X i = bareDegree G i := by omega
  by_cases bare : Bare G v i
  · have q : (reserve G X ends i).card + f i ≤ 13 - bareDegree G i := h.room_bare hi
    have fee (z : Nat) (hz : z ≤ 12) : 2*(z*z/4) ≤ 6*z := by interval_cases z <;> decide
    have := fee (reserve G X ends i).card (by omega)
    simp [Fuel.yy,row,bare,sub]
    omega
  · have z : f i = 0 := by simp [f,bare]
    have le := h.room_marked hi bare
    have inc := Nat.mul_le_mul le le
    simp only [Fuel.yy,row,bare,not_false_eq_true,decide_true,if_true,z,mul_zero,add_zero]
    exact m.trans (Nat.mul_le_mul_left 2 (Nat.div_le_div_right inc))

end Assignment
end Erdos151.Order67.G11.PrivatePath
