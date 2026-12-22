import Order67G11PrivateSafety
import Order67G11PrivateScalar

namespace Erdos151.Order67.G11.PrivatePath
open Finset SimpleGraph G12
open scoped Classical
local notation "V" => Fin 67

variable {G : SimpleGraph V} {v : V} {p : V → V} {X : Finset V} {ends : V → Finset V}
    {i j k x y z : V}
local notation "S" => G.neighborFinset v


noncomputable def single (G : SimpleGraph V) (v : V) (p : V → V)
    (X : Finset V) (ends : V → Finset V) (i : V) :=
  (mates X ends i).filter fun x => (shared G v p i (opp ends i x)).card = 1

noncomputable def row (G : SimpleGraph V) (v : V) (p : V → V)
    (X : Finset V) (ends : V → Finset V) (i : V) : Row :=
  ⟨decide (¬ Bare G v i),bareDegree G i - loss G v p X i,(mates X ends i).card,
    (hid G v p i).card,(single G v p X ends i).card,slots G v i⟩

theorem rev {u w : V} (a : Bare G u w) : Bare G w u :=
  ⟨a.1.symm,fun ⟨t,b,c⟩ => a.2 ⟨t,c,b⟩⟩

namespace Assignment
variable (h : Assignment G v p X ends)
include h

theorem degree_room (hi : i ∈ S) :
    (mates X ends i).card + (hid G v p i).card + (X.filter (G.Adj (p i))).card ≤ 12 := by
  let T := (mates X ends i).image (fun x => p (opp ends i x))
  let B := X.filter (G.Adj (p i))
  let H := hid G v p i
  have hc : T.card = (mates X ends i).card := card_image_of_injOn fun _ hx _ hy e =>
    h.opposite_inj i hx hy (h.priv_inj (h.pair hx).2.2 (h.pair hy).2.2 e)
  have hs : H ⊆ S := filter_subset _ _
  have xh : ∀ a ∈ T, ∃ j ∈ S, p j = a := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact ⟨_,(h.pair hx).2.2,rfl⟩
  have df : Disjoint T H := by
    apply Finset.disjoint_left.mpr
    intro a ha m
    obtain ⟨j,hj,rfl⟩ := xh a ha
    exact h.priv_off hj (hs m)
  have dg : Disjoint (T ∪ H) B := by
    apply Finset.disjoint_left.mpr
    intro a ha m
    rcases mem_union.mp ha with t|t
    · obtain ⟨j,hj,rfl⟩ := xh a t
      exact h.priv_ne hj (mem_filter.mp m).1 rfl
    · exact h.rest_off (mem_filter.mp m).1 (hs t)
  have no : i ∉ T ∪ H ∪ B := by
    intro u
    simp only [mem_union] at u
    rcases u with (m|m)|m
    · obtain ⟨j,hj,e⟩ := xh i m
      exact h.priv_off hj (e.symm ▸ hi)
    · exact (mem_filter.mp m).2.2.2 rfl
    · exact h.rest_off (mem_filter.mp m).1 hi
  have s : insert i (T ∪ H ∪ B) ⊆ G.neighborFinset (p i) := by
    intro a ha
    apply (G.mem_neighborFinset _ _).mpr
    simp only [mem_insert,mem_union] at ha
    rcases ha with rfl|((m|m)|m)
    · exact (h.priv _ hi).2.1
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp m
      exact h.forced_adj hx
    · exact (mem_filter.mp m).2.2.1.symm
    · exact (mem_filter.mp m).2
  have q := (card_le_card s).trans ((G.card_neighborFinset_eq_degree _).le.trans (h.hd _))
  rw [card_insert_of_notMem no,card_union_of_disjoint dg,card_union_of_disjoint df,hc] at q
  exact Nat.le_of_succ_le_succ q

theorem bare_sum (hi : i ∈ S) :
    bareDegree G i = ((mates X ends i).filter (Bare G i)).card + 1 +
      (if Bare G v i then 1 else 0) + loss G v p X i := by
  have aux (z) (iz : Bare G i z) (n : z ≠ v) (m : z ≠ p i) :
      z ∈ mates X ends i ∨ z ∈ skipped G v p X := by
    have zo : z ∈ coverOutsiders G v := mem_coverOutsiders.mpr
      ⟨n,fun e => iz.2 ⟨v,(G.mem_neighborFinset _ _).mp hi,e⟩⟩
    have all : z ∈ coverOutsiders G v \ (S).image p := by
      apply mem_sdiff.mpr
      refine ⟨zo,?_⟩
      intro u
      obtain ⟨j,hj,rfl⟩ := mem_image.mp u
      have e : i ≠ j := fun e => m (congrArg p e.symm)
      exact (h.priv_safe hj).2 _ (mem_insert_self _ _)
        i (mem_insert_of_mem (mem_erase.mpr ⟨e,hi⟩)) (rev iz)
    by_cases zx : z ∈ X
    · left
      refine mem_filter.mpr ⟨zx,?_⟩
      by_contra bad
      exact (h.repair _ zx).2 _ (mem_insert_self _ _)
        i (mem_insert_of_mem (mem_sdiff.mpr ⟨hi,bad⟩)) (rev iz)
    exact Or.inr (mem_sdiff.mpr ⟨all,zx⟩)
  let T := insert (p i) (mates X ends i)
  have pv := (mem_coverOutsiders.mp (h.priv_out hi)).1
  have pn : p i ∉ mates X ends i := fun hx => h.priv_ne hi (mem_filter.mp hx).1 rfl
  let Y := skipped G v p X
  have apart : Disjoint T Y := by
    refine disjoint_left.mpr fun z hz hy => ?_
    obtain ⟨a,b⟩ := mem_sdiff.mp hy
    rcases mem_insert.mp hz with rfl|m
    · exact (mem_sdiff.mp a).2 (mem_image_of_mem p hi)
    exact b (mem_filter.mp m).1
  have eq : (univ.filter (Bare G i)).erase v = (T ∪ Y).filter (Bare G i) := by
    ext z
    simp only [T,mem_filter,mem_union,mem_insert,mem_erase,mem_univ,true_and]
    constructor
    · rintro ⟨n,u⟩
      exact ⟨or_assoc.mpr (or_iff_not_imp_left.mpr (aux z u n)),u⟩
    · rintro ⟨(rfl|h₁)|m,u⟩
      · exact ⟨pv,u⟩
      · exact ⟨(mem_coverOutsiders.mp (h.rest_out (mem_filter.mp h₁).1)).1,u⟩
      · exact ⟨(mem_coverOutsiders.mp (mem_sdiff.mp (mem_sdiff.mp m).1).1).1,u⟩
  have add : ((univ.filter (Bare G i)).erase v).card =
      ((mates X ends i).filter (Bare G i)).card+1 + loss G v p X i := by
    rw [eq,filter_union,card_union_of_disjoint
      (apart.mono (filter_subset _ _) (filter_subset _ _))]
    apply congrArg (· + loss G v p X i)
    unfold T
    rw [filter_insert,if_pos (rev (h.priv _ hi).2),
      card_insert_of_notMem (fun e => pn (mem_filter.mp e).1)]
  unfold bareDegree
  by_cases b : Bare G v i
  · have vv : v ∈ univ.filter (Bare G i) := mem_filter.mpr ⟨mem_univ _,rev b⟩
    rw [if_pos b,add_right_comm,← add,card_erase_of_mem vv]
    have := card_pos.mpr ⟨_,vv⟩
    omega
  · have vv : v ∉ univ.filter (Bare G i) := fun e => b (rev (mem_filter.mp e).2)
    rw [if_neg b,add_zero,← add,erase_eq_of_notMem vv]

theorem marked_count (_hi : i ∈ S) :
    (mates X ends i).card ≤ ((mates X ends i).filter (Bare G i)).card + slots G v i := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro z hz
  obtain ⟨a,b⟩ := mem_filter.mp hz
  rcases h.touch z a i b with u|u
  · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hz,rev u⟩))
  · exact mem_union.mpr (.inr (mem_filter.mpr ⟨h.rest_out a,u⟩))

theorem bare_mates (bi : Bare G v i) (hx : x ∈ mates X ends i) : Bare G i x := by
  obtain ⟨xx,ix⟩ := mem_filter.mp hx
  rcases h.touch x xx i ix with b|b
  · exact rev b
  obtain ⟨_,t,ht,e⟩ := mem_filter.mp b
  exact (bi.2 ⟨t,(mem_filter.mp ht).2.1.symm,e.symm⟩).elim

theorem row_valid (hi : i ∈ S) : (row G v p X ends i).Valid := by
  refine ⟨le_trans (Nat.le_add_right _ _) (h.degree_room hi),card_le_card (filter_subset _ _),?_⟩
  have b := h.bare_sum hi
  have a := card_le_card (filter_subset (Bare G i) (mates X ends i))
  have t := h.marked_count hi
  by_cases m : Bare G v i
  · have eq : (mates X ends i).filter (Bare G i) = mates X ends i :=
      filter_true_of_mem fun _ => h.bare_mates m
    simp [row,m]
    rw [if_pos m,eq] at b
    omega
  · have z := (h.bound i (mem_filter.mpr ⟨mem_univ _,(G.mem_neighborFinset _ _).mp hi,m⟩)).1
    rw [if_neg m] at b
    simp [row,m]
    omega

theorem sum_pairs : (∑ i ∈ S, (row G v p X ends i).d) = 2 * X.card := by
  change (∑ i ∈ S, (mates X ends i).card) = 2 * X.card
  simp only [mates,card_filter]
  rw [sum_comm]
  have q (x) (hx : x ∈ X) : (∑ i ∈ S, if i ∈ ends x then 1 else 0)=2 := by
    rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr (h.sub x hx),h.two x hx]
  rw [sum_congr rfl q,sum_const,smul_eq_mul,mul_comm]

theorem sum_hidden :
    (∑ i ∈ S, (row G v p X ends i).r) ≤ ∑ i ∈ S, (row G v p X ends i).H := by
  simp only [row,hid,card_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro a ha
  by_cases b : Bare G v a
  · simp only [b,true_and,Row.H,not_true_eq_false,decide_false,Bool.false_eq_true,if_false,
      ← card_filter]
    let T := (S).filter (fun i => G.Adj a (p i) ∧ a ≠ i)
    have sp : T ⊆ S := filter_subset _ _
    have sub : T.image p ⊆ markedNbrs G a := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      obtain ⟨is,ai,n⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_univ _,ai,fun e =>
        (h.priv_safe is).2 _ (mem_insert_self _ _) a
          (mem_insert_of_mem (mem_erase.mpr ⟨n,ha⟩)) (rev e)⟩
    have le := card_le_card sub
    rw [card_image_of_injOn (h.priv_inj.mono sp)] at le
    exact le.trans (by have := Generalisation12.Luna.original_partition G a;have := h.hd a;omega)
  · simp [b]

end Assignment
end Erdos151.Order67.G11.PrivatePath
