import Order67G11ActiveFourDonor
import Order67G11CoreCharge

/-! Each active vertex with eight marked and five bare neighbours has
at least three high bare neighbours. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph Generalisation12.Luna LinkBounds G11 G12
open scoped Classical

variable {n s : Nat} {G Q : SimpleGraph (Fin n)} {v : Fin n}

theorem Critical.marked_total (core : Critical G Q) (X : ∀ v, SharedRoot G v s)
    (hd : ∀ x, G.degree x ≤ 13) (hv : v ∈ active Q)
    (h : G.degree v - bareDegree G v = 8) :
    (∑ y ∈ markedNbrs G v, markedPrice G X y v) ≤ 113 := by
  have q8 : Q.degree v = 8 := le_antisymm ((core.degree_le v).trans_eq h) (core.positive _ hv)
  have eq : Q.neighborFinset v = markedNbrs G v := by
    apply eq_of_subset_of_card_le
    · exact fun _ hy => mem_filter.mpr ⟨mem_univ _,core.sub ((Q.mem_neighborFinset _ _).mp hy)⟩
    rw [card_neighborFinset_eq_degree,q8,← degree_sub_bare,h]
  let H := univ.filter (fun x : Q.neighborSet v => 9 ≤ G.degree x.val - bareDegree G x.val)
  let p := fun x : Q.neighborSet v => markedPrice G X x.val v
  rw [← eq,sum_subtype _ (p := fun x => x ∈ Q.neighborSet v) (fun x => Q.mem_neighborFinset v x)]
  refine link_price_sum ((Q.card_neighborSet_eq_degree v).trans q8)
    (DegreeEight.link_triangle_free core.four v) (core.not_near hv) (core.link_lower v)
    H p ?_ ?_
  · intro x
    have vx : Q.Adj v x.val := x.property
    have xm : v ∈ markedNbrs G x.val := mem_filter.mpr ⟨mem_univ _,core.sub vx.symm⟩
    have up := core.transverse v x (X x.val)
    let z : {i // i ∈ markedNbrs G x.val} := ⟨v,xm⟩
    change _ ≤ (X x.val).link.degree z at up
    have top := (X x.val).link.degree_lt_card_verts z
    rw [Fintype.card_coe] at top
    have part := original_partition G x.val
    have dv := hd x.val
    have lo := (core.positive _ (active_of_adj vx)).trans (core.degree_le _)
    unfold p
    rw [markedPrice,dif_pos xm]
    refine (Nat.add_le_add (Nat.add_le_add le_rfl up) le_rfl).trans ?_
    unfold z at top ⊢
    simp only [H,mem_filter,mem_univ,true_and]
    split <;> omega
  · intro x price z hz
    have xz : Q.Adj x.val z.val := ((Q.induce (Q.neighborSet v)).mem_neighborFinset _ _).mp hz
    exact mem_filter.mpr ⟨mem_univ _,
      core.great_price X hd (show Q.Adj v x.val from x.property).symm xz z.property price⟩

theorem live_eight_three {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13) (X : ∀ v, SharedRoot G v 13)
    (v : Fin 67) (hv : v ∈ live G univ) (h : G.degree v - bareDegree G v = 8)
    (b : bareDegree G v = 5) : 3 ≤ highBareContacts G v := by
  have hd (x) : G.degree x ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 x)
  obtain ⟨Q,core,_,mem⟩ := mem_live.mp hv
  have upper := core.marked_total X hd mem h
  have degree : G.degree v = 13 := by omega
  have lower := (strongContactFloor_le_lambdaSum G v h4 cap).trans (low_price_bound G X v)
  rw [degree,b,show strongContactFloor 13 5 = 186 by decide] at lower
  let B := univ.filter (Bare G v)
  have bound (y) (_ : y ∈ B) : bareDegree G y - 1 ≤ 4 + (if 6 ≤ bareDegree G y then 8 else 0) := by
    have := hd y
    have := original_partition G y
    split <;> omega
  have same : B.filter (fun y => 6 ≤ bareDegree G y) = (highSet G).filter (Bare G v) := by
    ext y
    simp [B,highSet,and_comm]
  have total := sum_le_sum bound
  rw [sum_add_distrib,← sum_filter,same,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    show B.card = 5 from b] at total
  dsimp only [B] at total
  unfold highBareContacts
  omega

#print axioms Critical.marked_total
#print axioms live_eight_three
end Erdos151.Order67.G11Core
