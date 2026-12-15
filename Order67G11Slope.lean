import Order67G11LeafPayment
import Order67G11DynamicCount

/-! A lower bound on the total of unsuccessful choices gives a
contradiction with the available bare-degree shortfall. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph Generalisation12.Luna
open scoped Classical

variable {n : Nat} {G : SimpleGraph (Fin n)} {R : Finset (Fin n)}
  {u D : Nat} {P : Nat → Nat → Nat → Prop}

private theorem slope_weight {t p v : Nat} (m h : Nat) (hp : p ≤ v) (hv : v ≤ t) :
    (t-v)*m + v*min m h ≤ (t-p)*m + p*h := by
  have split : (t-p)*m = (t-v)*m + (v-p)*m := by rw [← add_mul]; congr 1; omega
  have split' : v*min m h = (v-p)*min m h + p*min m h := by
    rw [← add_mul,Nat.sub_add_cancel hp]
  rw [split,split',add_assoc]
  have := Nat.mul_le_mul_left (v-p) (min_le_left m h)
  have := Nat.mul_le_mul_left p (min_le_right m h)
  omega

private theorem slope_count (G : SimpleGraph (Fin n)) (R : Finset (Fin n))
    (hu : (densePool G univ).card ≤ u) (m h : Nat) :
    let t := (live G R).card
    let v := min t (min u (liveExcess G R))
    (t-v)*m + v*min m h ≤ ∑ x ∈ live G R, if insideMarked G (live G R) x - 8 = 0 then m else h := by
  let L := live G R
  let q := fun x => insideMarked G L x - 8
  let H := L.filter (fun x => q x ≠ 0)
  have sub : H ⊆ L := filter_subset _ _
  have hi : H ⊆ densePool G univ := by
    intro x hx
    obtain ⟨hl,pos⟩ := mem_filter.mp hx
    have ge := insideMarked_mono G (subset_univ L) x
    rw [insideMarked_univ] at ge
    unfold q at pos
    exact (mem_dense G _).mpr ⟨live_mono G (subset_univ R) hl,by omega⟩
  have bound : H.card ≤ min L.card (min u (liveExcess G R)) := by
    refine le_min (card_le_card sub) (le_min ((card_le_card hi).trans hu) ?_)
    calc
      _ = ∑ _x ∈ H, 1 := by simp
      _ ≤ ∑ x ∈ H, q x := sum_le_sum fun x hx => Nat.one_le_iff_ne_zero.mpr (mem_filter.mp hx).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  refine (slope_weight m h bound (min_le_left _ _)).trans_eq ?_
  change (L.card-H.card)*m + H.card*h = ∑ x ∈ L, if q x = 0 then m else h
  rw [← card_sdiff_of_subset sub,← smul_eq_mul,← sum_const,← smul_eq_mul,← sum_const,
    ← sum_sdiff sub]
  congr 1
  · refine sum_congr rfl fun x hx => ?_
    obtain ⟨hl,nh⟩ := mem_sdiff.mp hx
    have z : q x = 0 := Classical.byContradiction fun he => nh (mem_filter.mpr ⟨hl,he⟩)
    rw [if_pos z]
  exact sum_congr rfl fun x hx => (if_neg (mem_filter.mp hx).2).symm

theorem slope_select_offset {a b m h z : Nat}
    (hd : ∀ z, G.degree z ≤ 13) (hu : (densePool G univ).card ≤ u)
    (hD : liveDebt G R ≤ D)
    (bad : ∀ q y : Nat, q ≤ y → y ≤ 5 → ¬P q y 0 → (if q = 0 then m else h) + b*q ≤ a*y + z)
    (hit : let t := (live G R).card
           let v := min t (min u (liveExcess G R))
           z*t + a*D < (t-v)*m + v*min m h + b*liveExcess G R) :
    ∃ x ∈ live G R, ∃ q y r, q ≤ insideMarked G (live G R) x - 8 ∧
      y = 5 - residualBare G R x ∧ r+1 ≤ (live G R \ live G (R.erase x)).card ∧ P q y r := by
  by_contra no
  apply (not_le_of_gt hit)
  refine (Nat.add_le_add_right (slope_count G R hu m h) _).trans ?_
  refine le_trans ?_ (Nat.add_le_add_left (Nat.mul_le_mul_left a hD) _)
  have count : z*(live G R).card = ∑ _x ∈ live G R, z := by rw [sum_const,smul_eq_mul,mul_comm]
  rw [count,add_comm (∑ _x ∈ live G R, z)]
  unfold liveExcess liveDebt
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨small,cap⟩ := live_cost_le hd hx
  refine bad _ _ small cap (fun ok => no ⟨x,hx,_,_,0,le_rfl,rfl,?_,ok⟩)
  exact card_pos.mpr ⟨x,mem_sdiff.mpr ⟨hx,fun hn => notMem_erase x R (live_subset _ _ hn)⟩⟩

theorem slope_select {a b m h : Nat}
    (hd : ∀ z, G.degree z ≤ 13) (hu : (densePool G univ).card ≤ u)
    (hD : liveDebt G R ≤ D)
    (bad : ∀ q y : Nat, q ≤ y → y ≤ 5 → ¬P q y 0 → (if q = 0 then m else h) + b*q ≤ a*y)
    (hit : let t := (live G R).card
           let v := min t (min u (liveExcess G R))
           a*D < (t-v)*m + v*min m h + b*liveExcess G R) :
    ∃ x ∈ live G R, ∃ q y r, q ≤ insideMarked G (live G R) x - 8 ∧
      y = 5 - residualBare G R x ∧ r+1 ≤ (live G R \ live G (R.erase x)).card ∧ P q y r := by
  apply slope_select_offset (a:=a) (b:=b) (m:=m) (h:=h) (z:=0) hd hu hD
  · simpa only [Nat.add_zero] using bad
  · simpa only [Nat.zero_mul,Nat.zero_add] using hit

theorem slope_r_select {k r : Nat}
    (hd : ∀ z, G.degree z ≤ 13) (hu : (densePool G univ).card ≤ u)
    (hD : liveDebt G R ≤ D)
    (hr : r ≤ 2) (pos : 0 < k)
    (size : let t := (live G R).card
            let e := liveExcess G R
            k ≤ dynamicCount r t (min t (min u e)) e)
    (enough : ∀ y : Nat, y ≤ 5 → y ≤ D/k → P 0 y r) :
    ∃ x ∈ live G R, ∃ q y r, q ≤ insideMarked G (live G R) x - 8 ∧
      y = 5 - residualBare G R x ∧ r+1 ≤ (live G R \ live G (R.erase x)).card ∧ P q y r := by
  let A := internalOffers G R r
  have many : k ≤ A.card := by
    refine le_trans ?_ (dynamicCount_le G R hd hr)
    refine size.trans ?_
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl|rfl|rfl <;>
      norm_num [dynamicCount] <;> omega
  let y := fun x => 5 - residualBare G R x
  obtain ⟨x,hx,least⟩ := exists_min_image A y (card_pos.mp (pos.trans_le many))
  have member : A ⊆ live G R := filter_subset _ _
  refine ⟨x,member hx,0,y x,r,Nat.zero_le _,rfl,internal_loss hx,
    enough _ (Nat.sub_le _ _) ?_⟩
  apply (Nat.le_div_iff_mul_le pos).mpr
  calc
    _ ≤ y x * A.card := Nat.mul_le_mul_left _ many
    _ = ∑ _v ∈ A, y x := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ v ∈ A, y v := sum_le_sum least
    _ ≤ liveDebt G R := sum_le_sum_of_subset_of_nonneg member (fun _ _ _ => Nat.zero_le _)
    _ ≤ D := hD

#print axioms slope_select_offset
#print axioms slope_r_select
#print axioms slope_select
end Erdos151.Order67.G11Core
