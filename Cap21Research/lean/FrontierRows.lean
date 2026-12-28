import FrontierColumns

/-! Transfer the integer column tests to the pointwise inequalities.
    Both terminal degrees are free to vary, also at inactive vertices. -/
namespace Erdos151.Cap21.Limit.Frontier
open Erdos151.PriceCheck Erdos151.PriceCheck.Paired Erdos151.PriceCheck.Paired.Live
open Erdos151.Cap21.Replay Word
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)

set_option maxHeartbeats 4000000

structure Certified : Prop where
  lines : side
  off : ∀ m ∈ interval 0 21, offTest m
  tag : ∀ q ∈ interval 8 21, tagTest q
  stay : ∀ m ∈ interval 8 21, stayTest m

variable {x : CutRow} {u : Label}

theorem Certified.inactive (cert : Certified) (v : P.valid x) (off : x.live = false)
    (i j : ℕ) (hi : i ≤ 21) (hj : j ≤ 21) (width : (i:ℤ)+j ≤ x.width) :
    P.host offer.b 94 x + (P.line offer.b 35 false i + P.line offer.b 35 false j) ≤ limits.idle := by
  have md : x.m+x.b ≤ 21 := v.2.1
  have size : x.width.toNat ≤ 42 := by unfold CutRow.width CutRow.d; omega
  have test := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp
    (List.all_eq_true.mp cert.lines i (in_interval (by omega) hi)) j (in_interval (by omega) hj))).2
  have bound := of_decide_eq_true (List.all_eq_true.mp test x.width.toNat (in_interval (by omega) size))
  have host := of_decide_eq_true (List.all_eq_true.mp (cert.off x.m
    (in_interval (by omega) (by omega))) x (in_rows v off).2)
  exact (add_le_add le_rfl bound).trans host

theorem Certified.survivor (cert : Certified) (v : P.valid x) (on : x.live = true)
    (i j : ℕ) (hi : i ≤ 21) (hj : j ≤ 21) (ok : Valid 6 x ((i:ℤ)+j) u) :
    P.stay offer.b (-20) x + (P.line offer.b 35 true i + P.line offer.b 35 true j +
      reward x ((i:ℤ)+j) u) ≤ limits.stay := by
  have md : x.m+x.b ≤ 21 := v.2.1
  have qm := v.2.2.2.1
  have lo := v.2.2.2.2 on
  obtain ⟨nn,up,pos,top,live⟩ := ok
  have link : 0 ≤ u.link := by rcases live with a|a <;> omega
  let g := (marked x ((i:ℤ)+j) u.loss).toNat
  let b := ((x.b:ℤ)-u.loss).toNat
  have eg : marked x ((i:ℤ)+j) u.loss = (g:ℤ) := (Int.toNat_of_nonneg pos).symm
  have eb : (b:ℤ) = (x.b:ℤ)-u.loss := Int.toNat_of_nonneg (by omega)
  have er : x.r = x.m - x.q := rfl
  have sum : i+j = x.r+2*b+g := by unfold marked at eg; omega
  have line := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp
    (List.all_eq_true.mp cert.lines i (in_interval (by omega) hi)) j (in_interval (by omega) hj))).1
  rw [sum] at line
  have states := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (cert.tag x.q (in_interval lo (by omega))) x.r (in_interval (by omega) (by omega)))
      b (in_interval (by omega) (by omega))) g (in_interval (by omega) (by omega))
  obtain ⟨off,more⟩ := Bool.and_eq_true_iff.mp states
  have cost : get Frontier.lines (x.r+2*b+g) + credit x.q g b ⟨0,u.onSet,u.link,u.extra⟩ ≤
      value x.q x.r b := by
    rcases live with ⟨a,d,e⟩|⟨a,d,e,u0,u1,u2⟩
    · rw [a,d,e]
      exact of_decide_eq_true off
    have test := (Bool.or_eq_true_iff.mp more).resolve_left fun h => by
      have := of_decide_eq_true h
      omega
    have one := List.all_eq_true.mp (List.all_eq_true.mp test u.link.toNat
      (in_interval (by omega) (by omega))) u.extra.toNat (in_interval (by omega) (by omega))
    have row := (Bool.or_eq_true_iff.mp one).resolve_left fun h => by
      simp only [Bool.not_eq_true',decide_eq_false_iff_not] at h
      omega
    rw [a,← Int.toNat_of_nonneg d,← Int.toNat_of_nonneg u0]
    exact of_decide_eq_true row
  have mem := (in_rows v on).2
  have tests := List.all_eq_true.mp (cert.stay x.m (in_interval (by omega) (by omega))) x mem
  have bound := of_decide_eq_true (List.all_eq_true.mp tests b (in_interval (by omega) (by omega)))
  rw [reward,eg,← eb]
  have same : credit x.q g b ⟨0,u.onSet,u.link,u.extra⟩ = credit x.q g b u := rfl
  rw [same] at cost
  omega

private theorem uncapped (v : P.valid x) (on : x.live = true)
    (e B : ℤ) (ub : B ≤ x.b) :
    (rates.map fun t => 2*(t.2:ℤ)*capped t.1 x.excess e B).sum = income rates x.q e B := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  have test : rates.all fun j => decide (6 ≤ j.1) := by decide +kernel
  have low := of_decide_eq_true (List.all_eq_true.mp test t ht)
  have md : x.m+x.b ≤ 21 := v.2.1
  have qm := v.2.2.2.1
  congr 1
  simp only [capped,balance,due,CutRow.excess,on,if_true]
  split <;> omega

theorem deletion (v : P.valid x) (on : x.live = true)
    {e B : ℤ} (he : 0 ≤ e) (hx : e ≤ x.excess) (lh : x.h ≤ B) (ub : B ≤ x.b) :
    (-20 ≤ P.height e B → pick P offer (-20) x true e B + income rates x.q e B ≤ limits.pre) ∧
    (P.height e B ≤ -20 → pick P offer (-20) x false e B +
        income rates x.q e B + final e ≤ limits.last) := by
  obtain ⟨i,hi,eq⟩ := member (t:=(e,B)) (show ValidRow x from v) on (in_labels he hx lh ub)
  have ok := columns
  simp only [Bool.and_eq_true,vec,if_true,Bool.false_eq_true,if_false] at ok
  have pre := V.of_nonneg _ ok.1 hi
  have last := V.of_nonneg _ ok.2 hi
  have shift : extended.host 0 x + 8*(offer.b.f:ℤ) = P.host offer.b 0 x := by
    simp only [P,atOrder,extended,offer,Bid.host,hostBase,CutRow.activeAt,CutRow.activeCharge,on,if_true]
    push_cast
    ring
  have same (pre : Bool) : extended.selected (-20) x pre e B - offer.fee x + 8*(offer.b.f:ℤ) =
      pick P offer (-20) x pre e B := by
    unfold Bid.selected pick Model.pick
    rw [← show extended.host 0 x + 8*(offer.b.f:ℤ) = P.host offer.b 0 x from shift]
    change _ = extended.host 0 x + 8*(offer.b.f:ℤ) - extended.inactive*(2*(x.h:ℤ)+x.r) -
      (extended.paid:ℤ)*(16+2*e+4*B) - (if pre then (extended.energy:ℤ)*(2*e) else 0) +
      (extended.cuts.map fun j => row21 j (-20) x pre e B).sum +
      (extended.crossing:ℤ)*(2*B-x.b-x.h) - offer.fee x
    ring
  simp only [eq,add_sub_cancel_left,sub_nonneg,uncapped v on e B ub] at pre last
  rw [← same,← same]
  simp only [Offer.fee,Bid.selected,Bid.host,hostBase,on,if_true,mul_zero,add_zero,
    Bool.false_eq_true,if_false]
  constructor
  · intro test
    simpa only [if_pos (show -20 ≤ 3*e+2*B-26 from test),sub_nonneg,if_true] using pre
  · intro test
    have f : final e = ((5275264:ℕ):ℤ)*(8+2*e) := by unfold final; push_cast; ring
    rw [f]
    simpa only [if_pos (show 3*e+2*B-26 ≤ -20 from test),sub_nonneg,Bool.false_eq_true,if_false] using last

#print axioms Certified.inactive
#print axioms Certified.survivor
#print axioms deletion
end Erdos151.Cap21.Limit.Frontier
