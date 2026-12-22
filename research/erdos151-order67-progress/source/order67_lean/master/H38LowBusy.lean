import order67_lean.master.H37DoubleLow
import order67_lean.master.H38Busy
import order67_lean.master.H38LowBill

namespace Erdos151.Order67.Master.H38Low
open Reduction Exterior41 LowerPrices Busy35
open LowerPrices.Pure (zeros)
open scoped Classical
open Spend36 (internal loss room)
open Spend36.Sloped.Busy (supply)
open H37
open private Spend36.charged_link from order67_lean.master.DoubleCount36
open private zero_adj triple from order67_lean.master.PureTwelve
open private H37.low_room H37.users_low from order67_lean.master.H37DoubleLow
variable {G : Host} {x a b c : V}

private theorem low_row (f : Facts G) (pure : ∀ v, high G v → degree G v = Reduction.bareDegree G v)
    (few : count (Selection.inactive G) ≤ 1)
    (d : Reduction.bareDegree G x = 12) (many : 8 ≤ count (double35 G x))
    (ha : zeros G x a) (hb : zeros G x b) (hc : zeros G x c)
    (tri : Reduction.Tri G a b c) :
    6 + 3*(count (double35 G x) : Int) + mass G (users G x a) (others b c) +
      loss G b + loss G c ≤ 37 + 2 * loss G a := by
  have bound := H37.low_room f pure ha hb hc tri d many
  have := Spend36.charged_link f.cap d ha hb hc tri
  have top := triangle_supply_total35 f a
  have charge := H37.users_low f pure d ha hb hc tri
  have hit := anchor_pay f.cap d ha
  have pay : room G a + (count (Selection.inactive G) : Int) ≤ 37 := by omega
  unfold room internal loss at *
  omega

private theorem low_impossible (f : Facts G) (pure : ∀ v, high G v → degree G v = Reduction.bareDegree G v)
    (few : count (Selection.inactive G) ≤ 1)
    (d : Reduction.bareDegree G x = 12) (z : noContact G x = 3)
    (many : 9 ≤ count (double35 G x)) : False := by
  obtain ⟨i,j,k,si,sj,sk,ij,ik,jk⟩ := triple (S := Pure.zeros G x) (Nat.le_of_eq z.symm)
  have tri : Reduction.Tri G i j k :=
    ⟨zero_adj f.cap d si sj ij,zero_adj f.cap d sj sk jk,zero_adj f.cap d sk si ik.symm⟩
  have := low_row f pure few d (by omega) si sj sk tri
  have := low_row f pure few d (by omega) sj sk si tri.rotate
  have := low_row f pure few d (by omega) sk si sj tri.rotate.rotate
  have := shared_pay f.cap d si sj sk
  omega

theorem capEight (f : Facts G)
    (pure : ∀ v, high G v → degree G v = Reduction.bareDegree G v)
    (few : count (Selection.inactive G) ≤ 1)
    (x : V) (hx : Reduction.bareDegree G x = 12) (hz : noContact G x = 3) :
    count (double35 G x) ≤ 8 := by
  exact Nat.le_of_not_gt fun h => low_impossible f pure few hx hz h

theorem estimate8 (f : Facts G) (pure : Small35.Pure G)
    (few : count (Selection.inactive G) ≤ 1) (h : Reduction.highCount G = 38) (hx : Reduction.bareDegree G x = 12) :
    debit8 (highBare G x) ≤ Exterior41.total (fun y => keep (Reduction.Bare G x y)
      (H38.credit (Reduction.bareDegree G y) (highBare G y))) := by
  have pay := H38.low_bill f (pure x (by unfold high;omega)) h hx
  have bound := capEight f pure few x hx
  have hz : noContact G x ≤ 3 := Pure.zero12 f.free f.cap hx
  have hk : count (double35 G x) ≤ highBare G x := count_mono fun _ e => ⟨e.1,e.2.1⟩
  change _ ≤ Exterior41.total (fun y => keep (Reduction.Bare G x y) (supply G y))
  unfold debit8
  omega

end Erdos151.Order67.Master.H38Low
