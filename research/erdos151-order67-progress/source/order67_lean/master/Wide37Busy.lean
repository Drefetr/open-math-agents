import order67_lean.master.Wide37Bill
import order67_lean.master.Wide37Geometry
import order67_lean.master.BusyRows36

/-! At any twelve-root the double groups, zero vertices and contacts
use disjoint slots. The count survives even with mixed high vertices. -/
namespace Erdos151.Order67.Master.Wide37
open Spend36.Sloped.Busy (CapDoubles supply)
open Wide36 (mark)
open private Spend36.Sloped.Busy.single_pay from order67_lean.master.BusyContacts36
open Reduction Exterior41 LowerPrices
open LowerPrices.Pure (zeros)
open scoped Classical
open private Pure.marked_zero Pure.count_single Pure.single Pure.bare_rev Pure.indep_bare Pure.join Pure.anchor
  from order67_lean.lowerprices.Pure
open private zero_adj zero_pair from order67_lean.master.PureTwelve

open private Busy35.reached Busy35.groups Busy35.marks from order67_lean.master.BusyPoint35

theorem capNine (f : Facts G) (done : Complete G) (stop : NoSigning G) : CapDoubles G 9 := by
  intro x hx three
  obtain ⟨v,hv⟩ := Weighted27.Ramsey.member (P := Pure.zeros G x)
    (show 0 < noContact G x by omega)
  have xp : degree G x = Reduction.bareDegree G x := by
    apply Classical.byContradiction
    intro ne
    have := mark f.free stop x ne
    have := degree_le f.free f.cap x
    have := degree_split G x
    omega
  let R := Busy35.reached G x v
  let Z := fun y => zeros G x y ∧ y ≠ v
  let T := fun y => Reduction.Bare G x y ∧ G.adj v y
  have z : noContact G x ≤ count Z + count (fun y => y = v) := by
    apply count_cover_le
    intro y h
    by_cases e : y = v
    · exact .inr e
    exact .inl ⟨h,e⟩
  rw [count_singleton] at z
  have occ : count (double35 G x) ≤ count R := Busy35.groups f.cap hx hv
  have back : 1 + (if noContact G x = 3 then 1 else 0) ≤ count T := Busy35.marks f done xp hx hv
  rw [if_pos three] at back
  have zt : count Z + count T ≤ count (fun y => Z y ∨ T y) :=
    count_disjoint_le (fun _ h => .inl h) (fun _ h => .inr h)
      (fun _ h t => h.1.2.1 t.1.1)
  have lim : count R + count (fun y => Z y ∨ T y) ≤ degree G v := by
    refine count_disjoint_le (fun _ h => h.1)
      (fun _ h => h.elim (fun y => zero_adj f.cap hx hv y.1 y.2.symm) (fun t => t.2)) ?_
    rintro y ⟨_,j,hj,s⟩ (q|t)
    · exact q.1.2.2 ⟨j,hj.1,Pure.bare_rev s.2.2.2⟩
    exact s.1.1.2 t.1.1
  have := degree_le f.free f.cap v
  omega

theorem low_bill {G : Host} {x : V} (f : Facts G) (stop : NoSigning G)
    (h : Reduction.highCount G = 37) (hx : Reduction.bareDegree G x = 12) :
    4*(18+(highBare G x:Int)) ≤
      Exterior41.total (fun y => keep (Reduction.Bare G x y) (supply G y)) +
      2*((highBare G x:Int)+count (double35 G x)+2*noContact G x) := by
  have hi : high G x := by unfold high; omega
  have pure : degree G x = Reduction.bareDegree G x := by
    apply Classical.byContradiction
    intro ne
    have := mark f.free stop x ne
    have := degree_le f.free f.cap x
    have := degree_split G x
    omega
  have width := Pay.lowOut_eq G x
  simp only [Pure.marked_zero pure,keep,hi,not_true_eq_false,if_false,pure,hx,h,
    show Pay.highBare G x = highBare G x by rfl] at width
  have pay := Exterior41.total_le (Pure.count_single G x)
  rw [total_keep,total_add,total_add,total_mul,total_mul,total_mul,indicator,
    transpose (fun v y => keep (Pure.single G x y v) 1)] at pay
  simp only [indicator] at pay
  have budget := Spend36.Sloped.Busy.single_pay f.cap pure hx
  rw [Pay.clipBare_eq] at budget
  rw [show noContact G x = count (Pure.zeros G x) by rfl]
  omega

open private keep_MUL from order67_lean.master.PurePrices
open Five36 (At Row)
variable {G : Host} {cap : Nat}
theorem contacts (f : Facts G) (stop : NoSigning G) (h : Reduction.highCount G = 37)
    (bound : CapDoubles G cap) (b : Nat → Int → Nat)
    (s : V → Row) (a : ∀ x, At G x (s x)) (x : V) :
    0 ≤ busy b (s x) * allowance cap (s x).t + Exterior41.total (fun y =>
      keep (Reduction.Bare G x y) (busy b (s x) * bonus (s y))) := by
  simp only [keep_MUL,total_mul,←Int.mul_add]
  have yEq (y) : bonus (s y) = supply G y := by
    simp only [bonus,supply,(a y).bare,(a y).high]
  simp only [busy,(a x).bare,(a x).high,yEq]
  split
  · next hx =>
    apply Int.mul_nonneg (Int.natCast_nonneg _)
    have bill := low_bill f stop h hx
    have hz : noContact G x ≤ 3 := Pure.zero12 f.free f.cap hx
    have hk : count (double35 G x) ≤ highBare G x := count_mono fun _ e => ⟨e.1,e.2.1⟩
    have := bound x hx
    unfold allowance
    omega
  simp
end Erdos151.Order67.Master.Wide37
