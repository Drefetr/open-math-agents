import order67_lean.master.SmallPrice20Chart

/-! Two final price contradictions for order thirty and thirty-one.
The only catalogue premise at degree nine rules out an accepted chart,
with admissible labels, whose price exceeds the appropriate limit. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 PathRank
open scoped Classical
variable {G Q : Host} {v : V}

namespace PriceSmall
open Price20 (heavy)
open private Price20.upper from order67_lean.master.Ten20

private theorem cap (k : K4Free Q) (m : Minimal Q) (d : degree Q v = 10)
    {i : V} (vi : Q.adj v i) : into Q (Q.adj v) i ≤ 6 := by
  have t : into Q (Q.adj v) i + 4 ≤ degree Q v :=
    (R13.root_strong k m (show support Q v from ⟨_,vi⟩)).codegree k vi
  omega

/-- A light position with j heavy neighbours costs at most 14 + 2j.
Count these mixed edges from the heavy side, where each row has at
most six entries. The price at the centre is then at most 140. -/
private theorem ten (k : K4Free Q) (m : Minimal Q) (d : degree Q v = 10) :
    72 ≤ rate (order Q) * ((degree Q v : Int) - 8) + adjustment Q v := by
  let S := Q.adj v
  let R := heavy Q v
  have hi : mass Q R S ≤ 6 * count R := Price20.upper fun _ e => by
    have t : into Q S _ ≤ 6 := cap k m d e.1
    omega
  have h : 14 * (count R : Int) ≤
      14 * (count S : Int) + 2 * mass Q S R + adjustment Q v := by
    unfold mass adjustment neighbours
    rw [← indicator,← indicator,← total_mul,← total_mul,← total_mul,← total_add,← total_add]
    apply total_le
    intro i
    by_cases vi : Q.adj v i
    · have yes : S i := vi
      have dark : degree Q v ≠ 8 := by omega
      by_cases di : degree Q i = 8
      · have no : ¬ R i := fun t => t.2 di
        have j : joint Q v i (fun z => degree Q z ≠ 8) = into Q R i := by
          apply congrArg count
          funext z
          exact propext ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩,fun h => ⟨h.1.1,h.2,h.1.2⟩⟩
        have bound (p j : Nat) : price p j ≤ 14 + 2 * (j : Int) := by
          unfold price
          split <;> omega
        have := bound (joint Q v i (fun _ => True)) (into Q R i)
        simp [keep,yes,no,vi,share,oriented,dark,di,j]
        omega
      have onR : R i := ⟨vi,di⟩
      simp [keep,yes,onR,vi,share,oriented,dark,di]
    have no : ¬ S i := vi
    have noR : ¬ R i := fun a => vi a.1
    simp [keep,no,noR,vi]
  rw [mass_symm Q S R,show count S = 10 from d] at h
  rw [d]
  unfold rate
  split <;> omega

private theorem point (a : Local) (f : Facts G) (w : Witness G Q)
    (paths : LightCovered Q)
    (top : ∀ v, degree Q v ≤ 10)
    (nine : ∀ v, degree Q v = 9 → ∀ g ∈ book, ∀ m ∈ g.masks, ∀ c : Chart Q v g m,
      Forces c → g.accept m = true → bad (order Q) g m = true → False)
    (v : V) :
    keep (support Q v) 72 ≤ rate (order Q) * weight Q v + adjustment Q v := by
  have k := f.free.mono (w.1.trans (marked_sub G))
  by_cases s : support Q v
  · simp only [weight,keep,if_pos s,Int.mul_one]
    by_cases d : degree Q v ≤ 9
    · have adm := (a.paths.words _ k w.2).admission path_census k w.2
      exact small (minimum f.free w) (adm.cover k w.2.1) paths nine s d
    exact ten k w.2 (by have := top v; omega)
  have off : ∀ j, ¬ Q.adj v j := fun _ e => s ⟨_,e⟩
  simp [keep,s,weight,isolated s,adjustment,neighbours,off]

end PriceSmall

theorem exclude20 (a : Local) (f : Facts G) (w : Witness G Q) (lo : 30 ≤ order Q)
    (hi : order Q ≤ 31) (e : exc Q = 20) (paths : LightCovered Q)
    (nine : ∀ v, degree Q v = 9 → ∀ g ∈ book, ∀ m ∈ g.masks, ∀ c : Chart Q v g m,
      Forces c → g.accept m = true → PriceSmall.bad (order Q) g m = true → False) :
    False := by
  have top := ten20 a f w lo hi e paths
  have bound := total_le (PriceSmall.point a f w paths top nine)
  rw [total_keep,total_add,total_mul,sum_weight,PriceSmall.balance] at bound
  change (order Q : Int) * 72 ≤ PriceSmall.rate (order Q) * exc Q + 0 at bound
  rw [e] at bound
  unfold PriceSmall.rate at bound
  split at bound <;> omega

end Erdos151.Order67.Master
