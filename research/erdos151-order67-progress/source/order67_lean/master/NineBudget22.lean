import order67_lean.master.StarRemainder20
import order67_lean.master.Start22

/-! Numerical budget for a nine-link in a 135-edge witness. The mask t
overestimates the positions of tens. Every position contributing a start
is charged its actual width, including any extra degree at that start. -/
namespace Erdos151.Order67.Master.NineStart
open Reduction Exterior41 PathRank
open scoped Classical
open private SmallStar.transport_le SmallStar.low_le SmallStar.remainder_edges
  SmallStar.neighbour_count from order67_lean.master.StarRemainder20
variable {Q : Host} {x : V} {g : Group} {m : Nat}

noncomputable def debit (g : Group) (m t : Nat) (i : Fin g.rows.length) : Int :=
  if start g m t i then 1 + (bits g.rows.length (g.rows.get i) : Int) else SmallStar.low g m i

noncomputable def test (g : Group) (m t : Nat) : Bool :=
  let I := List.finRange g.rows.length
  let p := (I.filter (start g m t)).length
  let e := 270 + g.ordered - 2*(I.map (SmallStar.low g m)).sum
  let combined := 270 + g.ordered - 2*(I.map (debit g m t)).sum
  decide (6 ≤ p ∧ e ≤ 146 ∧ combined ≤ 10*(p : Int)+138)

def startsAt (a : Chart Q x g m) (t : Nat) : Set67 :=
  fun y => ∃ i : Fin g.rows.length, start g m t i = true ∧ a.f i = y

theorem adjacent (a : Chart Q x g m) (t : Nat) : ∀ y, startsAt a t y → Q.adj x y := by
  rintro _ ⟨i,_,rfl⟩
  exact a.adj i

theorem counted (a : Chart Q x g m) (t : Nat) :
    ((List.finRange g.rows.length).filter (start g m t)).length = count (startsAt a t) := by
  have perm := a.perm (startsAt a t) (start g m t) (adjacent a t) (by
    intro i
    exact ⟨fun h => ⟨i,h,rfl⟩,fun ⟨j,h,e⟩ => a.inj e ▸ h⟩)
  rw [← List.length_map (f := a.f)]
  exact perm.length_eq

theorem charged (k : K4Free Q) (minQ : Minimal Q) (a : Chart Q x g m) (t : Nat) :
    2*(edges (cut Q (PathRank.residual Q x)) + mass Q (startsAt a t) (PathRank.residual Q x)) ≤
      twice Q + g.ordered - 2*((List.finRange g.rows.length).map (debit g m t)).sum := by
  let f : V → Int := fun y => (degree Q y : Int) -
    keep (startsAt a t y) (into Q (PathRank.residual Q x) y)
  have le : ((List.finRange g.rows.length).map (debit g m t)).sum ≤ neighbours Q f x := by
    apply SmallStar.transport_le a
    intro i
    by_cases ht : start g m t i = true
    · have b : startsAt a t (a.f i) := ⟨i,ht,rfl⟩
      simp only [debit,if_pos ht, f,keep,if_pos b,a.codegree]
      have := SmallStar.neighbour_count Q x _ (a.adj i)
      omega
    have b : ¬ startsAt a t (a.f i) := fun ⟨j,h,e⟩ => ht (a.inj e ▸ h)
    simpa only [debit,if_neg ht,f,keep,if_neg b,Int.sub_zero] using SmallStar.low_le k minQ a i
  have eq : neighbours Q f x = neighbours Q (fun y => degree Q y) x -
      mass Q (startsAt a t) (PathRank.residual Q x) := by
    unfold neighbours mass
    rw [← total_sub]
    apply total_congr
    intro y
    by_cases edge : Q.adj x y
    · simp [keep,edge,f]
    have b : ¬ startsAt a t y := fun h => edge (adjacent a t y h)
    simp [keep,edge,b]
  rw [a.ordered_transfer]
  have := SmallStar.remainder_edges Q x
  omega

theorem budget (k : K4Free Q) (minQ : Minimal Q) (a : Chart Q x g m)
    (tot : twice Q = 270) {t : Nat} (ok : test g m t = true) :
    6 ≤ count (startsAt a t) ∧ edges (cut Q (PathRank.residual Q x)) ≤ 73 ∧
      edges (cut Q (PathRank.residual Q x)) + mass Q (startsAt a t) (PathRank.residual Q x) ≤
        5*(count (startsAt a t) : Int)+69 := by
  have b := SmallStar.budget k minQ a
  have c := charged k minQ a t
  unfold test at ok
  simp only [counted a t,decide_eq_true_eq] at ok
  omega

end Erdos151.Order67.Master.NineStart
