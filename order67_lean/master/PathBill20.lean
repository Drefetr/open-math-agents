import order67_lean.master.LinkUpper
import order67_lean.master.Path32

/-! Each prescribed edge pays no fee in either orientation. Transfer both
savings to the middle of the path. What remains there can be bounded by
Mantel on the free neighbours. At each end the entire link is nonbipartite. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 PathRank LowerDensity
open scoped Classical
open private joint_same cost bill flow outside_estimate nonneg_cost
  from order67_lean.master.PathTransfer
open private partition_mantel from order67_lean.pathrank.Accounting
variable {Q H M : Host} {v x y z w : V}

private theorem end_pairs (p : PathCore Q H v x y z) (k : K4Free H)
    (hw : pathSet x y z w) (wy : H.adj w y)
    (one : ∀ i, H.adj w i → pathSet x y z i → i = y) :
    linkPairs H w ≤ 2 * (((degree H w : Int) - 1)^2 / 4 + 1) := by
  let P := H.adj w
  obtain ⟨A,_,r,pr,top,a,_,_⟩ := maxcut H P ⟨y,wy⟩
  have ind (i j) (ai : A i) (aj : A j) : ¬ H.adj i j :=
    fun e => k w r i j pr (a _ ai).1 (a _ aj).1 ⟨(a _ ai).2,e,H.symm (a _ aj).2⟩
  have edge : ∃ i j, P i ∧ P j ∧ ¬ A i ∧ ¬ A j ∧ H.adj i j := by
    apply Classical.byContradiction
    intro no
    apply p.no_cut hw (fun i => decide (A i ↔ A y))
      (fun i wi hi => decide_eq_true (by rw [one i wi hi]))
    intro i j wi wj ij same
    by_cases ai : A i
    · have aj : ¬ A j := fun h => ind i j ai h ij
      by_cases h : A y <;> simp [ai,aj,h] at same
    have aj : A j := Classical.byContradiction fun nj => no ⟨i,j,wi,wj,ai,nj,ij⟩
    by_cases h : A y <;> simp [ai,aj,h] at same
  obtain ⟨i,j,wi,wj,ni,nj,ij⟩ := edge
  have bd := LinkUpper.link_bound (fun t h => (a t h).1) ind top (k w) wi wj ni nj ij
  change edges (cut H (H.adj w)) ≤ ((degree H w : Int)-1)^2 / 4 + 1 at bd
  rw [linkPairs,twice_edges]
  omega

private theorem middle_pairs (p : PathCore Q H v x y z) (k : K4Free H) :
    linkPairs H y - 2*((into H (H.adj y) x : Int) + into H (H.adj y) z) ≤
      2 * (((degree H y : Int)-2)^2 / 4) := by
  let S := ComparisonFloors.without (H.adj y) x
  let T := ComparisonFloors.without S z
  have sz : S z := ⟨p.yz,Ne.symm p.path.ne⟩
  have e : into H S z = into H (H.adj y) z :=
    Nat.le_antisymm (count_mono fun _ h => ⟨h.1.1,h.2⟩)
      (count_mono fun _ h => ⟨⟨h.1,fun eq => p.xz (H.symm (eq ▸ h.2))⟩,h.2⟩)
  obtain ⟨sx,dx⟩ := ComparisonFloors.erase_identity (P := H.adj y) (H.symm p.xy) H
  obtain ⟨st,dt⟩ := ComparisonFloors.erase_identity sz H
  have bound := partition_mantel (A := T) (v := y) k (fun _ h => h.1.1)
  have size : (degree H y : Int) - 2 = (count T : Int) := by
    change count S + 1 = degree H y at sx
    change count T + 1 = count S at st
    omega
  change mass H (H.adj y) (H.adj y) = mass H S S + _ at dx
  change mass H S S = mass H T T + _ at dt
  rw [mass_eq] at dx
  rw [e] at dt
  rw [mass_eq H T] at dt bound
  rw [size, Int.pow_succ, Int.pow_succ, Int.pow_zero,Int.one_mul,linkPairs,twice_edges]
  omega

private noncomputable def paid (H : Host) (X : Set67) (w : V) : Int :=
  neighbours H (fun i => keep (X i) (12 + 66*(into H (H.adj w) i : Int))) w

private theorem fee_path {X : Set67} (s : PathExtension H M X) (hw : X w) :
    cost H M X w ≤ 118 * linkPairs H w - 144 * (degree H w : Int) +
      156 * degree (cut H X) w - paid H X w := by
  have bd : neighbours H (fun i => keep (X i) (12 + 66*(into H (H.adj w) i : Int)) +
      (-12) + (-66)*(into H (H.adj w) i : Int)) w ≤ bill H M X w := by
    apply neighbours_le
    intro t e
    by_cases xt : X t
    · simp [flow,keep,hw,xt]
    have fee : tenFee M (fun _ => False) w t ≤ 12 + 66 * (into H (H.adj w) t : Int) := by
      unfold tenFee
      rw [joint_same (i := w) (j := t) s ⟨_,e⟩ ⟨_,H.symm e⟩ (.inr xt)]
      unfold tenPrice
      split <;> omega
    have pos := (tenFee_bounds M (fun _ => False) w t).1
    by_cases a : outsideLight M (fun _ => False) w <;>
      by_cases b : outsideLight M (fun _ => False) t <;>
        simp [flow,keep,xt,tenSigned,a,b] <;> omega
  rw [neighbours_add,neighbours_add,neighbours_const,neighbours_mul,← link_into] at bd
  unfold paid cost
  omega

private theorem paid_path (p : PathCore Q H v x y z) (w : V) :
    paid H (pathSet x y z) w =
      keep (H.adj w x) (12+66*(into H (H.adj w) x : Int)) +
      keep (H.adj w y) (12+66*(into H (H.adj w) y : Int)) +
      keep (H.adj w z) (12+66*(into H (H.adj w) z : Int)) := by
  rw [← p.total_path (fun i => keep (H.adj w i) (12+66*(into H (H.adj w) i : Int)))]
  unfold paid neighbours
  apply total_congr
  intro i
  by_cases h : H.adj w i <;> by_cases g : pathSet x y z i <;> simp [keep,h,g]

def end20 (d : Int) : Int := 236 * ((d-1)^2 / 4 + 1) - 144*(d-1)
def mid20 (d : Int) : Int := 104*(d*d / 4) + 132*((d-2)^2 / 4) - 144*(d-2)

private theorem bill20 (p : PathCore Q H v x y z) (k : K4Free H)
    (s : PathExtension H M (pathSet x y z)) :
    cost H M (pathSet x y z) x + cost H M (pathSet x y z) y + cost H M (pathSet x y z) z ≤
      end20 (degree H x) + mid20 (degree H y) + end20 (degree H z) := by
  have xx : pathSet x y z x := .inl rfl
  have yy : pathSet x y z y := .inr (.inl rfl)
  have zz : pathSet x y z z := .inr (.inr rfl)
  have a := end_pairs p k xx p.xy (by
    rintro i e (rfl|rfl|rfl)
    · exact (H.loopless _ e).elim
    · rfl
    · exact (p.xz e).elim)
  have c := end_pairs p k zz (H.symm p.yz) (by
    rintro i e (rfl|rfl|rfl)
    · exact (p.xz (H.symm e)).elim
    · rfl
    · exact (H.loopless _ e).elim)
  have b := middle_pairs p k
  have m := link_mantel k y
  have u := fee_path s xx
  have t := fee_path s yy
  have r := fee_path s zz
  have yx : ¬ H.adj z x := fun e => p.xz (H.symm e)
  have eq (j) : into H (H.adj j) y = into H (H.adj y) j := by
    unfold into
    congr 1
    funext i
    exact propext And.comm
  obtain ⟨hx,hy,hz⟩ := p.cut_degrees
  simp only [hx,hy,hz,paid_path p,keep,H.loopless,p.xy,p.yz,H.symm p.xy,H.symm p.yz,
    p.xz,yx,if_true,if_false,eq x,eq z] at u t r
  unfold end20 mid20
  omega

theorem rank20 (p : PathCore Q H v x y z) (k : K4Free H)
    (s : PathExtension H M (pathSet x y z)) (tests : PriceTests M)
    (cap : ∀ i, degree H i ≤ 13) :
    1524 * outsideExcess H (pathSet x y z) ≥
      760 * (count (outsideSet H (pathSet x y z)) : Int) -
        (end20 (degree H x) + mid20 (degree H y) + end20 (degree H z)) := by
  let X := pathSet x y z
  have low : 0 ≤ Exterior41.total (cost H M X) := nonneg_cost M p
  have upper : Exterior41.total (cost H M X) ≤ Exterior41.total (fun i =>
      1524 * keep (¬ X i) (weight H i) - 760 * keep (outsideSet H X i) 1 +
        keep (X i) (cost H M X i)) := by
    apply total_le
    intro i
    by_cases h : X i
    · simp [keep,outsideSet,h]
    by_cases hi : support H i
    · simpa [keep,outsideSet,h,hi] using outside_estimate s tests hi h (cap i)
    have nil (j) : ¬ H.adj i j := fun e => hi ⟨_,e⟩
    have nil' (j) : degree (cut H (H.adj i)) j = 0 := count_empty fun _ e => nil j e.2.1
    have nil'' : degree (cut H X) i = 0 := count_empty fun j e => nil j e.1
    simp [cost,linkPairs,← sum_degree,nil',nil'',outsideSet,weight,bill,neighbours,keep,nil,h,hi,isolated hi]
  rw [total_add,total_sub,total_mul,total_mul,indicator] at upper
  unfold X at upper low
  rw [p.total_path] at upper
  have bd := bill20 p k s
  unfold outsideExcess
  omega

end Erdos151.Order67.Master
