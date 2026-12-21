import order67_lean.master.Price20

/-! The excess-twenty price comparison at orders thirty and above. In
the one-heavy case at degree eleven the ordered link size is even, so
the two opposite slopes cannot both be tight. The ordinary triangle
rank bound then suffices, without strengthening rank by one. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 PathRank
open scoped Classical
variable {G Q : Host} {v : V}

namespace Price20

private theorem upper {R S : Set67} {b : Int} (h : ∀ i, R i → (into Q S i : Int) ≤ b) :
    mass Q R S ≤ b * count R := by
  rw [Int.mul_comm,← total_keep]
  apply total_le
  intro i
  by_cases e : R i
  · simpa only [keep,if_pos e] using h i e
  simp [keep,e]

private theorem large (k : K4Free Q) (m : Minimal Q) (d : 10 ≤ degree Q v)
    (top : degree Q v ≤ 13) :
    1380 + 9 * linkPairs Q v + (if 11 ≤ degree Q v then 1941 else 0) ≤
      2167 * ((degree Q v : Int) - 8) + 27 * degree Q v + net Q v := by
  have h (b : Int) (hb : (degree Q v : Int) ≤ b + 4) : mass Q (heavy Q v) (Q.adj v) ≤ b * count (heavy Q v) := by
    apply upper
    intro i e
    have t : into Q (Q.adj v) i + 4 ≤ degree Q v :=
      (R13.root_strong k m (show support Q v from ⟨_,e.1⟩)).codegree k e.1
    omega
  have coarse := slope k m d 9 373 0 (by intro p j pj hi; unfold price; split <;> omega)
  have nonneg : 0 ≤ mass Q (heavy Q v) (heavy Q v) := by rw [mass_eq]; exact Int.mul_nonneg (by decide) (Int.natCast_nonneg _)
  have up := slope k m d 89 531 82 (by intro p j pj hi; unfold price; split <;> omega)
  have down := slope k m d (-71) 51 82 (by intro p j pj hi; unfold price; split <;> omega)
  by_cases ten : degree Q v = 10
  · have := h 6 (by omega)
    by_cases few : count (heavy Q v) ≤ 1 <;> split <;> omega
  rw [if_pos (show 11 ≤ degree Q v by omega)]
  by_cases big : 12 ≤ degree Q v
  · have := h 9 (by omega)
    omega
  have := h 7 (by omega)
  by_cases pair : count (heavy Q v) = 2
  · have rr : mass Q (heavy Q v) (heavy Q v) ≤ 2 * count (heavy Q v) := upper fun i _ => by
      have le : into Q (heavy Q v) i ≤ count (heavy Q v) := count_mono fun _ t => t.1
      omega
    have := slope k m d 9 382 (-9) (by intro p j pj hi; unfold price; split <;> omega)
    omega
  have parity : linkPairs Q v = 2 * edges (cut Q (Q.adj v)) := twice_edges _
  by_cases few : count (heavy Q v) ≤ 1 <;> omega

noncomputable def margin (Q : Host) (v : V) : Int :=
  2167 * weight Q v + 27 * degree Q v + net Q v -
    (1380 * keep (support Q v) 1 + 9 * linkPairs Q v)

theorem point (a : Local) (f : Facts G) (w : Witness G Q) (paths : LightCovered Q) (v : V) :
    (if 11 ≤ degree Q v then 1941 else 0) ≤ margin Q v := by
  have sub := w.1.trans (marked_sub G)
  have k := f.free.mono sub
  by_cases s : support Q v
  · simp only [margin,weight,keep,if_pos s,Int.mul_one]
    by_cases d : degree Q v ≤ 9
    · have adm := (a.paths.words _ k w.2).admission path_census k w.2
      have := small (minimum f.free w) (adm.cover k w.2.1) paths s d
      split <;> omega
    have top := Nat.le_trans (degree_mono sub v) (degree_le f.free f.cap v)
    have := large k w.2 (by omega : 10 ≤ degree Q v) top
    omega
  have off : ∀ j, ¬ Q.adj v j := fun _ e => s ⟨_,e⟩
  have nil (j) : degree (cut Q (Q.adj v)) j = 0 := count_empty fun _ e => off j e.2.1
  simp [margin,keep,s,weight,isolated s,linkPairs,← sum_degree,nil,net,neighbours,off]

theorem budget (m : Minimal Q) :
    total (margin Q) ≤ 2167 * exc Q - 1380 * (order Q : Int) := by
  unfold margin
  rw [total_sub,total_add,total_add,total_add,total_mul,total_mul,total_mul,total_mul,
    sum_weight,sum_degree,cancel,indicator]
  have tri : total (linkPairs Q) = 6 * triangles Q := triangle_count _
  have rk := (rank_iff Q).mp (triangle_rank m)
  have tw := twice_edges Q
  unfold exc
  unfold order at *
  omega

end Price20

theorem ten20 (a : Local) (f : Facts G) (w : Witness G Q) (lo : 30 ≤ order Q)
    (hi : order Q ≤ 31) (e : exc Q = 20) (paths : LightCovered Q) :
    ∀ v, degree Q v ≤ 10 := by
  have p := Price20.point a f w paths
  have n (v : V) : 0 ≤ Price20.margin Q v := by have := p v; split at this <;> omega
  have b := Price20.budget w.2
  intro v
  have := LowerDensity.pointBound n v
  have := p v
  split at this <;> omega

end Erdos151.Order67.Master
