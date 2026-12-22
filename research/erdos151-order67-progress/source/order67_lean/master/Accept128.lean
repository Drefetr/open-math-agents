import order67_lean.master.Test128
import order67_lean.master.StarClosed29
import order67_lean.master.ClosedStar29

/-! Translate a successful closed-star leaf of the order-29 test to the
corresponding obstruction on the original vertex set. -/
namespace Erdos151.Order67.Master.Price128
open Reduction Exterior41 PathRank
open scoped Classical
open private remainder_edges transport_le neighbour_count from order67_lean.master.StarRemainder20
open private fast_eq perm_sum from order67_lean.pathrank.SeedSlack
open private size_nine from order67_lean.master.StarClosed29
open private out_sub from order67_lean.master.StarCore20
open SmallStar
variable {Q : Host} {x : V} {g : Group} {m : Nat}

private theorem remaining (c : Chart Q x g m) (M : edges Q ≤ 128) (l : Vec g)
    (lo : ∀ i, 8+l i ≤ degree Q (c.f i)) :
    2*edges (cut Q (PathRank.residual Q x)) ≤ rem2 g l := by
  have le := transport_le c (fun i => 8+(l i:Int)) (fun y => degree Q y)
    (fun i => by have := lo i; omega)
  have eq := remainder_edges Q x
  rw [twice_edges] at eq
  unfold rem2
  rw [c.ordered_transfer]
  omega

private theorem contacts (c : Chart Q x g m) (u : Vec g)
    (hi : ∀ i, degree Q (c.f i) ≤ 8+u i)
    (I : List (Fin g.rows.length)) :
    (I.map (fun i => (into Q (PathRank.residual Q x) (c.f i) : Int))).sum ≤
      (I.map (fun i => 7+(u i : Int)-(pdeg g i : Int))).sum := by
  induction I with
  | nil => exact Int.le_refl _
  | cons i I ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    refine Int.add_le_add ?_ ih
    have := hi i
    have := neighbour_count Q x _ (c.adj i)
    rw [pdeg,fast_eq,c.codegree]
    omega

private theorem star_cost (c : Chart Q x g m) (u : Vec g)
    (hi : ∀ i, degree Q (c.f i) ≤ 8+u i)
    (C : Set67) (cs : ∀ i, C i → Q.adj x i)
    (start_eq : ∀ i, start g m u i = true ↔ C (c.f i)) :
    mass Q C (PathRank.residual Q x) ≤
      (((List.finRange g.rows.length).filter (start g m u)).map
        (fun i => 7+(u i : Int)-(pdeg g i : Int))).sum := by
  let f : V → Int := fun i => into Q (PathRank.residual Q x) i
  have eq := perm_sum ((c.perm C _ cs start_eq).map f)
  rw [List.map_map] at eq
  refine Int.le_trans ?_ (contacts c u hi _)
  change _ ≤ (((List.finRange g.rows.length).filter (start g m u)).map (f ∘ c.f)).sum
  rw [eq]
  unfold mass Exterior41.total
  induction List.finRange 67 with
  | nil => exact Int.le_refl _
  | cons i I ih => by_cases h : C i <;> simp [h,keep,f] at ih ⊢ <;> omega

private theorem one_false (a : Local) (k : K4Free Q) (mi : Minimal Q) {y : V}
    (e : Q.adj x y) (top : degree Q y ≤ 12)
    (fail : ¬ Blue (cut Q (PathRank.residual Q x)) (prescribed Q x y))
    (cap : 2*edges (cut Q (PathRank.residual Q x)) ≤ 128) : False := by
  have tf : NoTriangle (cut Q (PathRank.residual Q x)) (prescribed Q x y) :=
    fun b c u h j q t => k y b c u h.1 j.1 q.1 (t.mono (cut_sub ..))
  obtain ⟨K,s,r⟩ := Failure.minimise_fixed (k.mono (cut_sub Q (PathRank.residual Q x)))
    ((unrestricted mi e).mono (out_sub e)) tf fail
  have p := Failure.prescription a.positions a.stars r.four r.colour r.triangle
    (size_nine mi e top) r.bad
  rw [twice_edges] at p
  have := le_edges s
  omega

set_option maxHeartbeats 800000 in
theorem accept_false (a : Local) (k : K4Free Q) (mi : Minimal Q) (n : order Q = 29)
    (M : edges Q ≤ 128) (top : ∀ i, degree Q i ≤ 12) (cov : CatalogueCover Q)
    (d0 : 8 ≤ degree Q x) (c : Chart Q x g m) (d : degree Q x ≤ 9) (l u : Vec g)
    (lo : ∀ i, 8+l i ≤ degree Q (c.f i)) (hi : ∀ i, degree Q (c.f i) ≤ 8+u i)
    (fail : ∀ i, start g m u i = true → ¬ Blue (cut Q (PathRank.residual Q x)) (prescribed Q x (c.f i)))
    (ok : accept g m l u = true) : False := by
  have rem := remaining c M l lo
  have sz := c.size
  simp only [accept] at ok
  split at ok
  · simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,forall_const] at ok
    have eight : degree Q x = 8 := by omega
    refine SmallStar.closed_star29 a k mi n eight (SmallStar.presc_size12 mi top)
      ?_ (by omega) (SmallStar.eight_balance29 cov eight M)
    intro y e
    obtain ⟨i,rfl⟩ := c.onto y e
    exact fail i (ok.2 i)
  have nine : degree Q x = 9 := by omega
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,List.mem_finRange,true_and] at ok
  rcases ok with ⟨cap,i,h⟩ | ⟨⟨cap,many,cost⟩,i,bi,j,bj,ij⟩
  · exact one_false a k mi (c.adj i) (top _) (fail i h) (by omega)
  let C : Set67 := fun y => ∃ i, start g m u i = true ∧ c.f i = y
  have cs : ∀ y, C y → Q.adj x y := by
    rintro _ ⟨i,_,rfl⟩
    exact c.adj i
  have start_eq (i) : start g m u i = true ↔ C (c.f i) :=
    ⟨fun h => ⟨i,h,rfl⟩,fun ⟨j,h,e⟩ => c.inj e ▸ h⟩
  have cnt : ((List.finRange g.rows.length).filter (start g m u)).length = count C := by
    rw [← List.length_map (f := c.f)]
    exact (c.perm C _ cs start_eq).length_eq
  rw [cnt] at many cost
  refine SmallStar.many_closed29_three a k mi n nine top cs ?_ many (by omega)
    (Int.le_trans (star_cost c u hi C cs start_eq) cost)
    ⟨c.f i,c.f j,(start_eq i).mp (List.mem_filter.mp bi).2,
      (start_eq j).mp (List.mem_filter.mp bj).2,(c.row i j).mp ij⟩
  rintro _ ⟨i,h,rfl⟩
  exact fail i h

end Erdos151.Order67.Master.Price128
