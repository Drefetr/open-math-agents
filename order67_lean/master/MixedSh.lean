import order67_lean.master.CaseData

/-! Charge a pure high neighbourhood on a host with small induced excess.
At most one further deletion is needed. When at most one inactive low
exists, two bare neighbours outside the highs rule out that deletion. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host} {v : V}

theorem pure_neighbours (p : degree G v = Reduction.bareDegree G v) (w : V → Int) :
    neighbours (Selection.bareNet G) w v = neighbours G w v := by
  have z : degree (marked G) v = 0 := by have := degree_split G v; omega
  apply total_congr
  intro y
  have e : (Selection.bareNet G).adj v y ↔ G.adj v y :=
    ⟨fun h => h.1,fun h => ⟨h,fun c =>
      (Nat.ne_of_gt (WitnessCore.support_iff_degree_pos.mp
        (show support (marked G) v from ⟨y,h,c⟩))) z⟩⟩
  rw [e]

theorem pure_charge (f : Facts G) (size : supportSize G ≤ 37) (hi : exc (J G) ≤ 24)
    (tables : ShortTables) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (p : degree G v = Reduction.bareDegree G v) :
    (if Selection.r G v = 0 then min (minimum12 (degree G v) 0) (minimum12 (degree G v) 1)
      else minimum12 (degree G v) 0) +
      2 * neighbours (Selection.bareNet G) (fun u => (degree G u : Int) + Reduction.bareDegree G u) v
      ≤ Selection.width G := by
  rw [pure_neighbours p]
  obtain ⟨r,L,_,_⟩ := completedLinks f.free
  obtain ⟨j,drop,price⟩ := high_price f.free f.cap tables f.floor f.individual size L
    (Selection32.validReduced12 nine ten) v
  have z : degree (marked G) v = 0 := by have := degree_split G v; omega
  have link : highLink G r v = 0 := by simp [highLink,z]
  have base := root_floor_le (m := 24) (u := Selection.r G v) (v := Selection.a G v)
    (j := j) (d := degree G v) (by decide) (drop.imp_right fun h => Int.le_trans h.2 hi)
  simp only [rootFloor,show 24 ≤ 24 by decide,if_true] at base
  rw [link] at price
  change minimum12 (degree G v) j ≤ _ at price
  omega

theorem mixed_sh (f : Facts G) (l : Lower) (size : supportSize G = 32)
    (h : Reduction.highCount G = 34) (e : exc (J G) = 18) (tables : ShortTables)
    {v : V} (p : degree G v = Reduction.bareDegree G v) (_hv : high G v) :
    (if Reduction.bareDegree G v - Selection.t G v ≤ 1 then
      min (minimum12 (degree G v) 0) (minimum12 (degree G v) 1) else minimum12 (degree G v) 0) +
      2 * neighbours (Selection.bareNet G) (fun u => (degree G u : Int) + Reduction.bareDegree G u) v
      ≤ Selection.width G := by
  have claim := pure_charge f (by omega) (by omega) tables l.nine l.ten p
  have := Across.inactive_count f.free f.cap
  have := Across.bare_inactive f.free f.cap v
  have q : into (Selection.bareNet G) (Selection.inactive G) v ≤ count (Selection.inactive G) :=
    count_mono fun _ u => u.1
  split at claim <;> split <;> omega

theorem mixed_width (f : Facts G) (stop : NoSigning G) (_h : Reduction.highCount G = 34)
    (hp : cell G ∈ Prices34.points) (five : crossing G = 5) (sz : supportSize G = 32)
    (x : V) (hx : Selection.inactive G x) (dx : degree (marked G) x = 5) :
    Selection.width G ≤ 1372 ∧ Selection.width G % 4 = 0 := by
  have test : Prices34.points.all (fun p => decide (p.c = 5 → p.e = 18 ∧ p.x ≤ 96)) = true :=
    by decide +kernel
  have val : crossing G = 5 → exc (J G) = 18 ∧ pureX G ≤ 96 :=
    of_decide_eq_true (List.all_eq_true.mp test _ hp)
  obtain ⟨ee,xx⟩ := val five
  obtain ⟨y,_,_,others⟩ := mixed34 f.free stop five
  have eq : x = y := by
    apply Classical.byContradiction
    intro no
    have := others x hx.1 no
    have := degree_split G x
    omega
  subst y
  have cast (a : V → Nat) : (Reduction.total a : Int) =
      Exterior41.total (fun v => (a v : Int)) := by
    unfold Reduction.total Exterior41.total
    induction List.finRange 67 with
    | nil => rfl
    | cons z l ih => simp [ih]
  have bound : twice G ≤ 603 + 4 * (supportSize G : Int) +
      (count (fun v => v = x) : Int) + (pureX G : Int) := by
    have base : Exterior41.total (fun _ => 9) = 603 := by decide +kernel
    unfold supportSize pureX
    rw [← sum_degree,← base,← indicator,← indicator,cast]
    simp only [← total_mul,← total_add]
    apply Exterior41.total_le
    intro v
    have := degree_le f.free f.cap v
    have := degree_split G v
    by_cases a : active G v
    · simp only [keep,if_pos a]
      split <;> split <;> omega
    by_cases e : v = x
    · subst v
      have lh : ¬ 6 ≤ Reduction.bareDegree G x := hx.2
      simp only [keep,if_neg a,if_true]
      split <;> omega
    have p := others v a e
    have no : ¬ support (marked G) v :=
      fun q => by have := WitnessCore.support_iff_degree_pos.mp q; omega
    simp only [keep,if_neg a,if_neg e,if_neg no]
    omega
  rw [count_singleton] at bound
  have := ambient_width G
  have := twice_edges G
  have := marked_cut_size f.free stop (by omega)
  omega

end Erdos151.Order67.Master
