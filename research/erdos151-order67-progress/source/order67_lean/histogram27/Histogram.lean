import order67_lean.histogram27.Census
import order67_lean.histogram27.Clipping
import order67_lean.histogram27.Regions
import order67_lean.histogram27.Replay

/-! The weighted comparison is fixed before any choice of the singleton.
Only the two finite region inputs remain in the graph theorem. -/
namespace Erdos151.Order67.Weighted27
open Reduction Exterior41

variable {G F : Host} {S P : Set67} {k : V → Nat}

/-- A uniform bound on the cost of a set made up of inexpensive vertices. -/
theorem bounded_cost {n : Nat} (h : ∀ x, P x → k x ≤ n) :
    cost k P ≤ (count P : Int) * n := by
  rw [← total_keep]
  apply total_le
  intro x
  by_cases hx : P x
  · simpa [keep,hx] using h x hx
  · simp [keep,hx]

theorem light_counts (v : Valid F (Light P k) k 0 0) :
    count (fun x => P x ∧ k x ≤ 1) ≤ 13 ∧ count (fun x => P x ∧ k x ≤ 2) ≤ 17 := by
  constructor
  · apply Nat.le_of_not_gt
    intro big
    obtain ⟨A,sub,n,ind⟩ := independent_of_size v.tf (fun x => P x ∧ k x ≤ 1) 5
      (by decide) (by decide) big
    have h := v.good A (fun x hx => ⟨(sub x hx).1,Nat.le_trans (sub x hx).2 (by decide)⟩) ind
    have := h.2.1 (by omega)
    have := bounded_cost (P := A) (k := k) (n := 1) (fun x hx => (sub x hx).2)
    omega
  · apply Nat.le_of_not_gt
    intro big
    obtain ⟨A,sub,n,ind⟩ := independent_of_size v.tf (fun x => P x ∧ k x ≤ 2) 6
      (by decide) (by decide) big
    have h := v.good A (fun x hx => ⟨(sub x hx).1,Nat.le_trans (sub x hx).2 (by decide)⟩) ind
    have := h.2.2 (by omega)
    have := bounded_cost (P := A) (k := k) (n := 2) (fun x hx => (sub x hx).2)
    omega

theorem weighted (v : Valid F (Light P k) k 0 0) (size : count P = 40)
    (cheap : cost k P ≤ 101) : Valid F P k 0 0 ∧ hist k P = survivor := by
  obtain ⟨low,mid⟩ := light_counts v
  have eq := census (clipped size cheap low mid) ⟨F,Light P k,k,v,rfl⟩
  have h := all_light size (show (hist k (Light P k)).size = 40 by rw [eq]; rfl)
  rw [h] at v eq
  exact ⟨v,eq⟩

theorem ambient (v : Valid F P k 0 0) (h : hist k P = survivor) (sub : Sub F G)
    (good : ∀ y, P y → ∀ A : Set67, (∀ x, A x → nbr G P y x) → Floors (count A) (cost k A))
    (y : V) (out : P y) (one : k y = 1) :
    hist k (nbr G P y) = singletonRow ∧ count (nbr G P y) = 5 ∧ cost k (nbr G P y) = 9 := by
  have small : ∀ x, nbr G P y x → k x ≤ 3 := fun x hx => v.small x hx.1
  have a : Allowed 0 0 (hist k (nbr G P y)) := by
    apply allowed small
    intro A inc
    simpa using good y out A inc
  have t := visit_super v y out sub a
  rw [one,h] at t
  have eq := singleton t
  rw [← size_eq small,← cost_eq small,eq]
  exact ⟨rfl,rfl,rfl⟩

theorem exterior_size (n : count S = 27) : count (complement S) = 40 := by
  have a := count_disjoint_le (S := complement S) (T := S) (U := fun _ => True)
    (fun _ _ => trivial) (fun _ _ => trivial) (fun _ h => h)
  have b := count_cover_le (S := complement S) (T := S) (U := fun _ => True)
    (fun x _ => (Classical.em (S x)).symm)
  rw [count_all] at a b
  omega

/-- The fixed inherited comparison supplies every premise of the
weighted recursion on the positions of weight at most three. -/
theorem initial (caps : RegionCaps G) (h : Local27 G S) (bare : barePairs G S ≤ 4)
    (comp : ComparisonOK G (complement S) F) :
    Valid F (Light (complement S) (into G S)) (into G S) 0 0 := by
  refine ⟨comp.triangleFree,fun _ e => e.2,?_⟩
  intro A inc ind
  have incl : ∀ x, A x → complement S x := fun x e => (inc x e).1
  have a := comp.safe A incl ind
  simp only [Nat.zero_add,Int.natCast_zero,Int.zero_add]
  exact ⟨h.cap _ a,floors caps h bare incl a⟩

theorem replay_comparison (caps : RegionCaps G) (h : Local27 G S)
    (bare : barePairs G S ≤ 4) {c : Paint} (ok : Good (inherited G (complement S)) c)
    (d : Nat) :
    replay d 0 0 (hist (into G S) (Light (complement S) (into G S))) := by
  apply replay_ok d (initial caps h bare (comparison_ok ok))
  exact degree_ok h (fun _ _ e => e.2.2.elim (fun b => b.1) (fun m => m.1.1))
    (fun _ e => e.1)

/-- No restriction on the witness, high count or marked edge count. -/
theorem exterior_row (caps : RegionCaps G) (h : Local27 G S)
    (bare : barePairs G S ≤ 4) (budget : mass G (complement S) S ≤ 101) :
    ∃ y, ¬ S y ∧ into G S y = 1 ∧ count (near G S y) = 5 ∧ mass G (near G S y) S = 9 := by
  let P := complement S
  let k := into G S
  obtain ⟨c,ok⟩ := h.exterior
  let F := comparison G P c ok
  have comp : ComparisonOK G P F := comparison_ok ok
  have sub : Sub F G := fun _ _ e => e.2.2.elim (fun b => b.1) (fun m => m.1.1)
  have safe (A : Set67) (inc : ∀ x, A x → P x) (a : Safe G A) : Floors (count A) (cost k A) :=
    ⟨h.cap _ a,floors caps h bare inc a⟩
  have v := initial caps h bare comp
  obtain ⟨allP,pop⟩ := weighted v (exterior_size h.size) budget
  have good (y : V) (_ : P y) (A : Set67) (inc : ∀ x, A x → nbr G P y x) :
      Floors (count A) (cost k A) := by
    have a := safe_neighbourhood h.four y
    apply safe A (fun x e => (inc x e).1)
    exact ⟨fun _ i _ j _ l => a.1 _ (inc _ i).2 _ (inc _ j).2 _ (inc _ l).2,
      fun _ i _ j => a.2 _ (inc _ i).2 _ (inc _ j).2⟩
  have two : count (bin k P 1) = 2 := congrArg Row.b pop
  obtain ⟨y,out,one⟩ := Ramsey.member (P := bin k P 1) (by omega)
  exact ⟨y,out,one,(ambient allP pop sub good y out one).2⟩

theorem histogram27 (caps : RegionCaps G) : Histogram27 G :=
  fun _ h _ bare budget => exterior_row caps h bare budget

theorem ceiling (caps : RegionCaps G) (hall : Hall27 G) (h : Local27 G S) :
    edges (inherited G S) ≤ 124 :=
  induced124 h hall (histogram27 caps)

end Erdos151.Order67.Weighted27
