import order67_lean.master.BusyLinkMass35
import order67_lean.master.Spend37
import order67_lean.master.PureTwelve

/-! Extend a set of independent anchors by one position at a time.
The outsiders that first meet an added anchor form a safe subset of
its neighbourhood. They can be adjoined to all the earlier anchors. -/
namespace Erdos151.Order67.Master.H37
open Reduction LowerPrices Lower33
open Exterior41 hiding combine
open scoped Classical
open private combine anchor from order67_lean.master.PureTwelve
variable {G : Host} {x : V}

def missed (G : Host) (x : V) (S : Set67) : Set67 :=
  fun z => z ≠ x ∧ ¬ G.adj x z ∧ ∀ y, S y → ¬ G.adj y z

private theorem reach (f : Facts G) (done : Complete G) (pure : degree G x = Reduction.bareDegree G x)
    {n : Nat} {S : Set67} (sub : ∀ y, S y → G.adj x y) (size : count S + n = degree G x) :
    2 * (count (missed G x S):Int) ≤ (n:Int) * (27 - 2*(degree G x:Int) + n) := by
  induction n generalizing S with
  | zero =>
    have e : count (missed G x S) = 0 := by
      apply count_empty
      intro z hz
      obtain ⟨y,yx,yz⟩ := done x z hz.1.symm hz.2.1
      have h : S y := by
        apply Classical.byContradiction
        intro m
        have : count S < degree G x := count_lt sub (G.symm yx) m
        omega
      exact hz.2.2 y h yz
    simp [e]
  | succ n ih =>
    have some : ∃ y, G.adj x y ∧ ¬ S y := by
      apply Classical.byContradiction
      intro m
      have : degree G x ≤ count S := count_mono fun y e =>
        Classical.byContradiction fun h => m ⟨y,e,h⟩
      omega
    obtain ⟨y,xy,ys⟩ := some
    let T : Set67 := fun i => S i ∨ i = y
    let U : Set67 := fun z => missed G x S z ∧ G.adj y z
    have top : count T = count S + 1 := by
      have h : count S + count (fun i => i = y) ≤ count T :=
        count_disjoint_le (fun _ a => .inl a) (fun _ b => .inr b) (fun _ a b => ys (b ▸ a))
      have l : count T ≤ count S + count (fun i => i = y) := count_cover_le (fun _ a => a)
      rw [count_singleton] at l h
      omega
    have step := ih (S := T) (fun _ a => a.elim (sub _) (fun b => b.symm ▸ xy)) (by omega)
    have mass : count (missed G x S) ≤ count (missed G x T) + count U := by
      apply count_cover_le
      intro i h
      by_cases yi : G.adj y i
      · exact .inr ⟨h,yi⟩
      exact .inl ⟨h.1,h.2.1,fun z s => s.elim (h.2.2 z) (fun b => b.symm ▸ yi)⟩
    have N := safe_neighbourhood f.free y
    have safe : Reduction.Safe G U :=
      ⟨fun i a j b k c => N.1 i a.2 j b.2 k c.2,fun i a j b => N.2 i a.2 j b.2⟩
    have bound : count S + count U ≤ 13 := combine f.cap
      (fun i j a b e => (anchor pure (sub i a)).2 ⟨j,G.symm (sub j b),G.symm e⟩)
      safe (fun i a h => h.1.2.1 (sub i a))
      (fun i _ a b e => b.1.2.2 i a e.1) (fun i _ _ a b _ t => b.1.2.2 i a t.1)
    simp only [Int.natCast_succ,Int.add_mul,Int.one_mul,← Int.add_assoc,Int.mul_add,Int.mul_one]
      at step ⊢
    omega

private theorem pureHigh (f : Facts G) (p : Spend37.Exterior G) (h : high G x) :
    degree G x = Reduction.bareDegree G x := by
  apply p.pure
  intro a
  have := WitnessCore.active_low f.free f.cap a
  unfold high at h
  omega

def pureAnchors (G : Host) (x : V) : Set67 := fun y => Reduction.Bare G x y ∧ high G y

theorem diameterMissing (f : Facts G) (p : Spend37.Exterior G) (done : Complete G) (x : V)
    (h : high G x) :
    2 * (count (missed G x (pureAnchors G x)):Int) ≤
      (Selection.r G x:Int)*(27-2*(degree G x:Int)+Selection.r G x) := by
  have pure := pureHigh f p h
  apply reach f done pure (fun _ a => a.1.1)
  apply Nat.le_antisymm
  · apply count_disjoint_le (fun _ a => a.1.1) (fun _ a => a.2.1)
    intro y b c
    have := WitnessCore.active_low f.free f.cap c.1
    exact Nat.not_le_of_gt (Nat.lt_succ_of_le this) b.2
  apply count_cover_le
  intro y e
  have q := anchor pure e
  by_cases a : active G y
  · exact .inr ⟨a,q⟩
  have highY : high G y := by
    unfold high
    rw [← p.pure y a]
    exact degree_ge f.free f.cap done y
  exact .inl ⟨q,highY⟩

theorem diameter (f : Facts G) (p : Spend37.Exterior G) (done : Complete G) (x : V)
    (h : high G x) :
    2*(30-(Selection.r G x:Int)) ≤
      (Selection.r G x:Int)*(27-2*(degree G x:Int)+Selection.r G x) +
      2*neighbours (Selection.bareNet G) (fun y => keep (high G y) (Selection.r G y:Int)) x := by
  let A := pureAnchors G x
  let S : Set67 := fun z => active G z ∧ ¬ G.adj x z
  have sz : 30 ≤ count S + Selection.r G x := by
    rw [← p.size]
    apply count_cover_le
    intro z hz
    by_cases e : G.adj x z
    · exact .inr ⟨hz,anchor (pureHigh f p h) e⟩
    exact .inl ⟨hz,e⟩
  have eq : neighbours (Selection.bareNet G) (fun y => keep (high G y) (Selection.r G y:Int)) x =
      mass (Selection.bareNet G) (active G) A := by
    rw [mass_symm]
    apply total_congr
    intro y
    by_cases e : Reduction.Bare G x y <;> simp [A,pureAnchors,keep,Selection.r,Selection.bareNet,e]
  rw [eq]
  have cover : (count S:Int) ≤ (count (missed G x A):Int) + mass (Selection.bareNet G) (active G) A := by
    rw [← indicator,← indicator]
    unfold mass
    rw [← total_add]
    apply Exterior41.total_le
    intro z
    by_cases zs : S z
    · have za := zs.1
      by_cases m : missed G x A z
      · simp [keep,zs,m,za]
      have vis : ∃ y, A y ∧ G.adj y z := by
        apply Classical.byContradiction
        intro nv
        have ne : z ≠ x := by
          intro t
          have := WitnessCore.active_low f.free f.cap (show active G x from t ▸ za)
          unfold high at h
          omega
        exact m ⟨ne,zs.2,fun y hy yz => nv ⟨y,hy,yz⟩⟩
      obtain ⟨y,ay,yz⟩ := vis
      have := Busy35.first_hit (G := Selection.bareNet G) ay
        ((Selection.bareNet G).symm (anchor (pureHigh f p ay.2) yz))
      simp only [keep,if_pos zs,if_neg m,if_pos za]
      omega
    simp only [keep,if_neg zs]
    split <;> split <;> omega
  have := diameterMissing f p done x h
  unfold A at cover ⊢
  omega

end Erdos151.Order67.Master.H37
