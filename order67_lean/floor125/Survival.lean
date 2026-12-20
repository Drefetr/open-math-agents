import order67_lean.floor125.Preliminary
import order67_lean.floor125.Deficit
import order67_lean.floor125.Packing

/-! Screens on actual, labelled links. A remainder of a full closure
uses the same induced graph for every one of those starts. -/
namespace Erdos151.Order67.Floor125
open Reduction Exterior41

def fullStarts (Q : Host) (x v : V) :=
  Start Q x v ∧ ∀ z, Q.adj x z → gone Q x v z

noncomputable def roomLeft (joint : Bool) (Q : Host) (x : V) : Int :=
  (if joint then 124 else 123) - 8 * degree Q x - excess Q x + edges (cut Q (Q.adj x))

theorem rem_edges (Q : Host) (x : V) :
    edges (remGraph Q x) =
      edges Q - 8 * degree Q x - excess Q x + edges (cut Q (Q.adj x)) := by
  let F := cut Q (complement (deleted x (Q.adj x)))
  have sub : Sub F (remGraph Q x) := by
    intro i j h
    have mem (a b) (e : Q.adj a b) (s : complement (deleted x (Q.adj x)) a) :
        remSet Q x a := ⟨⟨b,e⟩,fun t => s (.inl t),fun t => s (.inr t)⟩
    exact ⟨h.1,mem _ _ h.1 h.2.1,mem _ _ (Q.symm h.1) h.2.2⟩
  have rev : Sub (remGraph Q x) F :=
    fun _ _ e => ⟨e.1,fun t => t.elim e.2.1.2.1 e.2.1.2.2,fun t => t.elim e.2.2.2.1 e.2.2.2.2⟩
  have loss := cost_eq (Q := Q) (x := x) (Z := Q.adj x) (fun _ h => h)
  have eq : total (fun y => keep (Q.adj x y) ((degree Q y : Int) - 1)) =
      excess Q x + (degree Q x : Int)*7 := by
    rw [← neighbours_const]
    unfold excess
    rw [← neighbours_add]
    apply total_congr
    intro y
    by_cases e : Q.adj x y
    · simp [keep,e,incident_weight e]
      omega
    · simp [keep,e]
  have a := twice_mono sub
  have b := twice_mono rev
  rw [twice_edges,twice_edges] at a b
  unfold cost at loss
  rw [eq] at loss
  unfold F at a b
  omega

structure Screens (joint : Bool) (Q : Host) : Prop where
  strong : ∀ x, support Q x → Strong Q (Q.adj x)
  labels : ∀ x, support Q x → LabelTests Q x
  masks : Preliminary joint Q
  loss : ∀ x v, Start Q x v → cost Q x (gone Q x v) ≤ (if joint then 124 else 123) - 65
  partials : ∀ x, (degree Q x = 8 ∨ degree Q x = 9) →
    degree Q x ≤ count (fullStarts Q x) + 1 → 65 < roomLeft joint Q x
  allEight : ∀ x, degree Q x = 8 → count (fullStarts Q x) = 8 →
    67 ≤ roomLeft joint Q x ∧ (joint = true → roomLeft joint Q x ≤ 68 →
      shortage Q x ≤ roomLeft joint Q x - 65)
  reverse : Balanced joint Q

variable {Q : Host} {joint : Bool}

theorem screens (k : K4Free Q) (m : Minimal Q) (n : order Q = 27)
    (caps : AllCaps40 Q) (floor : Failure65 Q)
    (path : joint = true → RemainderInput Q)
    (budget : edges Q ≤ if joint then 124 else 123) : Screens joint Q := by
  have lo : MinEight Q := fun x hx => (caps x hx).range.1
  have hi : ∀ x, support Q x → degree Q x ≤ 12 := fun x hx => (caps x hx).range.2
  have sizes : ∀ x v, Q.adj x v → count (prescribed Q x v) ≤ 9 :=
    fun _ _ => prescribe_size40 m caps
  have bad (x v) (full : fullStarts Q x v) :
      ¬ Blue (remGraph Q x) (prescribed Q x v) := by
    obtain ⟨_,r⟩ := remainder_exists k m sizes floor full.1.1
    exact r.common_bad full.1 full.2
  have left (x) : edges (remGraph Q x) ≤ roomLeft joint Q x := by
    rw [rem_edges]
    unfold roomLeft
    omega
  refine ⟨fun x hx => ⟨lo x hx,WitnessCore.no_split m hx⟩,
    fun _ hx => label_tests k m caps hx,preliminary joint k m caps floor budget,?_,?_,?_,
    fun _ _ => reciprocal joint k m sizes floor budget⟩
  · intro x v start
    obtain ⟨_,r⟩ := remainder_exists k m sizes floor start.1
    exact Int.le_trans (r.start_cost start) (Int.sub_le_sub_right budget _)
  · intro x d many
    exact Int.lt_of_lt_of_le (partial_test k m n caps floor x (fullStarts Q x)
      d (fun _ h => h.1.1) many (bad x)) (left x)
  · intro x d num
    have allbad (v) (e : Q.adj x v) : ¬ Blue (remGraph Q x) (prescribed Q x v) := by
      apply bad x v
      apply Classical.byContradiction
      intro no
      have := count_lt (S := fullStarts Q x) (fun _ h => h.1.1) e no
      unfold degree at d
      omega
    refine ⟨Int.le_trans (remainder67 k m n lo hi sizes floor d allbad) (left x),?_⟩
    intro late few
    exact Int.le_trans (remainder_bound k m n lo hi sizes floor (path late) x d allbad
      (Int.le_trans (left x) few)).2 (Int.sub_le_sub_right (left x) _)

end Erdos151.Order67.Floor125
