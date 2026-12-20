import order67_lean.private41.Extension

/-! Counts and slot estimates with one choice at all anchors.
Neither a full exterior nor a lower degree at its vertices is needed. -/
namespace Erdos151.Order67.Private41
open Reduction Exterior41

noncomputable def bill (G : Host) (A Y : Set67) : Int :=
  (count (gather A (bareGroup G A Y)) : Int) + count (five G A Y)

variable {G F : Host} {A Y W : Set67} {s : V → Int}

/-- A five-mark anchor is empty on the bare side. Every charge, including
that unit, is supported by real incidences in Y. -/
theorem unit_estimates (f : Family F A W (bareGroup G A Y))
    (room : ∀ x, A x → into G Y x ≤ 5) (d : count A ≤ 13) (x : V) (a : A x) :
    let r := if count (markGroup G A Y x) = 5 then 1 else (0 : Int)
    let b := (count (bareGroup G A Y x) : Int) + r
    (r = 1 → count (bareGroup G A Y x) = 0) ∧
    b ≤ max 1 (count (bareGroup G A Y x) : Int) ∧
    b ≤ 14 - (count A : Int) ∧ b ≤ (into G Y x : Int) := by
  have := group_counts G A Y x
  have := f.size x a
  have := room x a
  dsimp
  split <;> omega

theorem slot_estimates (f : Family F A W (bareGroup G A Y))
    (room : ∀ x, A x → into G Y x ≤ 5) (d : count A ≤ 13)
    (slots : ∀ x, A x → min (14 - (count A : Int)) (into G Y x : Int) ≤ s x) :
    bill G A Y ≤ budget A (bareGroup G A Y) ∧
    bill G A Y ≤ over A s ∧
    bill G A Y ≤ over A (fun x => min 3 (s x)) + extra A (bareGroup G A Y) 3 := by
  let b := fun x => keep (A x) (count (bareGroup G A Y x) : Int) + keep (five G A Y x) 1
  have id : bill G A Y = total b := by
    unfold bill b
    rw [gather_count f.unique,← indicator,total_add]
    rfl
  have localBound (x) :
      b x ≤ keep (A x) (max 1 (count (bareGroup G A Y x) : Int)) ∧
      b x ≤ keep (A x) (s x) ∧
      b x ≤ keep (A x) (min 3 (s x)) +
        keep (A x) (max 0 ((count (bareGroup G A Y x) : Int) - 3)) := by
    by_cases ax : A x
    · have u := unit_estimates f room d x ax
      have := slots x ax
      simp only [b,keep,five,ax,true_and,if_true]
      omega
    · simp [b,keep,five,ax]
  rw [id]
  refine ⟨total_le (fun x => (localBound x).1),total_le (fun x => (localBound x).2.1),?_⟩
  unfold extra over
  rw [← total_add]
  exact total_le (fun x => (localBound x).2.2)

/-- A reusable form for arbitrary exterior sizes. In particular the
relations for j,l,r and z coexist with every clipped slot inequality. -/
structure Packing (G F : Host) (A Y W : Set67) (j : Nat) : Prop where
  choice : ∃ J, Pick G A Y J ∧ count (gather A J) = j ∧ W = baseSet G A Y J
  family : Family F A W (bareGroup G A Y)
  aug : Augment G F Y A W (bareGroup G A Y)
  split : count (fun y => Y y ∧ into G A y = 1) =
    count (gather A (bareGroup G A Y)) + count (gather A (markGroup G A Y))
  half : count (gather A (markGroup G A Y)) ≤ 2*j + count (five G A Y)
  ratio : 2 * count (gather A (markGroup G A Y)) ≤ 5*j
  size : count Y + j = count W + count (fun y => Y y ∧ 0 < into G A y)
  groups : bill G A Y ≤ budget A (bareGroup G A Y)
  prices : ∀ s : V → Int, (∀ x, A x → min (14 - (count A : Int)) (into G Y x : Int) ≤ s x) →
    bill G A Y ≤ over A s ∧
    bill G A Y ≤ over A (fun x => min 3 (s x)) + extra A (bareGroup G A Y) 3

theorem pack (h4 : K4Free G) (cap : Cap G) (ok : ComparisonOK G Y F)
    (fg : Sub F G) (safe : Safe G A) (dis : ∀ x, A x → ¬ Y x)
    (room : ∀ x, A x → into G Y x ≤ 5) :
    ∃ W j, Packing G F A Y W j := by
  obtain ⟨J,p⟩ := pick_exists h4 room
  obtain ⟨f,aug⟩ := p.family cap ok fg safe dis room
  have h {s : V → Int} := slot_estimates (s := s) f room (cap _ safe)
  exact ⟨_,_,⟨J,p,rfl,rfl⟩,f,aug,single_partition G A Y,p.allowance.1,p.allowance.2,
    p.balance,(h (s := fun x => (into G Y x : Int)) (fun _ _ => by omega)).1,
    fun _ le => (h le).2⟩

end Erdos151.Order67.Private41
