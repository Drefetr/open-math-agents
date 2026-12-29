import LayerResponse

/-!
The full two-pentagon link. Index the edges by walking from the common
hub first around 0,1,2,3,4 and then around 0,5,6,7,8. The booleans denote
membership in the selected side, so one flag handles either orientation.
-/

namespace Price58

namespace FiveIndex

def left (i : Fin 10) : Fin 9 :=
  match i.val with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4
  | 5 => 0 | 6 => 5 | 7 => 6 | 8 => 7 | _ => 8

def right (i : Fin 10) : Fin 9 :=
  match i.val with
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 0
  | 5 => 5 | 6 => 6 | 7 => 7 | 8 => 8 | _ => 0

def present (flip : Bool) (i : Fin 10) : Bool :=
  if i.val % 2 = 0 then !flip else flip

def indices : Finset (Fin 10) := {0,1,2,3,4,5,6,7,8,9}

theorem all_indices : ∀ i : Fin 10, i ∈ indices := by decide

theorem counts : ∀ flip b : Bool, (indices.filter (fun i => present flip i = b)).card = 5 := by
  decide

theorem separate : ∀ i j : Fin 10,
    ((left i = left j ∧ right i = right j) ∨ (left i = right j ∧ right i = left j)) →
    i = j := by decide

theorem simple : ∀ i : Fin 10, left i ≠ right i := by decide

/-- When edge j is deleted, alternate around the intact cycle from
the hub, breaking the alternation at its closing edge. On the damaged
cycle alternate outwards from both ends of the remaining path at the hub. -/
def spoke (flip : Bool) (j : Fin 10) (x : Fin 9) : Bool :=
  let first := decide (j.val < 5)
  let base :=
    if x.val = 0 then first
    else if first then
      decide (x.val % 2 = 0) != decide (j.val < x.val ∧ x.val < 5)
    else
      decide (x.val % 2 = 1) != decide (j.val ≤ x.val ∧ 5 ≤ x.val)
  if flip then !base else base

/- A positive certificate for each omission, checked for every other
edge in both orientations. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem answers : ∀ flip : Bool, ∀ j i : Fin 10, i ≠ j →
    (present flip i = true →
      ¬ (spoke flip j (left i) = true ∧ spoke flip j (right i) = true)) ∧
    (¬ present flip i = true →
      spoke flip j (left i) = true ∨ spoke flip j (right i) = true) := by
  decide

end FiveIndex

open FiveIndex

/-- Equality of unordered pairs without an order or equality test on U. -/
def SamePair {U : Type} (x y u v : U) : Prop :=
  (x = u ∧ y = v) ∨ (x = v ∧ y = u)

/-- The entire link with the prescribed signs, up to global inversion. -/
structure DoubleFive {U : Type} (H : Graph U) (rim : U → U → Prop) where
  label : Fin 9 → U
  inj : Function.Injective label
  flip : Bool
  exact_rim : ∀ x y, rim x y ↔ ∃ i : Fin 10, SamePair x y (label (left i)) (label (right i))
  status : ∀ i : Fin 10, H.adj (label (left i)) (label (right i)) ↔ present flip i = true

namespace DoubleFive

variable {U : Type} {H : Graph U} {rim : U → U → Prop} (d : DoubleFive H rim)

theorem on_rim (i : Fin 10) : rim (d.label (left i)) (d.label (right i)) :=
  (d.exact_rim _ _).mpr ⟨i,.inl ⟨rfl,rfl⟩⟩

include d in
theorem rim_symm {x y : U} (h : rim x y) : rim y x := by
  obtain ⟨i,p⟩ := (d.exact_rim x y).mp h
  apply (d.exact_rim y x).mpr
  refine ⟨i,?_⟩
  rcases p with ⟨a,b⟩|⟨a,b⟩
  · exact Or.inr ⟨b,a⟩
  · exact Or.inl ⟨b,a⟩

include d in
theorem rim_loopless (x : U) : ¬ rim x x := by
  intro h
  obtain ⟨i,p⟩ := (d.exact_rim x x).mp h
  rcases p with ⟨a,b⟩|⟨a,b⟩
  · exact simple i (d.inj (a.symm.trans b))
  · exact simple i (d.inj (b.symm.trans a))

theorem first : AlternatingFive H rim (d.label 0) (d.flip = false) := by
  refine ⟨d.label 1,d.label 2,d.label 3,d.label 4,
    d.on_rim 0,d.on_rim 1,d.on_rim 2,d.on_rim 3,d.on_rim 4,
    (d.status 0).trans ?_,(d.status 1).trans ?_,(d.status 2).trans ?_,
    (d.status 3).trans ?_,(d.status 4).trans ?_⟩
  all_goals cases d.flip <;> decide

theorem second : AlternatingFive H rim (d.label 0) (d.flip = true) := by
  refine ⟨d.label 5,d.label 6,d.label 7,d.label 8,
    d.on_rim 5,d.on_rim 6,d.on_rim 7,d.on_rim 8,d.on_rim 9,
    (d.status 5).trans ?_,(d.status 6).trans ?_,(d.status 7).trans ?_,
    (d.status 8).trans ?_,(d.status 9).trans ?_⟩
  all_goals cases d.flip <;> decide

include d in
theorem bad : Inconsistent H rim := by
  have p := d.first
  have q := d.second
  cases eq : d.flip
  · exact alternating_inconsistent H rim (d.label 0) (by simpa [eq] using p) (by simpa [eq] using q)
  · exact alternating_inconsistent H rim (d.label 0) (by simpa [eq] using q) (by simpa [eq] using p)

/-- The row on the terminal labels when the clause indexed by j is omitted. -/
def solution (j : Fin 10) (x : U) : Prop :=
  ∃ a, d.label a = x ∧ spoke d.flip j a = true

theorem solution_at (j : Fin 10) (a : Fin 9) :
    d.solution j (d.label a) ↔ spoke d.flip j a = true := by
  constructor
  · rintro ⟨b,hb,h⟩
    exact d.inj hb ▸ h
  · exact fun h => ⟨a,rfl,h⟩

theorem other_clause (j i : Fin 10) (ne : i ≠ j) :
    (H.adj (d.label (left i)) (d.label (right i)) →
      ¬ (d.solution j (d.label (left i)) ∧ d.solution j (d.label (right i)))) ∧
    (¬ H.adj (d.label (left i)) (d.label (right i)) →
      d.solution j (d.label (left i)) ∨ d.solution j (d.label (right i))) := by
  rw [d.status, d.solution_at, d.solution_at]
  exact answers d.flip j i ne

include d in
/-- Delete any unordered rim edge. The resulting formula has a solution,
including for the reverse orientation of each surviving edge. -/
theorem removable {x y : U} (edge : rim x y) :
    ∃ c : U → Prop, ∀ u v, rim u v → ¬ SamePair u v x y →
      (H.adj u v → ¬ (c u ∧ c v)) ∧ (¬ H.adj u v → c u ∨ c v) := by
  obtain ⟨j,p⟩ := (d.exact_rim _ _).mp edge
  refine ⟨d.solution j,?_⟩
  intro u v mem retain
  obtain ⟨i,q⟩ := (d.exact_rim _ _).mp mem
  have ne : i ≠ j := by
    intro eq
    subst i
    apply retain
    rcases p with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact q
    · exact Or.symm q
  have valid := d.other_clause j i ne
  rcases q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact valid
  · exact ⟨fun e h => valid.1 (H.symm e) (And.symm h),
      fun n => Or.symm (valid.2 (fun e => n (H.symm e)))⟩

include d in
theorem minimal {x y : U} (edge : rim x y) :
    ¬ Inconsistent H (fun u v => rim u v ∧ ¬ SamePair u v x y) := by
  obtain ⟨c,h⟩ := d.removable edge
  exact fun bad' => bad' ⟨c, fun u v p => h u v p.1 p.2⟩

variable [DecidableEq U]

/-- Finsets of actual label pairs, counting the two orientations only once. -/
def pair (i : Fin 10) : Finset U := {d.label (left i), d.label (right i)}

theorem pair_size (i : Fin 10) : (d.pair i).card = 2 :=
  Finset.card_pair (fun eq => simple i (d.inj eq))

theorem pair_eq (x y : U) (i : Fin 10) :
    ({x,y} : Finset U) = d.pair i ↔ SamePair x y (d.label (left i)) (d.label (right i)) := by
  constructor
  · intro eq
    have m1 : d.label (left i) ∈ ({x,y} : Finset U) := by rw [eq]; simp [pair]
    have m2 : d.label (right i) ∈ ({x,y} : Finset U) := by rw [eq]; simp [pair]
    simp only [Finset.mem_insert,Finset.mem_singleton] at m1 m2
    rcases m1 with a|a <;> rcases m2 with b|b
    · exact False.elim (simple i (d.inj (a.trans b.symm)))
    · exact Or.inl ⟨a.symm,b.symm⟩
    · exact Or.inr ⟨b.symm,a.symm⟩
    · exact False.elim (simple i (d.inj (a.trans b.symm)))
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · rfl
    · exact Finset.pair_comm _ _

theorem pair_inj : Function.Injective d.pair := by
  intro i j eq
  apply separate i j
  rcases (d.pair_eq _ _ j).mp eq with ⟨a,b⟩|⟨a,b⟩
  · exact Or.inl ⟨d.inj a,d.inj b⟩
  · exact Or.inr ⟨d.inj a,d.inj b⟩

def clauses (b : Bool) : Finset (Finset U) :=
  (indices.filter (fun i => present d.flip i = b)).image d.pair

theorem five (b : Bool) : (d.clauses b).card = 5 := by
  rw [clauses,Finset.card_image_of_injective _ d.pair_inj]
  exact counts _ _

theorem clauses_iff (x y : U) (b : Bool) :
    ({x,y} : Finset U) ∈ d.clauses b ↔ rim x y ∧ (H.adj x y ↔ b = true) := by
  have status (i : Fin 10) (p : SamePair x y (d.label (left i)) (d.label (right i))) :
      H.adj x y ↔ present d.flip i = true := by
    rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact d.status i
    · exact Iff.trans ⟨fun a => H.symm a,fun a => H.symm a⟩ (d.status i)
  constructor
  · intro mem
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp mem
    have p := (d.pair_eq x y i).mp eq.symm
    have colour := (Finset.mem_filter.mp hi).2
    exact ⟨(d.exact_rim x y).mpr ⟨i,p⟩,(status i p).trans (by rw [colour])⟩
  · rintro ⟨edge,col⟩
    obtain ⟨i,p⟩ := (d.exact_rim x y).mp edge
    have c := (status i p).symm.trans col
    have colour : present d.flip i = b := by
      cases e : present d.flip i <;> cases b <;> simp [e] at c ⊢
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨all_indices i,colour⟩,
      ((d.pair_eq x y i).mpr p).symm⟩

end DoubleFive

end Price58
