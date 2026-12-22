import order67_lean.r13survival.Labels

/-! The recursive degree choices in Gen.cpp, after fixing the two masks.
The input list gives the sum of their two bits at each position. -/
namespace Erdos151.Order67.R13
open Reduction Exterior41

def labelChoices (z : Nat) : List Nat :=
  if z = 2 then [2,3,4] else [z]

def admissiblePrefix (d : Nat) (mask s : Int) : Bool :=
  decide (s ≤ labelLimit d ∧ (d ≠ 9 ∨ s ≠ 15 ∨ s ≤ mask))

/-- `heavy` counts the heavy positions. `mask` is the sum of both mask counts.
At degree eleven the accumulated cost includes the surcharge at every step. -/
def genLabels (d : Nat) (heavy mask : Int) : List Nat → Int → List (List Nat)
  | [], s =>
    if admissiblePrefix d mask s ∧ (d ≠ 10 ∨ s ≠ 13 ∨ s ≤ mask ∨ s - heavy ≤ 3)
    then [[]] else []
  | z :: zs, s =>
    if admissiblePrefix d mask s then
      (labelChoices z).flatMap fun w =>
        (genLabels d heavy mask zs (s + labelCost d w)).map (w :: ·)
    else []

variable {Q : Host} {x y : V} {L : List V}

def visited (Q : Host) (x : V) (L : List V) : Set67 :=
  fun u => Q.adj x u ∧ u ∉ L

theorem visited_step (e : Q.adj x y) (nd : y ∉ L) :
    labelSum Q x (visited Q x L) = labelSum Q x (visited Q x (y :: L)) +
      labelCost (degree Q x) (degree Q y - 8) := by
  have one : total (fun z => keep (z = y) (labelCost (degree Q x) (degree Q y - 8))) =
      labelCost (degree Q x) (degree Q y - 8) := by
    rw [total_keep (fun z => z = y), count_singleton]
    simp
  unfold labelSum
  conv => rhs; rhs; rw [← one]
  rw [← total_add]
  apply total_congr
  intro z
  by_cases eq : z = y
  · subst z
    simp [keep,visited,e,nd]
  · have same : visited Q x (y :: L) z = visited Q x L z := by
      apply propext
      simp [visited,List.mem_cons,eq]
    rw [same]
    simp [keep,eq]

theorem Guards.admissible (g : Guards Q x) (L : List V) :
    admissiblePrefix (degree Q x) (maskSize Q x) (labelSum Q x (visited Q x L)) = true := by
  obtain ⟨le,nine⟩ := g.visit (visited Q x L) (fun _ h => h.1)
  apply decide_eq_true
  exact ⟨le,by omega⟩

theorem Guards.choice (g : Guards Q x) (e : Q.adj x y) :
    degree Q y - 8 ∈ labelChoices (labelFloor Q x y) := by
  have h := g.split y e
  dsimp only at h
  by_cases two : labelFloor Q x y = 2
  · simp [labelChoices,two] at h ⊢
    omega
  · simp [labelChoices,two] at h ⊢
    omega

theorem Guards.resume (g : Guards Q x) (nd : L.Nodup) (sub : ∀ y ∈ L, Q.adj x y) :
    (L.map fun y => degree Q y - 8) ∈ genLabels (degree Q x)
      (count (markSet Q x 9)) (maskSize Q x) (L.map (labelFloor Q x))
      (labelSum Q x (visited Q x L)) := by
  induction L with
  | nil =>
    have all : visited Q x [] = Q.adj x := by funext y; simp [visited]
    have test := g.admissible []
    have ten := g.finalTen
    rw [all] at test ⊢
    rw [List.map_nil,List.map_nil,genLabels,if_pos]
    · exact List.mem_cons_self
    · exact ⟨test,by omega⟩
  | cons y ys ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have e := sub y (List.mem_cons_self ..)
    have next := ih tail (fun z h => sub z (List.mem_cons_of_mem y h))
    rw [visited_step e fresh] at next
    rw [List.map_cons,List.map_cons,genLabels,if_pos (g.admissible _)]
    exact List.mem_flatMap.mpr ⟨_,g.choice e,List.mem_map.mpr ⟨_,next,rfl⟩⟩

/-- Any numbering of the actual link, with the two true masks, leads to the
actual word of degree excesses. No canonical numbering is assumed here. -/
theorem Guards.enumerate (g : Guards Q x) (nd : L.Nodup) (all : ∀ y, y ∈ L ↔ Q.adj x y) :
    (L.map fun y => degree Q y - 8) ∈ genLabels (degree Q x)
      (count (markSet Q x 9)) (maskSize Q x) (L.map (labelFloor Q x)) 0 := by
  have none (y) : ¬ visited Q x L y := fun h => h.2 ((all y).mpr h.1)
  have zero : labelSum Q x (visited Q x L) = 0 := by simp [labelSum,none,keep]
  rw [← zero]
  exact g.resume nd (fun y => (all y).mp)

/- Boundary tests on the recursive function, without a realisation claim. -/
example : genLabels 9 9 14 [] 15 = [] ∧ genLabels 9 9 15 [] 15 = [[]] := by decide +kernel
example : genLabels 10 9 10 [] 13 = [] ∧ genLabels 10 10 11 [] 13 = [[]] := by decide +kernel
example : genLabels 11 7 10 [2] 9 = [[2]] ∧
    genLabels 12 1 2 [2] 0 = [[2],[3],[4]] := by decide +kernel

end Erdos151.Order67.R13
