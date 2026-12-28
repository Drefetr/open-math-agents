import Two

/-!
Standalone draft for the small transversal certificates in Search.md.
The rejection recursion only reasons about hits. The cap and membership
of concrete rows among the maxima can be checked separately.
-/

namespace Erdos151.RamseyRelative.Blockage
open Erdos151.RamseyRelative.DegreeThree
open Erdos151.RamseyRelative.Alternating

variable {V : Type} {H : V → V → Prop} {m : (V → Prop) → Nat}
    {b : Nat} {K A B E : V → Prop} {p : V}

/-- Forced common neighbour plus a full independent open neighbourhood. -/
theorem forced_no_pair
    (force : ∀ X, Candidate H m (b+1) K X → X p)
    (sub : Inside E K) (free : Independent H E) (size : m E = b)
    (near : ∀ x, E x → H p x) (ak : Inside A K) (bk : Inside B K)
    (e : Prop) : ¬ FitsTwo H m (b+1) K A B e := by
  intro fits
  obtain ⟨_, _, ca, cb, separate, cover⟩ := (two_iff ak bk).mp fits
  have pa := force A ca
  have pb := force B cb
  have ne : ¬ e := fun h => separate h p pa pb
  obtain ⟨x, ex, hx⟩ := cover ne E sub free size
  exact Or.elim hx (fun ax => ca.2.1 p x pa ax (near x))
    (fun bx => cb.2.1 p x pb bx (near x))

/-- The chosen list is a partial independent hitting set.
    Short-circuit the next row if it already has a chosen point. -/
def reject (edge : Nat → Nat → Bool) (guard : Nat) :
    List (List Nat) → List Nat → Bool
  | [], _ => false
  | t :: ts, chosen =>
    if t.any (fun x => chosen.contains x) then
      reject edge guard ts chosen
    else
      t.all (fun x => (x == guard) || chosen.any (edge x) ||
        reject edge guard ts (x :: chosen))

def Meets (S : Nat → Prop) (ts : List (List Nat)) : Prop :=
  ∀ t ∈ ts, ∃ x ∈ t, S x

theorem reject_sound {edge : Nat → Nat → Bool} {guard : Nat}
    {ts : List (List Nat)} {S : Nat → Prop} {chosen : List Nat}
    (cert : reject edge guard ts chosen = true)
    (ind : Independent (fun u w => edge u w = true) S)
    (sub : ∀ u ∈ chosen, S u) (hits : Meets S ts) : S guard := by
  induction ts generalizing chosen with
  | nil => simp [reject] at cert
  | cons t ts ih =>
    have rest : Meets S ts := fun z hz => hits z (List.mem_cons_of_mem t hz)
    rw [reject] at cert
    split at cert
    · exact ih cert sub rest
    · obtain ⟨x, xt, sx⟩ := hits t (by simp)
      have step := List.all_eq_true.mp cert x xt
      by_cases eq : x = guard
      · exact eq ▸ sx
      have clean : chosen.any (edge x) ≠ true := by
        intro h
        obtain ⟨y, hy, xy⟩ := List.any_eq_true.mp h
        exact ind x y sx (sub y hy) xy
      have drop : chosen.any (edge x) = false := by
        cases e : chosen.any (edge x) with
        | false => rfl
        | true => exact False.elim (clean e)
      have next : reject edge guard ts (x :: chosen) = true := by
        simpa [eq, drop] using step
      refine ih next ?_ rest
      intro y hy
      rcases List.mem_cons.mp hy with h | h
      · exact h.symm ▸ sx
      · exact sub y h

-- Neighbour masks below v for K on each colour, using labels 0,...,20.
def rows (red : Bool) : List Nat :=
  (if red then [20520,35972,74498,131601] else [20516,35976,74497,131602]) ++
  [84040,1015809,525840,614402,937988,311372,286786,397330,100609,
   164996,1050513,1061410,1052852,1059112,1052448,1049056,1032192]

def edgeAt (red : Bool) (i j : Nat) : Bool :=
  Nat.testBit (((rows red)[i]?).getD 0) j

def tests : Bool → List (List Nat)
  | true =>
    [[0,1,4,8,9,13,20], [1,4,5,9,12,13,20], [1,3,6,13,14,16,18],
     [1,3,5,6,12,13,14], [0,2,6,7,15,17,18], [0,2,4,15,17,18,19],
     [0,7,8,9,10,11,20], [2,3,5,7,10,12,20], [3,5,6,8,11,13,20]]
  | false =>
    [[0,4,7,8,9,10,20], [0,1,4,8,9,13,20], [0,3,6,8,11,15,16],
     [3,5,6,8,11,13,20], [1,4,5,8,9,13,20], [2,4,5,7,10,12,20],
     [2,3,5,6,7,12,20], [1,2,12,14,17,18,19], [0,3,10,11,15,16,19]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem both_reject (red : Bool) : reject (edgeAt red) 20 (tests red) [] = true := by
  cases red <;> decide

theorem contains_p (red : Bool) (S : Nat → Prop)
    (ind : Independent (fun u w => edgeAt red u w = true) S)
    (hits : Meets S (tests red)) : S 20 :=
  reject_sound (both_reject red) ind (by simp) hits

#print axioms forced_no_pair
#print axioms contains_p
end Erdos151.RamseyRelative.Blockage
