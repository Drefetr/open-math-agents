import Std

/-!
Arithmetic interface to the independent-five lemma in Proof.md.
The four counts are nested populations b ≥ 10,11,12,13, respectively.
The two packing bounds and the bound on the eleven population are graph
inputs under the assumption that the required independent five is absent.
-/
namespace Erdos151.Order67.Integration

/-- Each selected row implies this weaker interface. -/
def fiveInput (H X B : Nat) : Prop :=
  64 ≤ X ∧ H + 27 ≤ X ∧ (12 ≤ B ∨ 67 ≤ X)

/-- If B has no independent five, there is a thirteen and there are
at least seven twelves or thirteens. A small P forces five thirteens. -/
theorem five_counts (H X P B C F : Nat)
    (score : X = P + B + C + F) (size : P ≤ H)
    (nest : F ≤ C ∧ C ≤ B) (bound : B ≤ 13)
    (lower : fiveInput H X B) :
    1 ≤ F ∧ 7 ≤ C ∧ (P ≤ 33 → 5 ≤ F ∧ 12 ≤ B) := by
  unfold fiveInput at lower
  omega

/-- In P a thirteen has a nonadjacent partner of degree at least twelve.
At most five common nonneighbours remain if they cannot be extended by
an independent triple. -/
theorem five_large (P u v common : Nat)
    (pair : P ≤ 2 + u + v + common)
    (left : u ≤ 13) (right : v ≤ 13) (ramsey : common ≤ 5) :
    P ≤ 33 := by omega

/-- In the small case an endpoint of a thirteen-thirteen edge also
has a nonadjacent thirteen. Its degree into P is at least five.
It has at least three neighbours of degree ≥ 11. -/
theorem five_small (P B u v common h nonadj : Nat)
    (population : 25 ≤ P) (rich : 12 ≤ B)
    (pair : P ≤ 2 + u + v + common)
    (partner : v ≤ 13) (triple : common ≤ 5)
    (split : B = 1 + h + nonadj) (four : nonadj ≤ 8) :
    5 ≤ u ∧ 3 ≤ h := by omega

/-- The packing bounds in the two Ramsey cases suffice to close the
arithmetic. The hypotheses here are precisely the numerical consequences
used from each case, conditional on failure to find the five. -/
theorem five_contradiction (H X P B C F : Nat)
    (score : X = P + B + C + F) (size : P ≤ H)
    (nest : F ≤ C ∧ C ≤ B) (bound : B ≤ 13)
    (lower : fiveInput H X B)
    (extension : 1 ≤ F → 7 ≤ C → P ≤ 33)
    (star : 25 ≤ P → 5 ≤ F → 12 ≤ B → False) : False := by
  obtain ⟨r,t,small⟩ := five_counts H X P B C F score size nest bound lower
  obtain ⟨many,rich⟩ := small (extension r t)
  exact star (by unfold fiveInput at lower; omega) many rich

#print axioms five_counts
#print axioms five_large
#print axioms five_small
#print axioms five_contradiction
end Erdos151.Order67.Integration
