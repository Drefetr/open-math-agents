import order67_lean.endpoint25.Original

/-! The five adapter identities suffice in both directions. The forward
direction uses the round trip only on the original host. -/
namespace Erdos151.Order67.Endpoint25

open Reduction
open Exterior41 (Host)

variable {GraphType SetType : Type}

/-- Only the order-67 instances of the public adapter facts are required. -/
structure Interface (toGraph : Host → GraphType) (fromGraph : GraphType → Host)
    (free capped : GraphType → Prop) (highs : GraphType → Nat)
    (size : SetType → Nat) (safe : GraphType → SetType → Prop) : Prop where
  back : ∀ G, fromGraph (toGraph G) = G
  four : ∀ F, K4Free (fromGraph F) ↔ free F
  count : ∀ F, highCount (fromGraph F) = highs F
  cap : ∀ F, Cap (fromGraph F) ↔ capped F
  noFourteen : ∀ F, capped F ↔ ¬ ∃ T, 14 ≤ size T ∧ safe F T

variable {toGraph : Host → GraphType} {fromGraph : GraphType → Host}
  {free capped : GraphType → Prop} {highs : GraphType → Nat}
  {size : SetType → Nat} {safe : GraphType → SetType → Prop}

theorem transport (i : Interface toGraph fromGraph free capped highs size safe)
    (endpoint : ∀ {F}, free F → highs F ≤ 25 → ∃ T, 14 ≤ size T ∧ safe F T) :
    ∀ G : Host, K4Free G → Cap G → highCount G ≤ 25 → False := by
  intro G k c h
  have four := (i.four (toGraph G)).mp (by rw [i.back]; exact k)
  have bound : highs (toGraph G) ≤ 25 := by
    rw [← i.count, i.back]
    exact h
  have cap := (i.cap (toGraph G)).mp (by rw [i.back]; exact c)
  exact (i.noFourteen _).mp cap (endpoint four bound)

/-- This also checks that the bridge has not weakened the endpoint statement. -/
theorem endpoint_iff (i : Interface toGraph fromGraph free capped highs size safe) :
    (∀ {F}, free F → highs F ≤ 25 → ∃ T, 14 ≤ size T ∧ safe F T) ↔ Through25 := by
  constructor
  · intro e
    exact transport i @e
  · intro small F k h
    apply Classical.byContradiction
    intro miss
    exact small (fromGraph F) ((i.four F).mpr k) ((i.cap F).mpr ((i.noFourteen F).mpr miss))
      (by rw [i.count]; exact h)

end Erdos151.Order67.Endpoint25
