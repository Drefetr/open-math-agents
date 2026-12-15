import Order67G11TripleBounds
import Order67G11RepairSix

/-! At degree thirteen, failure to gain even one unit of raw supply
forces the six reverse units from the private repair analysis. -/
namespace Erdos151.Order67.G11.Triple
open Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical

theorem covers_low (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13) (h4 : G.CliqueFree 4)
    (cap : ∀ T, Safe G T → T.card ≤ 13) (hc : Erdos151.Order67.highCount G = 26)
    (v : Fin 67) : CoversLow G X v := by
  let ell := strongContactFloorAt 67 13 (G.degree v) (bareDegree G v)
  obtain ⟨raw,clip,split⟩ := Repair.remaining G X h4 cap hc v
  constructor
  · unfold incoming
    split
    · exact raw
    exact (Nat.add_le_add_left (Nat.zero_le _) _).trans raw
  · unfold incoming
    split
    · exact clip
    exact (Nat.add_le_add_left (Nat.zero_le _) _).trans clip
  intro d lo
  change ell + 2 ≤ _ ∨ _
  by_cases e : ell+1 ≤ rawSupply G X v
  · rcases split e with h|h
    · exact .inl h
    exact .inr (.inl ⟨e,h⟩)
  right
  right
  rw [outgoing,if_pos lo]
  have eq : ell ≤ 186 := by
    unfold ell
    rw [d]
    exact (show ∀ b : Fin 6, strongContactFloorAt 67 13 13 b.val ≤ 186 by decide)
      ⟨bareDegree G v,lo⟩
  exact Repair.reverse_six G X h4 cap v d (by omega)

#print axioms covers_low
end Erdos151.Order67.G11.Triple
