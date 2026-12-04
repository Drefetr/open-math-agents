import Order67TenAnchorLinkCapsRamsey
import Order67TenAnchorResidueBudget

/-! Feed the actual ten-anchor link bounds into the profile arithmetic. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

private theorem conditioned_cap_list (p : Fin 5) (q : Nat) (hq : q ≤ 2) (hpq : p.val + q ≤ 4) :
    q < (tenAnchorConditionedLinks p).length ∧
      tenAnchorConditionedLinkCap p.val q = (tenAnchorConditionedLinks p)[q]?.getD 0 := by
  have hCases : q = 0 ∨ q = 1 ∨ q = 2 := by omega
  fin_cases p <;> rcases hCases with rfl | rfl | rfl <;>
    simp [tenAnchorConditionedLinks, tenAnchorConditionedLinkCap] at *

open Classical in
/-- The complete conditioned-link input to `ten_anchor_actual_profiles_of_bounds`
follows from the physical graph and local ten-anchor hypotheses. -/
theorem ten_anchor_actual_conditioned_links {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 10) :
    ∀ a ∈ I,
      let caps := tenAnchorConditionedLinks (tenAnchorPrivateSize G I a)
      let q := (ordinaryUnique (G := G) I (residue (G := G) I) a).card
      q < caps.length ∧ ((residue (G := G) I).filter (G.Adj a)).card ≤ caps[q]?.getD 0 := by
  classical
  intro a ha
  let P := privateGroup (G := G) I a
  let U := ordinaryUnique (G := G) I (residue (G := G) I) a
  let p := tenAnchorPrivateSize G I a
  let q := U.card
  have hp : p.val = P.card := ten_anchor_private_size_eq hNo14 hI hSize ha
  have hq : q ≤ 2 := ten_anchor_unique_le_two hG hLocal ha
  have hpq : p.val + q ≤ 4 := by
    have hb := ten_anchor_link_independent_budget (J := ∅) hG hNo14 hI hSize ha
      (empty_subset _) (by simp)
    change (∅ : Finset (Fin 67)).card + P.card + U.card ≤ 4 at hb
    simp only [card_empty, zero_add] at hb
    omega
  obtain ⟨hLength, hTable⟩ := conditioned_cap_list p q hq hpq
  have hCap := ten_anchor_conditioned_link_cap_unconditional hG hNo14 hI hLocal hSize ha
  change ((residue (G := G) I).filter (G.Adj a)).card ≤ tenAnchorConditionedLinkCap P.card q at hCap
  rw [← hp, hTable] at hCap
  exact ⟨hLength, hCap⟩

end Erdos151.Order67
