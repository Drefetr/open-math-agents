import order67_lean.host38.Bridge
import order67_lean.host38.Tests

/-! Standalone diagnostics, outside the public import chain. -/
namespace Erdos151.Order67.Host38
open Reduction Certificates Certificates.H38

variable {G : Net} {y : V} {q : Int} {xs : List Nat}

example (r : MixedRoot G y) :
    ∃ c, Good (within (marked G) (outside G y)) c := r.colour

example (ram : Ramsey11) (r : MixedRoot G y) (c : Colour)
    (h : Good (inherited G y) c) (b : Bool) :
    218502 ≤ 1000 * edges (keep G y c h b) + 100 * vol (keep G y c h b) (users G y) := by
  rw [← Root.coefficient.1]
  exact colour_fee ram r h b

example (ram : Ramsey11) (r : MixedRoot G y) (pl : Placement G) :
    sigma (G.adj y) (anchorBill G) ≤ 605992 ∧ code G y = mixed22.witness := by
  have h := covers_bill ram r pl
  rw [column_eq r, Root.coefficient.2.2.2.1] at h
  exact ⟨h,column_eq r⟩

example (ram : Ramsey11) (r : MixedRoot G y) (pl : Placement G) (hq : 0 < q)
    (other : OtherRows G y q xs) (inc : Sparse.entry xs 557 = remaining557 G y * q) :
    Sparse.Matches 597 351 mixedPoint.rhs q (List.replicate q.toNat (code G y) ++ xs) :=
  insert_matches ram r pl hq other inc

/-- The public mixed placement still requires all the other incidences.
This consumes the certificate with a generic allowed-column theorem. -/
theorem conditional_exclusion {allowed : Step → Nat → Prop}
    (ram : Ramsey11) (r : MixedRoot G y) (pl : Placement G)
    (hall : bareIn G (active G) ≤ 14)
    (listed : allowed .mixed mixed22.witness)
    (columns : ∀ s k, allowed s k → s.card.good k = true)
    (rest : Rest (allowed .mixed) G y q xs) : False := by
  obtain ⟨hp,h⟩ := mixed_support ram r pl hall listed rest
  exact exclude_points columns hp h

end Erdos151.Order67.Host38

open Erdos151.Order67.Host38
#check handshake
#check squares
#check loss
#check MixedRoot.no_zero
#check MixedRoot.sizes
#check MixedRoot.active_anchor
#check MixedRoot.colour
#check keep_tf
#check keep_alpha
#check alpha_drop
#check Ramsey11
#check one_floor
#check neighbourhood
#check degree_sum
#check colour_fee
#check four_fees
#check width_loss
#check root557
#check from_counts
#check caps
#check bare_cap
#check column_eq
#check coordinates
#check covers_bill
#check edge_double_count
#check remaining_bound
#check insert_matches
#check realize
#check mixed_support
#check conditional_exclusion

#print axioms handshake
#print axioms squares
#print axioms loss
#print axioms MixedRoot.no_zero
#print axioms MixedRoot.sizes
#print axioms MixedRoot.active_anchor
#print axioms MixedRoot.colour
#print axioms keep_tf
#print axioms keep_safe
#print axioms keep_alpha
#print axioms alpha_drop
#print axioms deleted_edges
#print axioms one_floor
#print axioms table_pair
#print axioms neighbourhood
#print axioms both_lists
#print axioms degree_sum
#print axioms apply_comparison
#print axioms colour_fee
#print axioms four_fees
#print axioms pair_vol
#print axioms width_loss
#print axioms root557
#print axioms from_counts
#print axioms caps
#print axioms bare_total
#print axioms bare_cap
#print axioms placement_key
#print axioms projection
#print axioms column_eq
#print axioms check_rows
#print axioms coordinates
#print axioms objective
#print axioms scored
#print axioms covers_bill
#print axioms edge_double_count
#print axioms remaining_bound
#print axioms insertion_entry
#print axioms insert_matches
#print axioms realize
#print axioms mixed_support
#print axioms conditional_exclusion
#print axioms Tests.collision
#print axioms Tests.reverse_sign
#print axioms Tests.boundaries
