import BareLoad
import CompareGraph

/-! A signed, tagged price for either payment bound. The terminal line
test and the child edge floor are explicit parameters. -/
namespace Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralAllowance
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {n C j : ℕ} {G : SimpleGraph (Fin n)} {P : Finset (Fin n)} {p credit : ℤ}

def barePrice (G : SimpleGraph (Fin n)) (j : ℕ) (z : ℤ) : ℤ :=
  (j:ℤ)*z - ∑ x ∈ activeSet G, max 0 (z - into (bare G) (activeSet G) x)

/-- The ordinary coefficient can be negative because the credit term is
retained on both sides. The tagged coefficient and their sum must be nonnegative. -/
theorem signed_terminal (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (w : Walk G j P p credit) (good : GraphColourable (restrict (markedGraph G) P))
    {child : ℕ → ℕ} (valid : ∀ m, ComparisonEdgeFloor (N := n) (C-1) m (child m))
    {r t u v : ℤ} (z : ℤ) (hr : 0 ≤ r+t) (ht : 0 ≤ t)
    (lines : ∀ d : ℕ, d ≤ C →
      max (u-r*d) (v-(r+2*t)*d) ≤
        2*((d:ℤ)*d + child (n-j-d-1)) - ((n-j:ℕ):ℤ)*d) :
    2*(((n:ℤ)-supportSize G)*u + ((supportSize G:ℤ)-j)*v) + (r+t)*p +
      t*(16*j + 2*barePrice G j z) ≤
      r*graphWidth G + 2*t*loadOn G univ (activeSet G) := by
  obtain ⟨c,ok⟩ := good
  obtain ⟨len,_,nonneg,_⟩ := accounting w
  let S := P ∩ activeSet G
  have inc : S ⊆ P := inter_subset_left
  have sz : P.card = n-j := by omega
  have price (b : Bool) := Erdos151.Cap18.priced_side inc sz (side_triangleFree (untrimmed ok) b)
    (fun {_ _} e => e.2) (side_cap_of (untrimmed ok) b cap) valid lines
  have both := add_le_add (price false) (price true)
  have count := (walk_bare_mass h4 w).1
  have card : (S.card : ℤ) = (supportSize G : ℤ)-j := by dsimp [S]; omega
  have load := walk_bare_price h4 w z
  rw [card, Nat.cast_sub (by omega : j ≤ n)] at both
  rw [← sides_active_load inc (untrimmed ok)] at load
  have savings := mul_le_mul_of_nonneg_left load ht
  have extra := mul_nonneg hr nonneg
  rw [raw_terminal_width w ok]
  unfold barePrice
  linarith only [both, savings, extra]

#print axioms signed_terminal
end
end Erdos151.Adaptive
