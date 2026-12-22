import order67_lean.selection32.Modes
import order67_lean.selection32.Columns
import order67_lean.selection32.ColourTen

/-! Public handoff on the *same* host as the cut, boundary and price row. -/
namespace Erdos151.Order67.Selection32
open Reduction Exterior41 Lower33

/-- The only closure used by the historical fixed-count systems.
The selection inequality itself does not require even this much. -/
def HighClosed (G : Host) : Prop :=
  ∀ x y, highs G x → highs G y → x ≠ y → ¬ G.adj x y → Common G x y

/-- All retained price cases, with the actual saving for their lower T endpoint.
No choice of crossing bits, inactive colours, order or root slack is an input. -/
theorem necessary {G : Host} (k : K4Free G) (cap : Cap G)
    (bad : ¬ Colourable (marked G)) (h32 : highCount G = 32)
    (floor27 : WitnessCore.OrderFloor G 27) (rank : RankBound G)
    (density : (supportSize G : Int) < 2 * exc (J G)) (upper : exc (J G) ≤ 20)
    (span : ∀ Q, Witness G Q → order Q = supportSize G)
    (five : 1 ≤ count (fives G)) (bound : deficit G - exc (J G) ≤ 7)
    (fees : Charges12) :
    ∃ row, Matches G row ∧ PriceInequality G row (rowSaving G row) := by
  obtain ⟨row,_,_,hit,_,use⟩ :=
    selection_row k cap bad h32 floor27 rank density upper span five bound
  exact ⟨row,hit,use fees (mode_extension fees)⟩

/-- Inputs to be established on a high-only closure. All of these concern
one host. In particular no density result on a deletion state is assumed. -/
structure Boundary (G : Host) : Prop where
  floor27 : WitnessCore.OrderFloor G 27
  rank : RankBound G
  density : (supportSize G : Int) < 2 * exc (J G)
  upper : exc (J G) ≤ 20
  span : ∀ Q, Witness G Q → order Q = supportSize G
  five : 1 ≤ count (fives G)
  bound : deficit G - exc (J G) ≤ 7

/-- Conditional interface to the remaining price and high-completion work.
The final price hypothesis includes feasibility of all the other columns. -/
theorem exclude_of_prices {G : Host} (k : K4Free G) (cap : Cap G)
    (bad : ¬ Colourable (marked G)) (h32 : highCount G = 32)
    (close : ∀ F : Host, K4Free F → Cap F → ¬ Colourable (marked F) →
      highCount F = 32 → ∃ H : Host, Sub F H ∧ marked H = marked F ∧
      highs H = highs F ∧ K4Free H ∧ Cap H ∧ HighClosed H)
    (cut : ∀ H : Host, K4Free H → Cap H → ¬ Colourable (marked H) →
      highCount H = 32 → HighClosed H → Boundary H)
    (fees : Charges12)
    (prices : ∀ (H : Host) (row : PriceCase), K4Free H → Cap H → ¬ Colourable (marked H) →
      highCount H = 32 → HighClosed H → Boundary H → Matches H row →
      PriceInequality H row (rowSaving H row) → False) : False := by
  obtain ⟨H,_,eq,heq,kh,ch,hc⟩ := close G k cap bad h32
  have countH : highCount H = 32 := (congrArg count heq).trans h32
  have bh : ¬ Colourable (marked H) := eq.symm ▸ bad
  have b := cut H kh ch bh countH hc
  obtain ⟨row,hit,ineq⟩ := necessary kh ch bh countH b.floor27 b.rank b.density b.upper
    b.span b.five b.bound fees
  exact prices H row kh ch bh countH hc b hit ineq

/-- Direct host-column form of the required objective and every hinc row.
The cut is on the actual graph. There is no per-column choice of an order. -/
theorem price_columns {G : Host} (k : K4Free G) (cap : Cap G)
    (bad : ¬ Colourable (marked G)) (h32 : highCount G = 32)
    (b : Boundary G) (fees : Charges12) :
    ∃ row, Matches G row ∧ Columns.target row ≤ Columns.sum G row ∧
      ∀ group : Set67,
        total (fun v => keep (group v ∧ outside G v) ((j G v - Z G (35-row.bot) v : Nat) : Int)) ≤
        total (fun v => keep (group v ∧ outside G v) (into (marked G) (highs G) v)) := by
  obtain ⟨row,hit,price⟩ := necessary k cap bad h32 b.floor27 b.rank b.density b.upper
    b.span b.five b.bound fees
  have := inactive_size k cap
  have := hit.2.2.2.1
  exact ⟨row,hit,Columns.objective price,hinc k cap (by omega)⟩

/-- Independent alternative from an order-ten four-colouring. -/
theorem top_selection {G : Host} (k : K4Free G) (cap : Cap G)
    (h32 : highCount G = 32) (low : 26 ≤ supportSize G) (hi : supportSize G ≤ 28) :
    let m := supportSize G - 25
    ∃ a r c, Level G m a ∧ Selection G (topSaving G m a) r c :=
  expensive_selection k cap h32 low hi (four_ten k)

/-- Apply the alternative price alone, using the same comparisons and the
mode and P bounds of a matching row. This does not change the stored level. -/
theorem top_price {G : Host} {row : PriceCase} (k : K4Free G) (cap : Cap G)
    (h32 : highCount G = 32) (lo : 26 ≤ supportSize G) (hi : supportSize G ≤ 28)
    (fees : Charges12) (span : ∀ Q, Witness G Q → order Q = supportSize G)
    (bound : deficit G - exc (J G) ≤ 7) (hit : Matches G row) :
    let m := supportSize G - 25
    ∃ a, Level G m a ∧ PriceInequality G row (topSaving G m a) := by
  obtain ⟨a,_,_,lv,sel⟩ := top_selection k cap h32 lo hi
  obtain ⟨mem,eq,fits⟩ := hit
  obtain ⟨_,_,_,_,_,_,_,_,par⟩ := row_spec mem
  have h : row.mode = .parity → exc (J G) = 18 := by
    intro p
    rw [eq,par p]
    rfl
  exact ⟨a,lv,sel.score k cap mem fits
    (comparison_bound fees k cap (deletions_of_span span) (paid k cap)
      sel.good sel.need (crossing_bounds k cap).2 bound h (mode_extension fees))⟩

end Erdos151.Order67.Selection32
