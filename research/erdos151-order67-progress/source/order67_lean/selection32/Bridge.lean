import order67_lean.selection32.Selections
import order67_lean.selection32.Comparisons

/-! The chosen order and triple are shared by all six comparisons.
Only the price row domain uses the external cuts on excess. -/
namespace Erdos151.Order67.Selection32
open Reduction Exterior41 Lower33

variable {G : Host} {row : PriceCase} {S : Int} {r : V → Nat} {c : Triple}

theorem paid (k : K4Free G) (cap : Cap G) : Paid G c (z G r c) :=
  fun _ _ _ => count_mono (fun _ h => ⟨⟨past_out k cap h.1.1,h.1.2⟩,h.2⟩)

theorem Selection.score (sel : Selection G S r c)
    (k : K4Free G) (cap : Cap G) (mem : row ∈ rows)
    (fits : row.Fits (exc (J G)).toNat (supportSize G) (count (fives G)))
    (inp : ComparisonInputs G row c (z G r c)) : PriceInequality G row S := by
  apply selection_score k cap mem fits (s := s G r)
    (fun v hv => ⟨s_le k cap v,sel.price v hv⟩)
    (hh_count k cap sel.ord) sel.saving _ inp
  rw [size_count k cap sel.ord sel.good sel.initial]
  split <;> omega

noncomputable def rowSaving (G : Host) (row : PriceCase) :=
  uniformSaving G (35-row.bot)

def Matches (G : Host) (row : PriceCase) : Prop :=
  row ∈ rows ∧ exc (J G) = (row.e : Int) ∧
    row.Fits (exc (J G)).toNat (supportSize G) (count (fives G))

theorem select_row (k : K4Free G) (cap : Cap G) (h32 : highCount G = 32)
    (lo : 27 ≤ supportSize G) (hit : Matches G row) :
    ∃ r c, Selection G (rowSaving G row) r c := by
  have := inactive_size k cap
  have := hit.2.2.2.1
  exact uniform_selection k cap (by omega) (by omega)

theorem selected_price (k : K4Free G) (cap : Cap G) (fees : Charges12)
    (span : ∀ Q, Witness G Q → order Q = supportSize G)
    (bound : deficit G - exc (J G) ≤ 7) (hit : Matches G row)
    (sel : Selection G (rowSaving G row) r c) (ext : CrossingExtension G row c) :
    PriceInequality G row (rowSaving G row) := by
  obtain ⟨mem,eq,fits⟩ := hit
  obtain ⟨_,_,_,_,_,_,_,_,par⟩ := row_spec mem
  have h : row.mode = .parity → exc (J G) = 18 := by
    intro p
    rw [eq,par p]
    rfl
  exact sel.score k cap mem fits
    (comparison_bound fees k cap (deletions_of_span span) (paid k cap)
      sel.good sel.need (crossing_bounds k cap).2 bound h ext)

theorem selection_row (k : K4Free G) (cap : Cap G) (bad : ¬ Colourable (marked G))
    (h32 : highCount G = 32) (floor27 : WitnessCore.OrderFloor G 27)
    (rank : RankBound G) (density : (supportSize G : Int) < 2 * exc (J G))
    (upper : exc (J G) ≤ 20) (span : ∀ Q, Witness G Q → order Q = supportSize G)
    (five : 1 ≤ count (fives G)) (bound : deficit G - exc (J G) ≤ 7) :
    ∃ row r c, Matches G row ∧ Selection G (rowSaving G row) r c ∧
      (Charges12 → CrossingExtension G row c → PriceInequality G row (rowSaving G row)) := by
  obtain ⟨row,h⟩ := assignCase k cap bad h32 floor27 rank density upper span five bound
  obtain ⟨Q,w⟩ := noncolourable_iff_witness.mp bad
  have lo : 27 ≤ supportSize G := (span Q w) ▸ (show 27 ≤ order Q from floor27 Q w)
  obtain ⟨r,c,sel⟩ := select_row k cap h32 lo (row := row) h
  exact ⟨row,r,c,h,sel,fun fees => selected_price k cap fees span bound h sel⟩

end Erdos151.Order67.Selection32
