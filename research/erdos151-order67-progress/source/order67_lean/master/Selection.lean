import order67_lean.selection32.Modes
import order67_lean.lowerprices.Selection

namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
open LowerPrices.Selection
open scoped Classical
variable {G : Host}

/-- Match an actual price card, including its endpoints, rather than just its number. -/
def mode : Mode → Selection32.Mode
  | .plain => .plain
  | .parity => .parity
  | .slack => .slack

def row (c : Case) : Selection32.PriceCase :=
  ⟨c.id,c.e.toNat,c.bot,c.top,c.n,c.u,mode c.mode,-1⟩

theorem rows : cards.map row = Selection32.rows := by decide +kernel

theorem fee_eq {d b : Nat} (hd : d ≤ 13) (hb : b ≤ d) :
    Selection32.fee d b = fee d b := by
  have table : (List.range 14).all (fun x => (List.range (x+1)).all
      (fun y => decide (Selection32.fee x y = fee x y))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp table d
    (List.mem_range.mpr (by omega))) b (List.mem_range.mpr (by omega)))

theorem saved_eq {u : Nat} (h : u ≤ 7) (z i : Nat) :
    Selection32.saved u z i = saved u z i := by
  have bound : min z u ≤ 7 := Nat.le_trans (Nat.min_le_right _ _) h
  unfold Selection32.saved saved
  generalize min z u = t at *
  have c : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
  rcases c with e|e|e|e|e|e|e|e <;> subst t <;> rfl

theorem savings (k : K4Free G) (cap : Cap G) (c : Case) :
    Selection32.rowSaving G (row c) = saving G c := by
  unfold Selection32.rowSaving Selection32.uniformSaving Selection32.highSum saving
  apply total_congr
  intro v
  by_cases hv : high G v
  · have b : Selection32.j G v ≤ degree (marked G) v := count_mono (fun _ a => a.2)
    change keep (high G v) _ = _
    rw [keep,keep,if_pos hv,if_pos hv]
    exact saved_eq (Nat.le_trans b (Selection32.seven_cap k cap hv)) _ _
  · change keep (high G v) _ = _
    simp [keep,hv]

theorem recovery_eq (k : K4Free G) (cap : Cap G) (n : Nat) :
    Selection32.recovery G n = recovery G n := by
  apply total_congr
  intro v
  have d := degree_le k cap v
  have t := degree_split G v
  unfold Selection32.rootGain
  rw [fee_eq d (by omega)]
  rfl

theorem margin_eq (k : K4Free G) (cap : Cap G) (c : Case) :
    Selection32.margin G (row c) (Selection32.rowSaving G (row c)) = margin G c := by
  rw [savings k cap]
  have h : Selection32.deficit G = debt G := (debt_eq G).symm
  unfold Selection32.margin Selection32.parityUnit margin
  rw [h]
  have e : ((row c).mode = .parity) = (c.mode = .parity) := by
    simp only [row]; cases c.mode <;> simp [mode]
  simp only [e]
  rfl

theorem score (k : K4Free G) (cap : Cap G) (c : Case)
    (p : Selection32.PriceInequality G (row c) (Selection32.rowSaving G (row c))) :
    PriceInequality G c := by
  have e : ((row c).mode = .slack) = (c.mode = .slack) := by
    simp only [row]; cases c.mode <;> simp [mode]
  unfold Selection32.PriceInequality at p
  simp only [e,margin_eq k cap,Selection32.slackGain,recovery_eq k cap] at p
  exact p

theorem select (k : K4Free G) (cap : Cap G) (fees : Selection32.Charges12)
    (w : Window G) (c : Case) (hc : c ∈ cards)
    (fit : c.Fits (E G) (supportSize G) (activeFive G)) : SelectionRow G c := by
  have lo := w.lo
  have m : row c ∈ Selection32.rows := rows ▸ List.mem_map.mpr ⟨c,hc,rfl⟩
  have h := fit.1
  have hit : Selection32.Matches G (row c) := by
    refine ⟨m,?_,?_,fit.2⟩
    · change E G = (c.e.toNat : Int)
      omega
    · change (E G).toNat = c.e.toNat
      rw [h]
  have b : Selection32.deficit G - exc (J G) ≤ 7 := by
    rw [show Selection32.deficit G = debt G from (debt_eq G).symm]
    exact w.upper
  exact fromScore (score k cap c
    (Selection32.matched_price k cap w.count32 w.bottom fees w.span b hit))
end Erdos151.Order67.Master
