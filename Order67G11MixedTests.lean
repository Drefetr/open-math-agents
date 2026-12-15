import Order67G11MixedCheck

/-! Finite coverage of all degree classes. Only the bare-degree-five rows
distinguish the final three total degrees. The marked ledger is checked
on the entire rectangle, including values not realised by any link. -/
namespace Erdos151.Order67.G11

abbrev MarkLedger := Nat → Nat → Nat

def rowIndex (d b : Nat) : Nat := if b = 5 then d-10 else 0

def chosenQuotes (R : Quotes) : Quotes := fun d b t => R (rowIndex d b) b t

def everyQuote (R : Quotes) (f : Nat → Nat → Quote → Bool) : Bool :=
  (List.range 14).all fun b =>
    (List.range (b+1)).all fun t =>
      (List.range ((if b = 5 then 3 else 0)+1)).all fun i => f b t (R i b t)

theorem checked_entry {z i : Nat} {f : Nat → Bool}
    (ok : (List.range (z+1)).all f = true) (hi : i ≤ z) : f i = true :=
  List.all_eq_true.mp ok _ (List.mem_range.mpr (Nat.lt_succ_of_le hi))

theorem everyQuote_sound {R : Quotes} {f : Nat → Nat → Quote → Bool}
    (ok : everyQuote R f = true) {d b t : Nat}
    (hd : d ≤ 13) (hb : b ≤ d) (ht : t ≤ b) : f b t (chosenQuotes R d b t) = true := by
  have hi : rowIndex d b ≤ if b = 5 then 3 else 0 := by
    unfold rowIndex
    split <;> omega
  exact checked_entry (checked_entry (checked_entry ok (Nat.le_trans hb hd)) ht) hi

def mixedPairs (R : Quotes) : Bool :=
  everyQuote R fun b t p => everyQuote R fun c u q =>
    decide (mixedOwed p b c u + mixedOwed q c b t ≤ mixedPaid p c + mixedPaid q b)

def mixedMarks (R : Quotes) (P : MarkLedger) : Bool :=
  everyQuote R fun _ _ q => (List.range 27).all fun z =>
    (List.range 14).all fun u =>
      decide (q.raw*(z : Int) + q.clipped*Int.ofNat (z-2*u) ≤ q.marked + Int.ofNat (P z u))

def mixedSteps (P : MarkLedger) : Bool :=
  (List.range 14).all fun t => (List.range 26).all fun z =>
    decide (P z t ≤ P (z+1) t ∧ (z+1 < 26 → 2 * P (z+1) t ≤ P z t + P (z+2) t))

theorem mixed_pairs_le {R : Quotes} (ok : mixedPairs R = true)
    {d b t e c u : Nat} (hd : d ≤ 13) (hb : b ≤ d) (ht : t ≤ b)
    (he : e ≤ 13) (hc : c ≤ e) (hu : u ≤ c) :
    mixedOwed (chosenQuotes R d b t) b c u + mixedOwed (chosenQuotes R e c u) c b t ≤
      mixedPaid (chosenQuotes R d b t) c + mixedPaid (chosenQuotes R e c u) b :=
  of_decide_eq_true (everyQuote_sound (everyQuote_sound ok hd hb ht) he hc hu)

theorem mixed_marked_le {R : Quotes} {P : MarkLedger} (ok : mixedMarks R P = true)
    {d b t z u : Nat} (hd : d ≤ 13) (hb : b ≤ d) (ht : t ≤ b) (hz : z ≤ 26) (hu : u ≤ 13) :
    (chosenQuotes R d b t).raw*(z : Int) +
      (chosenQuotes R d b t).clipped*Int.ofNat (z-2*u) ≤
      (chosenQuotes R d b t).marked + Int.ofNat (P z u) :=
  of_decide_eq_true (checked_entry (checked_entry (everyQuote_sound ok hd hb ht) hz) hu)

theorem mixed_steps_le {P : MarkLedger} (ok : mixedSteps P = true)
    (t z : Nat) (ht : t ≤ 13) (hz : z < 26) :
    P z t ≤ P (z+1) t ∧ (z+1 < 26 → 2 * P (z+1) t ≤ P z t + P (z+2) t) :=
  of_decide_eq_true (checked_entry (checked_entry ok ht) (show z ≤ 25 by omega))

end Erdos151.Order67.G11
