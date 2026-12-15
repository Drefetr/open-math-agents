import Order67G11MixedTests

/-! Bare and marked incidence comparisons with separate prices for the
vertices of one critical graph. The active endpoint may pay extra when
its marked neighbour is outside that graph. -/
namespace Erdos151.Order67.G11

abbrev Supplements := Nat → Nat → Nat → Nat

def chosenExtra (I : Supplements) (d b t : Nat) : Nat := I (rowIndex d b) b t

def crossPairs (R S : Quotes) : Bool :=
  everyQuote R fun b t p => everyQuote S fun c u q =>
    decide (mixedOwed p b c u + mixedOwed q c b t ≤ mixedPaid p c + mixedPaid q b)

def flagPairs (R : Bool → Quotes) : Bool :=
  [false,true].all fun f => [false,true].all fun g => crossPairs (R f) (R g)

def adjusted (R : Bool → Quotes) (I : Supplements) (f g : Bool) : Quotes :=
  fun i b t =>
    let q := R f i b t
    { q with marked := q.marked + Int.ofNat (if f && !g then I i b t else 0) }

def flagMarks (R : Bool → Quotes) (I : Supplements) (P : Bool → MarkLedger) : Bool :=
  [false,true].all fun f => [false,true].all fun g =>
    mixedMarks (adjusted R I f g) (P g)

theorem check_bools {a : Bool → Bool → Bool}
    (ok : [false,true].all (fun f => [false,true].all (fun g => a f g)) = true)
    (f g : Bool) : a f g = true :=
  List.all_eq_true.mp (List.all_eq_true.mp ok f (by cases f <;> simp)) g (by cases g <;> simp)

theorem flag_pairs_le {R : Bool → Quotes} (ok : flagPairs R = true) (f g : Bool)
    {d b t e c u : Nat} (hd : d ≤ 13) (hb : b ≤ d) (ht : t ≤ b)
    (he : e ≤ 13) (hc : c ≤ e) (hu : u ≤ c) :
    mixedOwed (chosenQuotes (R f) d b t) b c u + mixedOwed (chosenQuotes (R g) e c u) c b t ≤
      mixedPaid (chosenQuotes (R f) d b t) c + mixedPaid (chosenQuotes (R g) e c u) b := by
  have check : crossPairs (R f) (R g) = true :=
    check_bools (a := fun i j => crossPairs (R i) (R j)) ok f g
  exact of_decide_eq_true (everyQuote_sound (everyQuote_sound check hd hb ht) he hc hu)

theorem flag_marks_le {R : Bool → Quotes} {I : Supplements} {P : Bool → MarkLedger}
    (ok : flagMarks R I P = true) {f g : Bool} {d b t z u : Nat}
    (hd : d ≤ 13) (hb : b ≤ d) (ht : t ≤ b) (hz : z ≤ 26) (hu : u ≤ 13) :
    (chosenQuotes (R f) d b t).raw*(z : Int) +
      (chosenQuotes (R f) d b t).clipped*Int.ofNat (z-2*u) ≤
      (chosenQuotes (R f) d b t).marked +
      Int.ofNat (if f && !g then chosenExtra I d b t else 0) + Int.ofNat (P g z u) := by
  have check : mixedMarks (adjusted R I f g) (P g) = true :=
    check_bools (a := fun i j => mixedMarks (adjusted R I i j) (P j)) ok f g
  exact mixed_marked_le check hd hb ht hz hu

end Erdos151.Order67.G11
