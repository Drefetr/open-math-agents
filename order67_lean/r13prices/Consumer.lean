import order67_lean.r13prices.Prices
import order67_lean.r13prices.Boundary

namespace Erdos151.Order67.R13
open Reduction Exterior41

example : PositiveRates rates := rates_positive
example : filteredRows.length = 196927 := filteredRows_length
example : Nonpositive (book filteredRows rates) := prices_checked

example {G : Host}
    (groups : ∀ Q, Witness G Q → order Q ≤ 26 → PrivateInput G Q)
    (failure : ∀ Q, Witness G Q → order Q ≤ 26 → AllCaps Q → Failure65 Q)
    (survives : Survival G filteredRows rates) :
    Inputs G (book filteredRows rates) :=
  joinInputs groups failure survives prices_checked

example {G : Host} (h4 : K4Free G) (c : Cap G) (room : Room G)
    (groups : ∀ Q, Witness G Q → order Q ≤ 26 → PrivateInput G Q)
    (failure : ∀ Q, Witness G Q → order Q ≤ 26 → AllCaps Q → Failure65 Q)
    (survives : Survival G filteredRows rates) {Q : Host} (w : Witness G Q) :
    27 ≤ order Q :=
  order27 h4 c room (inputs_of_survival groups failure survives) w

#print axioms priceRows_length
#print axioms priceKeys_nodup
#print axioms quote_spec
#print axioms rates_of_mem
#print axioms rates_of_absent
#print axioms rates_positive
#print axioms token_roundtrip
#print axioms unpack_token
#print axioms code_roundtrip
#print axioms unpack_code
#print axioms token_digits
#print axioms sum_words
#print axioms Deck.mem_expand
#print axioms Deck.get_token
#print axioms mem_filteredRows
#print axioms book_of_mem
#print axioms filteredRows_length
#print axioms row_spec
#print axioms prices_checked
#print axioms inputs_of_survival
#print axioms first8_mem
#print axioms mutation_rejected

end Erdos151.Order67.R13
