import Lean.Elab.Tactic.Omega

/-! Centered width-seven terminal budgets at six eight-spoke marks. -/

namespace Erdos151.Order67

/-- Zero isolates, six leaf marks: a width-five XI at a leaf has exactly
one selected peer mark and four selected grade-ten nonmarks. `grade` is the
chosen-high grade sum, `tens` counts chosen grade-ten highs, `deficit` is
the selected spoke deficit and `shortage` is the omitted-high shortage.
The graph bridge supplies the grade ceiling, one deficit per chosen
nonmark, one shortage per omitted peer leaf, and the marked cap eight. -/
theorem zero_isolate_leaf_eleven_profile
    {k tens grade deficit shortage : Nat}
    (hk : k ≤ 5) (hSlots : k + tens ≤ 5)
    (hGradeFloor : 49 ≤ grade) (hGradeCeiling : grade ≤ 45 + tens)
    (hDeficit : 5 ≤ deficit + k) (hShortage : 5 ≤ shortage + k)
    (hBudget : deficit + shortage ≤ 8) :
    k = 1 ∧ tens = 4 ∧ grade = 49 ∧ deficit = 4 ∧ shortage = 4 := by
  omega

/-- The high-grade equality at the preceding XI spends its raw ceiling at
the center. `low`, `center`, and `off` are respectively selected-low raw
grade, centered excess, and excess away from the center. -/
theorem zero_isolate_leaf_eleven_raw_exact {grade low center off : Nat}
    (hGrade : grade = 49) (hLow : low ≤ 30) (hCenter : 5 ≤ center)
    (hPacking : 74 + center + off ≤ grade + low) :
    low = 30 ∧ center = 5 ∧ off = 0 := by
  omega

/-- Four selected nonmarks, each with at most seven low spokes, spend
the four-unit XI deficit exactly only when each has seven spokes. -/
theorem zero_isolate_four_nonmarks_exact_spokes {c₁ c₂ c₃ c₄ : Nat}
    (h₁ : c₁ ≤ 7) (h₂ : c₂ ≤ 7) (h₃ : c₃ ≤ 7) (h₄ : c₄ ≤ 7)
    (hDeficit : (8 - c₁) + (8 - c₂) + (8 - c₃) + (8 - c₄) ≤ 4) :
    c₁ = 7 ∧ c₂ = 7 ∧ c₃ = 7 ∧ c₄ = 7 := by
  omega

/-- With six leaf marks and no isolates, a width-seven XII at a leaf
selects at least three of the five peer marks. The two inequalities project
the selected nonmark deficits and omitted-peer shortages. -/
theorem zero_isolate_leaf_twelve_peer_count {k deficit shortage : Nat}
    (hk : k ≤ 5) (hDeficit : 7 ≤ deficit + k)
    (hShortage : 5 ≤ shortage + k) (hBudget : deficit + shortage ≤ 6) :
    3 ≤ k ∧ k ≤ 5 := by
  omega

/-- With six leaf marks and no isolates, a width-seven XII at a `(10,7)`
center selects four or five marks. Every omitted mark costs a shortage unit
and every selected nonmark a deficit unit; the center is a nonmark. -/
theorem zero_isolate_ten_seven_twelve_peer_count {k tens grade deficit shortage : Nat}
    (hk : k ≤ 6) (hDeficit : 7 ≤ deficit + k)
    (hShortage : 6 ≤ shortage + k) (hBudget : deficit + shortage ≤ 6)
    (hSlots : k + tens ≤ 7) (hGrade : 65 ≤ grade) (hGradeCap : grade ≤ 63 + tens) :
    k = 4 ∨ k = 5 := by
  omega

/-- In the five-mark row, raw grade is exactly 65 and at most five total
selected deficit units remain. Equivalently, beyond the two compulsory
nonmark deficit units, at most three additional units may be spent. -/
theorem zero_isolate_ten_seven_five_mark_exact
    {grade low center off deficit shortage extra : Nat}
    (hGradeFloor : 65 ≤ grade) (hGradeCap : grade ≤ 65)
    (hLow : low ≤ 25) (hCenter : 6 ≤ center)
    (hPacking : 84 + center + off ≤ grade + low)
    (hShortage : 1 ≤ shortage) (hBudget : deficit + shortage ≤ 6)
    (hExtra : extra + 2 ≤ deficit) :
    grade = 65 ∧ low = 25 ∧ center = 6 ∧ off = 0 ∧
      deficit ≤ 5 ∧ extra ≤ 3 := by
  omega

/-- A five-mark width-seven row whose high grade reaches 65 must choose
two grade-ten nonmarks. -/
theorem zero_isolate_five_mark_tens {tens grade : Nat}
    (hSlots : tens ≤ 2) (hGrade : 65 ≤ grade) (hGradeCap : grade ≤ 63 + tens) :
    tens = 2 ∧ grade = 65 := by
  omega

/-- The three nonmarks in a four-leaf `(10,7)` XII row, once graph
projections classify them as `T=(10,7)`, `D=(10,6)`, `R=(9,7)`, or
`Q=(9,6)`, have exactly the five profiles listed. The grade floor is 29,
and at most one extra deficit beyond three compulsory units is available. -/
theorem zero_isolate_ten_seven_four_mark_profiles {t d r q : Nat}
    (hSize : t + d + r + q = 3)
    (hGrade : 29 ≤ 10 * (t + d) + 9 * (r + q))
    (hExtraDeficit : d + q ≤ 1) :
    (t = 2 ∧ d = 0 ∧ r = 1 ∧ q = 0) ∨
    (t = 2 ∧ d = 0 ∧ r = 0 ∧ q = 1) ∨
    (t = 1 ∧ d = 1 ∧ r = 1 ∧ q = 0) ∨
    (t = 3 ∧ d = 0 ∧ r = 0 ∧ q = 0) ∨
    (t = 2 ∧ d = 1 ∧ r = 0 ∧ q = 0) := by
  omega

/-- At the `2T+D` four-mark row, the fourteen high crossings comprise
three at the source, one at each omitted mark, at least two at each of four
other omitted nonmarks, and high excess. Thus the high excess is one. -/
theorem zero_isolate_two_t_d_crossing_excess {source marks other excess : Nat}
    (hSource : source = 3) (hMarks : marks = 2) (hOther : other = 8)
    (hCrossings : source + marks + other + excess = 14) : excess = 1 := by
  omega

/-- With at least three isolated marks, a full-width terminal from a
$(10,7)$ high has incompatible raw grade and marked packing bounds. -/
theorem ten_seven_spoke_terminal_impossible_at_six_marks
    {isolates leaves chosenIsolates chosenLeaves : Nat}
    (hMarks : isolates + leaves = 6) (hIsolates : 3 ≤ isolates)
    (hChosenIsolates : chosenIsolates ≤ isolates) (hChosenLeaves : chosenLeaves ≤ leaves)
    (hRaw : 2 * chosenIsolates + chosenLeaves ≤ 5)
    (hBudget : 7 - chosenIsolates - chosenLeaves +
      2 * (isolates - chosenIsolates) + (leaves - chosenLeaves) ≤ 6) :
    False := by
  omega

/-- A leaf terminal at six marks with at least three isolated marks
requires a chosen $(10,7)$ high. Absent that type, each grade-ten choice
costs an additional deficit unit beyond the one charged to every nonmark. -/
theorem leaf_terminal_requires_ten_seven_spoke_at_six_marks
    {isolates leaves chosenIsolates chosenLeaves tens : Nat}
    (hMarks : isolates + leaves = 6) (hIsolates : 3 ≤ isolates)
    (hChosenIsolates : chosenIsolates ≤ isolates) (hChosenLeaves : chosenLeaves + 1 ≤ leaves)
    (hRaw : chosenIsolates ≤ tens) (hTens : tens ≤ 7 - chosenIsolates - chosenLeaves)
    (hBudget : 7 - chosenIsolates - chosenLeaves + tens +
      2 * (isolates - chosenIsolates) + (leaves - 1 - chosenLeaves) ≤ 6) :
    False := by
  omega

/-- At two isolates a $(10,7)$ terminal selects one isolate and three leaves. -/
theorem ten_seven_spoke_terminal_rank_at_two_isolates {isolates leaves : Nat}
    (hIsolates : isolates ≤ 2) (hLeaves : leaves ≤ 4)
    (hRaw : 2 * isolates + leaves ≤ 5)
    (hBudget : 7 - isolates - leaves +
      2 * (2 - isolates) + (4 - leaves) ≤ 6) :
    isolates = 1 ∧ leaves = 3 := by
  omega

/-- A full width-seven XII row at a leaf `V = (9,8)` among six
eight-spoke highs, with exactly two isolated marks. `i` counts the chosen
isolates, `k` the chosen peer leaves, and `s` the chosen grade-ten nonmarks.
The other three leaves exclude the center. The raw grade floor gives `i ≤ s`;
without `(10,7)` highs, every grade-ten nonmark spends one deficit unit in
addition to the unit spent by every nonmark. The bound `hBudget` combines
these deficits with the omitted-mark shortages, namely `14 - 3*i - 2*k + s ≤ 6`,
written without truncated subtraction. -/
theorem leaf_twelve_row_rank_at_two_isolates
    {i k s : Nat}
    (hi : i ≤ 2) (hk : k ≤ 3)
    (hWidth : i + k ≤ 7) (hTens : s ≤ 7 - i - k)
    (hRaw : i ≤ s) (hBudget : 14 + s ≤ 6 + 3 * i + 2 * k) :
    (i = 1 ∧ k = 3 ∧ s = 1) ∨
    (i = 2 ∧ k = 2 ∧ s = 2) ∨
    (i = 2 ∧ k = 3 ∧ s = 2) := by
  omega

/-- For each feasible row, the selected high grades total exactly 63 and
no excess remains away from the center. `grade` is the selected-high grade
sum, `low` is the selected-low raw contribution, `center` is the center's
excess and `off` the remaining excess. The graph-to-count bridge must supply
the grade ceiling `grade + i ≤ 63 + s`, low cap 25, center floor 4, and
the order-twelve packing floor 84. -/
theorem leaf_twelve_row_exact_grade_and_excess_at_two_isolates
    {i k s grade low center off : Nat}
    (hi : i ≤ 2) (hk : k ≤ 3)
    (hWidth : i + k ≤ 7) (hTens : s ≤ 7 - i - k)
    (hRaw : i ≤ s) (hBudget : 14 + s ≤ 6 + 3 * i + 2 * k)
    (hGradeFloor : 63 ≤ grade) (hGradeCeiling : grade + i ≤ 63 + s)
    (hLow : low ≤ 25) (hCenter : 4 ≤ center)
    (hPacking : 84 + center + off ≤ grade + low) :
    grade = 63 ∧ low = 25 ∧ center = 4 ∧ off = 0 := by
  have hRanks := leaf_twelve_row_rank_at_two_isolates hi hk hWidth hTens hRaw hBudget
  rcases hRanks with h | h | h <;> rcases h with ⟨rfl, rfl, rfl⟩ <;> omega

/-- In the `(1,3)` and `(2,2)` rows the selected deficit and omitted-mark
shortages exhaust the marked packing allowance. `deficit` sums the selected
spoke deficits; `shortage` includes all unmarked omitted highs. The lower
bounds shown are the nonmark and grade-ten costs and the omitted isolated
marks and peer leaves, respectively. -/
theorem leaf_twelve_tight_rows_at_two_isolates
    {i k s deficit shortage : Nat}
    (hi : i ≤ 2) (hk : k ≤ 3) (hWidth : i + k ≤ 7)
    (hTens : s ≤ 7 - i - k) (hRaw : i ≤ s)
    (hDeficit : 7 - i - k + s ≤ deficit)
    (hShortage : 2 * (2 - i) + (3 - k) ≤ shortage)
    (hBudget : deficit + shortage ≤ 6)
    (hTight : (i = 1 ∧ k = 3) ∨ (i = 2 ∧ k = 2)) :
    deficit = 7 - i - k + s ∧
      shortage = 2 * (2 - i) + (3 - k) ∧ deficit + shortage = 6 := by
  rcases hTight with h | h <;> rcases h with ⟨rfl, rfl⟩ <;> omega

/-- A centered width-seven XII at a `(10,6)` high is impossible when
the six eight-spoke marks are two isolates and four leaves and there is no
`(10,7)` nonmark. Here `i`, `k`, and `s` count selected isolates, leaves,
and grade-ten nonmarks. The raw bound uses at least four retained old low
neighbors. The marked inequality combines the nonmark deficit, one extra
deficit for each grade-ten nonmark, and omitted-mark shortages; the center
is a nonmark, so all six marks count toward the shortage. The graph bridge
must establish that the terminal has width seven and these raw and marked
packing bounds. -/
theorem ten_six_centered_twelve_width_seven_impossible
    {i k s : Nat}
    (_hi : i ≤ 2) (hk : k ≤ 4) (hWidth : i + k ≤ 7)
    (hTens : s ≤ 7 - i - k) (hRaw : 2 + i ≤ s)
    (hBudget : 15 + s ≤ 3 * i + 2 * k + 7) : False := by
  omega

/-- The same contradiction applies after an independent append to the
bare ten of a `(10,6)` high. The single subsequent move retains at least
five old low neighbors, giving the stronger raw floor `3 + i ≤ s` and the
stronger marked budget six. The graph bridge must establish the validity
of the appended independent set, the width-seven terminal, and these bounds. -/
theorem ten_six_append_twelve_width_seven_impossible
    {i k s : Nat}
    (hi : i ≤ 2) (hk : k ≤ 4) (hWidth : i + k ≤ 7)
    (hTens : s ≤ 7 - i - k) (hRaw : 3 + i ≤ s)
    (hBudget : 15 + s ≤ 3 * i + 2 * k + 6) : False := by
  apply ten_six_centered_twelve_width_seven_impossible hi hk hWidth hTens
  · omega
  · omega

/-- At one isolated eight-spoke mark and five leaf marks, a full
width-seven XII at a leaf chooses `i` isolates and `k` of its four peer
leaves. The omitted-mark shortages and selected nonmark deficits give the
stated marked budget. -/
theorem leaf_twelve_row_rank_at_one_isolate {i k : Nat}
    (hi : i ≤ 1) (hk : k ≤ 4)
    (hBudget : 13 ≤ 6 + 3 * i + 2 * k) :
    (i = 0 ∧ k = 4) ∨ (i = 1 ∧ k = 2) ∨
    (i = 1 ∧ k = 3) ∨ (i = 1 ∧ k = 4) := by
  omega

/-- If there is no `(10,7)` nonmark, each selected grade-ten nonmark adds
one deficit. The raw floor gives `i ≤ s`. In particular a row selecting
the isolated mark and two peer leaves is impossible without that type. -/
theorem leaf_twelve_no_t_row_rank_at_one_isolate {i k s : Nat}
    (hi : i ≤ 1) (hk : k ≤ 4) (hRaw : i ≤ s)
    (hBudget : 13 + s ≤ 6 + 3 * i + 2 * k) :
    (i = 0 ∧ k = 4) ∨ (i = 1 ∧ k = 3) ∨ (i = 1 ∧ k = 4) := by
  omega

/-- A `(10,6)` centered width-seven XII with one isolated and five leaf
marks, absent `(10,7)` nonmarks, selects all five leaves, no isolate and
exactly two grade-ten nonmarks. `s ≤ 7-i-k` is the nonmark capacity, the raw
floor is `2+i ≤ s`, and the marked packing budget is seven. -/
theorem ten_six_twelve_no_t_rank_at_one_isolate {i k s : Nat}
    (hi : i ≤ 1) (hk : k ≤ 5) (hWidth : i + k ≤ 7)
    (hTens : s ≤ 7 - i - k) (hRaw : 2 + i ≤ s)
    (hBudget : 14 + s ≤ 3 * i + 2 * k + 7) :
    i = 0 ∧ k = 5 ∧ s = 2 := by
  omega

/-- An independent append to the bare ten of a `(10,6)` center leaves
at least five old low neighbors in a one-move XII successor, giving the
stronger raw floor and marked budget six. A width-seven successor is then
impossible in the no-`(10,7)` one-isolate setting. -/
theorem ten_six_append_twelve_no_t_impossible_at_one_isolate {i k s : Nat}
    (_hi : i ≤ 1) (hk : k ≤ 5) (hWidth : i + k ≤ 7)
    (hTens : s ≤ 7 - i - k) (hRaw : 3 + i ≤ s)
    (hBudget : 14 + s ≤ 3 * i + 2 * k + 6) : False := by
  omega

/-- The width-seven XII at a `(10,7)` center has three possible mark
profiles at one isolate, subject to the raw and marked bounds shown. -/
theorem ten_seven_twelve_rank_at_one_isolate {i k : Nat}
    (hi : i ≤ 1) (hk : k ≤ 5) (hRaw : 2 * i + k ≤ 5)
    (hBudget : 14 ≤ 6 + 3 * i + 2 * k) :
    (i = 0 ∧ k = 4) ∨ (i = 0 ∧ k = 5) ∨ (i = 1 ∧ k = 3) := by
  omega

/-- With seven $(10,7)$ highs and one other nonmark, the degree and shortage
counts force one leaf attachment to the seven and three to the nonmark. -/
theorem leaf_attachments_at_seven_ten_seven_spoke
    {tenAttachments otherAttachments tenEdges leafPairs : Nat}
    (hTenDegree : tenAttachments + 2 * tenEdges = 21)
    (hLeafDegree : tenAttachments + otherAttachments + 2 * leafPairs = 4)
    (hOther : 2 ≤ otherAttachments) :
    tenAttachments = 1 ∧ otherAttachments = 3 ∧ leafPairs = 0 := by
  omega

/-- At one pair and seven T centers, the two endpoint classes have sizes three
and four. The larger side has at most three incidences with singleton leaves
and at most four incidences with the sole non-T nonmark. -/
theorem seven_t_endpoint_class_sizes {small large crossing : Nat}
    (hCount : small + large = 7) (hMin : 2 ≤ small) (hOrder : small ≤ large)
    (hSmall : crossing ≤ 3 * small) (hLarge : 3 * large ≤ crossing + 7) :
    small = 3 ∧ large = 4 := by
  omega

/-- If the sole non-T nonmark has no T neighbors, the balanced T cut places
all three singleton attachments on the larger endpoint class. -/
theorem seven_t_leaf_attachments_of_no_other_neighbors
    {smallLeaves largeLeaves crossing : Nat}
    (hSmall : crossing + smallLeaves = 9) (hLarge : crossing + largeLeaves = 12)
    (hLeaves : smallLeaves + largeLeaves ≤ 3) :
    smallLeaves = 0 ∧ largeLeaves = 3 := by
  omega

end Erdos151.Order67
