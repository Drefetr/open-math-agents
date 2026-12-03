import Lean.Elab.Tactic.Omega

/-! Centered width-seven terminal budgets at six eight-spoke marks. -/

namespace Erdos151.Order67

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
