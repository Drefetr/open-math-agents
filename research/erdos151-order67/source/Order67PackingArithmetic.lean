import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Arithmetic for anchor sets at order 67

The graph argument supplies the private-group counts, residue size, edge floor and degree
budget. This file verifies the resulting integer inequalities. The edge floors, including the
analytic bounds of 23 and 30 at residue sizes 12 and 13, enter as hypotheses.
-/

namespace Erdos151.Order67

/-- Lower bounds on the residue's edge count at sizes zero through seventeen. -/
def tenAnchorResidualEdgeFloor : ℕ → ℕ
  | 0 | 1 | 2 | 3 => 0
  | 4 => 1
  | 5 => 2
  | 6 => 3
  | 7 => 5
  | 8 => 7
  | 9 => 9
  | 10 => 13
  | 11 => 16
  | 12 => 23
  | 13 => 30
  | 14 => 35
  | 15 => 45
  | 16 => 56
  | 17 => 68
  | _ => 0

/-- The sum of private-group sizes, where `cᵢ` counts groups of size `i`. -/
def tenAnchorPrivateCount (c1 c2 c3 c4 : ℕ) : ℕ := c1 + 2 * c2 + 3 * c3 + 4 * c4

/-- Counts of the size-zero through size-four groups account for all ten anchors. The
terms of `hbudget` count internal edges twice, the private-group costs, and the excess
ordinary contacts after allowing two unique contacts for every unsaturated group. -/
theorem ten_anchor_effective_sum_ge_59 {z e c0 c1 c2 c3 c4 : ℕ}
    (hz : z ≤ 17)
    (hgroups : c0 + c1 + c2 + c3 + c4 = 10)
    (hprivate : tenAnchorPrivateCount c1 c2 c3 c4 ≤ 57 - z)
    (hedges : tenAnchorResidualEdgeFloor z ≤ e)
    (hbudget : 2 * e + (z - 8) * c2 + (z - 3) * c3 + max z (2 * z - 8) * c4 +
      (z - 2 * (10 - c4)) ≤ 12 * z) :
    59 ≤ 2 * (57 - z) - tenAnchorPrivateCount c1 c2 c3 c4 := by
  by_contra! hsmall
  interval_cases z <;>
    norm_num [tenAnchorPrivateCount, tenAnchorResidualEdgeFloor, Nat.max_def] at * <;> omega

/-- The extra cross edge at a size-three group pays for its sole ordinary unique contact. -/
theorem ten_anchor_effective_sum_ge_60 {z e c0 c1 c2 c3 c4 : ℕ}
    (hz : z ≤ 17)
    (hgroups : c0 + c1 + c2 + c3 + c4 = 10)
    (hprivate : tenAnchorPrivateCount c1 c2 c3 c4 ≤ 57 - z)
    (hedges : tenAnchorResidualEdgeFloor z ≤ e)
    (hbudget : 2 * e + (z - 8) * c2 + (z - 3) * c3 + max z (2 * z - 8) * c4 +
      (z - 2 * (c0 + c1 + c2)) ≤ 12 * z) :
    60 ≤ 2 * (57 - z) - tenAnchorPrivateCount c1 c2 c3 c4 := by
  by_contra! hsmall
  interval_cases z <;>
    norm_num [tenAnchorPrivateCount, tenAnchorResidualEdgeFloor, Nat.max_def] at * <;> omega

/-- The complement Turán and minimum-degree floors for the eleven-anchor residue. -/
def elevenAnchorResidualEdgeFloor : ℕ → ℕ
  | 0 | 1 | 2 => 0
  | 3 => 1
  | 4 => 2
  | 5 => 4
  | 6 => 6
  | 7 => 11
  | 8 => 16
  | _ => 0

/-- Paying for the ordinary unique contacts at size-two groups excludes
effective budget 70 for eleven anchors. -/
theorem eleven_anchor_effective_sum_ge_71 {z e c0 c1 c2 c3 : ℕ}
    (hz : z ≤ 8)
    (hgroups : c0 + c1 + c2 + c3 = 11)
    (hprivate : tenAnchorPrivateCount c1 c2 c3 0 ≤ 56 - z)
    (hedges : elevenAnchorResidualEdgeFloor z ≤ e)
    (hbudget : 2 * e + (z - 3) * c2 + max z (2 * z - 6) * c3 +
      (z - 2 * (c0 + c1)) ≤ 12 * z) :
    71 ≤ 2 * (56 - z) - tenAnchorPrivateCount c1 c2 c3 0 := by
  by_contra! hsmall
  interval_cases z <;>
    norm_num [tenAnchorPrivateCount, elevenAnchorResidualEdgeFloor, Nat.max_def] at * <;> omega

/-- A budget of at most 83 for twelve anchors leaves just the triangle residue
and the three near-saturated groups used in the graph argument. -/
theorem twelve_anchor_budget_le_83_cases {z c0 c1 c2 : ℕ}
    (hz : z ≤ 3)
    (hgroups : c0 + c1 + c2 = 12)
    (hbudget : z * (z - 1) + z * c2 +
      (z - (2 * c0 + if z < 3 then c1 else 0)) ≤ 12 * z)
    (heffective : 2 * (55 - z) - (c1 + 2 * c2) ≤ 83) :
    z = 3 ∧ c0 = 0 ∧ c1 = 3 ∧ c2 = 9 := by
  interval_cases z <;> norm_num at * <;> omega

/-- Additional elementary density bounds for the ten-anchor residual. -/
def tenAnchorRefinedFloor (z : ℕ) : ℕ :=
  if z = 11 then 19 else if z = 12 then 24 else if z = 14 then 38
  else tenAnchorResidualEdgeFloor z

/-- The ten-anchor budget combined with the ordinary link incidence caps. -/
theorem ten_anchor_effective_sum_ge_62 {z e c0 c1 c2 c3 c4 : ℕ}
    (hz : z ≤ 17)
    (hgroups : c0 + c1 + c2 + c3 + c4 = 10)
    (hprivate : tenAnchorPrivateCount c1 c2 c3 c4 ≤ 57 - z)
    (hedges : tenAnchorRefinedFloor z ≤ e)
    (hbudget : 2 * e + (z - 8) * c2 + (z - 3) * c3 + max z (2 * z - 8) * c4 +
      (z - (2 * c0 + (2 - (z - 12)) * c1)) ≤ 12 * z)
    (hcontacts : 2 * z ≤ 15 * c0 + 10 * c1 + 7 * c2 + 3 * c3) :
    62 ≤ 2 * (57 - z) - tenAnchorPrivateCount c1 c2 c3 c4 := by
  by_contra! hsmall
  have hlinear : 2 * (57 - z) ≤ 61 + tenAnchorPrivateCount c1 c2 c3 c4 := by omega
  clear hsmall
  interval_cases z <;>
    norm_num [tenAnchorRefinedFloor, tenAnchorResidualEdgeFloor, tenAnchorPrivateCount,
      Nat.max_def] at * <;> try omega
  have hfour : c4 ≤ 10 := by omega
  interval_cases c4 <;> omega

/-- Minimum cross cost per saturated group, including the matching obstruction. -/
def elevenSaturatedCost (z e : ℕ) : ℕ :=
  if z = 6 ∧ e = 6 then 7 else max z (2 * z - 6)

/-- The refined eleven-anchor budget at effective sum at most 71 leaves one row. -/
theorem eleven_anchor_budget_le_71_cases {z e c0 c1 c2 c3 : ℕ}
    (hz : z ≤ 8)
    (hgroups : c0 + c1 + c2 + c3 = 11)
    (hprivate : tenAnchorPrivateCount c1 c2 c3 0 ≤ 56 - z)
    (hedges : elevenAnchorResidualEdgeFloor z ≤ e)
    (hbudget : 2 * e + (z - 3) * c2 + elevenSaturatedCost z e * c3 ≤ 12 * z)
    (hcombined : 2 * e + (z - 3) * c2 + elevenSaturatedCost z e * c3 + z ≤
      12 * z + 2 * c0 + (2 - (z - 5)) * c1)
    (heffective : 2 * (56 - z) - tenAnchorPrivateCount c1 c2 c3 0 ≤ 71) :
    z = 6 ∧ e = 7 ∧ c0 = 0 ∧ c1 = 2 ∧ c2 = 0 ∧ c3 = 9 := by
  have hlinear : 2 * (56 - z) ≤ 71 + tenAnchorPrivateCount c1 c2 c3 0 := by omega
  clear heffective
  interval_cases z <;> by_cases h : e = 6 <;>
    norm_num [h, elevenSaturatedCost, Nat.max_def] at hbudget <;>
    norm_num [h, elevenSaturatedCost, Nat.max_def] at hcombined <;>
    norm_num [elevenAnchorResidualEdgeFloor] at hedges <;>
    norm_num [tenAnchorPrivateCount] at hprivate hlinear <;>
    omega

/-- In the nine-neighborhood of a four-spoke bare-degree-nine hub, the hub supplies
seven units of excess. Each pure high spoke costs five units of ordinary deficit and
private capacity, and each bare-degree-eight spoke costs at least three. -/
theorem four_spoke_bare_degree_nine_excluded {pureSpokes eightSpokes otherSpokes : ℕ}
    (hspokes : pureSpokes + eightSpokes + otherSpokes = 4)
    (hbare : 51 + 7 ≤ 25 + 9 * pureSpokes + 8 * eightSpokes + 7 * otherSpokes)
    (hordinary : 5 * pureSpokes + 3 * eightSpokes + 7 ≤ 19) : False := by
  omega

/-- With ordinary low degree caps of five, eight and eleven for highs of bare degrees
eight, seven and six, the bare and ordinary incidence bounds are incompatible on
a nine-set retaining at least seven bare neighbors of a hub. -/
theorem seven_retained_bare_degree_eight_excluded
    {retained retainedLow highAnchors bareDeficit highLowDegree totalDegree
      highHubContacts hubExcess otherHighExcess : ℕ}
    (hretained : 7 ≤ retained)
    (hcounts : retained ≤ highAnchors + retainedLow)
    (hhigh : highAnchors ≤ 9)
    (hbare : 51 + bareDeficit + (retained - 2) ≤ 45 + 3 * highAnchors)
    (hlowDegree : highLowDegree ≤ 5 * highAnchors + 3 * bareDeficit)
    (hdegreeLower : 98 + hubExcess + otherHighExcess ≤ totalDegree)
    (hdegreeUpper : totalDegree ≤ 13 * (9 - highAnchors) + highLowDegree +
      highHubContacts + 2 * (9 - highAnchors) + otherHighExcess)
    (hhub : highHubContacts + retainedLow ≤ hubExcess + 2) : False := by
  omega

/-- Degree eleven at independence eleven imposes this bound on the number of such hubs
through the excess at the other hubs in a bare neighborhood. -/
theorem eleven_anchor_degree_eleven_hub_count_bound {hubs lowSpokes : ℕ}
    (hspokes : lowSpokes ≤ 4)
    (hspace : hubs ≤ lowSpokes + 2)
    (hexcess : (hubs - 1) * (hubs + 3 - lowSpokes) + 5 * lowSpokes ≤ 23) :
    hubs ≤ 3 ∧ (lowSpokes = 4 → hubs ≤ 2) := by
  have hthree : hubs ≤ 3 := by
    by_contra! hlarge
    have hproduct : 3 * (7 - lowSpokes) ≤ (hubs - 1) * (hubs + 3 - lowSpokes) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  refine ⟨hthree, ?_⟩
  intro hfour
  by_contra! hlarge
  have hproduct : 2 * 2 ≤ (hubs - 1) * (hubs + 3 - lowSpokes) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

/-- With bare degrees at most eight and at most six low spokes per high,
the effective and raw floors force seven high anchors and zero low-spoke deficit. -/
theorem eleven_anchor_low_degree_shape {highAnchors deficit bareSum excess : ℕ}
    (hfloor : 74 + excess ≤ bareSum)
    (hbare : bareSum ≤ 55 + 3 * highAnchors)
    (hcap : 74 + highAnchors + deficit ≤ 81) :
    highAnchors = 7 ∧ deficit = 0 ∧ excess ≤ 2 := by
  omega

/-- Clique capacity for an ordinary private group with at most two low vertices.
With one low vertex the high holders are independent, and with no low vertices
they lie in a triangle-free link. The absence of an independent triple gives
the respective high-holder bounds of two and five. -/
theorem ordinary_private_group_weight_bound {lows highs : ℕ}
    (hcapacity : lows = 2 ∧ highs = 0 ∨ lows = 1 ∧ highs ≤ 2 ∨ lows = 0 ∧ highs ≤ 5) :
    5 * (lows + highs) ≤ 10 + 3 * highs := by
  rcases hcapacity with h | h | h <;> omega

/-- A private fiber uses only nonpure highs to exceed two private vertices.
A pure holder is isolated in the holder graph. It cannot share a fiber with a
private low, and three holders including a pure one need two nonpure holders. -/
theorem ordinary_private_group_nonpure_weight_bound {lows pure nonpure : ℕ}
    (hcapacity : lows = 2 ∧ pure = 0 ∧ nonpure = 0 ∨
      lows = 1 ∧ pure = 0 ∧ nonpure ≤ 2 ∨
      lows = 0 ∧ pure = 0 ∧ nonpure ≤ 5 ∨
      lows = 0 ∧ pure + nonpure ≤ 2 ∨
      lows = 0 ∧ pure = 1 ∧ nonpure = 2) :
    5 * (lows + pure + nonpure) ≤ 10 + 3 * nonpure := by
  rcases hcapacity with h | h | h | h | h <;> omega

/-- With six nonpure holders, the fiber total is at most 19, while the
ordinary incidence count about a degree-eight hub with six low spokes
requires at least 20 when both high anchors have degree at most 13. -/
theorem eight_anchor_nonpure_private_contradiction {holders privates first second : ℕ}
    (hholders : holders ≤ 6) (hweighted : 5 * privates ≤ 80 + 3 * holders)
    (hfirst : first ≤ 13) (hsecond : second ≤ 13)
    (hincidence : 46 ≤ privates + first + second) : False := by
  omega

/-- Seven high holders can supply twenty private vertices at eight anchors only
if one fiber contains five such holders and the other surplus comes from a
size-three fiber containing two. -/
theorem eight_anchor_seven_holder_equality {ι : Type*} (anchors : Finset ι)
    {privates holders : ι → ℕ} (hcard : anchors.card = 8)
    (hprivates : 20 ≤ ∑ x ∈ anchors, privates x)
    (hholders : (∑ x ∈ anchors, holders x) ≤ 7)
    (hcap : ∀ x ∈ anchors, holders x ≤ 5)
    (hweight : ∀ x ∈ anchors, 5 * privates x ≤ 10 + 3 * holders x) :
    ∃ x ∈ anchors, ∃ y ∈ anchors, x ≠ y ∧
      holders x = 5 ∧ privates x = 5 ∧ holders y = 2 ∧ privates y = 3 := by
  classical
  have sum_bound (s : Finset ι) (hs : s ⊆ anchors)
      (hsmall : ∀ z ∈ s, holders z ≤ 4) :
      2 * (∑ z ∈ s, privates z) ≤ 4 * s.card + ∑ z ∈ s, holders z := by
    have hpoint (z : ι) (hz : z ∈ s) : 2 * privates z ≤ 4 + holders z := by
      have hle := hsmall z hz
      have hw := hweight z (hs hz)
      interval_cases holders z <;> omega
    calc
      2 * (∑ z ∈ s, privates z) = ∑ z ∈ s, 2 * privates z :=
        Finset.mul_sum s privates 2
      _ ≤ ∑ z ∈ s, (4 + holders z) := Finset.sum_le_sum hpoint
      _ = 4 * s.card + ∑ z ∈ s, holders z := by
        simp [Finset.sum_add_distrib, Nat.mul_comm]
  obtain ⟨x, hx, hfive⟩ : ∃ x ∈ anchors, holders x = 5 := by
    by_contra! hnone
    have hsmall (z : ι) (hz : z ∈ anchors) : holders z ≤ 4 := by
      have := hcap z hz
      have := hnone z hz
      omega
    have := sum_bound anchors (Finset.Subset.refl _) hsmall
    omega
  let rest := anchors.erase x
  have hrest : rest ⊆ anchors := Finset.erase_subset _ _
  have hrest_card : rest.card = 7 := by
    simpa [rest, hcard] using Finset.card_erase_of_mem hx
  have hrest_holders : (∑ z ∈ rest, holders z) ≤ 2 := by
    have hsum := Finset.sum_erase_add _ holders hx
    change (∑ z ∈ rest, holders z) + holders x = ∑ z ∈ anchors, holders z at hsum
    omega
  have hrest_privates : 20 ≤ (∑ z ∈ rest, privates z) + privates x := by
    rw [Finset.sum_erase_add _ _ hx]
    exact hprivates
  have hholder (z : ι) (hz : z ∈ rest) : holders z ≤ 2 :=
    (Finset.single_le_sum (fun z _ ↦ Nat.zero_le (holders z)) hz).trans hrest_holders
  have hsum := sum_bound rest hrest (fun z hz ↦ (hholder z hz).trans (by decide))
  have hprivate_x : privates x = 5 := by
    have := hweight x hx
    omega
  obtain ⟨y, hy, hprivate_y⟩ : ∃ y ∈ rest, 2 < privates y := by
    by_contra! hnone
    have hcap_rest : (∑ z ∈ rest, privates z) ≤ 14 := by
      simpa [hrest_card] using (Finset.sum_le_sum hnone)
    omega
  have hne : x ≠ y := (Finset.mem_erase.mp hy).1.symm
  have hwy := hweight y (hrest hy)
  have hhy := hholder y hy
  exact ⟨x, hx, y, hrest hy, hne, hfive, hprivate_x, by omega, by omega⟩

/-- Sixteen incidences on five outside highs exceed the squared-degree budget
for eight degree-ten hubs with two outside neighbors each. -/
theorem eight_degree_ten_supports_impossible {a b c d e : ℕ}
    (ha : a ≤ 8) (hb : b ≤ 8) (hc : c ≤ 8) (hd : d ≤ 8) (he : e ≤ 8)
    (hsum : a + b + c + d + e = 16)
    (hbudget : a * a + b * b + c * c + d * d + e * e ≤ 48) : False := by
  have belowSquare (j : ℕ) (hj : j ≤ 8) : 6 * j ≤ j * j + 9 := by
    interval_cases j <;> decide
  have h₁ := belowSquare a ha
  have h₂ := belowSquare b hb
  have h₃ := belowSquare c hc
  have h₄ := belowSquare d hd
  have h₅ := belowSquare e he
  omega

/-- The thirteen-anchor floor and the cap for four eight-spoke highs force
all four to be selected and all the deducted losses to vanish. -/
theorem thirteen_anchor_four_eight_spoke_equality
    {eightSpoke deficit lowDeficit crossingLoss lowExcess : ℕ}
    (hcount : eightSpoke ≤ 4)
    (hcap : 95 + deficit + lowDeficit + crossingLoss + lowExcess ≤ 87 + 2 * eightSpoke) :
    eightSpoke = 4 ∧ deficit = 0 ∧ lowDeficit = 0 ∧ crossingLoss = 0 ∧ lowExcess = 0 := by
  omega

/-- An omitted high attains its two-contact contribution precisely when it
has at least two high contacts and no low contacts. -/
theorem omitted_high_contact_equality {highContacts lowContacts : ℕ} :
    highContacts - (highContacts + lowContacts - 2) = 2 ↔
      2 ≤ highContacts ∧ lowContacts = 0 := by
  omega

/-- At a five-spoke degree-eleven mark, retaining only old highs of positive
deficit rules out a terminal of order thirteen. -/
theorem five_spoke_degree_eleven_thirteen_impossible
    {lostHigh lostLow entrants deficit shortage : ℕ}
    (hlost : lostHigh + lostLow ≤ 2)
    (hentrants : entrants ≤ 2 + lostHigh + lostLow)
    (hretained : 6 ≤ lostHigh + deficit)
    (hmarked : deficit + shortage + lostHigh + 1 ≤ entrants + lostLow) : False := by
  omega

/-- A terminal of order twelve needs a high entrant or a lost low spoke.
When an old high is lost, it sees none of the other old highs, so the
entrant count and shortage together must account for its two contacts. -/
theorem five_spoke_degree_eleven_twelve_entrants
    {lostHigh lostLow entrants deficit shortage : ℕ}
    (hlost : lostHigh + lostLow ≤ 1)
    (hentrants : entrants ≤ 1 + lostHigh + lostLow)
    (hretained : 6 ≤ lostHigh + deficit)
    (hmarked : deficit + shortage + lostHigh ≤ 5 + entrants + lostLow)
    (hshortage : lostHigh = 1 → 2 ≤ entrants + shortage) :
    1 ≤ entrants + lostLow ∧ (lostHigh = 1 → lostLow = 0 ∧ entrants = 2) := by
  constructor
  · omega
  · intro hswap
    have hcontact := hshortage hswap
    omega

/-- For a seven-spoke degree-eleven mark, the six high anchors at order twelve
need at least three deficit units if at most two are degree-ten eight-spoke
highs. Equality forces both of those highs and three seven-spoke degree elevens. -/
theorem two_x_y_twelve_deficit_ge_three {highGrade deficit selectedX selectedY : ℕ}
    (hfloor : 62 ≤ highGrade)
    (henvelope : highGrade ≤ 54 + deficit + selectedX + selectedY)
    (hX : selectedX ≤ 2) (hY : selectedY ≤ deficit) :
    3 ≤ deficit ∧ (deficit = 3 → selectedX = 2 ∧ selectedY = 3 ∧ highGrade = 62) := by
  omega

/-- When there are six seven-spoke degree-eleven highs, their exclusive lows
and the other degree-ten eight-spoke high's six exclusive lows force the
twelve to choose four of the degree-eleven highs. At most one of those six
degree-eleven marks can use all four deficit units. -/
theorem two_x_six_y_exclusive_cover {selectedY fullDeficitY : ℕ}
    (hselected : selectedY ≤ 4)
    (hcover : 36 + fullDeficitY ≤ 24 + 3 + 2 * (1 + selectedY)) :
    selectedY = 4 ∧ fullDeficitY ≤ 1 := by
  omega

/-- With three eight-spoke degree-ten highs and no seven-spoke degree-eleven
high, a marked order-twelve terminal saturates both its grade and deficit bounds. -/
theorem three_x_no_y_twelve_saturated {selectedX deficit grade excess shortage : ℕ}
    (hX : selectedX ≤ 2) (hcap : deficit + shortage ≤ 4)
    (hfloor : 60 + excess ≤ grade) (henvelope : grade ≤ 54 + deficit + selectedX) :
    selectedX = 2 ∧ deficit = 4 ∧ grade = 60 ∧ excess = 0 ∧ shortage = 0 := by
  omega

/-- The four other highs on the saturated envelope have either four seven-spoke
highs, or one or two matched pairs of six- and eight-spoke highs. -/
theorem three_x_no_y_twelve_profiles {eight seven six : ℕ}
    (hcount : eight + seven + six = 4) (hdeficit : seven + 2 * six = 4) :
    (eight = 0 ∧ seven = 4 ∧ six = 0) ∨
    (eight = 1 ∧ seven = 2 ∧ six = 1) ∨
    (eight = 2 ∧ seven = 0 ∧ six = 2) := by
  omega

/-- At the third degree-ten mark in the four-cycle case, choosing both other
degree-ten marks bars every degree-eleven choice. The resulting cover is too small. -/
theorem three_x_four_y_exclusive_cover_impossible {selectedX selectedY : ℕ}
    (hX : selectedX ≤ 2) (hY : selectedY ≤ 2)
    (hbar : selectedX = 2 → selectedY = 0)
    (hcover : 4 * 6 + 2 * 5 ≤ 27 + 2 * (selectedX + selectedY)) : False := by
  by_cases hBoth : selectedX = 2
  · have hNone := hbar hBoth
    omega
  · omega

/-- With four eight-spoke degree-ten highs, a seven-spoke degree-eleven mark
needs two deficit units, and equality fixes the counts in its high support. -/
theorem four_x_y_twelve_deficit_ge_two {grade deficit selectedX selectedY : ℕ}
    (hfloor : 62 ≤ grade) (henvelope : grade ≤ 54 + deficit + selectedX + selectedY)
    (hX : selectedX ≤ 4) (hY : selectedY ≤ deficit) :
    2 ≤ deficit ∧ (deficit = 2 → selectedX = 4 ∧ selectedY = 2 ∧ grade = 62) := by
  omega

/-- Six seven-spoke degree-eleven highs leave only three units beyond the
minimum exclusive count, even at the largest high support. -/
theorem four_x_six_y_exclusive_cover_bounds {aboveMinimum selected : ℕ}
    (hselected : selected ≤ 6)
    (hcover : 36 + aboveMinimum ≤ 27 + 2 * selected) :
    5 ≤ selected ∧ aboveMinimum ≤ 3 := by
  omega

/-- At a marked twelve with four eight-spoke degree-ten highs and no
seven-spoke degree-eleven highs, the high cut spends the full raw slack. -/
theorem four_x_no_y_twelve_saturation {deficit shortage slack highExcess : ℕ}
    (henvelope : 3 + slack ≤ deficit) (hcap : deficit + shortage ≤ 4)
    (hcut : 16 + highExcess = 12 + slack + deficit + shortage) :
    deficit + shortage = 4 ∧ highExcess = slack := by
  omega

/-- At a degree-ten eight-spoke mark, the least possible deficit with five
such highs fixes the numbers of degree-ten and degree-eleven anchors. -/
theorem five_x_twelve_deficit_ge_one {grade deficit selectedX selectedY : ℕ}
    (hfloor : 60 ≤ grade) (henvelope : grade ≤ 54 + deficit + selectedX + selectedY)
    (hX : selectedX ≤ 4) (hY : selectedY ≤ deficit) :
    1 ≤ deficit ∧ (deficit = 1 → selectedX = 4 ∧ selectedY = 1 ∧ grade = 60) := by
  omega

/-- Each selected lower eight-spoke high costs a grade unit and each omitted
one costs a shortage unit. Two lower eights force equality in both bounds. -/
theorem y_twelve_lower_eights {grade chosenLower gradeEleven deficit shortage totalLower : ℕ}
    (hfloor : 62 ≤ grade) (hgrade : grade + chosenLower ≤ 60 + gradeEleven)
    (hdeficit : gradeEleven ≤ deficit) (homitted : totalLower ≤ chosenLower + shortage)
    (hcap : deficit + shortage ≤ 4) :
    totalLower ≤ 2 ∧
      (totalLower = 2 → grade = 62 ∧ deficit = 2 + chosenLower ∧ gradeEleven = deficit) := by
  omega

/-- In the lone seven-spoke degree-eleven case, an old degree-ten mark
cannot cover the omitted highs outside the first terminal. -/
theorem lone_y_twelve_residual_cover_impossible
    {selectedInside selectedOutside selectedResidual deficit shortage lowExcess : ℕ}
    (hcount : selectedInside + selectedOutside + selectedResidual = 5)
    (hinside : selectedInside ≤ 2) (houtside : selectedOutside ≤ 1)
    (hdeficit : selectedResidual + 1 ≤ deficit)
    (hcap : deficit + shortage + lowExcess ≤ 4)
    (hwitness : selectedInside = 2 → 1 ≤ lowExcess)
    (hcover : 2 * (6 - selectedResidual) ≤ 2 * selectedInside + selectedResidual + shortage) :
    False := by
  by_cases hboth : selectedInside = 2
  · have hexcess := hwitness hboth
    omega
  · omega

/-- When each grade-eleven choice spends at least two deficit units, six
anchors with at least one non-`X` cannot accommodate four lower eights. -/
theorem no_y_twelve_lower_eights
    {grade chosenLower gradeEleven deficit shortage totalLower : ℕ}
    (hfloor : 60 ≤ grade) (hgrade : grade + chosenLower ≤ 60 + gradeEleven)
    (hgradeEleven : 2 * gradeEleven ≤ deficit)
    (homitted : totalLower ≤ chosenLower + shortage)
    (hcap : deficit + shortage ≤ 4) (hnonX : 1 ≤ chosenLower + deficit) :
    totalLower ≤ 3 ∧
      (totalLower = 3 → grade = 60 ∧
        ((chosenLower = 0 ∧ deficit = 1 ∧ shortage = 3) ∨
         (chosenLower = 1 ∧ deficit = 2 ∧ shortage = 2))) := by
  omega

/-- A nine-set retaining seven spokes needs at least six high anchors when each
grade-eight anchor is pure. The three counts are for bare degrees six through eight. -/
theorem fifteen_high_retained_seven_needs_six {six seven eight : ℕ}
    (hraw : 5 * (six + seven + eight) + 12 ≤ 6 * six + 7 * seven + 8 * eight)
    (hcost : seven + 6 * eight ≤ 14) :
    6 ≤ six + seven + eight := by
  omega

/-- A grade-seven anchor below the adjusted ordinary low-degree ceiling loses one
unit of low incidence. Each remaining grade-seven anchor costs at least four units
of adjusted ordinary degree. The raw, incidence and cost bounds are incompatible. -/
theorem fifteen_high_retained_seven_impossible {six seven eight below spokes : ℕ}
    (hraw : 5 * (six + seven + eight) + 12 ≤ 6 * six + 7 * seven + 8 * eight)
    (hordinary : 15 * (six + seven + eight) + spokes + below ≤
      49 + 10 * six + 7 * seven + 4 * eight)
    (hcost : seven + 6 * eight ≤ 14)
    (hsaturated : 4 * seven + 6 * eight ≤ 14 + 4 * below) : False := by
  have hsize := fifteen_high_retained_seven_needs_six hraw hcost
  omega

/-- Seven or more isolated eight-spoke highs restrict any grade-ten terminal
to two possible low-spoke counts. The terminal order is ten plus the growth. -/
theorem isolated_eight_spoke_grade_ten_cases
    {isolates lowSpokes growth chosen retained : ℕ}
    (many : 7 ≤ isolates)
    (incidence : isolates ≤ lowSpokes + 3)
    (spokes : lowSpokes ≤ 6)
    (retention : lowSpokes ≤ retained + growth)
    (entrants : chosen ≤ 2 * growth)
    (budget :
      (growth = 0 ∧ 2 * isolates + retained ≤ 15 + 3 * chosen) ∨
      (growth = 1 ∧ 2 * isolates + retained ≤ 9 + 3 * chosen) ∨
      (growth = 2 ∧ 2 * isolates + retained ≤ 4 + 3 * chosen) ∨
      (growth = 3 ∧ 2 * isolates + retained + 2 ≤ 3 * chosen)) :
    isolates = 7 ∧
      ((lowSpokes = 4 ∧ (growth = 2 ∨ growth = 3)) ∨
       (lowSpokes = 5 ∧ growth = 3)) := by
  rcases budget with h | h | h | h <;> obtain ⟨rfl, h⟩ := h <;> omega

/-- The exact twelve-terminal budget bounds the number of eight-spoke
degree-nine highs that can be left out. -/
theorem eight_spoke_twelve_choices
    {leaves isolates chosen deficit shortage : ℕ}
    (selected : 7 ≤ chosen + deficit)
    (omitted : leaves + 2 * isolates ≤ 1 + chosen + shortage)
    (budget : deficit + shortage ≤ 6) :
    leaves + 2 * isolates ≤ 2 * chosen := by
  omega

/-- The upper bound on daughters at each mate and the total of eleven marks
force an attachment at each of the three nonmarks. -/
theorem eleven_eight_spoke_daughter_counts {j p a b c : ℕ}
    (hIsolates : j ≤ 1) (hTotal : 2 * p + a + b + c + j = 11)
    (hAttached : 0 < a + b + c)
    (hDegree : a + j ≤ 3 ∧ b + j ≤ 3 ∧ c + j ≤ 3)
    (hFirst : 0 < a → a + p + j ≤ 5)
    (hSecond : 0 < b → b + p + j ≤ 5)
    (hThird : 0 < c → c + p + j ≤ 5) :
    0 < a ∧ 0 < b ∧ 0 < c ∧
      (j = 0 → 1 ≤ p ∧ p ≤ 4) ∧
      (j = 1 → p = 2 ∧ a = 2 ∧ b = 2 ∧ c = 2) := by
  by_cases ha : 0 < a <;> by_cases hb : 0 < b <;> by_cases hc : 0 < c <;>
    simp [ha, hb, hc] at hFirst hSecond hThird <;> omega

/-- Two triangle-free comparisons share the ambient bare edges of the residual. -/
theorem residual_comparison_budget {order degree ordinary bare contact edgeFloor : ℕ}
    (hOrdinary : 2 * ordinary ≤ degree * order)
    (hBare : 2 * bare + contact ≤ 5 * order)
    (hColor : 2 * edgeFloor ≤ ordinary + bare) :
    4 * edgeFloor + contact ≤ (degree + 5) * order := by
  rw [Nat.add_mul]
  omega

end Erdos151.Order67
