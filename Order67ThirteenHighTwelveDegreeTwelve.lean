import Order67SharedTwelveRetainedCapAudit
import Order67SharedRetainedLocalityAudit

/-! The bare-degree twelve branch without eight-spoke highs at rank twelve. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open TwelveHighUpper (bare_row_card bare_row_independent)

open Classical in
/-- At independence twelve, a high of bare degree twelve has at most two low
bare spokes whenever all high vertices have at most seven such spokes. -/
theorem thirteen_high_twelve_degree_twelve_spokes_le_two
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7) (huH : u ∈ H)
    (huDegree : bareDegree G u = 12) : spokes G H u ≤ 2 := by
  classical
  let B := bareRow G u
  have hB : G.IsIndepSet B := bare_row_independent u
  have hB12 : B.card = 12 := (bare_row_card u).trans huDegree
  have huB : u ∉ B := by
    intro h
    exact (mem_filter.mp h).2.1.ne rfl
  have hCap := thirteen_high_twelve_retained_contacts_le_two c hH hAlpha hSpokes
    hB hB12 (mem_sdiff.mpr ⟨huH, huB⟩)
  have hRet : bareContacts G (B \ H) u = spokes G H u := by
    unfold bareContacts spokes ElevenHighThirteen.lows
    congr 1
    ext x
    simp only [B, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
    tauto
  omega

open Classical in
/-- Exact marked slack at a maximum twelve-set: selected seven-spoke
shortfalls and retained low contacts share a budget of two. -/
theorem thirteen_high_twelve_marked_deficit_budget
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12) (hu : u ∈ H \ I) :
    bareContacts G (I \ H) u + ∑ v ∈ I ∩ H, (7 - spokes G H v) ≤ 2 := by
  have hLocal := ordinary_local_of_maximum_independent hI (hI12.trans hAlpha.symm)
  have hFloor := effective_floor_at_local_twelve c.fourFree c.no14 hI hLocal hI12
  have hBudget := c.marked_budget hI hu
  have hDef : spokeDeficit G H I = (I ∩ H).card + ∑ v ∈ I ∩ H, (7 - spokes G H v) := by
    unfold spokeDeficit
    calc
      _ = ∑ v ∈ I ∩ H, (1 + (7 - spokes G H v)) := by
        apply sum_congr rfl
        intro v hv
        have h := hSpokes v (mem_inter.mp hv).2
        omega
      _ = _ := by rw [sum_add_distrib]; simp
  change 84 ≤ ElevenHighThirteen.effective G I at hFloor
  change ElevenHighThirteen.effective G I + bareContacts G (I \ H) u + spokeDeficit G H I +
    markedShortage G H I u ≤ 5 * I.card + 2 * H.card + (I ∩ H).card at hBudget
  rw [hDef, hI12, hH] at hBudget
  omega

open Classical in
/-- On the bare twelve-neighborhood, at most two combined units are available
for the centre's low spokes and its selected highs' seven-spoke shortfall. -/
theorem thirteen_high_twelve_degree_twelve_deficit_budget
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7) (huH : u ∈ H)
    (huDegree : bareDegree G u = 12) :
    spokes G H u + ∑ v ∈ bareRow G u ∩ H, (7 - spokes G H v) ≤ 2 := by
  let B := bareRow G u
  have hB : G.IsIndepSet B := bare_row_independent u
  have hB12 : B.card = 12 := (bare_row_card u).trans huDegree
  have huB : u ∉ B := by
    intro h
    exact (mem_filter.mp h).2.1.ne rfl
  have hCap := thirteen_high_twelve_marked_deficit_budget c hH hAlpha hSpokes
    hB hB12 (mem_sdiff.mpr ⟨huH, huB⟩)
  have hRet : bareContacts G (B \ H) u = spokes G H u := by
    unfold bareContacts spokes ElevenHighThirteen.lows
    congr 1
    ext x
    simp only [B, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
    tauto
  simpa [B, hRet] using hCap

open Classical in
/-- Every high bare neighbor of a degree-twelve hub has at least `5 + c_u`
low bare spokes; in the two-spoke case all ten have seven. -/
theorem thirteen_high_twelve_degree_twelve_neighbor_spokes
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (huH : u ∈ H)
    (huDegree : bareDegree G u = 12) (hvH : v ∈ H) (huv : Bare G u v) :
    5 + spokes G H u ≤ spokes G H v := by
  classical
  have hBudget := thirteen_high_twelve_degree_twelve_deficit_budget c hH hAlpha hSpokes huH huDegree
  have hv : v ∈ bareRow G u ∩ H := by
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, huv⟩, hvH⟩
  have hTerm := single_le_sum (s := bareRow G u ∩ H)
    (f := fun w => 7 - spokes G H w) (fun _ _ => Nat.zero_le _) hv
  have hBound := hSpokes v hvH
  omega

open Classical in
/-- With no eight-spoke highs, an eleven-degree high cannot have seven low spokes. -/
theorem thirteen_high_twelve_no_eleven_seven
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (huH : u ∈ H)
    (huDegree : bareDegree G u = 11) (hu7 : spokes G H u = 7) : False := by
  let B := bareRow G u
  have hB : G.IsIndepSet B := bare_row_independent u
  have hB11 : B.card = 11 := (bare_row_card u).trans huDegree
  have huB : u ∉ B := by
    intro h
    exact (mem_filter.mp h).2.1.ne rfl
  have hRet : bareContacts G (B \ H) u = 7 := by
    have hEq : bareContacts G (B \ H) u = spokes G H u := by
      unfold bareContacts spokes ElevenHighThirteen.lows
      congr 1
      ext x
      simp only [B, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    omega
  have hLocal : OrdinaryLocal G B :=
    retained_contacts_local_of_successor_cap huH hB (k := 2) (by omega)
      (fun J hJ hJsize huJ => thirteen_high_twelve_retained_contacts_le_two c hH hAlpha
        hSpokes hJ (by omega) huJ)
  have hFloor := effective_floor_at_local_eleven c.fourFree c.no14 hB hLocal hB11
  have hCenter : bareContacts G B u = 11 := by
    change (B.filter (Bare G u)).card = 11
    have hEq : B.filter (Bare G u) = B := by
      apply filter_eq_self.mpr
      intro v hv
      exact (mem_filter.mp hv).2
    rw [hEq]
    exact hB11
  have hEx : 9 ≤ ∑ v ∈ univ \ B, (bareContacts G B v - 2) := by
    have h := single_le_sum (s := univ \ B) (f := fun v => bareContacts G B v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huB⟩)
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hB
  change (∑ v ∈ B, bareDegree G v) = ElevenHighThirteen.effective G B + _ at hRaw
  have hWidth : (B ∩ H).card = 4 := by
    have h := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at h
    omega
  have hDef : spokeDeficit G H B = (B ∩ H).card + ∑ v ∈ B ∩ H, (7 - spokes G H v) := by
    unfold spokeDeficit
    calc
      _ = ∑ v ∈ B ∩ H, (1 + (7 - spokes G H v)) := by
        apply sum_congr rfl
        intro v hv
        have h := hSpokes v (mem_inter.mp hv).2
        omega
      _ = _ := by rw [sum_add_distrib]; simp
  have hBudget := c.marked_budget hB (mem_sdiff.mpr ⟨huH, huB⟩)
  change ElevenHighThirteen.effective G B + bareContacts G (B \ H) u + spokeDeficit G H B +
    markedShortage G H B u ≤ 5 * B.card + 2 * H.card + (B ∩ H).card at hBudget
  change 74 ≤ ElevenHighThirteen.effective G B at hFloor
  rw [hB11, hH, hDef, hRet] at hBudget
  have hDelta : (∑ v ∈ B ∩ H, (7 - spokes G H v)) = 0 := by omega
  have hGrade : ∀ v ∈ B ∩ H, bareDegree G v ≤ 11 := by
    intro v hv
    have hvH := (mem_inter.mp hv).2
    have hTerm := single_le_sum (s := B ∩ H) (f := fun w => 7 - spokes G H w)
      (fun _ _ => Nat.zero_le _) hv
    have hv7 : spokes G H v = 7 := by
      have hs := hSpokes v hvH
      omega
    have hvCap : bareDegree G v ≤ 12 := (bare_degree_le_independence_number G v).trans (le_of_eq hAlpha)
    by_contra! hh
    have hv12 : bareDegree G v = 12 := by omega
    have hLowV := thirteen_high_twelve_degree_twelve_spokes_le_two c hH hAlpha hSpokes hvH hv12
    omega
  have hHigh := sum_le_sum hGrade
  rw [sum_const, smul_eq_mul, hWidth] at hHigh
  have hLowSum : (∑ v ∈ B \ H, bareDegree G v) ≤ 35 := by
    have h := sum_le_sum (s := B \ H) (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
    have hc := card_sdiff_add_card_inter B H
    rw [hB11, hWidth] at hc
    rw [sum_const, smul_eq_mul] at h
    omega
  have hPart := sum_sdiff (f := fun v => bareDegree G v) (show B ∩ H ⊆ B from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  omega

open Classical in
/-- With no eight-spoke highs, an eleven-degree high cannot have six low spokes. -/
theorem thirteen_high_twelve_no_eleven_six
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (huH : u ∈ H)
    (huDegree : bareDegree G u = 11) (hu6 : spokes G H u = 6) : False := by
  let B := bareRow G u
  have hB : G.IsIndepSet B := bare_row_independent u
  have hB11 : B.card = 11 := (bare_row_card u).trans huDegree
  have huB : u ∉ B := by
    intro h
    exact (mem_filter.mp h).2.1.ne rfl
  have hRet : bareContacts G (B \ H) u = 6 := by
    have hEq : bareContacts G (B \ H) u = spokes G H u := by
      unfold bareContacts spokes ElevenHighThirteen.lows
      congr 1
      ext x
      simp only [B, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    omega
  have hLocal : OrdinaryLocal G B :=
    retained_contacts_local_of_successor_cap huH hB (k := 2) (by omega)
      (fun J hJ hJsize huJ => thirteen_high_twelve_retained_contacts_le_two c hH hAlpha
        hSpokes hJ (by omega) huJ)
  have hFloor := effective_floor_at_local_eleven c.fourFree c.no14 hB hLocal hB11
  have hCenter : bareContacts G B u = 11 := by
    change (B.filter (Bare G u)).card = 11
    have hEq : B.filter (Bare G u) = B := by
      apply filter_eq_self.mpr
      intro v hv
      exact (mem_filter.mp hv).2
    rw [hEq]
    exact hB11
  have hEx : 9 ≤ ∑ v ∈ univ \ B, (bareContacts G B v - 2) := by
    have h := single_le_sum (s := univ \ B) (f := fun v => bareContacts G B v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huB⟩)
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hB
  change (∑ v ∈ B, bareDegree G v) = ElevenHighThirteen.effective G B + _ at hRaw
  have hWidth : (B ∩ H).card = 5 := by
    have h := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at h
    omega
  have hDef : spokeDeficit G H B = (B ∩ H).card + ∑ v ∈ B ∩ H, (7 - spokes G H v) := by
    unfold spokeDeficit
    calc
      _ = ∑ v ∈ B ∩ H, (1 + (7 - spokes G H v)) := by
        apply sum_congr rfl
        intro v hv
        have h := hSpokes v (mem_inter.mp hv).2
        omega
      _ = _ := by rw [sum_add_distrib]; simp
  have hBudget := c.marked_budget hB (mem_sdiff.mpr ⟨huH, huB⟩)
  change ElevenHighThirteen.effective G B + bareContacts G (B \ H) u + spokeDeficit G H B +
    markedShortage G H B u ≤ 5 * B.card + 2 * H.card + (B ∩ H).card at hBudget
  change 74 ≤ ElevenHighThirteen.effective G B at hFloor
  rw [hB11, hH, hDef, hRet] at hBudget
  have hDelta : (∑ v ∈ B ∩ H, (7 - spokes G H v)) ≤ 1 := by omega
  have hGrade : ∀ v ∈ B ∩ H, bareDegree G v ≤ 10 + (7 - spokes G H v) := by
    intro v hv
    have hvH := (mem_inter.mp hv).2
    have hTerm := single_le_sum (s := B ∩ H) (f := fun w => 7 - spokes G H w)
      (fun _ _ => Nat.zero_le _) hv
    have hs := hSpokes v hvH
    have hvCap : bareDegree G v ≤ 12 := (bare_degree_le_independence_number G v).trans (le_of_eq hAlpha)
    have hvLow : 6 ≤ spokes G H v := by omega
    have hvLe11 : bareDegree G v ≤ 11 := by
      by_contra! hh
      have hv12 : bareDegree G v = 12 := by omega
      have h := thirteen_high_twelve_degree_twelve_spokes_le_two c hH hAlpha hSpokes hvH hv12
      omega
    by_cases hv7 : spokes G H v = 7
    · have hvLe10 : bareDegree G v ≤ 10 := by
        by_contra! hh
        have hv11 : bareDegree G v = 11 := by omega
        exact thirteen_high_twelve_no_eleven_seven c hH hAlpha hSpokes hvH hv11 hv7
      omega
    · omega
  have hHigh := sum_le_sum hGrade
  rw [sum_add_distrib, sum_const, smul_eq_mul, hWidth] at hHigh
  have hHigh51 : (∑ v ∈ B ∩ H, bareDegree G v) ≤ 51 := by omega
  have hLowSum : (∑ v ∈ B \ H, bareDegree G v) ≤ 30 := by
    have h := sum_le_sum (s := B \ H) (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
    have hc := card_sdiff_add_card_inter B H
    rw [hB11, hWidth] at hc
    rw [sum_const, smul_eq_mul] at h
    omega
  have hPart := sum_sdiff (f := fun v => bareDegree G v) (show B ∩ H ⊆ B from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  omega

open Classical in
/-- A two-spoke degree-twelve hub has a seven-spoke high bare neighbor of
bare degree at least nine. -/
theorem thirteen_high_twelve_degree_twelve_two_spoke_witness
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (huH : u ∈ H)
    (huDegree : bareDegree G u = 12) (hu2 : spokes G H u = 2) :
    ∃ v ∈ H, Bare G u v ∧ spokes G H v = 7 ∧ 9 ≤ bareDegree G v := by
  classical
  let B := bareRow G u
  have hB : G.IsIndepSet B := bare_row_independent u
  have hB12 : B.card = 12 := (bare_row_card u).trans huDegree
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hLocal := ordinary_local_of_maximum_independent hB (hB12.trans hAlpha.symm)
  have hFloor := effective_floor_at_local_twelve c.fourFree c.no14 hB hLocal hB12
  have hCenter : bareContacts G B u = 12 := by
    change (B.filter (Bare G u)).card = 12
    have hEq : B.filter (Bare G u) = B := by
      apply filter_eq_self.mpr
      intro v hv
      exact (mem_filter.mp hv).2
    rw [hEq, hB12]
  have hEx : 10 ≤ ∑ v ∈ univ \ B, (bareContacts G B v - 2) := by
    have h := single_le_sum (s := univ \ B) (f := fun v => bareContacts G B v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huB⟩)
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hB
  change (∑ v ∈ B, bareDegree G v) = ElevenHighThirteen.effective G B + _ at hRaw
  change 84 ≤ ElevenHighThirteen.effective G B at hFloor
  have hWidth : (B ∩ H).card = 10 := by
    have h := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at h
    omega
  have hSeven (v : Fin 67) (hv : v ∈ B ∩ H) : spokes G H v = 7 := by
    have hvsp := thirteen_high_twelve_degree_twelve_neighbor_spokes c hH hAlpha hSpokes huH huDegree
      (mem_inter.mp hv).2 (mem_filter.mp (mem_inter.mp hv).1).2
    have hvCap := hSpokes v (mem_inter.mp hv).2
    omega
  by_contra! hNo
  have hEach : ∀ v ∈ B ∩ H, bareDegree G v ≤ 8 := by
    intro v hv
    have hNot := hNo v (mem_inter.mp hv).2 (mem_filter.mp (mem_inter.mp hv).1).2 (hSeven v hv)
    omega
  have hHigh := sum_le_sum hEach
  rw [sum_const, smul_eq_mul, hWidth] at hHigh
  have hLowSum : (∑ v ∈ B \ H, bareDegree G v) ≤ 10 := by
    have h := sum_le_sum (s := B \ H) (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
    have hc := card_sdiff_add_card_inter B H
    rw [hB12, hWidth] at hc
    rw [sum_const, smul_eq_mul] at h
    omega
  have hPart := sum_sdiff (f := fun v => bareDegree G v) (show B ∩ H ⊆ B from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  omega

#print axioms thirteen_high_twelve_degree_twelve_two_spoke_witness
#print axioms thirteen_high_twelve_no_eleven_six

#print axioms thirteen_high_twelve_no_eleven_seven
#print axioms thirteen_high_twelve_degree_twelve_neighbor_spokes
#print axioms thirteen_high_twelve_marked_deficit_budget
#print axioms thirteen_high_twelve_degree_twelve_deficit_budget
#print axioms thirteen_high_twelve_degree_twelve_spokes_le_two
end Erdos151.Order67
