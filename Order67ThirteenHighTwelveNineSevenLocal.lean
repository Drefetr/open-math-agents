import Order67ThirteenHighTwelveElevenFive

/-! Locality of the (9,7) witness near a degree-twelve hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open TwelveHighUpper (bare_row_card bare_row_independent low_contacts_drop_at_most_one)

open Classical in
/-- An eleven-set retaining five low contacts of an omitted high has at most
two selected seven-spoke deficit units. -/
theorem rank_twelve_eleven_retaining_five_deficit_le_two
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (hvH : v ∈ H)
    (hI : G.IsIndepSet I) (hI11 : I.card = 11) (hRet : 5 ≤ bareContacts G (I \ H) v) :
    (∑ w ∈ I ∩ H, (7 - spokes G H w)) ≤ 2 := by
  have hvI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) v)
  have hLocal : OrdinaryLocal G I :=
    retained_contacts_local_of_successor_cap hvH hI (k := 2) (by omega)
      (fun J hJ hJsize hvJ => thirteen_high_twelve_retained_contacts_le_two c hH hAlpha
        hSpokes hJ (by omega) hvJ)
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  have hBudget := c.marked_budget hI (mem_sdiff.mpr ⟨hvH, hvI⟩)
  change effective G I + bareContacts G (I \ H) v + spokeDeficit G H I +
    markedShortage G H I v ≤ 5 * I.card + 2 * H.card + (I ∩ H).card at hBudget
  have hDef : spokeDeficit G H I = (I ∩ H).card + ∑ x ∈ I ∩ H, (7 - spokes G H x) := by
    unfold spokeDeficit
    calc
      _ = ∑ x ∈ I ∩ H, (1 + (7 - spokes G H x)) := by
        apply sum_congr rfl
        intro x hx
        have h := hSpokes x (mem_inter.mp hx).2
        omega
      _ = _ := by rw [sum_add_distrib]; simp
  rw [hI11, hH, hDef] at hBudget
  omega

open Classical in
/-- Such an eleven-set cannot contain any degree-twelve high. -/
theorem rank_twelve_eleven_retaining_five_omits_degree_twelve
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (huH : u ∈ H) (hu12 : bareDegree G u = 12)
    (hvH : v ∈ H) (hI : G.IsIndepSet I) (hI11 : I.card = 11)
    (hRet : 5 ≤ bareContacts G (I \ H) v) : u ∉ I := by
  intro huI
  have hDelta := rank_twelve_eleven_retaining_five_deficit_le_two c hH hAlpha hSpokes hvH hI hI11 hRet
  have huCap := thirteen_high_twelve_degree_twelve_spokes_le_two c hH hAlpha hSpokes huH hu12
  have huTerm := single_le_sum (s := I ∩ H) (f := fun x => 7 - spokes G H x)
    (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨huI, huH⟩)
  omega

open Classical in
/-- Retaining five low and seven total center contacts is impossible at order
eleven with at most five highs. -/
theorem rank_twelve_no_eleven_five_highs_five_low_seven_total
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (hvH : v ∈ H)
    (hI : G.IsIndepSet I) (hI11 : I.card = 11) (hWidth : (I ∩ H).card ≤ 5)
    (hRet : 5 ≤ bareContacts G (I \ H) v) (hTotal : 7 ≤ bareContacts G I v) : False := by
  have hvI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) v)
  have hLocal : OrdinaryLocal G I :=
    retained_contacts_local_of_successor_cap hvH hI (k := 2) (by omega)
      (fun J hJ hJsize hvJ => thirteen_high_twelve_retained_contacts_le_two c hH hAlpha
        hSpokes hJ (by omega) hvJ)
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  have hDelta := rank_twelve_eleven_retaining_five_deficit_le_two c hH hAlpha hSpokes hvH hI hI11 hRet
  have hUpper := rank_twelve_no_eight_raw_deficit_bound (I := I) c hH hAlpha hSpokes
  rw [hI11] at hUpper
  have hEx : 5 ≤ ∑ w ∈ univ \ I, (bareContacts G I w - 2) := by
    have h := single_le_sum (s := univ \ I) (f := fun w => bareContacts G I w - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvI⟩)
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ w ∈ I, bareDegree G w) = effective G I + _ at hRaw
  omega

open Classical in
/-- Once (11,5) is excluded, twice a high's degree is bounded by twenty plus
its shortfall from seven low spokes. -/
theorem rank_twelve_no_eight_twice_grade_deficit_bound
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (hxH : x ∈ H) :
    2 * bareDegree G x ≤ 20 + (7 - spokes G H x) := by
  have hs := hSpokes x hxH
  have hb := (bare_degree_le_independence_number G x).trans (le_of_eq hAlpha)
  by_cases hb12 : bareDegree G x = 12
  · have h := thirteen_high_twelve_degree_twelve_spokes_le_two c hH hAlpha hSpokes hxH hb12
    omega
  · by_cases hb11 : bareDegree G x = 11
    · have h := rank_twelve_grade_eleven_spokes_le_four c hH hAlpha hSpokes hxH hb11
      omega
    · omega

open Classical in
/-- A local ten-set with at most three highs cannot retain six low and eight
total bare contacts to an omitted high. -/
theorem rank_twelve_no_local_ten_three_highs_six_low_eight_total
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (hvH : v ∈ H)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 3) (hRet : 6 ≤ bareContacts G (I \ H) v)
    (hTotal : 8 ≤ bareContacts G I v) : False := by
  classical
  have hvI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) v)
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  have hBudget := c.marked_budget hI (mem_sdiff.mpr ⟨hvH, hvI⟩)
  change effective G I + bareContacts G (I \ H) v + spokeDeficit G H I +
    markedShortage G H I v ≤ 5 * I.card + 2 * H.card + (I ∩ H).card at hBudget
  have hDef : spokeDeficit G H I = (I ∩ H).card + ∑ x ∈ I ∩ H, (7 - spokes G H x) := by
    unfold spokeDeficit
    calc
      _ = ∑ x ∈ I ∩ H, (1 + (7 - spokes G H x)) := by
        apply sum_congr rfl
        intro x hx
        have h := hSpokes x (mem_inter.mp hx).2
        omega
      _ = _ := by rw [sum_add_distrib]; simp
  rw [hI10, hH, hDef] at hBudget
  have hDelta : (∑ x ∈ I ∩ H, (7 - spokes G H x)) ≤ 7 := by omega
  have hHigh := sum_le_sum (s := I ∩ H) (fun x hx =>
    rank_twelve_no_eight_twice_grade_deficit_bound c hH hAlpha hSpokes (mem_inter.mp hx).2)
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at hHigh
  have hLow := sum_le_sum (s := I \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter I H
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  have hEx : 6 ≤ ∑ w ∈ univ \ I, (bareContacts G I w - 2) := by
    have h := single_le_sum (s := univ \ I) (f := fun w => bareContacts G I w - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvI⟩)
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ w ∈ I, bareDegree G w) = effective G I + _ at hRaw
  omega

open Classical in
/-- An independent set containing a degree-twelve high selects at most three highs. -/
theorem rank_twelve_degree_twelve_containing_set_width_le_three
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (huH : u ∈ H) (hu12 : bareDegree G u = 12)
    (hI : G.IsIndepSet I) (huI : u ∈ I) : (I ∩ H).card ≤ 3 := by
  classical
  let B := bareRow G u
  have hCap := thirteen_high_twelve_degree_twelve_spokes_le_two c hH hAlpha hSpokes huH hu12
  have hWidth : 10 ≤ (B ∩ H).card := by
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at hCut
    omega
  have hOutside : (H \ B).card ≤ 3 := by
    have hPart := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hH] at hPart
    omega
  have hSub : I ∩ H ⊆ H \ B := by
    intro x hx
    have hxI := (mem_inter.mp hx).1
    have hxH := (mem_inter.mp hx).2
    have hxB : x ∉ B := fun hxB => by
      have hux := (mem_filter.mp hxB).2.1
      exact hI huI hxI hux.ne hux
    exact mem_sdiff.mpr ⟨hxH, hxB⟩
  exact (card_le_card hSub).trans hOutside

open Classical in
/-- A (9,7) high bare adjacent to a degree-twelve high has a local bare nine-set. -/
theorem rank_twelve_nine_seven_bare_row_local_of_degree_twelve_neighbor
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (huH : u ∈ H) (hu12 : bareDegree G u = 12)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (huv : Bare G u v) : OrdinaryLocal G (bareRow G v) := by
  classical
  let B := bareRow G v
  have hB : G.IsIndepSet B := bare_row_independent v
  have hB9 : B.card = 9 := (bare_row_card v).trans hv9
  have hvu : Bare G v u := ⟨huv.1.symm, fun ⟨z, hvz, huz⟩ => huv.2 ⟨z, huz, hvz⟩⟩
  have huB : u ∈ B := mem_filter.mpr ⟨mem_univ _, hvu⟩
  have huBH : u ∈ B ∩ H := mem_inter.mpr ⟨huB, huH⟩
  have hWidth : (B ∩ H).card = 2 := by
    have hCut := (bare_row_cut (G := G) (H := H) v).1
    change (B ∩ H).card + spokes G H v = bareDegree G v at hCut
    omega
  have hRet : bareContacts G (B \ H) v = 7 := by
    have hEq : bareContacts G (B \ H) v = spokes G H v := by
      unfold bareContacts spokes ElevenHighThirteen.lows
      congr 1
      ext x
      simp only [B, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    omega
  have hCenter : bareContacts G B v = 9 := by
    change (B.filter (Bare G v)).card = 9
    have hEq : B.filter (Bare G v) = B := by
      apply filter_eq_self.mpr
      intro x hx
      exact (mem_filter.mp hx).2
    rw [hEq, hB9]
  by_contra hNot
  obtain ⟨K, hK, hStep1⟩ := exists_ordinary_enlargement_step hB hNot
  have hK10 : K.card = 10 := by rw [hStep1.size, hB9]
  have hLowDrop1 := low_contacts_drop_at_most_one (H := H) v hStep1
  have hAllDrop1 := low_contacts_drop_at_most_one (H := ∅) v hStep1
  simp only [sdiff_empty] at hAllDrop1
  have hKRet : 6 ≤ bareContacts G (K \ H) v := by omega
  have hKAll : 8 ≤ bareContacts G K v := by omega
  have hChain1 : EnlargementChain B K 1 := .step hStep1.size hStep1.lost (.refl K)
  have hKWidth := enlargement_chain_high_count (H := H) hChain1
  have hKWidth3 : (K ∩ H).card ≤ 3 := by
    by_cases huK : u ∈ K
    · exact rank_twelve_degree_twelve_containing_set_width_le_three c hH hAlpha hSpokes huH hu12 hK huK
    · have huLost : u ∈ (B ∩ H) \ K := mem_sdiff.mpr ⟨huBH, huK⟩
      have hPos := card_pos.mpr ⟨u, huLost⟩
      omega
  have hKLocal : OrdinaryLocal G K := by
    by_contra hKNot
    obtain ⟨J, hJ, hStep2⟩ := exists_ordinary_enlargement_step hK hKNot
    have hJ11 : J.card = 11 := by rw [hStep2.size, hK10]
    have hLowDrop2 := low_contacts_drop_at_most_one (H := H) v hStep2
    have hAllDrop2 := low_contacts_drop_at_most_one (H := ∅) v hStep2
    simp only [sdiff_empty] at hAllDrop2
    have hJRet : 5 ≤ bareContacts G (J \ H) v := by omega
    have hJAll : 7 ≤ bareContacts G J v := by omega
    have huJ := rank_twelve_eleven_retaining_five_omits_degree_twelve c hH hAlpha hSpokes huH hu12 hvH hJ hJ11 hJRet
    have hChain2 : EnlargementChain B J 2 := .step hStep1.size hStep1.lost (.step hStep2.size hStep2.lost (.refl J))
    have hJWidth := enlargement_chain_high_count (H := H) hChain2
    have huLost : u ∈ (B ∩ H) \ J := mem_sdiff.mpr ⟨huBH, huJ⟩
    have hPos := card_pos.mpr ⟨u, huLost⟩
    exact rank_twelve_no_eleven_five_highs_five_low_seven_total c hH hAlpha hSpokes hvH hJ hJ11
      (by omega) hJRet hJAll
  exact rank_twelve_no_local_ten_three_highs_six_low_eight_total c hH hAlpha hSpokes hvH hK hKLocal hK10
    hKWidth3 hKRet hKAll

open Classical in
/-- In the local bare nine-row of a (9,7) witness, the second high bare
neighbor also has degree twelve and all excess is concentrated at the witness. -/
theorem rank_twelve_nine_seven_second_neighbor_twelve_concentrated
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (huH : u ∈ H) (hu12 : bareDegree G u = 12)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hqH : q ∈ H) (hqu : q ≠ u) (huv : Bare G u v) (hvq : Bare G v q) :
    bareDegree G q = 12 ∧
      (∑ x ∈ univ \ bareRow G v, (bareContacts G (bareRow G v) x - 2)) = 7 := by
  classical
  let B := bareRow G v
  have hB : G.IsIndepSet B := bare_row_independent v
  have hB9 : B.card = 9 := (bare_row_card v).trans hv9
  have hvB : v ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hLocal := rank_twelve_nine_seven_bare_row_local_of_degree_twelve_neighbor
    c hH hAlpha hSpokes huH hu12 hvH hv9 hv7 huv
  change OrdinaryLocal G B at hLocal
  have hFloor : 52 ≤ effective G B := effective_floor_at_local_nine c.fourFree c.no14 hB hLocal hB9
  have hWidth : (B ∩ H).card = 2 := by
    have hCut := (bare_row_cut (G := G) (H := H) v).1
    change (B ∩ H).card + spokes G H v = bareDegree G v at hCut
    omega
  have hvu : Bare G v u := ⟨huv.1.symm, fun ⟨z, hvz, huz⟩ => huv.2 ⟨z, huz, hvz⟩⟩
  have huMem : u ∈ B ∩ H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hvu⟩, huH⟩
  have hqMem : q ∈ B ∩ H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hvq⟩, hqH⟩
  have hPairSub : ({u, q} : Finset (Fin 67)) ⊆ B ∩ H := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact huMem
    · exact hqMem
  have hPairCard : ({u, q} : Finset (Fin 67)).card = 2 := by simp [hqu, Ne.symm hqu]
  have hPair : B ∩ H = {u, q} := by
    symm
    apply eq_of_subset_of_card_le hPairSub
    omega
  have hLow := sum_le_sum (s := B \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter B H
  rw [hB9, hWidth] at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show B ∩ H ⊆ B from inter_subset_left)
  rw [sdiff_inter_self_left, hPair, sum_pair (Ne.symm hqu), hu12] at hPart
  have hCenter : bareContacts G B v = 9 := by
    change (B.filter (Bare G v)).card = 9
    have hEq : B.filter (Bare G v) = B := by
      apply filter_eq_self.mpr
      intro x hx
      exact (mem_filter.mp hx).2
    rw [hEq, hB9]
  have hEx : 7 ≤ ∑ x ∈ univ \ B, (bareContacts G B x - 2) := by
    have h := single_le_sum (s := univ \ B) (f := fun x => bareContacts G B x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvB⟩)
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hB
  change (∑ x ∈ B, bareDegree G x) = effective G B + _ at hRaw
  have hqCap := (bare_degree_le_independence_number G q).trans (le_of_eq hAlpha)
  change bareDegree G q = 12 ∧ (∑ x ∈ univ \ B, (bareContacts G B x - 2)) = 7
  omega

open Classical in
/-- Two degree-twelve highs sharing a (9,7) bare neighbor have at least nine
common seven-spoke high bare neighbors, when the first has positive low spokes. -/
theorem rank_twelve_two_degree_twelve_common_seven_spokes
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (huH : u ∈ H) (hu12 : bareDegree G u = 12)
    (huPos : 0 < spokes G H u) (hvH : v ∈ H) (hv9 : bareDegree G v = 9)
    (hv7 : spokes G H v = 7) (hqH : q ∈ H) (hqu : q ≠ u)
    (huv : Bare G u v) (hvq : Bare G v q) :
    9 ≤ ((H.filter (Bare G u)).filter fun x => Bare G q x ∧ spokes G H x = 7).card := by
  classical
  let P := H.filter (Bare G u)
  let N := H.filter (Bare G q)
  let Bad := P.filter fun x => spokes G H x ≠ 7
  let Good := (N ∩ P) \ Bad
  have hq12 := (rank_twelve_nine_seven_second_neighbor_twelve_concentrated
    c hH hAlpha hSpokes huH hu12 hvH hv9 hv7 hqH hqu huv hvq).1
  have huCap := thirteen_high_twelve_degree_twelve_spokes_le_two c hH hAlpha hSpokes huH hu12
  have hqCap := thirteen_high_twelve_degree_twelve_spokes_le_two c hH hAlpha hSpokes hqH hq12
  have hPcard : P.card + spokes G H u = 12 := by
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    have hCut2 := (bare_row_cut (G := G) (H := H) u).2
    change (bareRow G u ∩ H).card + spokes G H u = bareDegree G u at hCut
    change (bareRow G u ∩ H).card = P.card at hCut2
    omega
  have hNcard : 10 ≤ N.card := by
    have hCut := (bare_row_cut (G := G) (H := H) q).1
    have hCut2 := (bare_row_cut (G := G) (H := H) q).2
    change (bareRow G q ∩ H).card + spokes G H q = bareDegree G q at hCut
    change (bareRow G q ∩ H).card = N.card at hCut2
    omega
  have huq : ¬ G.Adj u q := fun huq => hvq.2 ⟨u, huv.1, huq⟩
  have huNotP : u ∉ P := fun h => (mem_filter.mp h).2.1.ne rfl
  have hqNotP : q ∉ P := fun h => huq (mem_filter.mp h).2.1
  have huOut : u ∈ H \ P := mem_sdiff.mpr ⟨huH, huNotP⟩
  have hqOut : q ∈ H \ P := mem_sdiff.mpr ⟨hqH, hqNotP⟩
  have hOutCard : (H \ P).card = 1 + spokes G H u := by
    have h := card_sdiff_add_card_inter H P
    have hSub : P ⊆ H := filter_subset _ _
    rw [inter_eq_right.mpr hSub, hH] at h
    omega
  have hNoutSub : N \ P ⊆ ((H \ P).erase u).erase q := by
    intro x hx
    have hxN := (mem_sdiff.mp hx).1
    have hxP := (mem_sdiff.mp hx).2
    have hxq := (mem_filter.mp hxN).2.1.ne.symm
    have hxu : x ≠ u := by
      intro e
      subst x
      exact huq (mem_filter.mp hxN).2.1.symm
    exact mem_erase.mpr ⟨hxq, mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨(mem_filter.mp hxN).1, hxP⟩⟩⟩
  have hEraseCard : (((H \ P).erase u).erase q).card + 1 = spokes G H u := by
    have h1 := card_erase_add_one huOut
    have hqAfter : q ∈ (H \ P).erase u := mem_erase.mpr ⟨hqu, hqOut⟩
    have h2 := card_erase_add_one hqAfter
    omega
  have hOutsideBound := card_le_card hNoutSub
  have hNpart := card_sdiff_add_card_inter N P
  have hNinter : 11 - spokes G H u ≤ (N ∩ P).card := by omega
  have hBudget := thirteen_high_twelve_degree_twelve_deficit_budget c hH hAlpha hSpokes huH hu12
  have hProw : bareRow G u ∩ H = P := by
    ext x
    simp only [P, bareRow, mem_filter, mem_inter, mem_univ, true_and]
    tauto
  rw [hProw] at hBudget
  have hBadEach : ∀ x ∈ Bad, 1 ≤ 7 - spokes G H x := by
    intro x hx
    have hxP := (mem_filter.mp hx).1
    have hs := hSpokes x (mem_filter.mp hxP).1
    have hne := (mem_filter.mp hx).2
    omega
  have hBadSum := sum_le_sum hBadEach
  rw [sum_const, smul_eq_mul, mul_one] at hBadSum
  have hBadSub := sum_le_sum_of_subset_of_nonneg (s := Bad) (t := P)
    (f := fun x => 7 - spokes G H x) (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have hBadBound : Bad.card + spokes G H u ≤ 2 := by omega
  have hGoodPart := card_sdiff_add_card_inter (N ∩ P) Bad
  have hGoodBad : ((N ∩ P) ∩ Bad).card ≤ Bad.card := card_le_card inter_subset_right
  have hGood9 : 9 ≤ Good.card := by change 9 ≤ ((N ∩ P) \ Bad).card; omega
  have hGoodSub : Good ⊆ (H.filter (Bare G u)).filter (fun x => Bare G q x ∧ spokes G H x = 7) := by
    intro x hx
    obtain ⟨hxNP, hxBad⟩ := mem_sdiff.mp hx
    obtain ⟨hxN, hxP⟩ := mem_inter.mp hxNP
    have hx7 : spokes G H x = 7 := by
      by_contra hne
      exact hxBad (mem_filter.mpr ⟨hxP, hne⟩)
    exact mem_filter.mpr ⟨hxP, (mem_filter.mp hxN).2, hx7⟩
  exact hGood9.trans (card_le_card hGoodSub)

open Classical in
/-- A seven-spoke high with two distinct high bare neighbors has degree nine. -/
theorem rank_twelve_seven_spokes_two_high_neighbors_degree_nine
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u q x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (huH : u ∈ H) (hqH : q ∈ H) (hqu : q ≠ u)
    (hxH : x ∈ H) (hx7 : spokes G H x = 7) (hux : Bare G u x) (hqx : Bare G q x) :
    bareDegree G x = 9 := by
  classical
  have hxu : Bare G x u := ⟨hux.1.symm, fun ⟨z, hxz, huz⟩ => hux.2 ⟨z, huz, hxz⟩⟩
  have hxq : Bare G x q := ⟨hqx.1.symm, fun ⟨z, hxz, hqz⟩ => hqx.2 ⟨z, hqz, hxz⟩⟩
  have hSub : ({u, q} : Finset (Fin 67)) ⊆ H.filter (Bare G x) := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact mem_filter.mpr ⟨huH, hxu⟩
    · exact mem_filter.mpr ⟨hqH, hxq⟩
  have hPair : ({u, q} : Finset (Fin 67)).card = 2 := by simp [Ne.symm hqu]
  have hHigh := card_le_card hSub
  rw [hPair] at hHigh
  change 2 ≤ bareContacts G H x at hHigh
  have hCut := (bare_row_cut (G := G) (H := H) x).1
  have hCut2 := (bare_row_cut (G := G) (H := H) x).2
  change (bareRow G x ∩ H).card + spokes G H x = bareDegree G x at hCut
  change (bareRow G x ∩ H).card = bareContacts G H x at hCut2
  have hb := (bare_degree_le_independence_number G x).trans (le_of_eq hAlpha)
  by_contra hNe
  have hCases : bareDegree G x = 10 ∨ bareDegree G x = 11 ∨ bareDegree G x = 12 := by omega
  rcases hCases with h10 | h11 | h12
  · have h := rank_twelve_grade_ten_spokes_le_six c hH hAlpha hSpokes hxH h10
    omega
  · exact thirteen_high_twelve_no_eleven_seven c hH hAlpha hSpokes hxH h11 hx7
  · have h := thirteen_high_twelve_degree_twelve_spokes_le_two c hH hAlpha hSpokes hxH h12
    omega

#print axioms rank_twelve_seven_spokes_two_high_neighbors_degree_nine
#print axioms rank_twelve_two_degree_twelve_common_seven_spokes
#print axioms rank_twelve_nine_seven_second_neighbor_twelve_concentrated
#print axioms rank_twelve_degree_twelve_containing_set_width_le_three
#print axioms rank_twelve_nine_seven_bare_row_local_of_degree_twelve_neighbor
#print axioms rank_twelve_no_local_ten_three_highs_six_low_eight_total
#print axioms rank_twelve_no_eleven_five_highs_five_low_seven_total
#print axioms rank_twelve_no_eight_twice_grade_deficit_bound
#print axioms rank_twelve_eleven_retaining_five_deficit_le_two
#print axioms rank_twelve_eleven_retaining_five_omits_degree_twelve
end Erdos151.Order67
