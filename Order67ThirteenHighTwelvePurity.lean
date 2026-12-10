import Order67ThirteenHighTwelveZeroStar

/-! Purity of high-grade types at rank twelve without eight-spoke highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open TwelveHighUpper (bare_row_card bare_row_independent)

open Classical in
/-- A degree-eleven high with at least three low spokes is pure. -/
theorem rank_twelve_grade_eleven_three_spokes_pure
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (huH : u ∈ H)
    (hu11 : bareDegree G u = 11) (hu3 : 3 ≤ spokes G H u) :
    ∀ v, G.Adj u v → Bare G u v := by
  classical
  let B := bareRow G u
  have hB : G.IsIndepSet B := bare_row_independent u
  have hB11 : B.card = 11 := (bare_row_card u).trans hu11
  have hRet : bareContacts G (B \ H) u = spokes G H u := by
    unfold bareContacts spokes ElevenHighThirteen.lows
    congr 1
    ext x
    simp only [B, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
    tauto
  intro v huv
  by_contra hNot
  have hvB : v ∉ B := fun h => hNot (mem_filter.mp h).2
  have hMiss : ∀ x ∈ B, ¬ G.Adj v x := by
    intro x hx hvx
    exact (mem_filter.mp hx).2.2 ⟨v, huv.symm, hvx⟩
  let I := insert v B
  have hI : G.IsIndepSet I := indep_insert_of_misses hB hMiss
  have hI12 : I.card = 12 := by dsimp [I]; rw [card_insert_of_notMem hvB, hB11]
  have hKeep : 3 ≤ bareContacts G (I \ H) u := by
    have hSub : B \ H ⊆ I \ H := by
      intro x hx
      exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
    have h := card_le_card (filter_subset_filter (Bare G u) hSub)
    change bareContacts G (B \ H) u ≤ bareContacts G (I \ H) u at h
    omega
  have huI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hCap := thirteen_high_twelve_retained_contacts_le_two c hH hAlpha hSpokes hI hI12
    (mem_sdiff.mpr ⟨huH, huI⟩)
  omega

open Classical in
/-- An eleven-set with six or fewer highs cannot retain five low and ten total
bare contacts to a high. -/
theorem rank_twelve_no_eleven_six_highs_five_low_ten_total
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (huH : u ∈ H)
    (hI : G.IsIndepSet I) (hI11 : I.card = 11) (hWidth : (I ∩ H).card ≤ 6)
    (hRet : 5 ≤ bareContacts G (I \ H) u) (hTotal : 10 ≤ bareContacts G I u) : False := by
  have huI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hLocal : OrdinaryLocal G I :=
    retained_contacts_local_of_successor_cap huH hI (k := 2) (by omega)
      (fun J hJ hJsize huJ => thirteen_high_twelve_retained_contacts_le_two c hH hAlpha
        hSpokes hJ (by omega) huJ)
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  have hDelta := rank_twelve_eleven_retaining_five_deficit_le_two c hH hAlpha hSpokes huH hI hI11 hRet
  have hUpper := rank_twelve_no_eight_raw_deficit_bound (I := I) c hH hAlpha hSpokes
  rw [hI11] at hUpper
  have hEx : 8 ≤ ∑ w ∈ univ \ I, (bareContacts G I w - 2) := by
    have h := single_le_sum (s := univ \ I) (f := fun w => bareContacts G I w - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ w ∈ I, bareDegree G w) = effective G I + _ at hRaw
  omega

open Classical in
/-- Degree-ten highs with five or six low spokes are pure. -/
theorem rank_twelve_grade_ten_five_spokes_pure
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (huH : u ∈ H)
    (hu10 : bareDegree G u = 10) (hu5 : 5 ≤ spokes G H u) :
    ∀ v, G.Adj u v → Bare G u v := by
  classical
  let B := bareRow G u
  have hB : G.IsIndepSet B := bare_row_independent u
  have hB10 : B.card = 10 := (bare_row_card u).trans hu10
  have hBWidth : (B ∩ H).card ≤ 5 := by
    have h := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at h
    omega
  have hRet : bareContacts G (B \ H) u = spokes G H u := by
    unfold bareContacts spokes ElevenHighThirteen.lows
    congr 1
    ext x
    simp only [B, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
    tauto
  have hAll : bareContacts G B u = 10 := by
    change (B.filter (Bare G u)).card = 10
    have hEq : B.filter (Bare G u) = B := by
      apply filter_eq_self.mpr
      intro x hx
      exact (mem_filter.mp hx).2
    rw [hEq, hB10]
  intro v huv
  by_contra hNot
  have hvB : v ∉ B := fun h => hNot (mem_filter.mp h).2
  have hMiss : ∀ x ∈ B, ¬ G.Adj v x := by
    intro x hx hvx
    exact (mem_filter.mp hx).2.2 ⟨v, huv.symm, hvx⟩
  let I := insert v B
  have hI : G.IsIndepSet I := indep_insert_of_misses hB hMiss
  have hI11 : I.card = 11 := by dsimp [I]; rw [card_insert_of_notMem hvB, hB10]
  have hWidth : (I ∩ H).card ≤ 6 := by
    have hSub : I ∩ H ⊆ insert v (B ∩ H) := by
      intro x hx
      rcases mem_insert.mp (mem_inter.mp hx).1 with rfl | hxB
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hxB, (mem_inter.mp hx).2⟩)
    have h := card_le_card hSub
    have hc := card_insert_le v (B ∩ H)
    omega
  have hKeep : 5 ≤ bareContacts G (I \ H) u := by
    have hSub : B \ H ⊆ I \ H := by
      intro x hx
      exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
    have h := card_le_card (filter_subset_filter (Bare G u) hSub)
    change bareContacts G (B \ H) u ≤ bareContacts G (I \ H) u at h
    omega
  have hTotal : 10 ≤ bareContacts G I u := by
    have h := card_le_card (filter_subset_filter (Bare G u) (subset_insert v B))
    change bareContacts G B u ≤ bareContacts G I u at h
    omega
  exact rank_twelve_no_eleven_six_highs_five_low_ten_total c hH hAlpha hSpokes huH hI hI11
    hWidth hKeep hTotal

#print axioms rank_twelve_no_eleven_six_highs_five_low_ten_total
#print axioms rank_twelve_grade_ten_five_spokes_pure
#print axioms rank_twelve_grade_eleven_three_spokes_pure
end Erdos151.Order67
