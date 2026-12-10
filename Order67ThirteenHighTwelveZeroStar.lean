import Order67ThirteenHighTwelvePositiveDegreeTwelve

/-! Structural reduction of the remaining zero-spoke degree-twelve case. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
/-- A zero-spoke degree-twelve high has every other high as a bare neighbor;
there are no edges between those twelve leaves. -/
theorem rank_twelve_degree_twelve_zero_spoke_high_star
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (hH : H.card = 13) (huH : u ∈ H) (hu12 : bareDegree G u = 12) (hu0 : spokes G H u = 0) :
    (∀ v ∈ H, v ≠ u → Bare G u v) ∧
      (∀ v ∈ H, v ≠ u → ∀ w ∈ H, w ≠ u → ¬ G.Adj v w) := by
  classical
  let B := bareRow G u
  have hWidth : (B ∩ H).card = 12 := by
    have h := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at h
    omega
  have hSub : B ∩ H ⊆ H.erase u := by
    intro v hv
    have hvB := (mem_inter.mp hv).1
    exact mem_erase.mpr ⟨(mem_filter.mp hvB).2.1.ne.symm, (mem_inter.mp hv).2⟩
  have hErase : (H.erase u).card = 12 := by rw [card_erase_of_mem huH, hH]
  have hEq : B ∩ H = H.erase u := eq_of_subset_of_card_le hSub (by omega)
  have hBare : ∀ v ∈ H, v ≠ u → Bare G u v := by
    intro v hv hvu
    have hvB : v ∈ B ∩ H := by rw [hEq]; exact mem_erase.mpr ⟨hvu, hv⟩
    exact (mem_filter.mp (mem_inter.mp hvB).1).2
  refine ⟨hBare, ?_⟩
  intro v hv hvu w hw hwu hvw
  exact (hBare v hv hvu).2 ⟨w, (hBare w hw hwu).1.symm, hvw.symm⟩

open Classical in
/-- In the zero-spoke star, any independent set containing its center has at
most one high vertex. -/
theorem rank_twelve_zero_spoke_star_containing_width_le_one
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (hH : H.card = 13) (huH : u ∈ H) (hu12 : bareDegree G u = 12) (hu0 : spokes G H u = 0)
    (hI : G.IsIndepSet I) (huI : u ∈ I) : (I ∩ H).card ≤ 1 := by
  have hStar := (rank_twelve_degree_twelve_zero_spoke_high_star hH huH hu12 hu0).1
  have hSub : I ∩ H ⊆ {u} := by
    intro v hv
    have hvI := (mem_inter.mp hv).1
    have hvH := (mem_inter.mp hv).2
    have heq : v = u := by
      by_contra hne
      have hadj := (hStar v hvH hne).1
      exact hI huI hvI hadj.ne hadj
    simpa [heq]
  have h := card_le_card hSub
  simpa using h

open Classical in
/-- Away from the center of the high star, only that center can receive high
bare crossings, giving the effective cap 5n + 2t + 2. -/
theorem rank_twelve_zero_star_omitted_effective_cap
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7)
    (huH : u ∈ H) (hu12 : bareDegree G u = 12) (hu0 : spokes G H u = 0)
    (hI : G.IsIndepSet I) (huI : u ∉ I) :
    effective G I ≤ 5 * I.card + 2 * (I ∩ H).card + 2 := by
  classical
  let S := I ∩ H
  let Y := H \ I
  have hStar := (rank_twelve_degree_twelve_zero_spoke_high_star hH huH hu12 hu0).2
  have hCap := effective_sum_le_capped_high_contacts (H := H) hI
  change effective G I ≤ (∑ x ∈ I \ H, bareDegree G x) +
    (∑ x ∈ S, spokes G H x) + ∑ y ∈ Y, min (bareContacts G S y) 2 at hCap
  have hLow := sum_le_sum (s := I \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hHigh := sum_le_sum (s := S) (fun x hx => hSpokes x (mem_inter.mp hx).2)
  rw [sum_const, smul_eq_mul] at hHigh
  have huY : u ∈ Y := mem_sdiff.mpr ⟨huH, huI⟩
  have hAt (y : Fin 67) (hy : y ∈ Y) :
      min (bareContacts G S y) 2 ≤ if y = u then 2 else 0 := by
    by_cases hyu : y = u
    · simp [hyu]
    · have hZero : bareContacts G S y = 0 := by
        unfold bareContacts
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hxS := (mem_filter.mp hx).1
        have hyx := (mem_filter.mp hx).2.1
        have hxu : x ≠ u := fun e => huI (e ▸ (mem_inter.mp hxS).1)
        exact hStar y (mem_sdiff.mp hy).1 hyu x (mem_inter.mp hxS).2 hxu hyx
      simp [hyu, hZero]
  have hSum := sum_le_sum hAt
  have hIte : (∑ y ∈ Y, (if y = u then 2 else 0 : ℕ)) = 2 := by
    simp [huY]
  rw [hIte] at hSum
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hCards
  change effective G I ≤ 5 * I.card + 2 * S.card + 2
  omega

open Classical in
/-- Any independent set containing the star center has raw sum at most 5n+7. -/
theorem rank_twelve_zero_star_center_raw_cap
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (huH : u ∈ H) (hu12 : bareDegree G u = 12) (hu0 : spokes G H u = 0)
    (hI : G.IsIndepSet I) (huI : u ∈ I) :
    (∑ x ∈ I, bareDegree G x) ≤ 5 * I.card + 7 := by
  have hWidth := rank_twelve_zero_spoke_star_containing_width_le_one hH huH hu12 hu0 hI huI
  have hCap := independent_bare_sum_high_low_cap c.lowGrade (I := I) (r := 12)
    (fun x _ => (bare_degree_le_independence_number G x).trans (le_of_eq hAlpha))
  have hCards := card_sdiff_add_card_inter I H
  omega

open Classical in
/-- A maximum twelve-set in the zero-spoke star has at least eleven highs. -/
theorem rank_twelve_zero_star_no_max_twelve_width_ten
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7)
    (huH : u ∈ H) (hu12 : bareDegree G u = 12) (hu0 : spokes G H u = 0)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12) (hWidth : (I ∩ H).card ≤ 10) : False := by
  have hLocal := ordinary_local_of_maximum_independent hI (hI12.trans hAlpha.symm)
  have hFloor : 84 ≤ effective G I := effective_floor_at_local_twelve c.fourFree c.no14 hI hLocal hI12
  by_cases huI : u ∈ I
  · have hRawCap := rank_twelve_zero_star_center_raw_cap c hH hAlpha huH hu12 hu0 hI huI
    have hRaw := bareDegree_sum_eq_effective_add_excess hI
    change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
    omega
  · have hCap := rank_twelve_zero_star_omitted_effective_cap c hH hSpokes huH hu12 hu0 hI huI
    omega

open Classical in
/-- The zero-spoke star has no independent eleven-set with at most eight highs. -/
theorem rank_twelve_zero_star_no_eleven_width_eight
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7)
    (huH : u ∈ H) (hu12 : bareDegree G u = 12) (hu0 : spokes G H u = 0)
    (hI : G.IsIndepSet I) (hI11 : I.card = 11) (hWidth : (I ∩ H).card ≤ 8) : False := by
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
    have hJ12 : J.card = 12 := by rw [hStep.size, hI11]
    have hChain : EnlargementChain I J 1 := .step hStep.size hStep.lost (.refl J)
    have hJWidth := enlargement_chain_high_count (H := H) hChain
    exact rank_twelve_zero_star_no_max_twelve_width_ten c hH hAlpha hSpokes huH hu12 hu0 hJ hJ12 (by omega)
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  by_cases huI : u ∈ I
  · have hRawCap := rank_twelve_zero_star_center_raw_cap c hH hAlpha huH hu12 hu0 hI huI
    have hRaw := bareDegree_sum_eq_effective_add_excess hI
    change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
    omega
  · have hCap := rank_twelve_zero_star_omitted_effective_cap c hH hSpokes huH hu12 hu0 hI huI
    omega

open Classical in
/-- The zero-spoke star has no independent ten-set with at most five highs. -/
theorem rank_twelve_zero_star_no_ten_width_five
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7)
    (huH : u ∈ H) (hu12 : bareDegree G u = 12) (hu0 : spokes G H u = 0)
    (hI : G.IsIndepSet I) (hI10 : I.card = 10) (hWidth : (I ∩ H).card ≤ 5) : False := by
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
    have hJ11 : J.card = 11 := by rw [hStep.size, hI10]
    have hChain : EnlargementChain I J 1 := .step hStep.size hStep.lost (.refl J)
    have hJWidth := enlargement_chain_high_count (H := H) hChain
    exact rank_twelve_zero_star_no_eleven_width_eight c hH hAlpha hSpokes huH hu12 hu0 hJ hJ11 (by omega)
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  by_cases huI : u ∈ I
  · have hRawCap := rank_twelve_zero_star_center_raw_cap c hH hAlpha huH hu12 hu0 hI huI
    have hRaw := bareDegree_sum_eq_effective_add_excess hI
    change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
    omega
  · have hCap := rank_twelve_zero_star_omitted_effective_cap c hH hSpokes huH hu12 hu0 hI huI
    omega

open Classical in
/-- The star excludes a nine-set of width at most two retaining six bare
contacts at any omitted center. -/
theorem rank_twelve_zero_star_no_nine_width_two_retaining_six
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7)
    (huH : u ∈ H) (hu12 : bareDegree G u = 12) (hu0 : spokes G H u = 0)
    (hI : G.IsIndepSet I) (hI9 : I.card = 9) (hWidth : (I ∩ H).card ≤ 2)
    (hvI : v ∉ I) (hRet : 6 ≤ bareContacts G I v) : False := by
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
    have hJ10 : J.card = 10 := by rw [hStep.size, hI9]
    have hChain : EnlargementChain I J 1 := .step hStep.size hStep.lost (.refl J)
    have hJWidth := enlargement_chain_high_count (H := H) hChain
    exact rank_twelve_zero_star_no_ten_width_five c hH hAlpha hSpokes huH hu12 hu0 hJ hJ10 (by omega)
  have hFloor : 52 ≤ effective G I := effective_floor_at_local_nine c.fourFree c.no14 hI hLocal hI9
  by_cases huI : u ∈ I
  · have hRawCap := rank_twelve_zero_star_center_raw_cap c hH hAlpha huH hu12 hu0 hI huI
    have hEx : 4 ≤ ∑ x ∈ univ \ I, (bareContacts G I x - 2) := by
      have h := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
        (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvI⟩)
      omega
    have hRaw := bareDegree_sum_eq_effective_add_excess hI
    change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
    omega
  · have hCap := rank_twelve_zero_star_omitted_effective_cap c hH hSpokes huH hu12 hu0 hI huI
    omega

#print axioms rank_twelve_zero_star_no_max_twelve_width_ten
#print axioms rank_twelve_zero_star_no_eleven_width_eight
#print axioms rank_twelve_zero_star_no_ten_width_five
#print axioms rank_twelve_zero_star_no_nine_width_two_retaining_six
#print axioms rank_twelve_zero_star_omitted_effective_cap
#print axioms rank_twelve_zero_star_center_raw_cap
#print axioms rank_twelve_degree_twelve_zero_spoke_high_star
#print axioms rank_twelve_zero_spoke_star_containing_width_le_one
end Erdos151.Order67
