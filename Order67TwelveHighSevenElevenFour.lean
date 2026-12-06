import Order67TwelveHighSevenNineProfile

/-! Eliminate a bare-degree-eleven four-spoke hub in the twelve-high seven-spoke branch. -/
namespace Erdos151.Order67.TwelveHighUpper

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective bare_chain_retained_spoke_count retained_center_contact
  bare_grade_spoke_split)
open ManyHigh (bareRow bare_row_cut)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

private theorem bare_symm_eleven_four {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨z, hzy, hzx⟩ => h.2 ⟨z, hzx, hzy⟩⟩

open Classical in
private theorem local_eleven_of_retaining_two
    (hNoTwelve : ∀ {I : Finset (Fin 67)} {u : Fin 67}, G.IsIndepSet I → I.card = 12 →
      u ∈ H \ I → 1 ≤ bareContacts G (I \ H) u → False)
    {I : Finset (Fin 67)} {u : Fin 67} (hu : u ∈ H)
    (hI : G.IsIndepSet I) (hI11 : I.card = 11)
    (hKeep : 2 ≤ bareContacts G (I \ H) u) : OrdinaryLocal G I := by
  by_contra hNot
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
  have hJ12 : J.card = 12 := by rw [hStep.size, hI11]
  have hRetain := low_contacts_drop_at_most_one (H := H) u hStep
  have huJ := omitted_of_positive_low_contacts (H := H) hJ
    (by omega : 0 < bareContacts G (J \ H) u)
  exact hNoTwelve hJ hJ12 (mem_sdiff.mpr ⟨hu, huJ⟩) (by omega)

open Classical in
theorem Context.no_eight_eleven_spokes_le_three (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7) (hTop : ∀ v ∈ H, bareDegree G v ≤ 11)
    (hSeven : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 9)
    (hTen : ∀ v ∈ H, bareDegree G v = 10 → spokes G H v ≤ 5)
    (hEleven : ∀ v ∈ H, bareDegree G v = 11 → spokes G H v ≤ 4)
    (hNoTwelve : ∀ {I : Finset (Fin 67)} {u : Fin 67}, G.IsIndepSet I → I.card = 12 →
      u ∈ H \ I → 1 ≤ bareContacts G (I \ H) u → False)
    {q : Fin 67} (hq : q ∈ H) (hq11 : bareDegree G q = 11) : spokes G H q ≤ 3 := by
  by_contra! hBig
  have hq4 : spokes G H q = 4 := le_antisymm (hEleven q hq hq11) hBig
  let B := bareRow G q
  let S := B ∩ H
  let W := (H \ B).erase q
  have hB : G.IsIndepSet B := bare_row_independent q
  have hB11 : B.card = 11 := hq11
  have hqB : q ∉ B := fun h => G.irrefl (mem_filter.mp h).2.1
  have hBKeep := bare_row_low_contacts (G := G) (H := H) (u := q)
  change spokes G H q ≤ bareContacts G (B \ H) q at hBKeep
  have hBLocal := local_eleven_of_retaining_two hNoTwelve hq hB hB11
    (by omega : 2 ≤ bareContacts G (B \ H) q)
  obtain ⟨hS7, hW4, hSGrade, ⟨p, hpS, hp7⟩, hShort, hContacts⟩ :=
    c.eleven_four_bare_row_profile hSpokes hTop hTen hEleven hq hq11 hq4 hBLocal
  change S.card = 7 at hS7
  change W.card = 4 at hW4
  change (∑ w ∈ W, (2 - bareContacts G S w)) ≤ 1 at hShort
  have hpH := (mem_inter.mp hpS).2
  have hp9 := (hSGrade p hpS).1
  have hpq : Bare G p q := bare_symm_eleven_four (mem_filter.mp (mem_inter.mp hpS).1).2
  let A := bareRow G p
  have hA : G.IsIndepSet A := bare_row_independent p
  have hA9 : A.card = 9 := hp9
  have hpA : p ∉ A := fun h => G.irrefl (mem_filter.mp h).2.1
  have hqA : q ∈ A ∩ H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hpq⟩, hq⟩
  have hAWidth : (A ∩ H).card = 2 := by
    have hCut := (bare_row_cut (G := G) (H := H) p).1
    change (A ∩ H).card + spokes G H p = bareDegree G p at hCut
    omega
  have hNotA : ¬ OrdinaryLocal G A := by
    intro hLocal
    have hFloor : 52 ≤ effective G A := effective_floor_at_local_nine c.many.fourFree c.many.no14 hA hLocal hA9
    have hRaw := independent_bare_sum_high_low_cap c.many.lowGrade (I := A)
      (fun v hv => hTop v (mem_inter.mp hv).2)
    have hPart := card_sdiff_add_card_inter A H
    have hCenter := centered_raw_bound hA hpA
    have hExact : bareContacts G A p = 9 := by
      have hAll (v : Fin 67) (hv : v ∈ A) : Bare G p v := (mem_filter.mp hv).2
      change (A.filter (Bare G p)).card = 9
      rw [filter_eq_self.mpr hAll, hA9]
    omega
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hA hNotA
  have hJ10 : J.card = 10 := by rw [hStep.size, hA9]
  have hChain : EnlargementChain A J 1 := .step hStep.size hStep.lost (.refl J)
  have hJLocal : OrdinaryLocal G J := by
    by_contra hNot
    obtain ⟨I, hI, hNext⟩ := exists_ordinary_enlargement_step hJ hNot
    have hI11 : I.card = 11 := by rw [hNext.size, hJ10]
    have hLong : EnlargementChain A I 2 :=
      .step hStep.size hStep.lost (.step hNext.size hNext.lost (.refl I))
    obtain ⟨_, hKeep⟩ := bare_chain_retained_spoke_count (H := H) hI hLong (by omega)
    have hILocal := local_eleven_of_retaining_two hNoTwelve hpH hI hI11
      (by omega : 2 ≤ bareContacts G (I \ H) p)
    obtain ⟨hOld, _, hGrades, _⟩ :=
      c.nine_seven_local_eleven_profile hSpokes hSeven hpH hp9 hp7 hI hILocal hLong
    have hq9 := (hGrades q (mem_inter.mpr ⟨hOld hqA, hq⟩)).1
    omega
  obtain ⟨hRetainQ, _, _, hHasTen, hProfiles, _⟩ :=
    c.nine_seven_local_ten_profile hSpokes hTop hTen hEleven hpH hp9 hp7 hJ hJLocal hChain
  obtain ⟨r, hr⟩ := card_pos.mp (show 0 < ((J ∩ H).filter fun v => bareDegree G v = 10).card by omega)
  obtain ⟨hrJH, hr10⟩ := mem_filter.mp hr
  obtain ⟨hrJ, hrH⟩ := mem_inter.mp hrJH
  have hr5 : spokes G H r = 5 := by
    rcases hProfiles r hrJH with h | h | h <;> omega
  have hqJ := hRetainQ hqA
  have hrq : r ≠ q := by intro e; rw [e, hq11] at hr10; omega
  have hrB : r ∉ B := fun h =>
    let hEdge := (mem_filter.mp h).2.1
    hJ hqJ hrJ hEdge.ne hEdge
  have hrW : r ∈ W := mem_erase.mpr ⟨hrq, mem_sdiff.mpr ⟨hrH, hrB⟩⟩
  let R := bareRow G r
  let F := R ∩ H
  let W₀ := W.erase r
  have hR10 : R.card = 10 := hr10
  have hR : G.IsIndepSet R := bare_row_independent r
  have hrR : r ∉ R := fun h => G.irrefl (mem_filter.mp h).2.1
  have hF5 : F.card = 5 := by
    have hCut := (bare_row_cut (G := G) (H := H) r).1
    change F.card + spokes G H r = bareDegree G r at hCut
    omega
  have hW₀3 : W₀.card = 3 := by rw [card_erase_of_mem hrW, hW4]
  have hqR : q ∉ R := fun h =>
    let hEdge := (mem_filter.mp h).2.1
    hJ hrJ hqJ hEdge.ne hEdge
  have hPartition (v : Fin 67) (hvH : v ∈ H) (hvq : v ≠ q) (hvr : v ≠ r) :
      v ∈ S ∪ W₀ := by
    by_cases hvB : v ∈ B
    · exact mem_union_left _ (mem_inter.mpr ⟨hvB, hvH⟩)
    · exact mem_union_right _ (mem_erase.mpr ⟨hvr, mem_erase.mpr ⟨hvq, mem_sdiff.mpr ⟨hvH, hvB⟩⟩⟩)
  have hFPart : F ⊆ S ∪ W₀ := fun v hv => hPartition v (mem_inter.mp hv).2
    (fun h => hqR (h ▸ (mem_inter.mp hv).1))
    (fun h => hrR (h ▸ (mem_inter.mp hv).1))
  have hFS : F ∩ S = S.filter (Bare G r) := by
    ext v
    simp [F, S, R, bareRow] <;> tauto
  have hF2 : (F ∩ S).card ≤ 2 := by
    rw [hFS]
    exact hContacts r hrW
  have hFMinus : F \ S = W₀ := by
    apply eq_of_subset_of_card_le
    · intro v hv
      exact (mem_union.mp (hFPart (mem_sdiff.mp hv).1)).resolve_left (mem_sdiff.mp hv).2
    · have hCut := card_sdiff_add_card_inter F S
      omega
  have hWIn : W₀ ⊆ F := hFMinus ▸ sdiff_subset
  have hFGrade (v : Fin 67) (hv : v ∈ F) : bareDegree G v ≤ 9 := by
    rcases mem_union.mp (hFPart hv) with hvS | hvW
    · exact (hSGrade v hvS).1.le
    · have hvH := (mem_inter.mp hv).2
      have hvNotB := (mem_sdiff.mp (mem_of_mem_erase (mem_of_mem_erase hvW))).2
      have hSub : H.filter (Bare G v) ⊆ insert r (S.filter (Bare G v)) := by
        intro z hz
        obtain ⟨hzH, hvz⟩ := mem_filter.mp hz
        by_cases hzr : z = r
        · exact mem_insert.mpr (Or.inl hzr)
        · have hzq : z ≠ q := by
            intro e
            subst z
            exact hvNotB (mem_filter.mpr ⟨mem_univ _, bare_symm_eleven_four hvz⟩)
          rcases mem_union.mp (hPartition z hzH hzq hzr) with hzS | hzW
          · exact mem_insert_of_mem (mem_filter.mpr ⟨hzS, hvz⟩)
          · exact (hR (mem_inter.mp hv).1 (mem_inter.mp (hWIn hzW)).1 hvz.1.ne hvz.1).elim
      have hDeg3 := (card_le_card hSub).trans (card_insert_le r (S.filter (Bare G v)))
      change bareContacts G H v ≤ bareContacts G S v + 1 at hDeg3
      have hDeg2 := hContacts v (mem_of_mem_erase hvW)
      change bareContacts G S v ≤ 2 at hDeg2
      have hCut := bare_grade_spoke_split (G := G) (H := H) v
      have hSpoke := hSpokes v hvH
      have hCap := hTop v hvH
      by_contra! hMany
      by_cases h10 : bareDegree G v = 10
      · have := hTen v hvH h10
        omega
      · have h11 : bareDegree G v = 11 := by omega
        have := hEleven v hvH h11
        omega
  have hNotR : ¬ OrdinaryLocal G R := by
    intro hLocal
    have hFloor : 63 ≤ effective G R := effective_floor_at_local_ten c.many.fourFree c.many.no14 hR hLocal hR10
    have hRaw := independent_bare_sum_high_low_cap c.many.lowGrade (I := R) hFGrade
    have hPart := card_sdiff_add_card_inter R H
    change (R \ H).card + F.card = R.card at hPart
    change _ ≤ 5 * (R \ H).card + 9 * F.card at hRaw
    have hCenter := centered_raw_bound hR hrR
    have hExact : bareContacts G R r = 10 := by
      have hAll (v : Fin 67) (hv : v ∈ R) : Bare G r v := (mem_filter.mp hv).2
      change (R.filter (Bare G r)).card = 10
      rw [filter_eq_self.mpr hAll, hR10]
    omega
  obtain ⟨I, hI, hNext⟩ := exists_ordinary_enlargement_step hR hNotR
  let U := I ∩ H
  have hI11 : I.card = 11 := by rw [hNext.size, hR10]
  have hLast : EnlargementChain R I 1 := .step hNext.size hNext.lost (.refl I)
  obtain ⟨hrI, hKeep⟩ := bare_chain_retained_spoke_count (H := H) hI hLast (by omega)
  have hLocal := local_eleven_of_retaining_two hNoTwelve hrH hI hI11
    (by omega : 2 ≤ bareContacts G (I \ H) r)
  have hOldR (v : Fin 67) (hv : v ∈ R) : Bare G r v := (mem_filter.mp hv).2
  have hRetain := (retained_center_contact hOldR hI hLast (by omega)).2
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.many.fourFree c.many.no14 hI hLocal hI11
  have hMark := c.no_eight_marked_budget hSpokes hI (mem_sdiff.mpr ⟨hrH, hrI⟩)
  have hLoss : sevenSpokeLoss G H I ≤ 1 := by omega
  have hRawPre : (∑ v ∈ U, bareDegree G v) ≤ 9 * U.card + sevenSpokeLoss G H I := by
    have hEach (v : Fin 67) (hv : v ∈ U) : bareDegree G v ≤ 9 + (7 - spokes G H v) := by
      have hvH := (mem_inter.mp hv).2
      have hCap := hTop v hvH
      by_cases h10 : bareDegree G v = 10
      · have := hTen v hvH h10
        omega
      · by_cases h11 : bareDegree G v = 11
        · have := hEleven v hvH h11
          omega
        · omega
    have hSum := sum_le_sum (s := U) hEach
    rw [sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_comm U.card 9] at hSum
    exact hSum
  have hRaw := c.many.raw_partition_bound I
  change _ ≤ 5 * (I \ H).card + ∑ v ∈ U, bareDegree G v at hRaw
  have hPart := card_sdiff_add_card_inter I H
  change (I \ H).card + U.card = I.card at hPart
  have hCenter := centered_raw_bound hI hrI
  have hGrowth := enlargement_chain_high_count (H := H) hLast
  change U.card + (F \ I).card ≤ F.card + 2 * 1 at hGrowth
  have hU7 : U.card = 7 := by omega
  have hFIn : F ⊆ I := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
  have hqI : q ∉ I := by
    intro hqI
    have hDiff := card_sdiff_add_card_inter F S
    rw [hFMinus] at hDiff
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (F ∩ S).card by omega)
    have hEdge := (mem_filter.mp (mem_inter.mp (mem_inter.mp hv).2).1).2.1
    exact hI hqI (hFIn (mem_inter.mp hv).1) hEdge.ne hEdge
  have hUPart : U ⊆ S ∪ W₀ := fun v hv => hPartition v (mem_inter.mp hv).2
    (fun h => hqI (h ▸ (mem_inter.mp hv).1))
    (fun h => hrI (h ▸ (mem_inter.mp hv).1))
  have hU4 : 4 ≤ (U ∩ S).card := by
    have hOther := card_le_card (show U \ S ⊆ W₀ from fun v hv =>
      (mem_union.mp (hUPart (mem_sdiff.mp hv).1)).resolve_left (mem_sdiff.mp hv).2)
    have hPart := card_sdiff_add_card_inter U S
    omega
  have hQCenter : 4 ≤ bareContacts G I q := by
    have hSub : U ∩ S ⊆ I.filter (Bare G q) := fun v hv =>
      mem_filter.mpr ⟨(mem_inter.mp (mem_inter.mp hv).1).1,
        (mem_filter.mp (mem_inter.mp (mem_inter.mp hv).2).1).2⟩
    exact hU4.trans (card_le_card hSub)
  have hCharged : 9 ≤ ∑ v ∈ univ \ I, (bareContacts G I v - 2) := by
    have hPair : insert r ({q} : Finset (Fin 67)) ⊆ univ \ I := by
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact mem_sdiff.mpr ⟨mem_univ _, hrI⟩
      · rw [mem_singleton.mp hv]
        exact mem_sdiff.mpr ⟨mem_univ _, hqI⟩
    have hSum := sum_le_sum_of_subset_of_nonneg (f := fun v => bareContacts G I v - 2)
      hPair (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert (by simpa using hrq : r ∉ ({q} : Finset (Fin 67))), sum_singleton] at hSum
    omega
  have hExact := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hExact
  have hGrades (v : Fin 67) (hv : v ∈ U) : bareDegree G v = 9 := by
    have hCap (x : Fin 67) (hx : x ∈ U) : bareDegree G x ≤ 9 := by
      rcases mem_union.mp (hUPart hx) with hxS | hxW
      · exact (hSGrade x hxS).1.le
      · exact hFGrade x (hWIn hxW)
    by_contra hNot
    have hLt := lt_of_le_of_ne (hCap v hv) hNot
    have hStrict : (∑ v ∈ U, bareDegree G v) < 63 := by
      simpa [hU7] using sum_lt_sum (s := U) hCap ⟨v, hv, hLt⟩
    omega
  have hWU : W₀ ⊆ U := fun v hv => mem_inter.mpr ⟨hFIn (hWIn hv), (mem_inter.mp (hWIn hv)).2⟩
  have hAt (v : Fin 67) (hv : v ∈ W₀) :
      1 ≤ (7 - spokes G H v) + (2 - bareContacts G S v) := by
    have hvU := hWU hv
    have hvH := (mem_inter.mp hvU).2
    have hSpoke := hSpokes v hvH
    have hCut := bare_grade_spoke_split (G := G) (H := H) v
    have hNine := hGrades v hvU
    have hSub : insert r (S.filter (Bare G v)) ⊆ H.filter (Bare G v) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨hrH, bare_symm_eleven_four (mem_filter.mp (mem_inter.mp (hWIn hv)).1).2⟩
      · exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hx).1).2, (mem_filter.mp hx).2⟩
    have hrNot : r ∉ S.filter (Bare G v) :=
      fun h => hrB (mem_inter.mp (mem_filter.mp h).1).1
    have hContact := card_le_card hSub
    rw [card_insert_of_notMem hrNot] at hContact
    change bareContacts G S v + 1 ≤ bareContacts G H v at hContact
    omega
  have hTotal := sum_le_sum (s := W₀) hAt
  rw [sum_add_distrib, sum_const, smul_eq_mul, hW₀3] at hTotal
  have hLeft := sum_le_sum_of_subset_of_nonneg (f := fun v => 7 - spokes G H v)
    hWU (fun _ _ _ => Nat.zero_le _)
  change _ ≤ sevenSpokeLoss G H I at hLeft
  have hRight := sum_le_sum_of_subset_of_nonneg (f := fun v => 2 - bareContacts G S v)
    (erase_subset r W) (fun _ _ _ => Nat.zero_le _)
  change (∑ v ∈ W₀, (2 - bareContacts G S v)) ≤ ∑ v ∈ W, (2 - bareContacts G S v) at hRight
  omega

#print axioms Context.no_eight_eleven_spokes_le_three

end Erdos151.Order67.TwelveHighUpper
