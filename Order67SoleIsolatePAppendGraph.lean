import Order67IsolatedLargeHighLowGood
import Order67SoleIsolateDomination
import Order67SoleIsolatePAppend
import Order67DiscardedLowPairs

/-! The ambient high-append rank at a sole-isolate five-spoke grade ten. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

open Classical in
/-- Selected high grades and spoke deficits when grade ten has at most five spokes. -/
theorem sole_isolate_selected_noTD_budgets {S H : Finset (Fin n)} {j : Fin n}
    (hSH : S ⊆ H) (hjGrade : bareDegree G j = 8)
    (hjSpoke : bareContacts G (univ \ H) j = 8)
    (hHigh : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hNonmark : ∀ v ∈ H, v ≠ j → bareContacts G (univ \ H) v ≤ 7)
    (hNoTD : ∀ v ∈ H, bareDegree G v = 10 → bareContacts G (univ \ H) v ≤ 5) :
    let z : Nat := if j ∈ S then 1 else 0
    let q := (S.filter fun v => bareDegree G v = 10).card
    let g := ∑ v ∈ S, bareDegree G v
    let d := ∑ v ∈ S, (8 - bareContacts G (univ \ H) v)
    g + 2 * z ≤ 10 * S.card ∧ g + z ≤ 9 * S.card + q ∧ S.card + 2 * q ≤ d + z := by
  dsimp only
  let mark (v : Fin n) : Nat := if v = j then 1 else 0
  let ten (v : Fin n) : Nat := if bareDegree G v = 10 then 1 else 0
  let deficit (v : Fin n) := 8 - bareContacts G (univ \ H) v
  have hZ : (∑ v ∈ S, mark v) = if j ∈ S then 1 else 0 := by simp [mark]
  have hQ : (∑ v ∈ S, ten v) = (S.filter fun v => bareDegree G v = 10).card := by
    simp [ten, sum_boole]
  have hPoint (v : Fin n) (hv : v ∈ S) :
      bareDegree G v + 2 * mark v ≤ 10 ∧ bareDegree G v + mark v ≤ 9 + ten v ∧
        1 + 2 * ten v ≤ deficit v + mark v := by
    have hGrade := hHigh v (hSH hv)
    by_cases hvj : v = j
    · subst v
      simp [mark, ten, deficit, hjGrade, hjSpoke]
    · have hSpoke := hNonmark v (hSH hv) hvj
      by_cases hTen : bareDegree G v = 10
      · have := hNoTD v (hSH hv) hTen
        simp [mark, ten, deficit, hvj, hTen]
        omega
      · simp [mark, ten, deficit, hvj, hTen]
        omega
  have hGrade := sum_le_sum fun v hv => (hPoint v hv).1
  have hTens := sum_le_sum fun v hv => (hPoint v hv).2.1
  have hDeficit := sum_le_sum fun v hv => (hPoint v hv).2.2
  rw [sum_add_distrib, ← mul_sum, hZ] at hGrade
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hQ, hZ] at hDeficit
  exact ⟨by simpa [Nat.mul_comm] using hGrade,
    by simpa [sum_add_distrib, hZ, hQ, Nat.mul_comm] using hTens,
    by simpa [deficit] using hDeficit⟩

open Classical in
private theorem pAppend_selected_nonmark {S H : Finset (Fin n)} {j y : Fin n}
    (hSH : S ⊆ H) (hj : j ∈ S) (hy : y ∈ S.erase j)
    (hWidth : S.card = 8) (hjGrade : bareDegree G j = 8)
    (hjSpoke : bareContacts G (univ \ H) j = 8)
    (hHigh : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hNonmark : ∀ v ∈ H, v ≠ j → bareContacts G (univ \ H) v ≤ 7)
    (hQ : (S.filter fun v => bareDegree G v = 10).card = 0)
    (hG : (∑ v ∈ S, bareDegree G v) = 71)
    (hD : (∑ v ∈ S, (8 - bareContacts G (univ \ H) v)) ≤ 8) :
    bareDegree G y = 9 ∧ 6 ≤ bareContacts G (univ \ H) y := by
  have hSeven : (S.erase j).card = 7 := by rw [card_erase_of_mem hj, hWidth]
  have hNoTen : S.filter (fun v => bareDegree G v = 10) = ∅ := card_eq_zero.mp hQ
  have hGradeLe (v : Fin n) (hv : v ∈ S.erase j) : bareDegree G v ≤ 9 := by
    have hvS := mem_of_mem_erase hv
    have hMax := hHigh v (hSH hvS)
    have hNe : bareDegree G v ≠ 10 := by
      intro he
      have hMem : v ∈ S.filter (fun t => bareDegree G t = 10) := mem_filter.mpr ⟨hvS, he⟩
      rw [hNoTen] at hMem
      exact notMem_empty _ hMem
    omega
  have hGradeSum : (∑ v ∈ S.erase j, bareDegree G v) = 63 := by
    have hSplit := sum_erase_add S (bareDegree G) hj
    omega
  have hYGrade : bareDegree G y = 9 := by
    by_contra hNe
    have hY := hGradeLe y hy
    have hLT := sum_lt_sum hGradeLe ⟨y, hy, by omega⟩
    simp [hGradeSum, hSeven] at hLT
  let deficit (v : Fin n) := 8 - bareContacts G (univ \ H) v
  have hDefSum : (∑ v ∈ S.erase j, deficit v) ≤ 8 := by
    have hSplit := sum_erase_add S deficit hj
    have hZero : deficit j = 0 := by simp [deficit, hjSpoke]
    change (∑ v ∈ S, deficit v) ≤ 8 at hD
    omega
  have hSix : ((S.erase j).erase y).card = 6 := by rw [card_erase_of_mem hy, hSeven]
  have hOthers : 6 ≤ ∑ v ∈ (S.erase j).erase y, deficit v := by
    calc
      6 = ∑ _v ∈ (S.erase j).erase y, (1 : Nat) := by simp [hSix]
      _ ≤ _ := sum_le_sum fun v hv => by
        have hv' := mem_of_mem_erase hv
        have hBound := hNonmark v (hSH (mem_of_mem_erase hv')) (ne_of_mem_erase hv')
        dsimp [deficit]
        omega
  have hDefPart := sum_erase_add (S.erase j) deficit hy
  have hYDef : deficit y ≤ 2 := by omega
  exact ⟨hYGrade, by dsimp [deficit] at hYDef; omega⟩

open Classical in
/-- At the terminal after a high append to a five-spoke bare ten, the
width-eight XII retains every initial high. The non-isolate entrant has
grade nine and at least six low spokes. -/
theorem sole_isolate_five_spoke_ten_high_append_rank
    {I H K : Finset (Fin n)} {x y j : Fin n} {k : Nat}
    (hH : H.card = 14) (hx : x ∈ H) (hj : j ∈ H) (hxj : x ≠ j)
    (hI : I.card = 10) (hIHigh : (I ∩ H).card = 5)
    (hOld : ∀ v ∈ I, Bare G x v)
    (hyH : y ∈ H) (hyI : y ∉ I) (hyJ : y ≠ j)
    (hChain : OrdinaryEnlargementChain G (insert y I) K k)
    (hInd : G.IsIndepSet K) (hMax : K.card ≤ 12)
    (hHigh : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hjGrade : bareDegree G j = 8) (hjIso : bareContacts G H j = 0)
    (hNonmark : ∀ v ∈ H, v ≠ j → bareContacts G (univ \ H) v ≤ 7)
    (hNoTD : ∀ v ∈ H, bareDegree G v = 10 → bareContacts G (univ \ H) v ≤ 5)
    (hFloor : let pack := ∑ z ∈ univ \ K, min (bareContacts G K z) 2
      (K.card = 11 → 74 ≤ pack) ∧ (K.card = 12 → 84 ≤ pack)) :
    k = 1 ∧ K.card = 12 ∧ (K ∩ H).card = 8 ∧ j ∈ K ∧
      insert y I ∩ H ⊆ K ∧ bareDegree G y = 9 ∧ 6 ≤ bareContacts G (univ \ H) y := by
  let S := K ∩ H
  let z : Nat := if j ∈ S then 1 else 0
  let q := (S.filter fun v => bareDegree G v = 10).card
  let g := ∑ v ∈ S, bareDegree G v
  let d := ∑ v ∈ S, (8 - bareContacts G (univ \ H) v)
  let s := ∑ v ∈ (H \ S).erase x, (2 - bareContacts G S v)
  let F := if k = 0 then 74 else 84
  obtain ⟨hSize, hLost, _⟩ := enlargement_chain_bounds hChain.toEnlargementChain
  rw [card_insert_of_notMem hyI, hI] at hSize
  have hk : k ≤ 1 := by omega
  have hF : F ≤ ∑ v ∈ univ \ K, min (bareContacts G K v) 2 := by
    have hRanks : k = 0 ∨ k = 1 := by omega
    rcases hRanks with h | h
    · simpa [F, h] using hFloor.1 (by omega)
    · simpa [F, h] using hFloor.2 (by omega)
  have hjSpoke : bareContacts G (univ \ H) j = 8 := by
    have hPart := bareContacts_partition (G := G) (I := univ) (H := H) j
    rw [univ_inter, hjIso, add_zero] at hPart
    exact hPart.trans hjGrade
  have hSpokes (v : Fin n) (hv : v ∈ H) : bareContacts G (univ \ H) v ≤ 8 := by
    by_cases he : v = j
    · simp [he, hjSpoke]
    · exact (hNonmark v hv he).trans (by decide)
  have hStart : (insert y I ∩ H).card = 6 := by
    have hInter : insert y I ∩ H = insert y (I ∩ H) := by
      ext v
      by_cases he : v = y
      · subst v
        simp [hyH]
      · simp [he]
    rw [hInter, card_insert_of_notMem (fun h => hyI (mem_inter.mp h).1), hIHigh]
  have hGrowth := enlargement_chain_high_count (H := H) hChain.toEnlargementChain
  change S.card + ((insert y I ∩ H) \ K).card ≤ (insert y I ∩ H).card + 2 * k at hGrowth
  rw [hStart] at hGrowth
  have hWidth : S.card ≤ 6 + 2 * k := by omega
  have hOldLost (A : Finset (Fin n)) (hAI : A ⊆ I) : (A \ K).card ≤ k :=
    (card_le_card (sdiff_subset_sdiff_left K (hAI.trans (subset_insert y I)))).trans hLost
  have hRetained (A : Finset (Fin n)) (hAI : A ⊆ I) : A.card - k ≤ (A ∩ K).card := by
    have hPart := card_sdiff_add_card_inter A K
    have := hOldLost A hAI
    omega
  have hCenter : 10 - k ≤ bareContacts G K x := by
    rw [← hI]
    refine (hRetained I (Subset.refl _)).trans (card_le_card ?_)
    intro v hv
    exact mem_filter.mpr ⟨(mem_inter.mp hv).2, hOld v (mem_inter.mp hv).1⟩
  have hxOut : x ∉ K := by
    intro hxK
    have hPos : 0 < bareContacts G K x := by omega
    obtain ⟨v, hv⟩ := card_pos.mp hPos
    have he := (mem_filter.mp hv).2.1
    exact hInd hxK (mem_filter.mp hv).1 he.ne he
  have hLowOld : (I \ H).card = 5 := by
    have hPart := card_inter_add_card_sdiff I H
    omega
  have hCenterLow : 5 - k ≤ bareContacts G (K \ H) x := by
    rw [← hLowOld]
    refine (hRetained (I \ H) sdiff_subset).trans (card_le_card ?_)
    intro v hv
    obtain ⟨hvL, hvK⟩ := mem_inter.mp hv
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvK, (mem_sdiff.mp hvL).2⟩,
      hOld v (mem_sdiff.mp hvL).1⟩
  have hRaw : F + (8 - k) ≤ 5 * (11 + k - S.card) + g := by
    have hPacking := terminal_floor_add_excess_le_bare_degree_sum hInd hx hxOut hF
    have hPart := card_inter_add_card_sdiff K H
    have hLowCap : (∑ v ∈ K \ H, bareDegree G v) ≤ 5 * (K \ H).card := by
      simpa [Nat.mul_comm] using
        (sum_le_sum (fun v hv => hLow v (mem_sdiff.mp hv).2) :
          (∑ v ∈ K \ H, bareDegree G v) ≤ ∑ _v ∈ K \ H, 5)
    have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ K from inter_subset_left)
    change (∑ v ∈ K \ (K ∩ H), bareDegree G v) + g = _ at hSplit
    rw [sdiff_inter_self_left] at hSplit
    change S.card + (K \ H).card = K.card at hPart
    omega
  have hMarked : F + (5 - k) + d + s ≤ 5 * (11 + k) + 28 + S.card := by
    have hPacking := bare_selected_spoke_deficit_center_and_shortage_bound
      hInd hH hx hxOut hLow hSpokes hF
    have hOmitted : H \ K = H \ S := by
      ext v
      simp only [S, mem_sdiff, mem_inter]
      tauto
    rw [hOmitted] at hPacking
    change F + bareContacts G (K \ H) x + d + s ≤ 5 * K.card + 28 + S.card at hPacking
    omega
  have hz : z ≤ 1 := by dsimp [z]; split <;> decide
  have hShortage : 2 * (1 - z) ≤ s := by
    by_cases hjS : j ∈ S
    · simp [z, hjS]
    · have hMem : j ∈ (H \ S).erase x := mem_erase.mpr ⟨Ne.symm hxj, mem_sdiff.mpr ⟨hj, hjS⟩⟩
      have hMono : bareContacts G S j ≤ bareContacts G H j :=
        card_le_card (filter_subset_filter (Bare G j) inter_subset_right)
      have hZero : bareContacts G S j = 0 := by omega
      have hBound := single_le_sum (f := fun v => 2 - bareContacts G S v)
        (fun _ _ => Nat.zero_le _) hMem
      simpa [z, s, hjS, hZero] using hBound
  obtain ⟨hGrade, hTens, hDeficit⟩ :=
    sole_isolate_selected_noTD_budgets (S := S) (G := G) inter_subset_right
      hjGrade hjSpoke hHigh hNonmark hNoTD
  change g + 2 * z ≤ 10 * S.card at hGrade
  change g + z ≤ 9 * S.card + q at hTens
  change S.card + 2 * q ≤ d + z at hDeficit
  obtain ⟨hOne, hEight, hZOne, hQZero, hG, hDS⟩ :=
    sole_isolate_five_spoke_ten_high_append_arithmetic hk hWidth hz hGrade hTens
      hDeficit hShortage hRaw hMarked
  have hjS : j ∈ S := by
    by_contra h
    simp [z, h] at hZOne
  have hNoLoss : ((insert y I ∩ H) \ K).card = 0 := by omega
  have hKeep : insert y I ∩ H ⊆ K := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hNoLoss)
  have hyK := hKeep (mem_inter.mpr ⟨mem_insert_self y I, hyH⟩)
  have hyS : y ∈ S.erase j := mem_erase.mpr ⟨hyJ, mem_inter.mpr ⟨hyK, hyH⟩⟩
  have hdLe : d ≤ 8 := (Nat.le_add_right d s).trans hDS
  have hY := pAppend_selected_nonmark (G := G) (S := S) inter_subset_right hjS hyS hEight
    hjGrade hjSpoke hHigh hNonmark hQZero hG hdLe
  exact ⟨hOne, by omega, hEight, (mem_inter.mp hjS).1, hKeep, hY⟩

open Classical in
/-- A high that independently appends to the bare ten of a five-spoke
grade ten is a nonmark. Its width-eight XII retains all six starting highs. -/
theorem sole_isolate_five_spoke_ten_high_append
    {H : Finset (Fin n)} {x y j : Fin n}
    (hH : H.card = 14) (hx : x ∈ H) (hj : j ∈ H) (hyH : y ∈ H)
    (hxGrade : bareDegree G x = 10) (hxSpoke : bareContacts G (univ \ H) x = 5)
    (hjGrade : bareDegree G j = 8) (hjIso : bareContacts G H j = 0)
    (hHigh : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hNonmark : ∀ v ∈ H, v ≠ j → bareContacts G (univ \ H) v ≤ 7)
    (hNoTD : ∀ v ∈ H, bareDegree G v = 10 → bareContacts G (univ \ H) v ≤ 5)
    (hMax : ∀ K : Finset (Fin n), G.IsIndepSet K → K.card ≤ 12)
    (hLowMax : ∀ K : Finset (Fin n), K ⊆ univ \ H → G.IsIndepSet K → K.card ≤ 8)
    (hFloor : ∀ K : Finset (Fin n), OrdinaryLocal G K →
      let pack := ∑ z ∈ univ \ K, min (bareContacts G K z) 2
      (K.card = 9 → 52 ≤ pack) ∧ (K.card = 10 → 63 ≤ pack) ∧
        (K.card = 11 → 74 ≤ pack) ∧ (K.card = 12 → 84 ≤ pack))
    (hyI : y ∉ bareNeighborhood G x)
    (hAppend : G.IsIndepSet (insert y (bareNeighborhood G x) : Finset (Fin n))) :
    ∃ K : Finset (Fin n), G.IsIndepSet K ∧ OrdinaryLocal G K ∧
      OrdinaryEnlargementChain G (insert y (bareNeighborhood G x)) K 1 ∧
      K.card = 12 ∧ (K ∩ H).card = 8 ∧ j ∈ K ∧
      insert y (bareNeighborhood G x) ∩ H ⊆ K ∧
      bareDegree G y = 9 ∧ 6 ≤ bareContacts G (univ \ H) y := by
  let I := bareNeighborhood G x
  have hOld (v : Fin n) : v ∈ I ↔ Bare G x v := by simp [I, bareNeighborhood]
  have hI : I.card = 10 := hxGrade
  have hIHigh : (I ∩ H).card = 5 := by
    have hFilter : I ∩ H = H.filter (Bare G x) := by
      ext v
      simp [hOld, and_comm]
    rw [hFilter]
    change bareContacts G H x = 5
    have hSplit := bareContacts_partition (G := G) (I := univ) (H := H) x
    rw [univ_inter, hxSpoke] at hSplit
    change 5 + bareContacts G H x = bareDegree G x at hSplit
    omega
  have hxj : x ≠ j := by
    intro he
    rw [he, hjGrade] at hxGrade
    omega
  have hjSpoke : bareContacts G (univ \ H) j = 8 := by
    have hPart := bareContacts_partition (G := G) (I := univ) (H := H) j
    rw [univ_inter, hjIso, add_zero] at hPart
    exact hPart.trans hjGrade
  have hSpokes (v : Fin n) (hv : v ∈ H) : bareContacts G (univ \ H) v ≤ 8 := by
    by_cases he : v = j
    · simp [he, hjSpoke]
    · exact (hNonmark v hv he).trans (by decide)
  have hNoT (v : Fin n) (hv : v ∈ H) (hg : bareDegree G v = 10) :
      bareContacts G (univ \ H) v ≤ 6 := (hNoTD v hv hg).trans (by decide)
  have hMarkGrade (v : Fin n) (hv : v ∈ H) (hc : bareContacts G (univ \ H) v = 8) :
      bareDegree G v = 8 := by
    by_cases he : v = j
    · exact he ▸ hjGrade
    · have := hNonmark v hv he
      omega
  have hGradeDef := isolated_mark_grade_le_spoke_deficit hHigh hSpokes hMarkGrade hNoT
  have hPLow := isolated_large_high_low_good hH hx (Or.inr ⟨hI, hIHigh.le⟩)
    hOld hHigh hLow hSpokes hGradeDef hMax (fun K _ hK => (hFloor K hK).2)
  have hJDom := sole_isolate_bare_eight_dominates hH hj hjGrade hjIso hLow hHigh
    hSpokes hNonmark hNoT hMax hLowMax (fun K _ hLocal => hFloor K hLocal)
  have hyJ : y ≠ j := by
    intro he
    subst y
    obtain ⟨v, _, hJV, hXV⟩ := sole_isolate_common_bare_low hjIso hx hJDom hPLow
    exact hAppend (mem_insert_self j I) (mem_insert_of_mem ((hOld v).mpr hXV))
      hJV.1.ne hJV.1
  obtain ⟨K, k, hInd, hLocal, hChain⟩ := exists_ordinary_local_after_adjacency_enlargements hAppend
  obtain ⟨hk, hSize, hWidth, hJKeep, hKeep, hGrade, hSpoke⟩ :=
    sole_isolate_five_spoke_ten_high_append_rank hH hx hj hxj hI hIHigh
      (fun v hv => (hOld v).mp hv) hyH hyI hyJ hChain hInd (hMax K hInd)
      hHigh hLow hjGrade hjIso hNonmark hNoTD (hFloor K hLocal).2.2
  exact ⟨K, hInd, hLocal, hk ▸ hChain, hSize, hWidth, hJKeep, hKeep, hGrade, hSpoke⟩

open Classical in
private theorem pAppend_highWidth (H : Finset (Fin n)) (v : Fin n) :
    (bareNeighborhood G v ∩ H).card = bareContacts G H v := by
  unfold bareContacts
  congr 1
  ext z
  simp [bareNeighborhood, and_comm]

open Classical in
private theorem pAppend_of_nonbare {x y : Fin n} (hAdj : G.Adj x y) (hNonbare : ¬ Bare G x y) :
    y ∉ bareNeighborhood G x ∧ G.IsIndepSet (insert y (bareNeighborhood G x) : Finset (Fin n)) := by
  let I := bareNeighborhood G x
  have hOld (v : Fin n) : v ∈ I ↔ Bare G x v := by simp [I, bareNeighborhood]
  refine ⟨fun hy => hNonbare ((hOld y).mp hy), ?_⟩
  intro u hu v hv hne huv
  change u ∈ insert y I at hu
  change v ∈ insert y I at hv
  rcases mem_insert.mp hu with huY | hu
  · subst u
    rcases mem_insert.mp hv with hvY | hv
    · exact hne hvY.symm
    · exact ((hOld v).mp hv).2 ⟨y, hAdj.symm, huv⟩
  · rcases mem_insert.mp hv with hvY | hv
    · subst v
      exact ((hOld u).mp hu).2 ⟨y, hAdj.symm, huv.symm⟩
    · exact ((hOld u).mp hu).2 ⟨v, ((hOld v).mp hv).1.symm, huv.symm⟩

open Classical in
/-- The eight selected highs of the append XII spend the entire marked
budget once its nonmark entrant has exactly six spokes. -/
private theorem pAppend_width_eight_crossings
    {I H K : Finset (Fin n)} {x y j : Fin n}
    (hH : H.card = 14) (hx : x ∈ H)
    (hILow : (I \ H).card = 5) (hOld : ∀ v ∈ I, Bare G x v)
    (hChain : OrdinaryEnlargementChain G (insert y I) K 1) (hInd : G.IsIndepSet K)
    (hK : K.card = 12) (hWidth : (K ∩ H).card = 8)
    (hjS : j ∈ K ∩ H) (hyS : y ∈ (K ∩ H).erase j)
    (hySpoke : bareContacts G (univ \ H) y = 6)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, bareContacts G (univ \ H) v ≤ 8)
    (hNonmark : ∀ v ∈ H, v ≠ j → bareContacts G (univ \ H) v ≤ 7)
    (hF : 84 ≤ ∑ v ∈ univ \ K, min (bareContacts G K v) 2) :
    ∀ z ∈ H, z ∉ K → z ≠ x → 2 ≤ bareContacts G (K ∩ H) z := by
  let S := K ∩ H
  let deficit (v : Fin n) := 8 - bareContacts G (univ \ H) v
  have hLost := (enlargement_chain_bounds hChain.toEnlargementChain).2.1
  have hLostLow : ((I \ H) \ K).card ≤ 1 :=
    (card_le_card (sdiff_subset_sdiff_left K
      ((show I \ H ⊆ I from sdiff_subset).trans (subset_insert y I)))).trans hLost
  have hKeepLow : 4 ≤ ((I \ H) ∩ K).card := by
    have hPart := card_sdiff_add_card_inter (I \ H) K
    omega
  have hCount : ((I \ H) ∩ K).card ≤ bareContacts G (K \ H) x := by
    apply card_le_card
    intro v hv
    obtain ⟨hvL, hvK⟩ := mem_inter.mp hv
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvK, (mem_sdiff.mp hvL).2⟩,
      hOld v (mem_sdiff.mp hvL).1⟩
  have hCenterLow := hKeepLow.trans hCount
  have hxOut : x ∉ K := by
    intro hxK
    have hPos : 0 < bareContacts G (K \ H) x := by omega
    obtain ⟨v, hv⟩ := card_pos.mp hPos
    have he := (mem_filter.mp hv).2.1
    exact hInd hxK (mem_sdiff.mp (mem_filter.mp hv).1).1 he.ne he
  have hSix : ((S.erase j).erase y).card = 6 := by
    rw [card_erase_of_mem hyS, card_erase_of_mem hjS, show S.card = 8 from hWidth]
  have hOthers : 6 ≤ ∑ v ∈ (S.erase j).erase y, deficit v := by
    calc
      6 = ∑ _v ∈ (S.erase j).erase y, (1 : Nat) := by simp [hSix]
      _ ≤ _ := sum_le_sum fun v hv => by
        have hv' := mem_of_mem_erase hv
        have hBound := hNonmark v (mem_inter.mp (mem_of_mem_erase hv')).2 (ne_of_mem_erase hv')
        dsimp [deficit]
        omega
  have hBudget := bare_selected_spoke_deficit_center_and_shortage_bound
    hInd hH hx hxOut hLow hSpokes hF
  change 84 + bareContacts G (K \ H) x + (∑ v ∈ S, deficit v) +
    (∑ v ∈ (H \ K).erase x, (2 - bareContacts G S v)) ≤ 5 * K.card + 28 + S.card at hBudget
  have hYDef : deficit y = 2 := by simp [deficit, hySpoke]
  have hPartY := sum_erase_add (S.erase j) deficit hyS
  have hPartJ := sum_erase_add S deficit hjS
  have hDeficit : 8 ≤ ∑ v ∈ S, deficit v := by omega
  change S.card = 8 at hWidth
  intro z hzH hzK hzx
  have hz : z ∈ (H \ K).erase x := mem_erase.mpr ⟨hzx, mem_sdiff.mpr ⟨hzH, hzK⟩⟩
  have hCost := single_le_sum (f := fun v => 2 - bareContacts G S v)
    (fun _ _ => Nat.zero_le _) hz
  change 2 ≤ bareContacts G S z
  omega

open Classical in
/-- A five-spoke grade ten is pure in the sole-isolate branch with
no grade-ten high of six or seven low spokes. -/
theorem sole_isolate_five_spoke_ten_pure
    {H : Finset (Fin n)} {x j : Fin n}
    (hH : H.card = 14) (hx : x ∈ H) (hj : j ∈ H)
    (hxGrade : bareDegree G x = 10) (hxSpoke : bareContacts G (univ \ H) x = 5)
    (hjGrade : bareDegree G j = 8) (hjIso : bareContacts G H j = 0)
    (hHigh : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hNonmark : ∀ v ∈ H, v ≠ j → bareContacts G (univ \ H) v ≤ 7)
    (hNoTD : ∀ v ∈ H, bareDegree G v = 10 → bareContacts G (univ \ H) v ≤ 5)
    (hMax : ∀ K : Finset (Fin n), G.IsIndepSet K → K.card ≤ 12)
    (hLowMax : ∀ K : Finset (Fin n), K ⊆ univ \ H → G.IsIndepSet K → K.card ≤ 8)
    (hFloor : ∀ K : Finset (Fin n), OrdinaryLocal G K →
      let pack := ∑ z ∈ univ \ K, min (bareContacts G K z) 2
      (K.card = 9 → 52 ≤ pack) ∧ (K.card = 10 → 63 ≤ pack) ∧
        (K.card = 11 → 74 ≤ pack) ∧ (K.card = 12 → 84 ≤ pack)) :
    ∀ y, G.Adj x y → Bare G x y := by
  let I := bareNeighborhood G x
  have hOld (v : Fin n) : v ∈ I ↔ Bare G x v := by simp [I, bareNeighborhood]
  have hI : I.card = 10 := hxGrade
  have hIHigh : (I ∩ H).card = 5 := by
    rw [show (I ∩ H).card = bareContacts G H x from pAppend_highWidth H x]
    have hPart := bareContacts_partition (G := G) (I := univ) (H := H) x
    rw [univ_inter, hxSpoke] at hPart
    change 5 + bareContacts G H x = bareDegree G x at hPart
    omega
  have hILow : (I \ H).card = 5 := by
    have hPart := card_inter_add_card_sdiff I H
    omega
  have hjSpoke : bareContacts G (univ \ H) j = 8 := by
    have hPart := bareContacts_partition (G := G) (I := univ) (H := H) j
    rw [univ_inter, hjIso, add_zero] at hPart
    exact hPart.trans hjGrade
  have hSpokes (v : Fin n) (hv : v ∈ H) : bareContacts G (univ \ H) v ≤ 8 := by
    by_cases he : v = j
    · simp [he, hjSpoke]
    · exact (hNonmark v hv he).trans (by decide)
  have hNoT (v : Fin n) (hv : v ∈ H) (hg : bareDegree G v = 10) :
      bareContacts G (univ \ H) v ≤ 6 := (hNoTD v hv hg).trans (by decide)
  have hMarkGrade (v : Fin n) (hv : v ∈ H) (hc : bareContacts G (univ \ H) v = 8) :
      bareDegree G v = 8 := by
    by_cases he : v = j
    · exact he ▸ hjGrade
    · have := hNonmark v hv he
      omega
  have hGradeDef := isolated_mark_grade_le_spoke_deficit hHigh hSpokes hMarkGrade hNoT
  have hPLow := isolated_large_high_low_good hH hx (Or.inr ⟨hI, hIHigh.le⟩)
    hOld hHigh hLow hSpokes hGradeDef hMax (fun K _ hK => (hFloor K hK).2)
  have hJPure := sole_isolate_pure_without_ten_seven hH hj hjGrade hjIso hLow hHigh
    hSpokes hNonmark hNoT hMax hLowMax (fun K _ hLocal => hFloor K hLocal)
  have hJMiss (v : Fin n) (hvH : v ∈ H) : ¬ G.Adj j v := by
    intro h
    have hPos : 0 < bareContacts G H j := card_pos.mpr ⟨v, mem_filter.mpr ⟨hvH, hJPure v h⟩⟩
    omega
  have hR (v : Fin n) (hvH : v ∈ H) (hvGrade : bareDegree G v = 9)
      (hvSpoke : bareContacts G (univ \ H) v = 7) :
      ∀ u, G.Adj v u → Bare G v u := by
    have hOldCount : (bareNeighborhood G v ∩ H).card = 2 := by
      rw [pAppend_highWidth]
      have hPart := bareContacts_partition (G := G) (I := univ) (H := H) v
      rw [univ_inter, hvSpoke] at hPart
      change 7 + bareContacts G H v = bareDegree G v at hPart
      omega
    exact isolated_spoke_center_pure hH hvH (Or.inl ⟨hvGrade, hOldCount.le⟩)
      (fun u => by simp) hHigh hLow hSpokes hGradeDef hMax
        (fun K _ hK => (hFloor K hK).2)
  have hTerminal (v : Fin n) (hvH : v ∈ H) (hvAdj : G.Adj x v) (hvNonbare : ¬ Bare G x v) :
      ∃ K : Finset (Fin n), G.IsIndepSet K ∧ OrdinaryLocal G K ∧
        OrdinaryEnlargementChain G (insert v I) K 1 ∧ K.card = 12 ∧ (K ∩ H).card = 8 ∧
        j ∈ K ∧ insert v I ∩ H ⊆ K ∧
        bareDegree G v = 9 ∧ bareContacts G (univ \ H) v = 6 := by
    obtain ⟨hOut, hAppend⟩ := pAppend_of_nonbare hvAdj hvNonbare
    obtain ⟨K, hInd, hLocal, hChain, hSize, hWidth, hJKeep, hKeep, hGrade, hSpoke⟩ :=
      sole_isolate_five_spoke_ten_high_append hH hx hj hvH hxGrade hxSpoke hjGrade
        hjIso hHigh hLow hNonmark hNoTD hMax hLowMax hFloor hOut hAppend
    have hvj : v ≠ j := by
      intro he
      rw [he, hjGrade] at hGrade
      omega
    have hUpper := hNonmark v hvH hvj
    have hNotSeven : bareContacts G (univ \ H) v ≠ 7 := by
      intro h
      have hBare := hR v hvH hGrade h x hvAdj.symm
      exact hvNonbare ⟨hvAdj, fun ⟨a, haX, haV⟩ => hBare.2 ⟨a, haV, haX⟩⟩
    exact ⟨K, hInd, hLocal, hChain, hSize, hWidth, hJKeep, hKeep, hGrade, by omega⟩
  intro y hyAdj
  by_contra hyNonbare
  have hyH : y ∈ H := by
    by_contra hy
    exact hyNonbare (hPLow y hy hyAdj)
  have hTriangle : ∃ z, G.Adj z x ∧ G.Adj z y := by
    by_contra h
    exact hyNonbare ⟨hyAdj, h⟩
  obtain ⟨z, hzx, hzy⟩ := hTriangle
  have hzNonbare : ¬ Bare G x z := fun h => h.2 ⟨y, hyAdj.symm, hzy.symm⟩
  have hzH : z ∈ H := by
    by_contra hz
    exact hzNonbare (hPLow z hz hzx.symm)
  obtain ⟨K, hInd, hLocal, hChain, hSize, hWidth, hJKeep, hKeep, hyGrade, hySpoke⟩ :=
    hTerminal y hyH hyAdj hyNonbare
  let S := K ∩ H
  have hyK : y ∈ K := hKeep (mem_inter.mpr ⟨mem_insert_self y I, hyH⟩)
  have hyj : y ≠ j := by
    intro he
    rw [he, hjGrade] at hyGrade
    omega
  have hzOut : z ∉ K := fun hzK => hInd hzK hyK hzy.ne hzy
  have hjS : j ∈ S := mem_inter.mpr ⟨hJKeep, hj⟩
  have hyS : y ∈ S.erase j := mem_erase.mpr ⟨hyj, mem_inter.mpr ⟨hyK, hyH⟩⟩
  have hTwo := pAppend_width_eight_crossings hH hx hILow (fun v hv => (hOld v).mp hv)
    hChain hInd hSize hWidth hjS hyS hySpoke hLow hSpokes hNonmark
    ((hFloor K hLocal).2.2.2 hSize) z hzH hzOut hzx.ne
  let B := insert j (insert y (I ∩ H))
  have hBS : B ⊆ S := by
    refine insert_subset_iff.mpr ⟨hjS, ?_⟩
    intro v hv
    rw [← insert_inter_of_mem hyH] at hv
    exact mem_inter.mpr ⟨hKeep hv, (mem_inter.mp hv).2⟩
  have hyI : y ∉ I ∩ H := fun h => hyNonbare ((hOld y).mp (mem_inter.mp h).1)
  have hjI : j ∉ I ∩ H := fun h => hJMiss x hx ((hOld j).mp (mem_inter.mp h).1).1.symm
  have hjNot : j ∉ insert y (I ∩ H) := by simp [Ne.symm hyj, hjI]
  have hBCard : B.card = 7 := by
    simp [B, card_insert_of_notMem hjNot, card_insert_of_notMem hyI, hIHigh]
  have hComplement : (S \ B).card = 1 := by
    have hPart := card_sdiff_add_card_eq_card hBS
    change S.card = 8 at hWidth
    omega
  have hAtMost : bareContacts G S z ≤ 1 := by
    rw [← hComplement]
    apply card_le_card
    intro v hv
    obtain ⟨hvS, hvBare⟩ := mem_filter.mp hv
    refine mem_sdiff.mpr ⟨hvS, fun hvB => ?_⟩
    change v ∈ insert j (insert y (I ∩ H)) at hvB
    rcases mem_insert.mp hvB with hvj | hvB
    · subst v
      exact hJMiss z hzH hvBare.1.symm
    · rcases mem_insert.mp hvB with hvy | hvOld
      · subst v
        exact hvBare.2 ⟨x, hzx.symm, hyAdj⟩
      · exact ((hOld v).mp (mem_inter.mp hvOld).1).2 ⟨z, hzx, hvBare.1⟩
  change 2 ≤ bareContacts G S z at hTwo
  omega

open Classical in
/-- Two five-spoke grade tens with no bare edge or common bare high
neighbor have a common bare low in the sole-isolate branch. -/
theorem sole_isolate_five_spoke_tens_share_bare_low
    {H : Finset (Fin n)} {x y j : Fin n}
    (hH : H.card = 14) (hx : x ∈ H) (hy : y ∈ H) (hj : j ∈ H)
    (hxGrade : bareDegree G x = 10) (hxSpoke : bareContacts G (univ \ H) x = 5)
    (hyGrade : bareDegree G y = 10) (hySpoke : bareContacts G (univ \ H) y = 5)
    (hjGrade : bareDegree G j = 8) (hjIso : bareContacts G H j = 0)
    (hHigh : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hNonmark : ∀ v ∈ H, v ≠ j → bareContacts G (univ \ H) v ≤ 7)
    (hNoTD : ∀ v ∈ H, bareDegree G v = 10 → bareContacts G (univ \ H) v ≤ 5)
    (hMax : ∀ K : Finset (Fin n), G.IsIndepSet K → K.card ≤ 12)
    (hLowMax : ∀ K : Finset (Fin n), K ⊆ univ \ H → G.IsIndepSet K → K.card ≤ 8)
    (hFloor : ∀ K : Finset (Fin n), OrdinaryLocal G K →
      let pack := ∑ z ∈ univ \ K, min (bareContacts G K z) 2
      (K.card = 9 → 52 ≤ pack) ∧ (K.card = 10 → 63 ≤ pack) ∧
        (K.card = 11 → 74 ≤ pack) ∧ (K.card = 12 → 84 ≤ pack))
    (hMiss : ¬ Bare G x y)
    (hHighMiss : ∀ v ∈ H, Bare G x v → ¬ Bare G y v) :
    ∃ l ∉ H, Bare G x l ∧ Bare G y l := by
  let I := bareNeighborhood G x
  have hOld (v : Fin n) : v ∈ I ↔ Bare G x v := by simp [I, bareNeighborhood]
  have hyOut : y ∉ I := fun hyI => hMiss ((hOld y).mp hyI)
  have hInd : G.IsIndepSet I := by
    intro u hu v hv _ huv
    exact ((hOld u).mp hu).2 ⟨v, ((hOld v).mp hv).1.symm, huv.symm⟩
  have hPure := sole_isolate_five_spoke_ten_pure hH hy hj hyGrade hySpoke hjGrade hjIso
    hHigh hLow hNonmark hNoTD hMax hLowMax hFloor
  have hNoAppend : ¬ G.IsIndepSet (insert y I : Finset (Fin n)) := by
    intro hAppend
    obtain ⟨K, _, _, _, _, _, _, _, hGrade, _⟩ :=
      sole_isolate_five_spoke_ten_high_append hH hx hj hy hxGrade hxSpoke hjGrade hjIso
        hHigh hLow hNonmark hNoTD hMax hLowMax hFloor hyOut hAppend
    omega
  obtain ⟨l, hlI, hlH, hyl⟩ := bare_shared_old_low_of_no_append hInd hNoAppend hPure
    (fun v hv => hHighMiss v (mem_inter.mp hv).2 ((hOld v).mp (mem_inter.mp hv).1))
  exact ⟨l, hlH, (hOld l).mp hlI, hyl⟩

end Erdos151.Order67
