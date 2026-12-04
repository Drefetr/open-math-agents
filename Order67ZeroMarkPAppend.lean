import Order67IsolatedLargeHighLowGood
import Order67SoleIsolateDomination
import Order67DiscardedLowPairs

/-! The high-append obstruction at a five-spoke grade ten without eight-spoke highs. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

/-- Without marks, a high append reaches a width-eight XII with exact
spoke and shortage budgets. Here the deficit is measured from seven. -/
theorem zero_mark_five_spoke_ten_high_append_arithmetic {k w g d s : Nat}
    (hk : k ≤ 1) (hw : w ≤ 6 + 2 * k)
    (hGrade : g ≤ 10 * w) (hWeighted : 2 * g ≤ 18 * w + d)
    (hSharp : d = 0 → g ≤ 9 * w)
    (hRaw : (if k = 0 then 74 else 84) + (8 - k) ≤ 5 * (11 + k - w) + g)
    (hMarked : (if k = 0 then 74 else 84) + (5 - k) + w + d + s ≤
      5 * (11 + k) + 28 + w) :
    k = 1 ∧ w = 8 ∧ d = 0 ∧ s = 0 ∧ 71 ≤ g := by
  have hCases : k = 0 ∨ k = 1 := by omega
  rcases hCases with rfl | rfl
  · simp at hRaw hMarked hw
    have hSix : w = 6 := by omega
    omega
  · simp at hRaw hMarked hw
    have hDef : d = 0 := by omega
    have := hSharp hDef
    exact ⟨rfl, by omega, hDef, by omega, by omega⟩

open Classical in
/-- In the actual XII after the append, all six initial highs are retained,
there is at most one grade-eight choice, and omitted off-center highs
have two bare crossings. -/
theorem zero_mark_five_spoke_ten_high_append_rank
    {I K H : Finset (Fin n)} {x y : Fin n} {k : Nat}
    (hH : H.card = 14) (hx : x ∈ H) (hI : I.card = 10) (hIHigh : (I ∩ H).card = 5)
    (hOld : ∀ v ∈ I, Bare G x v) (hyH : y ∈ H) (hyI : y ∉ I)
    (hChain : OrdinaryEnlargementChain G (insert y I) K k) (hInd : G.IsIndepSet K)
    (hMax : K.card ≤ 12)
    (hHigh : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hNoMark : ∀ v ∈ H, bareContacts G (univ \ H) v ≤ 7)
    (hNoTD : ∀ v ∈ H, bareDegree G v = 10 → bareContacts G (univ \ H) v ≤ 5)
    (hFloor : let pack := ∑ v ∈ univ \ K, min (bareContacts G K v) 2
      (K.card = 11 → 74 ≤ pack) ∧ (K.card = 12 → 84 ≤ pack)) :
    k = 1 ∧ K.card = 12 ∧ (K ∩ H).card = 8 ∧ insert y I ∩ H ⊆ K ∧
      71 ≤ (∑ v ∈ K ∩ H, bareDegree G v) ∧
      (∀ v ∈ K ∩ H, bareContacts G (univ \ H) v = 7 ∧
        (bareDegree G v = 8 ∨ bareDegree G v = 9)) ∧
      ((K ∩ H).filter fun v => bareDegree G v = 8).card ≤ 1 ∧
      (∀ z ∈ H, z ∉ K → z ≠ x → 2 ≤ bareContacts G (K ∩ H) z) := by
  let S := K ∩ H
  let c (v : Fin n) := bareContacts G (univ \ H) v
  let g := ∑ v ∈ S, bareDegree G v
  let d := ∑ v ∈ S, (7 - c v)
  let s := ∑ v ∈ (H \ K).erase x, (2 - bareContacts G S v)
  let F := if k = 0 then 74 else 84
  obtain ⟨hSize, hLost, _⟩ := enlargement_chain_bounds hChain.toEnlargementChain
  rw [card_insert_of_notMem hyI, hI] at hSize
  have hk : k ≤ 1 := by omega
  have hF : F ≤ ∑ v ∈ univ \ K, min (bareContacts G K v) 2 := by
    have hCases : k = 0 ∨ k = 1 := by omega
    rcases hCases with h | h
    · simpa [F, h] using hFloor.1 (by omega)
    · simpa [F, h] using hFloor.2 (by omega)
  have hStart : (insert y I ∩ H).card = 6 := by
    rw [insert_inter_of_mem hyH, card_insert_of_notMem (fun h => hyI (mem_inter.mp h).1), hIHigh]
  have hGrow := enlargement_chain_high_count (H := H) hChain.toEnlargementChain
  change S.card + ((insert y I ∩ H) \ K).card ≤ (insert y I ∩ H).card + 2 * k at hGrow
  rw [hStart] at hGrow
  have hWidth : S.card ≤ 6 + 2 * k := by omega
  have hKept (A : Finset (Fin n)) (hAI : A ⊆ I) : A.card - k ≤ (A ∩ K).card := by
    have hRemoved := (card_le_card (sdiff_subset_sdiff_left K
      (hAI.trans (subset_insert y I)))).trans hLost
    have hPart := card_sdiff_add_card_inter A K
    omega
  have hCenter : 10 - k ≤ bareContacts G K x := by
    rw [← hI]
    refine (hKept I (Subset.refl _)).trans (card_le_card ?_)
    intro v hv
    exact mem_filter.mpr ⟨(mem_inter.mp hv).2, hOld v (mem_inter.mp hv).1⟩
  have hxOut : x ∉ K := by
    intro hxK
    have hPos : 0 < bareContacts G K x := by omega
    obtain ⟨v, hv⟩ := card_pos.mp hPos
    have he := (mem_filter.mp hv).2.1
    exact hInd hxK (mem_filter.mp hv).1 he.ne he
  have hOldLow : (I \ H).card = 5 := by
    have hPart := card_inter_add_card_sdiff I H
    omega
  have hCenterLow : 5 - k ≤ bareContacts G (K \ H) x := by
    rw [← hOldLow]
    refine (hKept (I \ H) sdiff_subset).trans (card_le_card ?_)
    intro v hv
    obtain ⟨hvL, hvK⟩ := mem_inter.mp hv
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvK, (mem_sdiff.mp hvL).2⟩, hOld v (mem_sdiff.mp hvL).1⟩
  have hRaw : F + (8 - k) ≤ 5 * (11 + k - S.card) + g := by
    have hPacking := terminal_floor_add_excess_le_bare_degree_sum hInd hx hxOut hF
    have hPart : S.card + (K \ H).card = K.card := card_inter_add_card_sdiff K H
    have hLowCap : (∑ v ∈ K \ H, bareDegree G v) ≤ 5 * (K \ H).card := by
      simpa [Nat.mul_comm] using
        (sum_le_sum (fun v hv => hLow v (mem_sdiff.mp hv).2) :
          (∑ v ∈ K \ H, bareDegree G v) ≤ ∑ _v ∈ K \ H, 5)
    have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ K from inter_subset_left)
    change (∑ v ∈ K \ (K ∩ H), bareDegree G v) + g = _ at hSplit
    rw [sdiff_inter_self_left] at hSplit
    omega
  have hD8 : (∑ v ∈ S, (8 - c v)) = S.card + d := by
    calc
      _ = ∑ v ∈ S, (1 + (7 - c v)) := by
        apply sum_congr rfl
        intro v hv
        have : c v ≤ 7 := hNoMark v (mem_inter.mp hv).2
        omega
      _ = _ := by simp [sum_add_distrib, d]
  have hMarked : F + (5 - k) + S.card + d + s ≤ 5 * (11 + k) + 28 + S.card := by
    have hPacking := bare_selected_spoke_deficit_center_and_shortage_bound
      hInd hH hx hxOut hLow (fun v hv => (hNoMark v hv).trans (by decide)) hF
    change F + bareContacts G (K \ H) x + (∑ v ∈ S, (8 - c v)) + s ≤
      5 * K.card + 28 + S.card at hPacking
    omega
  have hGrade : g ≤ 10 * S.card := by
    simpa [g, Nat.mul_comm] using
      (sum_le_sum (fun v hv => hHigh v (mem_inter.mp hv).2) :
        (∑ v ∈ S, bareDegree G v) ≤ ∑ _v ∈ S, 10)
  have hWeighted : 2 * g ≤ 18 * S.card + d := by
    calc
      _ = ∑ v ∈ S, 2 * bareDegree G v := by
        change 2 * (∑ v ∈ S, bareDegree G v) = _
        rw [mul_sum]
      _ ≤ ∑ v ∈ S, (18 + (7 - c v)) := sum_le_sum fun v hv => by
        have hvH := (mem_inter.mp hv).2
        have hCap := hHigh v hvH
        by_cases he : bareDegree G v = 10
        · have : c v ≤ 5 := hNoTD v hvH he
          omega
        · omega
      _ = _ := by simp [sum_add_distrib, d, Nat.mul_comm]
  have hSeven (hd : d = 0) (v : Fin n) (hv : v ∈ S) : c v = 7 := by
    have hCap : c v ≤ 7 := hNoMark v (mem_inter.mp hv).2
    have hPart : 7 - c v ≤ d := single_le_sum (f := fun t => 7 - c t)
      (fun _ _ => Nat.zero_le _) hv
    omega
  have hNineBound (hd : d = 0) (v : Fin n) (hv : v ∈ S) : bareDegree G v ≤ 9 := by
    have hvH := (mem_inter.mp hv).2
    have hCap := hHigh v hvH
    have hNe : bareDegree G v ≠ 10 := by
      intro he
      have : c v ≤ 5 := hNoTD v hvH he
      have := hSeven hd v hv
      omega
    omega
  have hSharp (hd : d = 0) : g ≤ 9 * S.card := by
    simpa [g, Nat.mul_comm] using
      (sum_le_sum (hNineBound hd) : (∑ v ∈ S, bareDegree G v) ≤ ∑ _v ∈ S, 9)
  obtain ⟨hOne, hEight, hd, hs, hg⟩ :=
    zero_mark_five_spoke_ten_high_append_arithmetic hk hWidth hGrade hWeighted hSharp hRaw hMarked
  have hLostHigh : ((insert y I ∩ H) \ K).card = 0 := by omega
  have hRetain : insert y I ∩ H ⊆ K := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hLostHigh)
  let deficit (v : Fin n) := 9 - bareDegree G v
  have hBalance : g + (∑ v ∈ S, deficit v) = 9 * S.card := by
    calc
      _ = ∑ v ∈ S, (bareDegree G v + deficit v) := by rw [sum_add_distrib]
      _ = ∑ _v ∈ S, (9 : Nat) := sum_congr rfl fun v hv => by
        have hb := hNineBound hd v hv
        dsimp [deficit]
        omega
      _ = _ := by simp [Nat.mul_comm]
  have hSumDef : (∑ v ∈ S, deficit v) ≤ 1 := by omega
  have hTypes (v : Fin n) (hv : v ∈ S) : c v = 7 ∧ (bareDegree G v = 8 ∨ bareDegree G v = 9) := by
    have hPart : deficit v ≤ ∑ u ∈ S, deficit u :=
      single_le_sum (f := deficit) (fun _ _ => Nat.zero_le _) hv
    have hSmall : 9 - bareDegree G v ≤ 1 := hPart.trans hSumDef
    have hUpper := hNineBound hd v hv
    exact ⟨hSeven hd v hv, by omega⟩
  have hOneEight : (S.filter fun v => bareDegree G v = 8).card ≤ 1 := by
    calc
      _ = ∑ v ∈ S.filter (fun v => bareDegree G v = 8), deficit v := by
        calc
          _ = ∑ _v ∈ S.filter (fun v => bareDegree G v = 8), (1 : Nat) := by simp
          _ = _ := sum_congr rfl fun v hv => by simp [deficit, (mem_filter.mp hv).2]
      _ ≤ ∑ v ∈ S, deficit v :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      _ ≤ 1 := hSumDef
  have hCross (z : Fin n) (hzH : z ∈ H) (hzK : z ∉ K) (hzx : z ≠ x) :
      2 ≤ bareContacts G S z := by
    have hz : z ∈ (H \ K).erase x := mem_erase.mpr ⟨hzx, mem_sdiff.mpr ⟨hzH, hzK⟩⟩
    have hPart : 2 - bareContacts G S z ≤ s :=
      single_le_sum (f := fun v => 2 - bareContacts G S v) (fun _ _ => Nat.zero_le _) hz
    omega
  exact ⟨hOne, by omega, hEight, hRetain, hg, hTypes, hOneEight, hCross⟩

open Classical in
private theorem zeroMarkP_high_width (H : Finset (Fin n)) (v : Fin n) :
    (bareNeighborhood G v ∩ H).card = bareContacts G H v := by
  unfold bareContacts
  congr 1
  ext z
  simp [bareNeighborhood, and_comm]

open Classical in
private theorem zeroMarkP_append_of_nonbare {x y : Fin n} (hAdj : G.Adj x y)
    (hNonbare : ¬ Bare G x y) :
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
/-- Without marks and without a grade ten of more than five spokes, a
five-spoke grade ten has no nonbare ordinary neighbor. -/
theorem zero_mark_five_spoke_ten_pure
    {H : Finset (Fin n)} {x : Fin n}
    (hH : H.card = 14) (hx : x ∈ H)
    (hxGrade : bareDegree G x = 10) (hxSpoke : bareContacts G (univ \ H) x = 5)
    (hHigh : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hNoMark : ∀ v ∈ H, bareContacts G (univ \ H) v ≤ 7)
    (hNoTD : ∀ v ∈ H, bareDegree G v = 10 → bareContacts G (univ \ H) v ≤ 5)
    (hMax : ∀ K : Finset (Fin n), G.IsIndepSet K → K.card ≤ 12)
    (hFloor : ∀ K : Finset (Fin n), OrdinaryLocal G K →
      let pack := ∑ v ∈ univ \ K, min (bareContacts G K v) 2
      (K.card = 10 → 63 ≤ pack) ∧ (K.card = 11 → 74 ≤ pack) ∧
        (K.card = 12 → 84 ≤ pack)) :
    ∀ y, G.Adj x y → Bare G x y := by
  let I := bareNeighborhood G x
  have hOld (v : Fin n) : v ∈ I ↔ Bare G x v := by simp [I, bareNeighborhood]
  have hI : I.card = 10 := hxGrade
  have hIHigh : (I ∩ H).card = 5 := by
    rw [show (I ∩ H).card = bareContacts G H x from zeroMarkP_high_width H x]
    have hPart := bareContacts_partition (G := G) (I := univ) (H := H) x
    rw [univ_inter, hxSpoke] at hPart
    change 5 + bareContacts G H x = bareDegree G x at hPart
    omega
  have hSpokes (v : Fin n) (hv : v ∈ H) : bareContacts G (univ \ H) v ≤ 8 :=
    (hNoMark v hv).trans (by decide)
  have hGradeDef := isolated_mark_grade_le_spoke_deficit hHigh hSpokes
    (fun v hv he => by have := hNoMark v hv; omega)
    (fun v hv hg => (hNoTD v hv hg).trans (by decide))
  have hPLow := isolated_large_high_low_good hH hx (Or.inr ⟨hI, hIHigh.le⟩)
    hOld hHigh hLow hSpokes hGradeDef hMax (fun K _ hLocal => hFloor K hLocal)
  have hR (v : Fin n) (hvH : v ∈ H) (hvGrade : bareDegree G v = 9)
      (hvSpoke : bareContacts G (univ \ H) v = 7) : ∀ u, G.Adj v u → Bare G v u := by
    have hOldCount : (bareNeighborhood G v ∩ H).card = 2 := by
      rw [zeroMarkP_high_width]
      have hPart := bareContacts_partition (G := G) (I := univ) (H := H) v
      rw [univ_inter, hvSpoke] at hPart
      change 7 + bareContacts G H v = bareDegree G v at hPart
      omega
    exact isolated_spoke_center_pure hH hvH (Or.inl ⟨hvGrade, hOldCount.le⟩)
      (fun u => by simp) hHigh hLow hSpokes hGradeDef hMax (fun K _ hLocal => hFloor K hLocal)
  have hTerminal (v : Fin n) (hvH : v ∈ H) (hvAdj : G.Adj x v) (hvNonbare : ¬ Bare G x v) :
      ∃ K : Finset (Fin n), G.IsIndepSet K ∧ v ∈ K ∧
        bareDegree G v = 8 ∧ bareContacts G (univ \ H) v = 7 ∧
        (∀ z ∈ H, z ∉ K → z ≠ x → 2 ≤ bareContacts G (K ∩ H) z) := by
    obtain ⟨hvI, hAppend⟩ := zeroMarkP_append_of_nonbare hvAdj hvNonbare
    obtain ⟨K, k, hInd, hLocal, hChain⟩ := exists_ordinary_local_after_adjacency_enlargements hAppend
    obtain ⟨_, _, _, hKeep, _, hTypes, _, hCross⟩ :=
      zero_mark_five_spoke_ten_high_append_rank hH hx hI hIHigh (fun u hu => (hOld u).mp hu)
        hvH hvI hChain hInd (hMax K hInd) hHigh hLow hNoMark hNoTD (hFloor K hLocal).2
    have hvK : v ∈ K := hKeep (mem_inter.mpr ⟨mem_insert_self v I, hvH⟩)
    obtain ⟨hSeven, hGrade⟩ := hTypes v (mem_inter.mpr ⟨hvK, hvH⟩)
    refine ⟨K, hInd, hvK, ?_, hSeven, hCross⟩
    rcases hGrade with hEight | hNine
    · exact hEight
    · have hBare := hR v hvH hNine hSeven x hvAdj.symm
      exact (hvNonbare ⟨hvAdj, fun ⟨a, haX, haV⟩ => hBare.2 ⟨a, haV, haX⟩⟩).elim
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
  obtain ⟨K, hInd, hyK, _, _, hCross⟩ := hTerminal y hyH hyAdj hyNonbare
  obtain ⟨_, _, _, hzEight, hzSeven, _⟩ := hTerminal z hzH hzx.symm hzNonbare
  have hzOut : z ∉ K := fun hzK => hInd hzK hyK hzy.ne hzy
  have hTwo := hCross z hzH hzOut hzx.ne
  have hPart := bareContacts_partition (G := G) (I := univ) (H := H) z
  rw [univ_inter, hzSeven] at hPart
  change 7 + bareContacts G H z = bareDegree G z at hPart
  have hMono : bareContacts G (K ∩ H) z ≤ bareContacts G H z :=
    card_le_card (filter_subset_filter (Bare G z) inter_subset_right)
  omega

open Classical in
/-- In the zero-mark branch, two five-spoke grade tens with no bare edge
or common bare high neighbor have a common bare low. -/
theorem zero_mark_five_spoke_tens_share_bare_low
    {H : Finset (Fin n)} {x y : Fin n}
    (hH : H.card = 14) (hx : x ∈ H) (hy : y ∈ H)
    (hxGrade : bareDegree G x = 10) (hxSpoke : bareContacts G (univ \ H) x = 5)
    (hyGrade : bareDegree G y = 10) (hySpoke : bareContacts G (univ \ H) y = 5)
    (hHigh : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hNoMark : ∀ v ∈ H, bareContacts G (univ \ H) v ≤ 7)
    (hNoTD : ∀ v ∈ H, bareDegree G v = 10 → bareContacts G (univ \ H) v ≤ 5)
    (hMax : ∀ K : Finset (Fin n), G.IsIndepSet K → K.card ≤ 12)
    (hFloor : ∀ K : Finset (Fin n), OrdinaryLocal G K →
      let pack := ∑ v ∈ univ \ K, min (bareContacts G K v) 2
      (K.card = 10 → 63 ≤ pack) ∧ (K.card = 11 → 74 ≤ pack) ∧
        (K.card = 12 → 84 ≤ pack))
    (hMiss : ¬ Bare G x y)
    (hHighMiss : ∀ v ∈ H, Bare G x v → ¬ Bare G y v) :
    ∃ l ∉ H, Bare G x l ∧ Bare G y l := by
  let I := bareNeighborhood G x
  have hOld (v : Fin n) : v ∈ I ↔ Bare G x v := by simp [I, bareNeighborhood]
  have hyOut : y ∉ I := fun h => hMiss ((hOld y).mp h)
  have hI : I.card = 10 := hxGrade
  have hIHigh : (I ∩ H).card = 5 := by
    rw [show (I ∩ H).card = bareContacts G H x from zeroMarkP_high_width H x]
    have hPart := bareContacts_partition (G := G) (I := univ) (H := H) x
    rw [univ_inter, hxSpoke] at hPart
    change 5 + bareContacts G H x = bareDegree G x at hPart
    omega
  have hInd : G.IsIndepSet I := by
    intro u hu v hv _ huv
    exact ((hOld u).mp hu).2 ⟨v, ((hOld v).mp hv).1.symm, huv.symm⟩
  have hPure := zero_mark_five_spoke_ten_pure hH hy hyGrade hySpoke
    hHigh hLow hNoMark hNoTD hMax hFloor
  have hNoAppend : ¬ G.IsIndepSet (insert y I : Finset (Fin n)) := by
    intro hAppend
    obtain ⟨K, _, hTerm, hLocal, hChain⟩ := exists_ordinary_local_after_adjacency_enlargements hAppend
    obtain ⟨_, _, _, hKeep, _, hTypes, _, _⟩ :=
      zero_mark_five_spoke_ten_high_append_rank hH hx hI hIHigh (fun v hv => (hOld v).mp hv)
        hy hyOut hChain hTerm (hMax K hTerm) hHigh hLow hNoMark hNoTD (hFloor K hLocal).2
    have hyK := hKeep (mem_inter.mpr ⟨mem_insert_self y I, hy⟩)
    rcases (hTypes y (mem_inter.mpr ⟨hyK, hy⟩)).2 with hEight | hNine <;> omega
  obtain ⟨l, hlI, hlH, hyl⟩ := bare_shared_old_low_of_no_append hInd hNoAppend hPure
    (fun v hv => hHighMiss v (mem_inter.mp hv).2 ((hOld v).mp (mem_inter.mp hv).1))
  exact ⟨l, hlH, (hOld l).mp hlI, hyl⟩

end Erdos151.Order67
