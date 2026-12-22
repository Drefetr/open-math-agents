import Order67GraphTerminalOverlap
import Order67SaturatedSwapPairs

/-! Pairing the high entrants of two saturated swaps and charging their discarded lows. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

/-- Spending the full raw budget on the effective floor, the center, and the
chosen-high crossings leaves no low excess. At an omitted noncenter high, the
full row has at most two contacts or exactly its chosen-high contact count. -/
theorem terminal_caps_of_spent_high_budget {H K : Finset (Fin n)} {center : Fin n}
    {floor rawCap : Nat} (hInd : G.IsIndepSet K) (hCenterH : center ∈ H) (hCenterOut : center ∉ K)
    (hFloor : floor ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2)
    (hRaw : (∑ z ∈ K, bareDegree G z) ≤ rawCap)
    (hSpent : rawCap ≤ floor + (bareContacts G K center - 2) +
      ∑ z ∈ (H \ K).erase center, (bareContacts G (K ∩ H) z - 2)) :
    (∑ l ∈ (univ \ H) \ K, (bareContacts G K l - 2)) = 0 ∧
      ∀ y ∈ (H \ K).erase center, bareContacts G K y ≤ max 2 (bareContacts G (K ∩ H) y) := by
  classical
  have hBudget := terminal_floor_add_excess_le_bare_degree_sum hInd hCenterH hCenterOut hFloor
  constructor
  · omega
  intro y hy
  let highs := (H \ K).erase center
  let outsiders := (univ \ K).erase center
  let full := fun z => bareContacts G K z - 2
  let projected := fun z => bareContacts G (K ∩ H) z - 2
  have hSubset : highs ⊆ outsiders := by
    intro z hz
    obtain ⟨hne, hzH⟩ := mem_erase.mp hz
    exact mem_erase.mpr ⟨hne, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hzH).2⟩⟩
  have hSpent' : rawCap ≤ floor + full center + ∑ z ∈ highs, projected z := hSpent
  have hCenterOutside : center ∈ univ \ K := mem_sdiff.mpr ⟨mem_univ _, hCenterOut⟩
  have hCenterPart := sum_erase_add (univ \ K) full hCenterOutside
  change (∑ z ∈ outsiders, full z) + full center = _ at hCenterPart
  have hDegree := bareDegree_sum_eq_effective_add_excess hInd
  change _ = _ + ∑ z ∈ univ \ K, full z at hDegree
  have hProjectedAtMost (z : Fin n) : projected z ≤ full z := by
    exact Nat.sub_le_sub_right (card_le_card (filter_subset_filter _ inter_subset_left)) _
  have hRest : (∑ z ∈ highs.erase y, projected z) ≤ ∑ z ∈ outsiders.erase y, full z := by
    calc
      _ ≤ ∑ z ∈ highs.erase y, full z := sum_le_sum (fun z _ => hProjectedAtMost z)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (erase_subset_erase y hSubset)
        (fun _ _ _ => Nat.zero_le _)
  have hFull := sum_erase_add outsiders full (hSubset hy)
  have hProjected := sum_erase_add highs projected hy
  have hY : full y ≤ projected y := by omega
  change bareContacts G K y - 2 ≤ bareContacts G (K ∩ H) y - 2 at hY
  by_cases hTwo : bareContacts G (K ∩ H) y ≤ 2
  · rw [max_eq_left hTwo]
    omega
  · rw [max_eq_right (by omega : 2 ≤ bareContacts G (K ∩ H) y)]
    omega

/-- A saturated two-swap chain removes two distinct original lows. The two
pairs of new highs partition the final entrants, and each pair meets its own
discarded low in the ordinary graph. -/
theorem ordinary_saturated_two_swap_pairs {I K H : Finset (Fin n)}
    (hChain : OrdinaryEnlargementChain G I K 2)
    (hGain : (K ∩ H).card = (I ∩ H).card + 4) :
    ∃ a b : Fin n, a ∉ H ∧ b ∉ H ∧ a ≠ b ∧ I \ K = {a, b} ∧
      ∃ P Q : Finset (Fin n), P.card = 2 ∧ Q.card = 2 ∧ Disjoint P Q ∧ P ∪ Q = K \ I ∧
        (∀ z ∈ P, G.Adj z a) ∧ (∀ z ∈ Q, G.Adj z b) := by
  have hFull : (K ∩ H).card = (I ∩ H).card + 2 * 2 := hGain
  obtain ⟨hKeep, hRemoved, _⟩ := enlargement_chain_of_full_high_gain hChain.toEnlargementChain hFull
  obtain ⟨a, b, hab, hAnchors⟩ := card_eq_two.mp hRemoved
  have ha : a ∈ I \ K := by simp [hAnchors]
  have hb : b ∈ I \ K := by simp [hAnchors]
  have hLow {l : Fin n} (hl : l ∈ I \ K) : l ∉ H :=
    fun hlH => (mem_sdiff.mp hl).2 (hKeep (mem_inter.mpr ⟨(mem_sdiff.mp hl).1, hlH⟩))
  obtain ⟨pair, hPair, hCover⟩ := ordinary_saturated_terminal_pairing hChain hFull
  obtain ⟨hCardA, hFinalA, hAdjA⟩ := hPair a ha
  obtain ⟨hCardB, hFinalB, hAdjB⟩ := hPair b hb
  refine ⟨a, b, hLow ha, hLow hb, hab, hAnchors,
    pair a, pair b, hCardA, hCardB, ?_, ?_, hAdjA, hAdjB⟩
  · exact disjoint_left.mpr fun z hza hzb => hab ((hCover z (hFinalA hza)).unique ⟨ha, hza⟩ ⟨hb, hzb⟩)
  · apply Subset.antisymm (union_subset hFinalA hFinalB)
    intro z hz
    obtain ⟨l, ⟨hl, hzPair⟩, _⟩ := hCover z hz
    rw [hAnchors, mem_insert, mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact mem_union_left _ hzPair
    · exact mem_union_right _ hzPair

/-- An old low meeting a vertex whose full contact allowance is filled by
its chosen high contacts must be removed from the terminal. -/
theorem ordinary_terminal_discard_of_filled_high_contacts {I K H : Finset (Fin n)}
    {a y : Fin n} (ha : a ∈ I) (haLow : a ∉ H) (hya : Bare G y a)
    (hCap : bareContacts G K y ≤ bareContacts G (K ∩ H) y) : a ∈ I \ K := by
  classical
  refine mem_sdiff.mpr ⟨ha, ?_⟩
  intro haK
  let S := (K ∩ H).filter (Bare G y)
  have haOut : a ∉ S := fun hl => haLow (mem_inter.mp (mem_filter.mp hl).1).2
  have hLarger : insert a S ⊆ K.filter (Bare G y) := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_filter.mpr ⟨haK, hya⟩
    · exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hz).1).1, (mem_filter.mp hz).2⟩
  have hCard := card_le_card hLarger
  rw [card_insert_of_notMem haOut] at hCard
  change bareContacts G (K ∩ H) y + 1 ≤ bareContacts G K y at hCard
  omega

/-- If only two high entrants can meet a discarded low, those two must be
its replacement pair. Low-goodness at either entrant makes the edge bare. -/
theorem ordinary_saturated_discard_pair_of_blockers {I K H P : Finset (Fin n)}
    {m : Nat} {a : Fin n} (hChain : OrdinaryEnlargementChain G I K m)
    (hGain : (K ∩ H).card = (I ∩ H).card + 2 * m) (ha : a ∈ I \ K)
    (hP : P.card = 2) (hBlock : ∀ z ∈ K \ I, z ∉ P → ¬ G.Adj z a) :
    ∀ z ∈ P, G.Adj z a := by
  classical
  obtain ⟨pair, hPair, _⟩ := ordinary_saturated_terminal_pairing hChain hGain
  obtain ⟨hCard, hEntrants, hAdj⟩ := hPair a ha
  have hSub : pair a ⊆ P := by
    intro z hz
    by_contra hzOut
    exact hBlock z (hEntrants hz) hzOut (hAdj z hz)
  have hEq := eq_of_subset_of_card_le hSub (by omega : P.card ≤ (pair a).card)
  simpa only [hEq] using hAdj

/-- In a saturated two-swap chain any three mutually distinct entrants
missing the same original low force that low to survive the two swaps. -/
theorem ordinary_terminal_retained_of_three_incompatible_entrants {I K H S : Finset (Fin n)}
    {a : Fin n} (hChain : OrdinaryEnlargementChain G I K 2)
    (hGain : (K ∩ H).card = (I ∩ H).card + 4)
    (ha : a ∈ I) (hNew : S ⊆ K \ I) (hThree : 3 ≤ S.card)
    (hAvoid : ∀ z ∈ S, ¬ G.Adj z a) : a ∈ K := by
  by_contra haOut
  have haGone : a ∈ I \ K := mem_sdiff.mpr ⟨ha, haOut⟩
  obtain ⟨left, right, _, _, _, hAnchors, P, Q, hPCard, hQCard, _, hEntrants, hP, hQ⟩ :=
    ordinary_saturated_two_swap_pairs hChain hGain
  rw [hAnchors, mem_insert, mem_singleton] at haGone
  rcases haGone with rfl | rfl
  · have hSub : S ⊆ Q := by
      intro z hz
      have hzBoth : z ∈ P ∪ Q := by rw [hEntrants]; exact hNew hz
      exact (mem_union.mp hzBoth).resolve_left (fun hp => hAvoid z hz (hP z hp))
    have hCard := card_le_card hSub
    omega
  · have hSub : S ⊆ P := by
      intro z hz
      have hzBoth : z ∈ P ∪ Q := by rw [hEntrants]; exact hNew hz
      exact (mem_union.mp hzBoth).resolve_right (fun hq => hAvoid z hz (hQ z hq))
    have hCard := card_le_card hSub
    omega

open Classical in
/-- An old vertex bare to `y` survives if `y` has at least three bare contacts
among the entrants. Their bare edges forbid their introduction at that vertex.
The surviving vertex is then another contact beyond the chosen-high count. -/
theorem ordinary_terminal_no_shared_old_of_three_high_crossings {I K H : Finset (Fin n)}
    {a y : Fin n} (hChain : OrdinaryEnlargementChain G I K 2)
    (hGain : (K ∩ H).card = (I ∩ H).card + 4)
    (ha : a ∈ I) (haLow : a ∉ H) (hya : Bare G y a)
    (hNew : (K ∩ H).filter (Bare G y) ⊆ K \ I)
    (hThree : 3 ≤ bareContacts G (K ∩ H) y)
    (hCap : bareContacts G K y ≤ bareContacts G (K ∩ H) y) : False := by
  let S := (K ∩ H).filter (Bare G y)
  have hAvoid : ∀ z ∈ S, ¬ G.Adj z a := by
    intro z hz hza
    exact (mem_filter.mp hz).2.2 ⟨a, hya.1.symm, hza.symm⟩
  have haK := ordinary_terminal_retained_of_three_incompatible_entrants hChain hGain ha hNew hThree hAvoid
  exact (mem_sdiff.mp (ordinary_terminal_discard_of_filled_high_contacts ha haLow hya hCap)).2 haK

/-- A low-good vertex that cannot append to an independent old set shares a
bare low with its center whenever it misses the old highs ordinarily. -/
theorem bare_shared_old_low_of_no_append_and_high_misses {I H : Finset (Fin n)} {y : Fin n}
    (hInd : G.IsIndepSet I) (hNoAppend : ¬ G.IsIndepSet (insert y I : Finset (Fin n)))
    (hLowGood : ∀ z ∉ H, G.Adj y z → Bare G y z)
    (hMissHigh : ∀ z ∈ I ∩ H, ¬ G.Adj y z) :
    ∃ a ∈ I, a ∉ H ∧ Bare G y a := by
  by_contra! hNoLow
  have hMiss (a : Fin n) (ha : a ∈ I) : ¬ G.Adj y a := by
    intro hAdj
    by_cases haHigh : a ∈ H
    · exact hMissHigh a (mem_inter.mpr ⟨ha, haHigh⟩) hAdj
    · exact hNoLow a ha haHigh (hLowGood a haHigh hAdj)
  apply hNoAppend
  intro u hu v hv hNe hAdj
  change u ∈ insert y I at hu
  change v ∈ insert y I at hv
  rcases mem_insert.mp hu with hEq | huOld
  · subst u
    rcases mem_insert.mp hv with hEq | hvOld
    · exact hNe hEq.symm
    · exact hMiss v hvOld hAdj
  · rcases mem_insert.mp hv with hEq | hvOld
    · subst v
      exact hMiss u huOld hAdj.symm
    · exact hInd huOld hvOld hNe hAdj

/-- For a pure vertex an ordinary miss can be read from the bare high graph. -/
theorem bare_shared_old_low_of_no_append {I H : Finset (Fin n)} {y : Fin n}
    (hInd : G.IsIndepSet I) (hNoAppend : ¬ G.IsIndepSet (insert y I : Finset (Fin n)))
    (hPure : ∀ z, G.Adj y z → Bare G y z)
    (hMissHigh : ∀ z ∈ I ∩ H, ¬ Bare G y z) :
    ∃ a ∈ I, a ∉ H ∧ Bare G y a :=
  bare_shared_old_low_of_no_append_and_high_misses hInd hNoAppend (fun z _ => hPure z)
    (fun z hz hAdj => hMissHigh z hz (hPure z hAdj))

/-- Two vertices with a common bare neighbor are ordinarily nonadjacent. -/
theorem ordinary_nonadjacent_of_common_bare_neighbor {w y z : Fin n}
    (hwy : Bare G w y) (hwz : Bare G w z) : ¬ G.Adj y z :=
  fun hyz => hwy.2 ⟨z, hwz.1.symm, hyz.symm⟩

/-- An omitted pure vertex receiving three or more high crossings in an
otherwise exact saturated two-swap row must meet one of its old highs. -/
theorem ordinary_terminal_three_crossings_force_old_high {I K H : Finset (Fin n)} {y : Fin n}
    (hChain : OrdinaryEnlargementChain G I K 2)
    (hGain : (K ∩ H).card = (I ∩ H).card + 4)
    (hInd : G.IsIndepSet I) (hNoAppend : ¬ G.IsIndepSet (insert y I : Finset (Fin n)))
    (hPure : ∀ z, G.Adj y z → Bare G y z)
    (hThree : 3 ≤ bareContacts G (K ∩ H) y)
    (hCap : bareContacts G K y ≤ bareContacts G (K ∩ H) y) :
    ∃ z ∈ I ∩ H, Bare G y z := by
  classical
  by_contra! hMissHigh
  obtain ⟨a, ha, haLow, hya⟩ := bare_shared_old_low_of_no_append hInd hNoAppend hPure hMissHigh
  apply ordinary_terminal_no_shared_old_of_three_high_crossings hChain hGain ha haLow hya _ hThree hCap
  intro z hz
  obtain ⟨hzSel, hyz⟩ := mem_filter.mp hz
  obtain ⟨hzK, hzH⟩ := mem_inter.mp hzSel
  exact mem_sdiff.mpr ⟨hzK, fun hzI => hMissHigh z (mem_inter.mpr ⟨hzI, hzH⟩) hyz⟩

private theorem three_le_bare_contacts {R : Finset (Fin n)} {l x u v : Fin n}
    (hx : x ∈ R) (hu : u ∈ R) (hv : v ∈ R) (hxu : x ≠ u) (hxv : x ≠ v) (huv : u ≠ v)
    (hlx : Bare G l x) (hlu : Bare G l u) (hlv : Bare G l v) :
    3 ≤ bareContacts G R l := by
  classical
  have hSub : ({x, u, v} : Finset (Fin n)) ⊆ R.filter (Bare G l) := by
    simp [insert_subset_iff, hx, hu, hv, hlx, hlu, hlv]
  simpa [bareContacts, hxu, hxv, huv] using card_le_card hSub

private theorem bare_symm {x y : Fin n} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨w, hwy, hwx⟩ => h.2 ⟨w, hwx, hwy⟩⟩

/-- If the source row has already filled a two-contact cap at `y` with
two entrants, an old low meeting `y` must be discarded. The bare edges from
`y` to both entrants forbid them from using that low as their swap anchor.
Consequently the two entrants use the other discarded low together. -/
theorem ordinary_terminal_forced_discard_pair {I K H : Finset (Fin n)} {x y a u v : Fin n}
    (hChain : OrdinaryEnlargementChain G I K 2)
    (hGain : (K ∩ H).card = (I ∩ H).card + 4)
    (hOld : ∀ l ∈ I, Bare G x l) (ha : a ∈ I) (hya : Bare G y a)
    (hu : u ∈ K \ I) (hv : v ∈ K \ I) (huv : u ≠ v)
    (hyu : Bare G y u) (hyv : Bare G y v) (hCap : bareContacts G K y ≤ 2)
    (huGood : ∀ l ∉ H, G.Adj u l → Bare G u l)
    (hvGood : ∀ l ∉ H, G.Adj v l → Bare G v l) :
    ∃ b ∈ I \ K, b ∉ H ∧ Bare G x b ∧ Bare G u b ∧ Bare G v b := by
  have hAvoidU : ¬ G.Adj u a := fun h => hyu.2 ⟨a, hya.1.symm, h.symm⟩
  have hAvoidV : ¬ G.Adj v a := fun h => hyv.2 ⟨a, hya.1.symm, h.symm⟩
  have haGone : a ∈ I \ K := by
    refine mem_sdiff.mpr ⟨ha, ?_⟩
    intro haK
    have haU : a ≠ u := fun h => (mem_sdiff.mp hu).2 (h ▸ ha)
    have haV : a ≠ v := fun h => (mem_sdiff.mp hv).2 (h ▸ ha)
    have hThree := three_le_bare_contacts haK (mem_sdiff.mp hu).1 (mem_sdiff.mp hv).1
      haU haV huv hya hyu hyv
    omega
  obtain ⟨left, right, hLeftLow, hRightLow, _, hAnchors, P, Q, _, _, _, hEntrants, hP, hQ⟩ :=
    ordinary_saturated_two_swap_pairs hChain hGain
  have hLeft : left ∈ I \ K := by simp [hAnchors]
  have hRight : right ∈ I \ K := by simp [hAnchors]
  have hU : u ∈ P ∪ Q := by rwa [hEntrants]
  have hV : v ∈ P ∪ Q := by rwa [hEntrants]
  rw [hAnchors, mem_insert, mem_singleton] at haGone
  rcases haGone with rfl | rfl
  · have huQ := (mem_union.mp hU).resolve_left (fun h => hAvoidU (hP u h))
    have hvQ := (mem_union.mp hV).resolve_left (fun h => hAvoidV (hP v h))
    exact ⟨right, hRight, hRightLow, hOld right (mem_sdiff.mp hRight).1,
      huGood right hRightLow (hQ u huQ), hvGood right hRightLow (hQ v hvQ)⟩
  · have huP := (mem_union.mp hU).resolve_right (fun h => hAvoidU (hQ u h))
    have hvP := (mem_union.mp hV).resolve_right (fun h => hAvoidV (hQ v h))
    exact ⟨left, hLeft, hLeftLow, hOld left (mem_sdiff.mp hLeft).1,
      huGood left hLeftLow (hP u huP), hvGood left hLeftLow (hP v hvP)⟩

/-- A receiver choosing the source and its two forced companions has positive
bare excess on the low outsiders. -/
theorem ordinary_terminal_forced_discard_pair_low_excess {I K H R : Finset (Fin n)}
    {x y a u v : Fin n} (hChain : OrdinaryEnlargementChain G I K 2)
    (hGain : (K ∩ H).card = (I ∩ H).card + 4)
    (hOld : ∀ l ∈ I, Bare G x l) (ha : a ∈ I) (hya : Bare G y a)
    (hu : u ∈ K \ I) (hv : v ∈ K \ I) (huv : u ≠ v)
    (hyu : Bare G y u) (hyv : Bare G y v) (hCap : bareContacts G K y ≤ 2)
    (huGood : ∀ l ∉ H, G.Adj u l → Bare G u l)
    (hvGood : ∀ l ∉ H, G.Adj v l → Bare G v l)
    (hSourceOut : x ∉ K) (hReceiver : G.IsIndepSet R) (hxR : x ∈ R) (huR : u ∈ R) (hvR : v ∈ R) :
    1 ≤ ∑ l ∈ (univ \ H) \ R, (bareContacts G R l - 2) := by
  obtain ⟨b, _, hbLow, hxb, hub, hvb⟩ :=
    ordinary_terminal_forced_discard_pair hChain hGain hOld ha hya hu hv huv hyu hyv hCap huGood hvGood
  have hbOut : b ∉ R := fun hbR => hReceiver hxR hbR hxb.1.ne hxb.1
  have hxu : x ≠ u := fun h => hSourceOut (h.symm ▸ (mem_sdiff.mp hu).1)
  have hxv : x ≠ v := fun h => hSourceOut (h.symm ▸ (mem_sdiff.mp hv).1)
  have hThree := three_le_bare_contacts hxR huR hvR hxu hxv huv
    (bare_symm hxb) (bare_symm hub) (bare_symm hvb)
  have hb : b ∈ (univ \ H) \ R := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hbLow⟩, hbOut⟩
  have hExcess := single_le_sum (f := fun l => bareContacts G R l - 2) (fun _ _ => Nat.zero_le _) hb
  omega

/-- The discarded-low obstruction applies to a low-good omitted high once
its ordinary misses at all old highs have been established. Its common low
with the source follows from the absence of an independent append. -/
theorem ordinary_terminal_forced_discard_pair_low_excess_of_no_append
    {I K H R : Finset (Fin n)} {x y u v : Fin n}
    (hChain : OrdinaryEnlargementChain G I K 2)
    (hGain : (K ∩ H).card = (I ∩ H).card + 4)
    (hOld : ∀ l ∈ I, Bare G x l)
    (hNoAppend : ¬ G.IsIndepSet (insert y I : Finset (Fin n)))
    (hYGood : ∀ l ∉ H, G.Adj y l → Bare G y l)
    (hHighMiss : ∀ l ∈ I ∩ H, ¬ G.Adj y l)
    (hu : u ∈ K \ I) (hv : v ∈ K \ I) (huv : u ≠ v)
    (hyu : Bare G y u) (hyv : Bare G y v) (hCap : bareContacts G K y ≤ 2)
    (huGood : ∀ l ∉ H, G.Adj u l → Bare G u l)
    (hvGood : ∀ l ∉ H, G.Adj v l → Bare G v l)
    (hSourceOut : x ∉ K) (hReceiver : G.IsIndepSet R) (hxR : x ∈ R) (huR : u ∈ R) (hvR : v ∈ R) :
    1 ≤ ∑ l ∈ (univ \ H) \ R, (bareContacts G R l - 2) := by
  have hInd : G.IsIndepSet I := by
    intro a ha b hb _ hab
    exact (hOld a ha).2 ⟨b, (hOld b hb).1.symm, hab.symm⟩
  obtain ⟨a, ha, _, hya⟩ := bare_shared_old_low_of_no_append_and_high_misses
    hInd hNoAppend hYGood hHighMiss
  exact ordinary_terminal_forced_discard_pair_low_excess hChain hGain hOld ha hya hu hv huv
    hyu hyv hCap huGood hvGood hSourceOut hReceiver hxR huR hvR

/-- If two of the four entrants cannot use a common old low whose marks
are already saturated by high crossings, the other two entrants use it.
A receiver choosing the source and those other entrants pays low excess. -/
theorem ordinary_terminal_complement_pair_low_excess
    {I K H R : Finset (Fin n)} {x y u v p q : Fin n}
    (hChain : OrdinaryEnlargementChain G I K 2)
    (hGain : (K ∩ H).card = (I ∩ H).card + 4)
    (hOld : ∀ l ∈ I, Bare G x l)
    (hNoAppend : ¬ G.IsIndepSet (insert y I : Finset (Fin n)))
    (hYGood : ∀ l ∉ H, G.Adj y l → Bare G y l)
    (hHighMiss : ∀ l ∈ I ∩ H, ¬ G.Adj y l)
    (hu : u ∈ K \ I) (hv : v ∈ K \ I) (huv : u ≠ v)
    (hyu : Bare G y u) (hyv : Bare G y v) (hCap : bareContacts G K y ≤ 2)
    (hEntrants : K \ I ⊆ ({u, v, p, q} : Finset (Fin n)))
    (hpq : p ≠ q) (hxp : x ≠ p) (hxq : x ≠ q)
    (hpGood : ∀ l ∉ H, G.Adj p l → Bare G p l)
    (hqGood : ∀ l ∉ H, G.Adj q l → Bare G q l)
    (hReceiver : G.IsIndepSet R) (hxR : x ∈ R) (hpR : p ∈ R) (hqR : q ∈ R) :
    1 ≤ ∑ l ∈ (univ \ H) \ R, (bareContacts G R l - 2) := by
  classical
  have hInd : G.IsIndepSet I := by
    intro a ha b hb _ hab
    exact (hOld a ha).2 ⟨b, (hOld b hb).1.symm, hab.symm⟩
  obtain ⟨a, ha, haLow, hya⟩ :=
    bare_shared_old_low_of_no_append_and_high_misses hInd hNoAppend hYGood hHighMiss
  have haGone : a ∈ I \ K := by
    refine mem_sdiff.mpr ⟨ha, ?_⟩
    intro haK
    have haU : a ≠ u := fun h => (mem_sdiff.mp hu).2 (h ▸ ha)
    have haV : a ≠ v := fun h => (mem_sdiff.mp hv).2 (h ▸ ha)
    have hThree := three_le_bare_contacts haK (mem_sdiff.mp hu).1 (mem_sdiff.mp hv).1
      haU haV huv hya hyu hyv
    omega
  have hBlock (z : Fin n) (hz : z ∈ K \ I) (hzPair : z ∉ ({p, q} : Finset (Fin n))) :
      ¬ G.Adj z a := by
    have hzAll := hEntrants hz
    rw [mem_insert, mem_insert] at hzAll
    rcases hzAll with rfl | rfl | hzOther
    · intro h
      exact hyu.2 ⟨a, hya.1.symm, h.symm⟩
    · intro h
      exact hyv.2 ⟨a, hya.1.symm, h.symm⟩
    · exact (hzPair hzOther).elim
  have hPair := ordinary_saturated_discard_pair_of_blockers hChain hGain haGone
    (show ({p, q} : Finset (Fin n)).card = 2 by simp [hpq]) hBlock
  have hpa := hpGood a haLow (hPair p (by simp))
  have hqa := hqGood a haLow (hPair q (by simp))
  have hxa := hOld a ha
  have haOut : a ∉ R := fun h => hReceiver hxR h hxa.1.ne hxa.1
  have hThree := three_le_bare_contacts hxR hpR hqR hxp hxq hpq
    (bare_symm hxa) (bare_symm hpa) (bare_symm hqa)
  have haOutside : a ∈ (univ \ H) \ R :=
    mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, haLow⟩, haOut⟩
  have hExcess := single_le_sum (f := fun l => bareContacts G R l - 2)
    (fun _ _ => Nat.zero_le _) haOutside
  omega

end Erdos151.Order67
