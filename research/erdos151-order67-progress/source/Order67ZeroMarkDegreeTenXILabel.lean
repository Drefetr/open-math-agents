import Order67DiscardedLowPairs
import Order67HighLabelProjection
import Order67IsolatedLargeHighLowGood
import Order67SoleIsolateDegreeSixRows
import Order67SoleIsolateDomination
import Order67ZeroMarkDDomination
import Order67IsolatedDRanks

/-! The single labeled zero-mark survivor with a six-spoke grade-ten XI. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

/-- The bare high graph and spoke counts in the zero-mark D-XI survivor. -/
def zeroMarkDXILabel : DegreeSixLabel where
  mask x := #[448, 448, 576, 576, 15360, 15360, 15, 3, 3, 12, 48, 48, 48, 48][x.val]?.getD 0
  spokes x := #[6, 6, 7, 7, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7][x.val]?.getD 0

private def support4 : Finset (Fin 14) := {2, 3, 7, 8, 10, 11, 12, 13}
private def support6 : Finset (Fin 14) := {0, 1, 2, 3, 4, 5}

private structure ZeroMarkDXIRow (x : Fin 14) (m : Nat) (S : Finset (Fin 14)) : Prop where
  omitted : x ∉ S
  independent : ∀ i ∈ S, ∀ j ∈ S, j ∉ zeroMarkDXILabel.neighbors i
  retains : zeroMarkDXILabel.neighbors x ⊆ S
  ranks : (m = 1 ∧ S.card = 6 ∧ 2 ≤ (S.filter fun i => zeroMarkDXILabel.grade i = 10).card) ∨
    (m = 2 ∧ S.card = 8 ∧ ∀ i ∈ S, zeroMarkDXILabel.spokes i = 7)

private theorem zero_mark_DXI_row4 {S : Finset (Fin 14)} {m : Nat}
    (h : ZeroMarkDXIRow 4 m S) : m = 2 ∧ S = support4 := by
  rcases h.ranks with ⟨_, _, hQ⟩ | ⟨hm, hW, hSeven⟩
  · have hNo5 : (5 : Fin 14) ∉ S := fun hv =>
      h.independent 10 (h.retains (by decide)) 5 hv (by decide)
    have hSub : (S.filter fun i => zeroMarkDXILabel.grade i = 10) ⊆ {6} := by
      intro i hi
      obtain ⟨hiS, hiTen⟩ := mem_filter.mp hi
      exact (by decide : ∀ u : Fin 14, zeroMarkDXILabel.grade u = 10 →
        u ≠ 4 → u ≠ 5 → u ∈ ({6} : Finset (Fin 14))) i hiTen
          (fun he => h.omitted (he ▸ hiS)) (fun he => hNo5 (he ▸ hiS))
    have hCap := card_le_card hSub
    rw [card_singleton] at hCap
    omega
  · have hNo9 : (9 : Fin 14) ∉ S := by
      intro h9
      have hNo2 : (2 : Fin 14) ∉ S := fun hv => h.independent 9 h9 2 hv (by decide)
      have hNo3 : (3 : Fin 14) ∉ S := fun hv => h.independent 9 h9 3 hv (by decide)
      have hSub : S ⊆ ({7, 8, 9, 10, 11, 12, 13} : Finset (Fin 14)) := by
        intro i hi
        exact (by decide : ∀ u : Fin 14, zeroMarkDXILabel.spokes u = 7 →
          u ≠ 2 → u ≠ 3 → u ∈ ({7, 8, 9, 10, 11, 12, 13} : Finset (Fin 14))) i (hSeven i hi)
            (fun he => hNo2 (he ▸ hi)) (fun he => hNo3 (he ▸ hi))
      have hCap := card_le_card hSub
      rw [hW, (by decide : ({7, 8, 9, 10, 11, 12, 13} : Finset (Fin 14)).card = 7)] at hCap
      omega
    have hSub : S ⊆ support4 := by
      intro i hi
      exact (by decide : ∀ u : Fin 14, zeroMarkDXILabel.spokes u = 7 →
        u ≠ 9 → u ∈ support4) i (hSeven i hi) (fun he => hNo9 (he ▸ hi))
    exact ⟨hm, eq_of_subset_of_card_le hSub (by rw [hW]; decide)⟩

private theorem zero_mark_DXI_row6 {S : Finset (Fin 14)} {m : Nat}
    (h : ZeroMarkDXIRow 6 m S) : m = 1 ∧ S = support6 := by
  rcases h.ranks with ⟨hm, hW, hQ⟩ | ⟨_, _, hSeven⟩
  · have hSub : (S.filter fun i => zeroMarkDXILabel.grade i = 10) ⊆ {4, 5} := by
      intro i hi
      obtain ⟨hiS, hiTen⟩ := mem_filter.mp hi
      exact (by decide : ∀ u : Fin 14, zeroMarkDXILabel.grade u = 10 → u ≠ 6 →
        u ∈ ({4, 5} : Finset (Fin 14))) i hiTen (fun he => h.omitted (he ▸ hiS))
    have hTens : (S.filter fun i => zeroMarkDXILabel.grade i = 10) = {4, 5} :=
      eq_of_subset_of_card_le hSub ((by decide : ({4, 5} : Finset (Fin 14)).card ≤ 2).trans hQ)
    have hKeep : support6 ⊆ S := by
      intro i hi
      rcases (by decide : ∀ u : Fin 14, u ∈ support6 →
        u ∈ zeroMarkDXILabel.neighbors 6 ∨ u ∈ ({4, 5} : Finset (Fin 14))) i hi with hOld | hTen
      · exact h.retains hOld
      · exact (mem_filter.mp (hTens.symm ▸ hTen)).1
    exact ⟨hm, (eq_of_subset_of_card_le hKeep (by rw [hW]; decide)).symm⟩
  · exact ((by decide : zeroMarkDXILabel.spokes 0 ≠ 7)
      (hSeven 0 (h.retains (by decide)))).elim

private structure ZeroMarkDXIAmbient (G : SimpleGraph (Fin n)) (e : Fin 14 ↪ Fin n) : Prop where
  bare : ∀ i j, j ∈ zeroMarkDXILabel.neighbors i ↔ Bare G (e i) (e j)
  spokes : ∀ i, bareContacts G (univ \ univ.map e) (e i) = zeroMarkDXILabel.spokes i
  lowDegree : ∀ z ∉ univ.map e, bareDegree G z ≤ 5
  maxIndependent : ∀ K : Finset (Fin n), G.IsIndepSet K → K.card ≤ 12
  floors : ∀ K : Finset (Fin n), OrdinaryLocal G K →
    let pack := ∑ z ∈ univ \ K, min (bareContacts G K z) 2
    (K.card = 10 → 63 ≤ pack) ∧ (K.card = 11 → 74 ≤ pack) ∧ (K.card = 12 → 84 ≤ pack)

open Classical in
private theorem ZeroMarkDXIAmbient.grade {e : Fin 14 ↪ Fin n}
    (h : ZeroMarkDXIAmbient G e) (i : Fin 14) : bareDegree G (e i) = zeroMarkDXILabel.grade i := by
  have hHigh := bareContacts_map_high_labels e zeroMarkDXILabel.neighbors h.bare univ i
  have hPart := bareContacts_partition (G := G) (I := univ) (H := univ.map e) (e i)
  rw [univ_inter, h.spokes, hHigh, univ_inter] at hPart
  simpa [DegreeSixLabel.grade, Nat.add_comm, bareDegree, bareContacts] using hPart.symm

open Classical in
private theorem ZeroMarkDXIAmbient.old {e : Fin 14 ↪ Fin n}
    (h : ZeroMarkDXIAmbient G e) (i j : Fin 14) :
    e j ∈ bareNeighborhood G (e i) ↔ j ∈ zeroMarkDXILabel.neighbors i := by
  simp [bareNeighborhood, h.bare]

open Classical in
private theorem ZeroMarkDXIAmbient.oldHigh {e : Fin 14 ↪ Fin n}
    (h : ZeroMarkDXIAmbient G e) (i : Fin 14) :
    (bareNeighborhood G (e i) ∩ univ.map e).card = (zeroMarkDXILabel.neighbors i).card := by
  have hLabels : highLabels e (bareNeighborhood G (e i)) = zeroMarkDXILabel.neighbors i := by
    ext j
    rw [mem_highLabels, h.old]
  rw [← highLabels_map, hLabels, card_map]

private theorem ZeroMarkDXIAmbient.highBounds {e : Fin 14 ↪ Fin n}
    (h : ZeroMarkDXIAmbient G e) :
    ∀ z ∈ univ.map e, bareDegree G z ≤ 10 ∧ bareContacts G (univ \ univ.map e) z ≤ 7 ∧
      (bareDegree G z = 10 → bareContacts G (univ \ univ.map e) z ≤ 6) := by
  intro z hz
  obtain ⟨i, _, rfl⟩ := mem_map.mp hz
  rw [h.grade, h.spokes]
  exact (by decide : ∀ i : Fin 14, zeroMarkDXILabel.grade i ≤ 10 ∧
    zeroMarkDXILabel.spokes i ≤ 7 ∧ (zeroMarkDXILabel.grade i = 10 →
      zeroMarkDXILabel.spokes i ≤ 6)) i

open Classical in
private theorem ZeroMarkDXIAmbient.exists_terminal {e : Fin 14 ↪ Fin n}
    (h : ZeroMarkDXIAmbient G e) (x : Fin 14) (hTen : zeroMarkDXILabel.grade x = 10)
    (hFour : (zeroMarkDXILabel.neighbors x).card = 4) :
    ∃ (K : Finset (Fin n)) (m : Nat), G.IsIndepSet K ∧ OrdinaryLocal G K ∧
      OrdinaryEnlargementChain G (bareNeighborhood G (e x)) K m ∧
      ZeroMarkDXIRow x m (highLabels e K) := by
  let I := bareNeighborhood G (e x)
  let H := (univ : Finset (Fin 14)).map e
  have hH : H.card = 14 := by simp [H]
  have hx : e x ∈ H := mem_map.mpr ⟨x, mem_univ x, rfl⟩
  have hOld (v : Fin n) : v ∈ I ↔ Bare G (e x) v := by simp [I, bareNeighborhood]
  have hI : I.card = 10 := (h.grade x).trans hTen
  have hOldHigh : (I ∩ H).card = 4 := (h.oldHigh x).trans hFour
  have hIndI : G.IsIndepSet I := by
    intro u hu v hv _ huv
    exact ((hOld u).mp hu).2 ⟨v, ((hOld v).mp hv).1.symm, huv.symm⟩
  obtain ⟨K, m, hInd, hLocal, hChain⟩ := exists_ordinary_local_after_adjacency_enlargements hIndI
  let S := highLabels e K
  have hMapped : S.map e = K ∩ H := highLabels_map e K
  have hWidthMap : (K ∩ H).card = S.card := by rw [← hMapped, card_map]
  have hBound := h.highBounds
  have hRank := at_most_one_isolate_d_terminal_ranks (M := ∅)
    hH (by simp) (by simp) (by simpa using hx) hI hOldHigh (fun v hv => (hOld v).mp hv)
    hChain hInd (h.maxIndependent K hInd) (fun v hv => (hBound v hv).1) h.lowDegree
    (fun v hv => (hBound v hv).2.1.trans (by decide)) (by simp) (by simp)
    (fun v hv => (hBound v (mem_sdiff.mp hv).1).2.1)
    (fun v hv hg => (hBound v (mem_sdiff.mp hv).1).2.2 hg) (h.floors K hLocal)
  obtain ⟨hp, hRanks⟩ := hRank
  have hKeep : (I ∩ H) ∩ K = I ∩ H :=
    eq_of_subset_of_card_le inter_subset_left (by rw [hOldHigh, hp])
  have hRetain (i : Fin 14) (hi : i ∈ zeroMarkDXILabel.neighbors x) : i ∈ S := by
    have hv : e i ∈ I ∩ H := mem_inter.mpr ⟨(h.old x i).mpr hi, mem_map.mpr ⟨i, mem_univ i, rfl⟩⟩
    rw [← hKeep] at hv
    exact (mem_highLabels e K i).mpr (mem_inter.mp hv).2
  have hxOut : x ∉ S := by
    intro hxS
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (zeroMarkDXILabel.neighbors x).card by rw [hFour]; decide)
    have hEdge := ((h.bare x v).mp hv).1
    exact hInd ((mem_highLabels e K x).mp hxS) ((mem_highLabels e K v).mp (hRetain v hv))
      hEdge.ne hEdge
  have hIndS (i : Fin 14) (hi : i ∈ S) (j : Fin 14) (hj : j ∈ S) :
      j ∉ zeroMarkDXILabel.neighbors i := by
    intro he
    have hEdge := ((h.bare i j).mp he).1
    exact hInd ((mem_highLabels e K i).mp hi) ((mem_highLabels e K j).mp hj) hEdge.ne hEdge
  refine ⟨K, m, hInd, hLocal, hChain, ⟨hxOut, hIndS, hRetain, ?_⟩⟩
  rcases hRanks with ⟨hm, hWidth, _, _, hTens, _⟩ | ⟨hm, hWidth, _, _, hExact⟩
  · have hQ := hTens (by simp)
    have hQMap : ((K ∩ H).filter fun v => bareDegree G v = 10).card =
        (S.filter fun i => zeroMarkDXILabel.grade i = 10).card := by
      rw [← hMapped, filter_map, card_map]
      congr 1
      ext i
      simp [h.grade]
    exact Or.inl ⟨hm, hWidthMap ▸ hWidth, hQMap ▸ hQ⟩
  · have hd := (hExact.2 (by simp)).1
    change (∑ v ∈ K ∩ H, (8 - bareContacts G (univ \ H) v)) = 8 at hd
    rw [← hMapped, sum_map] at hd
    have hD : (∑ v ∈ S, (8 - zeroMarkDXILabel.spokes v)) = 8 := by
      change (∑ v ∈ S, (8 - bareContacts G (univ \ univ.map e) (e v))) = 8 at hd
      simpa only [h.spokes] using hd
    have hP : (∑ v ∈ S, (8 - zeroMarkDXILabel.spokes v)) =
        S.card + ∑ v ∈ S, (7 - zeroMarkDXILabel.spokes v) := by
      calc
        _ = ∑ v ∈ S, (1 + (7 - zeroMarkDXILabel.spokes v)) := by
          apply sum_congr rfl
          intro v _
          have := (by decide : ∀ i : Fin 14, zeroMarkDXILabel.spokes i ≤ 7) v
          omega
        _ = _ := by simp [sum_add_distrib]
    have hW : S.card = 8 := hWidthMap ▸ hWidth
    have hDelta : (∑ v ∈ S, (7 - zeroMarkDXILabel.spokes v)) = 0 := by
      rw [hD, hW] at hP
      omega
    refine Or.inr ⟨hm, hW, fun i hi => ?_⟩
    have hCost : 7 - zeroMarkDXILabel.spokes i ≤ ∑ v ∈ S, (7 - zeroMarkDXILabel.spokes v) :=
      single_le_sum (f := fun v => 7 - zeroMarkDXILabel.spokes v) (fun _ _ => Nat.zero_le _) hi
    rw [hDelta] at hCost
    have := (by decide : ∀ v : Fin 14, zeroMarkDXILabel.spokes v ≤ 7) i
    omega

open Classical in
private theorem ZeroMarkDXIAmbient.raw_bound {e : Fin 14 ↪ Fin n}
    (h : ZeroMarkDXIAmbient G e) (K : Finset (Fin n)) :
    (∑ z ∈ K, bareDegree G z) ≤
      5 * (K.card - (highLabels e K).card) + ∑ i ∈ highLabels e K, zeroMarkDXILabel.grade i := by
  let H := (univ : Finset (Fin 14)).map e
  have hMapped : (highLabels e K).map e = K ∩ H := highLabels_map e K
  have hCard := card_inter_add_card_sdiff K H
  rw [← hMapped, card_map] at hCard
  have hLow := sum_le_sum (fun v hv => h.lowDegree v (mem_sdiff.mp hv).2)
    (s := K \ H) (g := fun _ => 5)
  simp only [sum_const, Nat.nsmul_eq_mul, Nat.mul_comm] at hLow
  have hNature := sum_sdiff (f := bareDegree G) (show K ∩ H ⊆ K from inter_subset_left)
  rw [sdiff_inter_self_left, ← hMapped, sum_map] at hNature
  simp only [h.grade] at hNature
  omega

open Classical in
private theorem ZeroMarkDXIAmbient.center_contact {e : Fin 14 ↪ Fin n}
    (h : ZeroMarkDXIAmbient G e) (x : Fin 14) {K : Finset (Fin n)} {m : Nat}
    (hChain : OrdinaryEnlargementChain G (bareNeighborhood G (e x)) K m) :
    zeroMarkDXILabel.grade x - m ≤ bareContacts G K (e x) := by
  let I := bareNeighborhood G (e x)
  have hPart := card_sdiff_add_card_inter I K
  have hSize : I.card = zeroMarkDXILabel.grade x := h.grade x
  have hLost : (I \ K).card ≤ m := (enlargement_chain_bounds hChain.toEnlargementChain).2.1
  have hKeep : (I ∩ K).card ≤ bareContacts G K (e x) := by
    apply card_le_card
    intro v hv
    exact mem_filter.mpr ⟨(mem_inter.mp hv).2, (mem_filter.mp (mem_inter.mp hv).1).2⟩
  omega

private theorem ZeroMarkDXIAmbient.grade_deficit {e : Fin 14 ↪ Fin n}
    (h : ZeroMarkDXIAmbient G e) :
    ∀ z ∈ univ.map e, bareDegree G z ≤ 8 + (8 - bareContacts G (univ \ univ.map e) z) :=
  isolated_mark_grade_le_spoke_deficit (fun v hv => (h.highBounds v hv).1)
    (fun v hv => (h.highBounds v hv).2.1.trans (by decide))
    (fun v hv he => by have := (h.highBounds v hv).2.1; omega)
    (fun v hv hg => (h.highBounds v hv).2.2 hg)

open Classical in
private theorem ZeroMarkDXIAmbient.pureR {e : Fin 14 ↪ Fin n} (h : ZeroMarkDXIAmbient G e)
    (i : Fin 14) (hNine : zeroMarkDXILabel.grade i = 9)
    (hTwo : (zeroMarkDXILabel.neighbors i).card ≤ 2) : ∀ v, G.Adj (e i) v → Bare G (e i) v := by
  have hi : e i ∈ univ.map e := mem_map.mpr ⟨i, mem_univ i, rfl⟩
  have hI : (bareNeighborhood G (e i)).card = 9 := (h.grade i).trans hNine
  exact isolated_spoke_center_pure (by simp) hi
    (Or.inl ⟨hI, (h.oldHigh i).trans_le hTwo⟩)
    (fun v => by simp [bareNeighborhood]) (fun v hv => (h.highBounds v hv).1) h.lowDegree
    (fun v hv => (h.highBounds v hv).2.1.trans (by decide))
    h.grade_deficit h.maxIndependent (fun K _ hLocal => h.floors K hLocal)

open Classical in
/-- The single zero-mark D-XI label is impossible in the ambient graph.
The forced XII at 4 supplies a discarded low with three contacts into
the exact XI at 6. -/
theorem zero_mark_degree_ten_XI_label_excluded (e : Fin 14 ↪ Fin n)
    (hBare : ∀ i j, j ∈ zeroMarkDXILabel.neighbors i ↔ Bare G (e i) (e j))
    (hSpokes : ∀ i, bareContacts G (univ \ univ.map e) (e i) = zeroMarkDXILabel.spokes i)
    (hLow : ∀ z ∉ univ.map e, bareDegree G z ≤ 5)
    (hMax : ∀ K : Finset (Fin n), G.IsIndepSet K → K.card ≤ 12)
    (hFloors : ∀ K : Finset (Fin n), OrdinaryLocal G K →
      let pack := ∑ z ∈ univ \ K, min (bareContacts G K z) 2
      (K.card = 10 → 63 ≤ pack) ∧ (K.card = 11 → 74 ≤ pack) ∧ (K.card = 12 → 84 ≤ pack)) :
    False := by
  let H := (univ : Finset (Fin 14)).map e
  let I := bareNeighborhood G (e 4)
  have h : ZeroMarkDXIAmbient G e := ⟨hBare, hSpokes, hLow, hMax, hFloors⟩
  have hH : H.card = 14 := by simp [H]
  have hMember (i : Fin 14) : e i ∈ H := mem_map.mpr ⟨i, mem_univ i, rfl⟩
  obtain ⟨K, mK, hK, hLocalK, hChainK, hRowK⟩ := h.exists_terminal 4 (by decide) (by decide)
  obtain ⟨R, mR, hR, hLocalR, hChainR, hRowR⟩ := h.exists_terminal 6 (by decide) (by decide)
  obtain ⟨rfl, hLabelsK⟩ := zero_mark_DXI_row4 hRowK
  obtain ⟨rfl, hLabelsR⟩ := zero_mark_DXI_row6 hRowR
  have hKSize : K.card = 12 :=
    (enlargement_chain_bounds hChainK.toEnlargementChain).1.trans
      (congrArg (· + 2) ((h.grade 4).trans (by decide)))
  have hRSize : R.card = 11 :=
    (enlargement_chain_bounds hChainR.toEnlargementChain).1.trans
      (congrArg (· + 1) ((h.grade 6).trans (by decide)))
  have hKOut : e 4 ∉ K := fun he => hRowK.omitted ((mem_highLabels e K 4).mpr he)
  have hROut : e 6 ∉ R := fun he => hRowR.omitted ((mem_highLabels e R 6).mpr he)
  have hKCross (i : Fin 14) : bareContacts G (K ∩ H) (e i) =
      (support4 ∩ zeroMarkDXILabel.neighbors i).card := by
    change bareContacts G (K ∩ univ.map e) (e i) = _
    rw [← highLabels_map e K, hLabelsK]
    exact bareContacts_map_high_labels e zeroMarkDXILabel.neighbors hBare support4 i
  have hKHigh5 : 2 ≤ ∑ z ∈ (H \ K).erase (e 4), (bareContacts G (K ∩ H) z - 2) := by
    have h5Out : e 5 ∉ K := by
      intro he
      have hi := (mem_highLabels e K 5).mpr he
      rw [hLabelsK] at hi
      exact (by decide : (5 : Fin 14) ∉ support4) hi
    have h5 : e 5 ∈ (H \ K).erase (e 4) :=
      mem_erase.mpr ⟨e.injective.ne (by decide), mem_sdiff.mpr ⟨hMember 5, h5Out⟩⟩
    have hPart := single_le_sum (f := fun z => bareContacts G (K ∩ H) z - 2)
      (fun _ _ => Nat.zero_le _) h5
    rw [hKCross] at hPart
    exact (by decide : 2 ≤ (support4 ∩ zeroMarkDXILabel.neighbors 5).card - 2).trans hPart
  have hRawK : (∑ z ∈ K, bareDegree G z) ≤ 92 := by
    have hRaw := h.raw_bound K
    rw [hKSize, hLabelsK] at hRaw
    exact hRaw.trans (by decide)
  have hCenterK : 8 ≤ bareContacts G K (e 4) :=
    (by decide : 8 ≤ zeroMarkDXILabel.grade 4 - 2).trans (h.center_contact 4 hChainK)
  obtain ⟨_, hCapK⟩ := terminal_caps_of_spent_high_budget hK (hMember 4) hKOut
    ((hFloors K hLocalK).2.2 hKSize) hRawK
      (by omega : 92 ≤ 84 + (bareContacts G K (e 4) - 2) +
        ∑ z ∈ (H \ K).erase (e 4), (bareContacts G (K ∩ H) z - 2))
  have hRawR : (∑ z ∈ R, bareDegree G z) ≤ 81 := by
    have hRaw := h.raw_bound R
    rw [hRSize, hLabelsR] at hRaw
    exact hRaw.trans (by decide)
  have hCenterR : 9 ≤ bareContacts G R (e 6) :=
    (by decide : 9 ≤ zeroMarkDXILabel.grade 6 - 1).trans (h.center_contact 6 hChainR)
  obtain ⟨hZeroR, _⟩ := terminal_caps_of_spent_high_budget hR (hMember 6) hROut
    ((hFloors R hLocalR).2.1 hRSize) hRawR
      (by omega : 81 ≤ 74 + (bareContacts G R (e 6) - 2) +
        ∑ z ∈ (H \ R).erase (e 6), (bareContacts G (R ∩ H) z - 2))
  have hNotInK : e 0 ∉ K := by
    intro he
    have hi := (mem_highLabels e K 0).mpr he
    rw [hLabelsK] at hi
    exact (by decide : (0 : Fin 14) ∉ support4) hi
  have hCap0 : bareContacts G K (e 0) ≤ 2 := by
    have h0 : e 0 ∈ (H \ K).erase (e 4) :=
      mem_erase.mpr ⟨e.injective.ne (by decide), mem_sdiff.mpr ⟨hMember 0, hNotInK⟩⟩
    have hCap := hCapK (e 0) h0
    rw [hKCross] at hCap
    exact hCap.trans (by decide)
  have hGain : (K ∩ H).card = (I ∩ H).card + 4 := by
    change (K ∩ univ.map e).card = (bareNeighborhood G (e 4) ∩ univ.map e).card + 4
    rw [← highLabels_map, card_map, hLabelsK, h.oldHigh]
    decide
  have hNewHigh := (enlargement_chain_of_full_high_gain hChainK.toEnlargementChain hGain).2.2
  have hEntrants : K \ I ⊆ ({e 7, e 8, e 2, e 3} : Finset (Fin n)) := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := mem_map.mp (hNewHigh hz)
    have hi := (mem_highLabels e K i).mpr (mem_sdiff.mp hz).1
    rw [hLabelsK] at hi
    have hNotOld : i ∉ zeroMarkDXILabel.neighbors 4 :=
      fun he => (mem_sdiff.mp hz).2 ((h.old 4 i).mpr he)
    have hNew := (by decide : ∀ v ∈ support4, v ∉ zeroMarkDXILabel.neighbors 4 →
      v ∈ ({7, 8, 2, 3} : Finset (Fin 14))) i hi hNotOld
    have hMap : e i ∈ ({7, 8, 2, 3} : Finset (Fin 14)).map e := mem_map.mpr ⟨i, hNew, rfl⟩
    simpa only [map_insert, map_singleton] using hMap
  have hNew (i : Fin 14) (hi : i ∈ support4) (hNotOld : i ∉ zeroMarkDXILabel.neighbors 4) :
      e i ∈ K \ I :=
    mem_sdiff.mpr ⟨(mem_highLabels e K i).mp (hLabelsK.symm ▸ hi), fun he => hNotOld ((h.old 4 i).mp he)⟩
  have hInR (i : Fin 14) (hi : i ∈ support6) : e i ∈ R :=
    (mem_highLabels e R i).mp (hLabelsR.symm ▸ hi)
  have hDom := zero_mark_six_spoke_ten_bare_ten_dominates hH (hMember 4)
    ((h.grade 4).trans (by decide)) ((hSpokes 4).trans (by decide))
    (fun z hz => (h.highBounds z hz).1) hLow (fun z hz => (h.highBounds z hz).2.1)
    hMax (fun K hLocal => (hFloors K hLocal).2)
  have hNoAppend : ¬ G.IsIndepSet (insert (e 0) I : Finset (Fin n)) := by
    intro hAppend
    have h0 : e 0 ∉ I := fun he =>
      (by decide : (0 : Fin 14) ∉ zeroMarkDXILabel.neighbors 4) ((h.old 4 0).mp he)
    obtain ⟨a, ha, haAdj⟩ := hDom (e 0) h0
    exact hAppend (mem_insert_self (e 0) I) (mem_insert_of_mem ha) haAdj.ne haAdj
  have hMiss (z : Fin n) (hz : z ∈ I ∩ H) : ¬ G.Adj (e 0) z := by
    obtain ⟨hzI, hzHigh⟩ := mem_inter.mp hz
    obtain ⟨i, _, rfl⟩ := mem_map.mp hzHigh
    have hi := (h.old 4 i).mp hzI
    obtain ⟨hNine, hTwo, h0⟩ := (by decide : ∀ v ∈ zeroMarkDXILabel.neighbors 4,
      zeroMarkDXILabel.grade v = 9 ∧ (zeroMarkDXILabel.neighbors v).card ≤ 2 ∧
        (0 : Fin 14) ∉ zeroMarkDXILabel.neighbors v) i hi
    intro he
    exact h0 ((hBare i 0).mpr (h.pureR i hNine hTwo (e 0) he.symm))
  have hGood0 := isolated_large_high_low_good hH (hMember 0)
    (Or.inl ⟨(h.grade 0).trans (by decide), (h.oldHigh 0).trans_le (by decide)⟩)
    (fun z => by simp) (fun z hz => (h.highBounds z hz).1) hLow
    (fun z hz => (h.highBounds z hz).2.1.trans (by decide)) h.grade_deficit hMax (fun K _ hLocal => hFloors K hLocal)
  have hExcess := ordinary_terminal_complement_pair_low_excess hChainK hGain
    (fun z hz => (mem_filter.mp hz).2) hNoAppend hGood0 hMiss
    (hNew 7 (by decide) (by decide)) (hNew 8 (by decide) (by decide))
    (e.injective.ne (by decide)) ((hBare 0 7).mp (by decide)) ((hBare 0 8).mp (by decide))
    hCap0 hEntrants (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))
    (fun z _ hz => h.pureR 2 (by decide) (by decide) z hz)
    (fun z _ hz => h.pureR 3 (by decide) (by decide) z hz)
    hR (hInR 4 (by decide)) (hInR 2 (by decide)) (hInR 3 (by decide))
  omega

end Erdos151.Order67
