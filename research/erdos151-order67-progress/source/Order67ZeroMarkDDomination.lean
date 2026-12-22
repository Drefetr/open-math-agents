import Order67LeafDomination
import Order67SoleIsolateDomination

/-! In the zero-mark branch, the bare neighborhood of a six-spoke grade ten
is an ordinary dominating set. -/
namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

open Classical in
/-- Any independent append to the bare ten would have too little bare degree
at XI or too many retained low spokes at XII. -/
theorem zero_mark_six_spoke_ten_bare_ten_dominates
    {H : Finset (Fin n)} {x : Fin n}
    (hH : H.card = 14) (hx : x ∈ H)
    (hGrade : bareDegree G x = 10)
    (hSix : bareContacts G (univ \ H) x = 6)
    (hHigh : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, bareContacts G (univ \ H) v ≤ 7)
    (hMax : ∀ K : Finset (Fin n), G.IsIndepSet K → K.card ≤ 12)
    (hFloor : ∀ K : Finset (Fin n), OrdinaryLocal G K →
      let pack := ∑ z ∈ univ \ K, min (bareContacts G K z) 2
      (K.card = 11 → 74 ≤ pack) ∧ (K.card = 12 → 84 ≤ pack)) :
    ∀ y ∉ bareNeighborhood G x, ∃ a ∈ bareNeighborhood G x, G.Adj y a := by
  intro y hy
  by_contra! hMiss
  let I := bareNeighborhood G x
  have hI : I.card = 10 := hGrade
  have hOld (a : Fin n) : a ∈ I ↔ Bare G x a := by simp [I, bareNeighborhood]
  have hILow : (I \ H).card = 6 := by
    have hSet : I \ H = (univ \ H).filter (Bare G x) := by
      ext a
      simp [hOld, and_comm]
    exact (congrArg card hSet).trans hSix
  have hIHigh : (I ∩ H).card = 4 := by
    have hCount := card_inter_add_card_sdiff I H
    omega
  have hSeed : G.IsIndepSet (insert y I : Finset (Fin n)) := by
    intro a ha b hb hne hab
    change a ∈ insert y I at ha
    change b ∈ insert y I at hb
    rcases mem_insert.mp ha with h | ha
    · subst a
      rcases mem_insert.mp hb with h | hb
      · exact hne h.symm
      · exact hMiss b hb hab
    · rcases mem_insert.mp hb with h | hb
      · subst b
        exact hMiss a ha hab.symm
      · exact ((hOld a).mp ha).2 ⟨b, ((hOld b).mp hb).1.symm, hab.symm⟩
  obtain ⟨K, m, hInd, hLocal, hChain⟩ :=
    exists_ordinary_local_after_adjacency_enlargements hSeed
  obtain ⟨hCard, hLost, _⟩ := enlargement_chain_bounds hChain.toEnlargementChain
  rw [card_insert_of_notMem hy, hI] at hCard
  have hSize := hMax K hInd
  have hm : m ≤ 1 := by omega
  have hOldLost : (I \ K).card ≤ m :=
    (card_le_card (sdiff_subset_sdiff_left K (subset_insert y I))).trans hLost
  have hOldLowLost : ((I \ H) \ K).card ≤ m :=
    (card_le_card (sdiff_subset_sdiff_left K sdiff_subset)).trans hOldLost
  have hOldKeep := card_sdiff_add_card_inter I K
  have hOldLowKeep := card_sdiff_add_card_inter (I \ H) K
  have hContacts : (I ∩ K).card ≤ bareContacts G K x :=
    card_le_card fun a ha =>
      mem_filter.mpr ⟨(mem_inter.mp ha).2, (hOld a).mp (mem_inter.mp ha).1⟩
  have hLowContacts : ((I \ H) ∩ K).card ≤ bareContacts G (K \ H) x := by
    apply card_le_card
    intro a ha
    obtain ⟨haOld, haK⟩ := mem_inter.mp ha
    obtain ⟨haI, haH⟩ := mem_sdiff.mp haOld
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨haK, haH⟩, (hOld a).mp haI⟩
  have hxOut : x ∉ K := by
    intro hxK
    have hPos : 0 < bareContacts G K x := by omega
    obtain ⟨a, ha⟩ := card_pos.mp hPos
    obtain ⟨haK, haEdge⟩ := mem_filter.mp ha
    exact hInd hxK haK haEdge.1.ne haEdge.1
  obtain ⟨h11, h12⟩ := hFloor K hLocal
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with h | h
  · have hWidth := enlargement_chain_high_count (H := H) hChain.toEnlargementChain
    have hSeedWidth : ((insert y I) ∩ H).card ≤ 5 := by
      by_cases hyH : y ∈ H
      · rw [insert_inter_of_mem hyH,
          card_insert_of_notMem (fun h => hy (mem_inter.mp h).1), hIHigh]
      · rw [insert_inter_of_notMem hyH, hIHigh]
        decide
    have hRaw := terminal_floor_add_excess_le_bare_degree_sum
      hInd hx hxOut (h11 (by omega))
    have hSumHigh : (∑ v ∈ K ∩ H, bareDegree G v) ≤ 10 * (K ∩ H).card := by
      simpa [Nat.mul_comm] using
        (sum_le_sum (fun v hv => hHigh v (mem_inter.mp hv).2) :
          (∑ v ∈ K ∩ H, bareDegree G v) ≤ ∑ _v ∈ K ∩ H, 10)
    have hSumLow : (∑ v ∈ K \ H, bareDegree G v) ≤ 5 * (K \ H).card := by
      simpa [Nat.mul_comm] using
        (sum_le_sum (fun v hv => hLow v (mem_sdiff.mp hv).2) :
          (∑ v ∈ K \ H, bareDegree G v) ≤ ∑ _v ∈ K \ H, 5)
    have hSum := sum_sdiff (f := bareDegree G) (show K ∩ H ⊆ K from inter_subset_left)
    rw [sdiff_inter_self_left] at hSum
    have hSplit := card_inter_add_card_sdiff K H
    omega
  · have hSpokes8 (v : Fin n) (hv : v ∈ H) :
        bareContacts G (univ \ H) v ≤ 8 := (hSpokes v hv).trans (by decide)
    have hCap := bare_selected_spoke_deficit_and_center_low_bound
      hInd hH hx hxOut hLow hSpokes8 (h12 (by omega))
    have hDef : (K ∩ H).card ≤ ∑ v ∈ K ∩ H, (8 - bareContacts G (univ \ H) v) := by
      simpa using (sum_le_sum (fun v hv => by
        have h := hSpokes v (mem_inter.mp hv).2
        omega) : (∑ _v ∈ K ∩ H, 1) ≤ ∑ v ∈ K ∩ H, (8 - bareContacts G (univ \ H) v))
    omega

end Erdos151.Order67
