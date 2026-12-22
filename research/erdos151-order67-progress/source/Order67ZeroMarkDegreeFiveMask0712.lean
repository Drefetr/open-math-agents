import Order67ZeroMarkDegreeFiveComplement
import Order67ZeroMarkDegreeFivePhysicalPairs
import Order67ZeroMarkDegreeFiveSymmetry

/-! The source-12 obstruction for the exact low mask at labels 0, 7, and 12. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)} {e : Fin 14 ↪ Fin n}

private def mask0712 : Finset (Fin 14) := {0, 7, 12}

private theorem source12_mask0712_cases (m : Nat) (S : Finset (Fin 14))
    (hRow : (m, S) ∈ h5Source12Rows) :
    let E := S \ zeroMarkH5Label.neighbors 12
    ((S ∩ mask0712).Nonempty ∧ (E ∩ mask0712).card ≤ 1) ∨
      E = {8, 10} ∨ E = {9, 11} ∨ E = {0, 7, 8, 10} ∨ E = {0, 7, 9, 11} := by
  simp only [h5Source12Rows, List.mem_cons, List.not_mem_nil, or_false] at hRow
  rcases hRow with h | h | h | h | h | h | h | h | h | h <;>
    injection h with _ hS <;> subst S <;> decide

private theorem source12_forced_two_entrants
    {I K H : Finset (Fin n)} {pair : Fin n → Finset (Fin n)} {a b : Fin n}
    (hPair : ActualLowMaskPairing G I K H H pair)
    (hEntrants : K \ I = {a, b}) (hab : a ≠ b) :
    ∃ l ∈ I \ K, a ∈ pair l ∧ b ∈ pair l := by
  classical
  have ha : a ∈ K \ I := by rw [hEntrants]; simp
  obtain ⟨l, ⟨hl, ha'⟩, _⟩ := hPair.uniqueAnchor a ha
  have hSub : pair l ⊆ ({a, b} : Finset (Fin n)) := by
    rw [← hEntrants]
    exact (hPair.pairs l hl).2.1
  have hEq := eq_of_subset_of_card_le hSub (by
    rw [(hPair.pairs l hl).1]
    simp [hab])
  exact ⟨l, hl, ha', by simp [hEq]⟩

/-- For the source-12 terminal of this graph, banning the two pairs
from labels 8 through 11 excludes an old low with mask `{0,7,12}`. -/
theorem zero_mark_h5_no_mask0712_of_pair_bans
    (h : ZeroMarkH5Ambient G e) {K : Finset (Fin n)} {m : Nat} {l : Fin n}
    {pair : Fin n → Finset (Fin n)}
    (hInd : G.IsIndepSet K)
    (hPair : ActualLowMaskPairing G (bareNeighborhood G (e 12)) K
      (univ.map e) (univ.map e) pair)
    (hRows : (m, highLabels e K) ∈ h5Source12Rows)
    (hEntrants : K \ bareNeighborhood G (e 12) =
      (highLabels e K \ zeroMarkH5Label.neighbors 12).map e)
    (hBanA : ∀ z ∈ bareNeighborhood G (e 12) \ K, ¬ (e 8 ∈ pair z ∧ e 10 ∈ pair z))
    (hBanB : ∀ z ∈ bareNeighborhood G (e 12) \ K, ¬ (e 9 ∈ pair z ∧ e 11 ∈ pair z))
    (hl : l ∉ univ.map e)
    (hMask : bareHighMask G (univ.map e) l = mask0712.map e) : False := by
  classical
  let I := bareNeighborhood G (e 12)
  let H := (univ : Finset (Fin 14)).map e
  let S := highLabels e K
  let E := S \ zeroMarkH5Label.neighbors 12
  change K \ I = E.map e at hEntrants
  have hOld : l ∈ I \ H := by
    have hHit : e 12 ∈ bareHighMask G H l := by
      rw [hMask]
      exact mem_map.mpr ⟨12, by decide, rfl⟩
    have hEdge := (mem_bareHighMask.mp hHit).2
    exact mem_sdiff.mpr ⟨(h.old 12 l).mpr
      ⟨hEdge.1.symm, fun ⟨v, hv1, hv2⟩ => hEdge.2 ⟨v, hv2, hv1⟩⟩, hl⟩
  have hFit (hHit : (S ∩ mask0712).Nonempty) :
      l ∈ I \ K ∧ pair l ⊆ (E ∩ mask0712).map e := by
    obtain ⟨i, hi⟩ := hHit
    have hiK := (mem_highLabels e K i).mp (mem_inter.mp hi).1
    have hiH : e i ∈ H := mem_map.mpr ⟨i, mem_univ i, rfl⟩
    have hiM : e i ∈ bareHighMask G H l := by
      rw [hMask]
      exact mem_map.mpr ⟨i, (mem_inter.mp hi).2, rfl⟩
    obtain ⟨hLost, hPaired⟩ := hPair.hit_old_low hInd hOld
      ⟨e i, mem_inter.mpr ⟨mem_inter.mpr ⟨hiK, hiH⟩, hiM⟩⟩
    have hSlot := (mem_sdiff.mp hLost).1
    have hWithin := (hPair.pairs l hSlot).2.1
    refine ⟨hSlot, ?_⟩
    intro z hz
    have hzE : z ∈ E.map e := hEntrants ▸ hWithin hz
    have hzH : z ∈ H := mem_map.mpr (by
      obtain ⟨j, _, hj⟩ := mem_map.mp hzE
      exact ⟨j, mem_univ j, hj⟩)
    have hzM := hPaired (mem_inter.mpr ⟨hz, hzH⟩)
    rw [hMask] at hzM
    rw [map_inter]
    exact mem_inter.mpr ⟨hzE, hzM⟩
  have hTwo {a b : Fin 14} (hE : E = {a, b}) (hab : a ≠ b)
      (hBan : ∀ z ∈ I \ K, ¬ (e a ∈ pair z ∧ e b ∈ pair z)) : False := by
    have hNew : K \ I = {e a, e b} := by
      rw [hEntrants, hE, map_insert, map_singleton]
    obtain ⟨z, hz, ha, hb⟩ := source12_forced_two_entrants hPair hNew (e.injective.ne hab)
    exact hBan z hz ⟨ha, hb⟩
  have hFour {a b : Fin 14} (hE : E = {0, 7, a, b}) (hab : a ≠ b)
      (hDistinct : Disjoint ({0, 7} : Finset (Fin 14)) {a, b})
      (hNoMask : Disjoint mask0712 {a, b})
      (hBan : ∀ z ∈ I \ K, ¬ (e a ∈ pair z ∧ e b ∈ pair z)) : False := by
    have hZeroE : (0 : Fin 14) ∈ E := by rw [hE]; simp
    obtain ⟨hlSlot, hSub⟩ := hFit
      ⟨0, mem_inter.mpr ⟨(mem_sdiff.mp hZeroE).1, by decide⟩⟩
    have hSplit : E = ({0, 7} : Finset (Fin 14)) ∪ {a, b} := by
      rw [hE]
      ext j
      simp only [mem_union, mem_insert, mem_singleton]
      tauto
    have hIntersection : E ∩ mask0712 = ({0, 7} : Finset (Fin 14)) := by
      rw [hSplit, union_inter_distrib_right]
      have hLeft : ({0, 7} : Finset (Fin 14)) ∩ mask0712 = {0, 7} := by decide
      rw [hLeft, disjoint_iff_inter_eq_empty.mp hNoMask.symm, union_empty]
    rw [hIntersection, map_insert, map_singleton] at hSub
    have hPairEq := eq_of_subset_of_card_le hSub (by
      rw [(hPair.pairs l hlSlot).1]
      simp [e.injective.ne (by decide : (0 : Fin 14) ≠ 7)])
    have hAll : K \ I = ({e 0, e 7} : Finset (Fin n)) ∪ {e a, e b} := by
      simp only [hEntrants, hSplit, map_union, map_insert, map_singleton]
    have hDisjoint : Disjoint ({e 0, e 7} : Finset (Fin n)) {e a, e b} := by
      simpa only [map_insert, map_singleton] using (disjoint_map e).mpr hDistinct
    obtain ⟨z, hz, _, ha, hb⟩ := hPair.complement_of_two_known_pairs hlSlot
      (by simp [hPairEq]) (by simp [hPairEq]) (e.injective.ne (by decide : (0 : Fin 14) ≠ 7))
      (e.injective.ne hab) hDisjoint hAll
    exact hBan z hz ⟨ha, hb⟩
  rcases source12_mask0712_cases m S hRows with ⟨hit, hSmall⟩ | hE | hE | hE | hE
  · obtain ⟨hlSlot, hSub⟩ := hFit hit
    have hCard := card_le_card hSub
    rw [card_map, (hPair.pairs l hlSlot).1] at hCard
    change (E ∩ mask0712).card ≤ 1 at hSmall
    omega
  · exact hTwo hE (by decide) hBanA
  · exact hTwo hE (by decide) hBanB
  · exact hFour hE (by decide) (by decide) (by decide) hBanA
  · exact hFour hE (by decide) (by decide) (by decide) hBanB

/-- The first zero-mark degree-five graph has no low whose bare high mask
is exactly labels 0, 7, and 12. The two receiver rows exclude each of the
otherwise possible additional pairs at source 12. -/
theorem zero_mark_h5_no_mask0712 (h : ZeroMarkH5Ambient G e) {l : Fin n}
    (hl : l ∉ univ.map e)
    (hMask : bareHighMask G (univ.map e) l = ({0, 7, 12} : Finset (Fin 14)).map e) : False := by
  classical
  let I := bareNeighborhood G (e 12)
  let H := (univ : Finset (Fin 14)).map e
  obtain ⟨K, m, pair, hInd, _, _, hPair, hDiscardLow, hRows, hEntrants, hBanA⟩ :=
    zero_mark_h5_source12_physical_pairs h
  obtain ⟨K8, _, hInd8, _, _, hRows8, hZero8⟩ := zero_mark_h5_source8_terminal h
  have hHigh (i : Fin 14) : e i ∈ H := mem_map.mpr ⟨i, mem_univ i, rfl⟩
  have hSelected (i : Fin 14) (hi : i ∈ ({9, 11, 12} : Finset (Fin 14))) : e i ∈ K8 ∩ H := by
    have hLabel : i ∈ highLabels e K8 := by
      simp only [mem_insert, mem_singleton] at hi
      rcases hRows8 with ⟨_, hSupport⟩ | ⟨_, hSupport⟩ <;> rw [hSupport] <;>
        rcases hi with rfl | rfl | rfl <;> decide
    exact mem_inter.mpr ⟨(mem_highLabels e K8 i).mp hLabel, hHigh i⟩
  have hBanB (z : Fin n) (hz : z ∈ I \ K) : ¬ (e 9 ∈ pair z ∧ e 11 ∈ pair z) := by
    intro hPairMembers
    exact zero_mark_degree_five_exceptional_pair_conflict hPair hInd8 hZero8
      (hHigh 12) (fun w hw => (h.old 12 w).mp hw) (mem_sdiff.mpr ⟨hz, hDiscardLow z hz⟩)
      hPairMembers.1 hPairMembers.2 (hHigh 9) (hHigh 11) (hSelected 9 (by decide))
      (hSelected 11 (by decide)) (hSelected 12 (by decide))
      ⟨fun he => (by decide : (12 : Fin 14) ≠ 9) (e.injective he),
        fun he => (by decide : (12 : Fin 14) ≠ 11) (e.injective he),
        fun he => (by decide : (9 : Fin 14) ≠ 11) (e.injective he)⟩
  exact zero_mark_h5_no_mask0712_of_pair_bans h hInd hPair hRows hEntrants hBanA hBanB hl hMask

end Erdos151.Order67
