import Order67BarePacking
import Order67OrdinaryEnlargement

/-! Charging shared terminal choices to the low outsiders of the receiving row. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)}

private theorem bare_reverse {x y : Fin n} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨w, hwy, hwx⟩ => h.2 ⟨w, hwx, hwy⟩⟩

/-- In a saturated chain, each move introducing two shared choices incurs
excess at its permanently removed anchor. The removed anchors partition
between the first move and the rest of the chain. -/
private theorem shared_le_moves_add_discarded_excess
    {I K H R shared : Finset (Fin n)} {m : ℕ} {mark : Fin n}
    (hChain : OrdinaryEnlargementChain G I K m)
    (hGain : (K ∩ H).card + ((I ∩ H) \ K).card = (I ∩ H).card + 2 * m)
    (hNew : shared ⊆ K \ I) (hRecv : shared ⊆ R)
    (hMark : mark ∈ R) (hNotShared : mark ∉ shared)
    (hOld : ∀ l ∈ I \ K, Bare G mark l)
    (hGood : ∀ x ∈ shared, ∀ l ∈ I \ K, G.Adj x l → Bare G x l) :
    shared.card ≤ m + ∑ l ∈ I \ K, (bareContacts G R l - 2) := by
  classical
  induction hChain generalizing shared with
  | refl I =>
    have hEmpty : shared = ∅ := subset_empty.mp (by simpa using hNew)
    simp [hEmpty]
  | @step I J K m hStep hRest ih =>
    obtain ⟨hLost, hAdded, hFinal, hPermanent, hTailGain⟩ :=
      enlargement_step_of_saturated_high_gain hStep.size hStep.lost
        hRest.toEnlargementChain hGain
    have hTailLost : J \ K ⊆ I \ K := by
      intro l hl
      obtain ⟨hlJ, hlK⟩ := mem_sdiff.mp hl
      apply mem_sdiff.mpr
      refine ⟨?_, hlK⟩
      by_contra hlI
      exact hlK (mem_sdiff.mp (mem_inter.mp (hFinal (mem_sdiff.mpr ⟨hlJ, hlI⟩))).1).1
    let first := shared ∩ J
    let later := shared \ J
    have hFirstAdds : first ⊆ J \ I := by
      intro x hx
      obtain ⟨hxShared, hxJ⟩ := mem_inter.mp hx
      exact mem_sdiff.mpr ⟨hxJ, (mem_sdiff.mp (hNew hxShared)).2⟩
    have hLaterNew : later ⊆ K \ J := by
      intro x hx
      obtain ⟨hxShared, hxJ⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp (hNew hxShared)).1, hxJ⟩
    have hCount : later.card + first.card = shared.card := by
      rw [show later = shared \ first by simp [later, first]]
      exact card_sdiff_add_card_eq_card inter_subset_left
    have hLater := ih hTailGain hLaterNew (fun _ hx => hRecv (mem_sdiff.mp hx).1)
      (fun hm => hNotShared (mem_sdiff.mp hm).1) (fun l hl => hOld l (hTailLost hl))
      (fun x hx l hl => hGood x (mem_sdiff.mp hx).1 l (hTailLost hl))
    obtain ⟨l, hSingleton⟩ := card_eq_one.mp hLost
    have hl : l ∈ I \ J := by simp [hSingleton]
    have hFirstCard := card_le_card hFirstAdds
    rw [hAdded] at hFirstCard
    have hFirst : first.card ≤ 1 + (bareContacts G R l - 2) := by
      by_cases hOne : first.card ≤ 1
      · omega
      · have hContact : insert mark first ⊆ R.filter (Bare G l) := by
          intro x hx
          rcases mem_insert.mp hx with rfl | hx
          · exact mem_filter.mpr ⟨hMark, bare_reverse (hOld l (hPermanent hl))⟩
          · have hxShared := (mem_inter.mp hx).1
            have hAdj := hStep.replacement_adj l hl x (hFirstAdds hx)
            exact mem_filter.mpr ⟨hRecv hxShared,
              bare_reverse (hGood x hxShared l (hPermanent hl) hAdj)⟩
        have hContactCount : (insert mark first).card ≤ bareContacts G R l :=
          card_le_card hContact
        have hMarkOut : mark ∉ first := fun hm => hNotShared (mem_inter.mp hm).1
        rw [card_insert_of_notMem hMarkOut] at hContactCount
        omega
    have hPartition : (I \ J) ∪ (J \ K) = I \ K := by
      apply Subset.antisymm
      · exact union_subset hPermanent hTailLost
      · intro x hx
        by_cases hxJ : x ∈ J
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hxJ, (mem_sdiff.mp hx).2⟩)
        · exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, hxJ⟩)
    have hDisjoint : Disjoint (I \ J) (J \ K) :=
      disjoint_left.mpr fun _ hIJ hJK => (mem_sdiff.mp hIJ).2 (mem_sdiff.mp hJK).1
    rw [← hPartition, sum_union hDisjoint, hSingleton, sum_singleton]
    omega

/-- If a receiving independent set chooses a source center, its shared
low-good choices cost one per source swap and any remaining choices are paid for
by bare excess at the receiver's low outsiders. A low-good vertex has only bare
edges to low vertices. -/
theorem ordinary_terminal_shared_low_good_le
    {I K H R shared : Finset (Fin n)} {m : ℕ} {mark : Fin n}
    (hChain : OrdinaryEnlargementChain G I K m)
    (hGain : (K ∩ H).card = (I ∩ H).card + 2 * m)
    (hOld : ∀ l ∈ I, Bare G mark l)
    (hReceiver : G.IsIndepSet R) (hMark : mark ∈ R) (hMarkOut : mark ∉ K)
    (hSource : shared ⊆ K) (hShared : shared ⊆ R)
    (hGood : ∀ x ∈ shared, ∀ l ∉ H, G.Adj x l → Bare G x l) :
    shared.card ≤ m + ∑ l ∈ (univ \ H) \ R, (bareContacts G R l - 2) := by
  classical
  have hOldOut (l : Fin n) (hl : l ∈ I) : l ∉ R := by
    intro hlR
    have hBare := hOld l hl
    exact hReceiver hMark hlR hBare.1.ne hBare.1
  have hNew : shared ⊆ K \ I :=
    fun x hx => mem_sdiff.mpr ⟨hSource hx, fun hxI => hOldOut x hxI (hShared hx)⟩
  have hKeep := (enlargement_chain_of_full_high_gain hChain.toEnlargementChain hGain).1
  have hLow (l : Fin n) (hl : l ∈ I \ K) : l ∉ H :=
    fun hlH => (mem_sdiff.mp hl).2 (hKeep (mem_inter.mpr ⟨(mem_sdiff.mp hl).1, hlH⟩))
  have hNoLostHigh : ((I ∩ H) \ K).card = 0 :=
    card_eq_zero.mpr (sdiff_eq_empty_iff_subset.mpr hKeep)
  have hOverlap := shared_le_moves_add_discarded_excess (H := H) hChain (by omega) hNew hShared hMark
    (fun hm => hMarkOut (hSource hm)) (fun l hl => hOld l (mem_sdiff.mp hl).1)
    (fun x hx l hl => hGood x hx l (hLow l hl))
  have hDiscarded : I \ K ⊆ (univ \ H) \ R := by
    intro l hl
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ l, hLow l hl⟩,
      hOldOut l (mem_sdiff.mp hl).1⟩
  have hExcess := sum_le_sum_of_subset_of_nonneg (f := fun l => bareContacts G R l - 2)
    hDiscarded (fun _ _ _ => Nat.zero_le _)
  omega

/-- The raw degree sum pays the effective floor, the centered excess, high
excess at the other omitted highs, and the low excess that is available for
shared-choice witnesses. -/
theorem terminal_floor_add_excess_le_bare_degree_sum
    {H R : Finset (Fin n)} {mark : Fin n} {floor : ℕ}
    (hR : G.IsIndepSet R) (hMarkHigh : mark ∈ H) (hMarkOut : mark ∉ R)
    (hFloor : floor ≤ ∑ x ∈ univ \ R, min (bareContacts G R x) 2) :
    floor + (bareContacts G R mark - 2) +
      (∑ x ∈ (H \ R).erase mark, (bareContacts G (R ∩ H) x - 2)) +
      (∑ x ∈ (univ \ H) \ R, (bareContacts G R x - 2)) ≤
        ∑ x ∈ R, bareDegree G x := by
  classical
  let highs := (H \ R).erase mark
  let lows := (univ \ H) \ R
  let excess := fun x => bareContacts G R x - 2
  have hDisjoint : Disjoint highs lows := by
    apply Finset.disjoint_left.mpr
    intro x hxHigh hxLow
    exact (mem_sdiff.mp (mem_sdiff.mp hxLow).1).2 (mem_sdiff.mp (mem_of_mem_erase hxHigh)).1
  have hMarkOutBoth : mark ∉ highs ∪ lows := by
    simp [highs, lows, hMarkHigh]
  have hOutside : insert mark (highs ∪ lows) = univ \ R := by
    ext x
    simp only [highs, lows, mem_insert, mem_union, mem_erase, mem_sdiff, mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨_, _, hx⟩ | ⟨_, hx⟩) <;> assumption
    · intro hx
      by_cases he : x = mark
      · exact Or.inl he
      · by_cases hh : x ∈ H
        · exact Or.inr (Or.inl ⟨he, hh, hx⟩)
        · exact Or.inr (Or.inr ⟨hh, hx⟩)
  have hSplit : (∑ x ∈ univ \ R, excess x) =
      excess mark + (∑ x ∈ highs, excess x) + ∑ x ∈ lows, excess x := by
    rw [← hOutside, sum_insert hMarkOutBoth, sum_union hDisjoint, Nat.add_assoc]
  have hHighExcess :
      (∑ x ∈ highs, (bareContacts G (R ∩ H) x - 2)) ≤ ∑ x ∈ highs, excess x := by
    apply sum_le_sum
    intro x _
    have hContacts : bareContacts G (R ∩ H) x ≤ bareContacts G R x :=
      card_le_card (filter_subset_filter _ inter_subset_left)
    exact Nat.sub_le_sub_right hContacts _
  have hRaw := bareDegree_sum_eq_effective_add_excess hR
  change _ = _ + ∑ x ∈ univ \ R, excess x at hRaw
  rw [hSplit] at hRaw
  change floor + excess mark + (∑ x ∈ highs, (bareContacts G (R ∩ H) x - 2)) +
    (∑ x ∈ lows, excess x) ≤ _
  omega

/-- Graph-level directed row constraint for a saturated source. The terms on
the left are the number of shared choices and the receiver's expenditures
before paying for its low witnesses. -/
theorem ordinary_terminal_directed_raw_bound
    {I K H R shared : Finset (Fin n)} {m floor gradeCost rawCap : ℕ}
    {source receiver : Fin n}
    (hChain : OrdinaryEnlargementChain G I K m)
    (hGain : (K ∩ H).card = (I ∩ H).card + 2 * m)
    (hOld : ∀ l ∈ I, Bare G source l)
    (hReceiver : G.IsIndepSet R) (hSourceIn : source ∈ R) (hSourceOut : source ∉ K)
    (hSource : shared ⊆ K) (hShared : shared ⊆ R)
    (hGood : ∀ x ∈ shared, ∀ l ∉ H, G.Adj x l → Bare G x l)
    (hReceiverHigh : receiver ∈ H) (hReceiverOut : receiver ∉ R)
    (hFloor : floor ≤ ∑ x ∈ univ \ R, min (bareContacts G R x) 2)
    (hRaw : (∑ x ∈ R, bareDegree G x) + gradeCost ≤ rawCap) :
    shared.card + gradeCost + (∑ x ∈ (H \ R).erase receiver,
      (bareContacts G (R ∩ H) x - 2)) + (bareContacts G R receiver - 2) + floor ≤
        rawCap + m := by
  have hOverlap := ordinary_terminal_shared_low_good_le hChain hGain hOld
    hReceiver hSourceIn hSourceOut hSource hShared hGood
  have hExcess := terminal_floor_add_excess_le_bare_degree_sum hReceiver
    hReceiverHigh hReceiverOut hFloor
  omega

end Erdos151.Order67
