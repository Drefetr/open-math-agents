import Order67ThirteenHighTwelveEightTenHighSum
import Order67ThirteenHighTwelveEightTenPure

/-! A seven-spoke ten with a bare high neighbor outside the family of eight-spoke tens is pure. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut spokeDeficit)
open TwelveHighUpper (eightTenHighs bare_row_independent bare_row_card)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_ten_seven_pure_with_exterior_mate
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v z : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hv : v ∈ H) (hv10 : bareDegree G v = 10) (hv7 : spokes G H v = 7)
    (hz : z ∈ H \ eightTenHighs G H) (hvz : Bare G v z) : PureAt G v := by
  intro x hvx
  by_contra hn
  let P := eightTenHighs G H
  let B := bareRow G v
  let I := insert x B
  have hB := bare_row_independent (G := G) v
  have hB10 := (bare_row_card (G := G) v).trans hv10
  change B.card = 10 at hB10
  have hxB : x ∉ B := fun hx => hn (mem_filter.mp hx).2
  have hzB : z ∈ B := mem_filter.mpr ⟨mem_univ _,hvz⟩
  have hI : G.IsIndepSet I := indep_insert_of_misses hB fun y hy hxy => (mem_filter.mp hy).2.2 ⟨x,hvx.symm,hxy⟩
  have hI11 : I.card = 11 := by change (insert x B).card = 11; rw [card_insert_of_notMem hxB,hB10]
  have hBI : B ⊆ I := subset_insert _ _
  have hChain : EnlargementChain B I 1 := .step (hI11.trans (by rw [hB10]))
    (by rw [sdiff_eq_empty_iff_subset.mpr hBI,card_empty]; decide) (.refl I)
  have hB3 : (B ∩ H).card = 3 := by
    have h := (bare_row_cut (G := G) (H := H) v).1
    change (B ∩ H).card + spokes G H v = bareDegree G v at h
    omega
  have hI4 : (I ∩ H).card ≤ 4 := by
    have hSub : I ∩ H ⊆ insert x (B ∩ H) := fun y hy => by
      obtain ⟨hyI,hyH⟩ := mem_inter.mp hy
      rcases mem_insert.mp hyI with rfl | hyB
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hyB,hyH⟩)
    have h := (card_le_card hSub).trans (card_insert_le x (B ∩ H))
    omega
  have hOld (y : Fin 67) (hy : y ∈ B) : Bare G v y := (mem_filter.mp hy).2
  have hNot : ¬ OrdinaryLocal G I := by
    intro hLocal
    have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven ctx.fourFree ctx.no14 hI hLocal hI11
    obtain ⟨hEff,hRaw⟩ := ctx.bare_chain_budgets hv hI hChain (by omega : 1 < bareDegree G v)
    have hCap := rank_twelve_eight_raw_deficit_bound (I := I) ctx hAlpha
    rw [hH,hI11,hv7] at hEff
    rw [hI11] at hCap
    have hContact : 10 ≤ bareContacts G I v := by
      have hSub : B ⊆ I.filter (Bare G v) := fun y hy => mem_filter.mpr ⟨hBI hy,hOld y hy⟩
      have h := card_le_card hSub
      change _ ≤ bareContacts G I v at h
      omega
    have hvI := TwelveHighUpper.omitted_of_positive_low_contacts (H := ∅) hI (by simpa using (show 0 < bareContacts G I v by omega))
    have hEx := single_le_sum (s := univ \ I) (f := fun w => bareContacts G I w - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,hvI⟩)
    have hSum := bareDegree_sum_eq_effective_add_excess hI
    change (∑ w ∈ I, bareDegree G w) = effective G I + _ at hSum
    omega
  obtain ⟨J,hJ,hStep⟩ := exists_ordinary_enlargement_step hI hNot
  have hJ12 : J.card = 12 := hStep.size.trans (by rw [hI11])
  have hChainJ : EnlargementChain B J 2 := .step (hI11.trans (by rw [hB10]))
    (by rw [sdiff_eq_empty_iff_subset.mpr hBI,card_empty]; decide) (.step hStep.size hStep.lost (.refl J))
  have hJWidth := ElevenHighThirteen.step_high_bound (H := H) hStep
  have hFloor : 84 ≤ effective G J := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ
    (ordinary_local_of_maximum_independent hJ (hJ12.trans hAlpha.symm)) hJ12
  obtain ⟨hEff,_⟩ := ctx.bare_chain_budgets hv hJ hChainJ (by omega : 2 < bareDegree G v)
  rw [hH,hJ12,hv7] at hEff
  have hCap := rank_twelve_eight_raw_deficit_bound (I := J) ctx hAlpha
  rw [hJ12] at hCap
  have hLostSub : B \ J ⊆ I \ J := fun w hw => mem_sdiff.mpr ⟨hBI (mem_sdiff.mp hw).1,(mem_sdiff.mp hw).2⟩
  have hLost : (B \ J).card ≤ 1 := (card_le_card hLostSub).trans hStep.lost
  have hRetain : 9 ≤ bareContacts G J v := by
    have hCard := card_sdiff_add_card_inter B J
    have hSub : B ∩ J ⊆ J.filter (Bare G v) := fun w hw =>
      mem_filter.mpr ⟨(mem_inter.mp hw).2,hOld w (mem_inter.mp hw).1⟩
    have h := card_le_card hSub
    change _ ≤ bareContacts G J v at h
    omega
  have hvJ := TwelveHighUpper.omitted_of_positive_low_contacts (H := ∅) hJ (by simpa using (show 0 < bareContacts G J v by omega))
  have hEx := single_le_sum (s := univ \ J) (f := fun w => bareContacts G J w - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,hvJ⟩)
  have hSum := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ w ∈ J, bareDegree G w) = effective G J + _ at hSum
  have hWidth : (J ∩ H).card = 6 := by omega
  have hBR : (B \ H).card = 7 := by
    have h := card_sdiff_add_card_inter B H
    omega
  have hLowLostSub : (B \ H) \ J ⊆ B \ J := fun w hw =>
    mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hw).1).1,(mem_sdiff.mp hw).2⟩
  have hLowLost := (card_le_card hLowLostSub).trans hLost
  have hLowPart := card_sdiff_add_card_inter (B \ H) J
  have hLowSub : (B \ H) ∩ J ⊆ (J \ H).filter (Bare G v) := fun w hw => by
    obtain ⟨hwBH,hwJ⟩ := mem_inter.mp hw
    obtain ⟨hwB,hwH⟩ := mem_sdiff.mp hwBH
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hwJ,hwH⟩,hOld w hwB⟩
  have hLowRet := card_le_card hLowSub
  change _ ≤ bareContacts G (J \ H) v at hLowRet
  have hMarked := ctx.marked_budget hJ (mem_sdiff.mpr ⟨hv,hvJ⟩)
  rw [hJ12,hH,hWidth] at hMarked
  have hDef : spokeDeficit G H J ≤ 2 := by omega
  have hHighCap := rank_twelve_eight_ten_high_sum_cap ctx hH hAlpha hDef
  change (∑ x ∈ J ∩ H, bareDegree G x) ≤ 9 * (J ∩ H).card + spokeDeficit G H J + (J ∩ P).card at hHighCap
  have hRaw := ctx.raw_partition_bound J
  have hSize := (card_sdiff_add_card_inter J H).trans hJ12
  have hFive : 5 ≤ (J ∩ P).card := by omega
  have hI4' : (I ∩ H).card = 4 := by omega
  have hHighRetention := enlargement_chain_high_count (H := H)
    (show EnlargementChain I J 1 from .step hStep.size hStep.lost (.refl J))
  change (J ∩ H).card + ((I ∩ H) \ J).card ≤ (I ∩ H).card + 2 at hHighRetention
  have hRetH : I ∩ H ⊆ J := by
    intro w hw
    by_contra h
    have hp : 0 < ((I ∩ H) \ J).card := card_pos.mpr ⟨w,mem_sdiff.mpr ⟨hw,h⟩⟩
    omega
  have hxH : x ∈ H := by
    by_contra hxH
    have hSub : I ∩ H ⊆ B ∩ H := fun w hw => by
      obtain ⟨hwI,hwH⟩ := mem_inter.mp hw
      rcases mem_insert.mp hwI with rfl | hwB
      · exact (hxH hwH).elim
      · exact mem_inter.mpr ⟨hwB,hwH⟩
    have h := card_le_card hSub
    omega
  have hxNot : x ∉ P := fun h => by
    obtain ⟨_,hc,hb⟩ := mem_filter.mp h
    exact hn (flipBare (rank_twelve_eight_ten_pure ctx hH hAlpha hxH hb hc v hvx.symm))
  have hxJ := hRetH (mem_inter.mpr ⟨mem_insert_self _ _,hxH⟩)
  have hzJ := hRetH (mem_inter.mpr ⟨hBI hzB,(mem_sdiff.mp hz).1⟩)
  have hxz : x ≠ z := fun h => hn (h.symm ▸ hvz)
  have hZ : ({x,z} : Finset (Fin 67)) ⊆ (J ∩ H) \ P := by
    apply insert_subset (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hxJ,hxH⟩,hxNot⟩)
    exact singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hzJ,(mem_sdiff.mp hz).1⟩,(mem_sdiff.mp hz).2⟩)
  have hSJ : (J ∩ H) ∩ P = J ∩ P := by rw [inter_assoc,inter_eq_right.mpr (show P ⊆ H from filter_subset _ _)]
  have hZCard := card_le_card hZ
  rw [card_insert_of_notMem (by simpa using hxz),card_singleton] at hZCard
  have hCut := card_sdiff_add_card_inter (J ∩ H) P
  rw [hSJ] at hCut
  omega

#print axioms rank_twelve_ten_seven_pure_with_exterior_mate
end Erdos151.Order67
