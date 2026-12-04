import Order67CompulsoryLowBudget
import Order67ZeroMarkDegreeFiveArchiveBudgets

/-! Common ambient budget arguments for the archived degree-five labels. -/
namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)} {e : Fin 14 ↪ Fin n}

def degreeSixSlack (L : DegreeSixLabel) (x : Fin 14) (m : Nat) (S : Finset (Fin 14)) : Nat :=
  (5 * (9 + m - S.card) + ∑ i ∈ S, L.grade i) -
    (degreeSixFloor m + (9 - m - 2) + L.excess x S)

theorem degreeSix_zero_excess_of_slack_zero {L : DegreeSixLabel} (h : DegreeSixAmbient G e L)
    {x : Fin 14} {m : Nat} {K : Finset (Fin n)} {S : Finset (Fin 14)}
    (hNine : L.grade x = 9) (hm : m ≤ 3) (hInd : G.IsIndepSet K) (hLocal : OrdinaryLocal G K)
    (hChain : OrdinaryEnlargementChain G (bareNeighborhood G (e x)) K m)
    (hSupport : highLabels e K = S) (hSlack : degreeSixSlack L x m S = 0) :
    (∑ l ∈ (univ \ univ.map e) \ K, (bareContacts G K l - 2)) = 0 := by
  have hCost := degreeSix_terminal_low_charges h hNine hm hInd hLocal hChain
  change _ + _ ≤ degreeSixSlack L x m (highLabels e K) at hCost
  rw [hSupport, hSlack] at hCost
  omega

/-- Project the distinct missed entrants from a saturated swap chain to
the label sets of a zero-excess receiver. -/
theorem degreeSix_zero_receiver_requires_missed_entrants {L : DegreeSixLabel}
    (h : DegreeSixAmbient G e L)
    (hCaps : ∀ i, L.grade i ≤ 10 ∧ L.spokes i ≤ 8 ∧ L.grade i ≤ 8 + (8 - L.spokes i))
    {x : Fin 14} {m : Nat} {K R : Finset (Fin n)} {S T : Finset (Fin 14)}
    (hIndR : G.IsIndepSet R) (hChain : OrdinaryEnlargementChain G (bareNeighborhood G (e x)) K m)
    (hS : highLabels e K = S) (hT : highLabels e R = T)
    (hWidth : S.card = (L.neighbors x).card + 2 * m) (hxS : x ∉ S) (hxT : x ∈ T)
    (hData : ∀ i ∈ S, i ∉ L.neighbors x → L.grade i = 9 ∧ (L.neighbors i).card ≤ 3)
    (hZero : (∑ l ∈ (univ \ univ.map e) \ R, (bareContacts G R l - 2)) = 0) :
    m ≤ ((S \ L.neighbors x) \ T).card := by
  classical
  let H := (univ : Finset (Fin 14)).map e
  let I := bareNeighborhood G (e x)
  have hGain : (K ∩ H).card = (I ∩ H).card + 2 * m := by
    rw [← highLabels_map, card_map, hS, h.oldHigh]
    exact hWidth
  have hNew := (enlargement_chain_of_full_high_gain hChain.toEnlargementChain hGain).2.2
  have hCenterR : e x ∈ R := (mem_highLabels e R x).mp (hT.symm ▸ hxT)
  have hCenterNew : e x ∉ K \ I := fun hxNew =>
    hxS (hS ▸ (mem_highLabels e K x).mpr (mem_sdiff.mp hxNew).1)
  have hGood (z : Fin n) (hz : z ∈ K \ I) (l : Fin n) (hl : l ∉ H) (hAdj : G.Adj z l) :
      Bare G z l := by
    obtain ⟨i, _, rfl⟩ := mem_map.mp (hNew hz)
    obtain ⟨hiK, hiI⟩ := mem_sdiff.mp hz
    obtain ⟨hiNine, hiWidth⟩ := hData i (hS ▸ (mem_highLabels e K i).mpr hiK)
      (fun hi => hiI ((h.old x i).mpr hi))
    exact h.nineLowGood hCaps i hiNine hiWidth l hl hAdj
  have hCount := saturated_receiver_missing_ge_moves hChain hGain
    (fun l hl => (mem_filter.mp hl).2)
    (mem_inter.mpr ⟨hCenterR, mem_map.mpr ⟨x, mem_univ _, rfl⟩⟩)
    hCenterNew hGood hIndR hZero
  have hMap : ((K \ I) \ R) = ((S \ L.neighbors x) \ T).map e := by
    ext z
    constructor
    · intro hz
      obtain ⟨hzNew, hzR⟩ := mem_sdiff.mp hz
      obtain ⟨i, _, rfl⟩ := mem_map.mp (hNew hzNew)
      obtain ⟨hiK, hiI⟩ := mem_sdiff.mp hzNew
      exact mem_map.mpr ⟨i, mem_sdiff.mpr ⟨mem_sdiff.mpr
        ⟨hS ▸ (mem_highLabels e K i).mpr hiK, fun hi => hiI ((h.old x i).mpr hi)⟩,
        fun hi => hzR ((mem_highLabels e R i).mp (hT.symm ▸ hi))⟩, rfl⟩
    · intro hz
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hz
      obtain ⟨hiS, hiT⟩ := mem_sdiff.mp hi
      obtain ⟨hiKS, hiIS⟩ := mem_sdiff.mp hiS
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_highLabels e K i).mp (hS.symm ▸ hiKS),
        fun hi => hiIS ((h.old x i).mp hi)⟩, fun hi => hiT (hT ▸ (mem_highLabels e R i).mpr hi)⟩
  rw [hMap, card_map] at hCount
  exact hCount

/-- The old center and all but one entrant of a saturated XI cannot be in
a receiver with zero omitted-low excess. -/
theorem degreeSix_zero_receiver_blocks_saturated_terminal {L : DegreeSixLabel}
    (h : DegreeSixAmbient G e L)
    (hCaps : ∀ i, L.grade i ≤ 10 ∧ L.spokes i ≤ 8 ∧ L.grade i ≤ 8 + (8 - L.spokes i))
    {x y : Fin 14} {K R : Finset (Fin n)} {S T : Finset (Fin 14)}
    (hIndR : G.IsIndepSet R) (hChain : OrdinaryEnlargementChain G (bareNeighborhood G (e x)) K 2)
    (hS : highLabels e K = S) (hT : highLabels e R = T)
    (hWidth : S.card = (L.neighbors x).card + 4) (hxS : x ∉ S) (hxT : x ∈ T)
    (hData : ∀ i ∈ S, i ∉ L.neighbors x → (i ∉ T → i = y) ∧ L.grade i = 9 ∧ (L.neighbors i).card ≤ 3)
    (hZero : (∑ l ∈ (univ \ univ.map e) \ R, (bareContacts G R l - 2)) = 0) : False := by
  have hCount := degreeSix_zero_receiver_requires_missed_entrants h hCaps hIndR hChain hS hT
    hWidth hxS hxT (fun i hi hOld => (hData i hi hOld).2) hZero
  have hCap : ((S \ L.neighbors x) \ T).card ≤ 1 := by
    calc
      _ ≤ ({y} : Finset (Fin 14)).card := card_le_card fun i hi => by
        obtain ⟨hiNew, hiT⟩ := mem_sdiff.mp hi
        obtain ⟨hiS, hiOld⟩ := mem_sdiff.mp hiNew
        exact mem_singleton.mpr ((hData i hiS hiOld).1 hiT)
      _ = 1 := card_singleton _
  omega

/-- A source with a two-swap terminal cannot have more compulsory partners
in a zero-excess receiver than its discard count plus retained budget. -/
theorem degreeSix_compulsory_partner_budget {L : DegreeSixLabel} (h : DegreeSixAmbient G e L)
    {x : Fin 14} {K R : Finset (Fin n)} {S T A : Finset (Fin 14)} {b : Nat}
    (hNine : L.grade x = 9) (hInd : G.IsIndepSet K) (hLocal : OrdinaryLocal G K)
    (hChain : OrdinaryEnlargementChain G (bareNeighborhood G (e x)) K 2)
    (hS : highLabels e K = S) (hIndR : G.IsIndepSet R) (hT : highLabels e R = T)
    (hZero : (∑ l ∈ (univ \ univ.map e) \ R, (bareContacts G R l - 2)) = 0)
    (hx : x ∈ T) (hxA : x ∉ A) (hAT : A ⊆ T)
    (hCover : ∀ i ∈ A, ∃ l ∉ univ.map e, Bare G (e x) l ∧ Bare G (e i) l)
    (hSat : ∀ i ∈ A, i ∉ S ∧ 2 ≤ L.crossings i S)
    (hSlack : degreeSixSlack L x 2 S = b) : A.card ≤ 2 + b := by
  classical
  let H := (univ : Finset (Fin 14)).map e
  let U := ((H \ K).erase (e x)).filter fun z => 2 ≤ bareContacts G (K ∩ H) z
  have hxR : e x ∈ R ∩ H := mem_inter.mpr
    ⟨(mem_highLabels e R x).mp (hT.symm ▸ hx), mem_map.mpr ⟨x, mem_univ _, rfl⟩⟩
  have hxNot : e x ∉ A.map e := by simpa using hxA
  have hAR : A.map e ⊆ R ∩ H := by
    rw [← highLabels_map e R, hT]
    exact map_subset_map.mpr hAT
  have hASat : A.map e ⊆ U := by
    intro z hz
    obtain ⟨i, hiA, rfl⟩ := mem_map.mp hz
    obtain ⟨hiOmitted, hiContact⟩ := hSat i hiA
    have hix : i ≠ x := fun he => hxA (he ▸ hiA)
    have hiK : e i ∉ K := fun hi => hiOmitted (hS ▸ (mem_highLabels e K i).mpr hi)
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨fun he => hix (e.injective he),
      mem_sdiff.mpr ⟨mem_map.mpr ⟨i, mem_univ _, rfl⟩, hiK⟩⟩, ?_⟩
    rw [← highLabels_map e K, hS, bareContacts_map_high_labels e L.neighbors h.bare]
    simpa [DegreeSixLabel.crossings, inter_comm] using hiContact
  have hCoverMap (z : Fin n) (hz : z ∈ A.map e) : ∃ l ∉ H, Bare G (e x) l ∧ Bare G z l := by
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hz
    exact hCover i hi
  have hBudget : (∑ l ∈ K \ H, bareContacts G U l) ≤ b := by
    have hCost := degreeSix_terminal_low_charges h hNine (by decide) hInd hLocal hChain
    change (∑ l ∈ (univ \ H) \ K, (bareContacts G K l - 2)) +
      (∑ l ∈ K \ H, bareContacts G U l) ≤ degreeSixSlack L x 2 (highLabels e K) at hCost
    rw [hS, hSlack] at hCost
    omega
  have hBound := compulsory_partners_le_discard_and_retained_budgets hIndR hZero hxR hxNot hAR hASat hCoverMap
    (enlargement_chain_bounds hChain.toEnlargementChain).2.1 hBudget
  simpa only [card_map] using hBound

end Erdos151.Order67
