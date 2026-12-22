import Order67ThirteenHighTwelveEightTenAtMostNine

/-! Five eight-spoke tens would need ten distinct exterior high neighbors. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_eight_ten_count_ge_six_of_nonempty
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : (eightTenHighs G H).Nonempty) : 6 ≤ (eightTenHighs G H).card := by
  let P := eightTenHighs G H
  have hPH : P ⊆ H := filter_subset _ _
  have hNoQ : ∀ x ∈ H, bareDegree G x = 11 → spokes G H x ≠ 7 :=
    fun x hx hb hc => rank_twelve_seven_eleven_impossible ctx hH hAlpha hx hb hc
  have hLocal (v : Fin 67) (hv : v ∈ P) : ∃ J : Finset (Fin 67), G.IsIndepSet J ∧
      bareRow G v ∩ H ⊆ J ∧ v ∉ J ∧ 4 ≤ (J ∩ P).card := by
    obtain ⟨hvH,hv8,hv10⟩ := mem_filter.mp hv
    obtain ⟨J,hJ,h12,h6,hKeep,hRet,hTot,_⟩ := rank_twelve_eight_ten_terminal ctx hH hAlpha hvH hv10 hv8
    obtain ⟨hSel,_,_⟩ := rank_twelve_eight_ten_terminal_p_count ctx hH hAlpha hNoQ hvH hJ h12 h6 hRet.ge hTot
    exact ⟨J,hJ,hKeep,TwelveHighUpper.omitted_of_positive_low_contacts hJ (lt_of_lt_of_le (by decide : 0 < 6) hRet.ge),hSel⟩
  by_contra! hFew
  change P.card < 6 at hFew
  obtain ⟨p,hp⟩ := hP
  obtain ⟨J,_,_,hpJ,hJ4⟩ := hLocal p hp
  have hSub (v : Fin 67) (K : Finset (Fin 67)) (hvK : v ∉ K) : K ∩ P ⊆ P.erase v := fun x hx =>
    mem_erase.mpr ⟨fun he => hvK (he ▸ (mem_inter.mp hx).1),(mem_inter.mp hx).2⟩
  have hP5 : P.card = 5 := by
    have h := card_le_card (hSub p J hpJ)
    rw [card_erase_of_mem hp] at h
    change (J ∩ P).card ≤ P.card - 1 at h
    omega
  have hWitness (v : Fin 67) (hv : v ∈ P) : ∃ K : Finset (Fin 67), G.IsIndepSet K ∧
      bareRow G v ∩ H ⊆ K ∧ P.erase v ⊆ K := by
    obtain ⟨K,hI,hKeep,hvK,hK4⟩ := hLocal v hv
    have he := eq_of_subset_of_card_le (hSub v K hvK) (by rw [card_erase_of_mem hv,hP5]; exact hK4)
    exact ⟨K,hI,hKeep,he ▸ inter_subset_left⟩
  have hInd (x : Fin 67) (hx : x ∈ P) (y : Fin 67) (hy : y ∈ P) : ¬ Bare G x y := by
    intro hxy
    have hy' : y ∈ P.erase x := mem_erase.mpr ⟨hxy.1.ne.symm,hy⟩
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < ((P.erase x).erase y).card by
      rw [card_erase_of_mem hy',card_erase_of_mem hx,hP5]; decide)
    obtain ⟨hvy,hv⟩ := mem_erase.mp hv
    obtain ⟨hvx,hvP⟩ := mem_erase.mp hv
    obtain ⟨K,hI,_,hKeep⟩ := hWitness v hvP
    exact hI (hKeep (mem_erase.mpr ⟨hvx.symm,hx⟩)) (hKeep (mem_erase.mpr ⟨hvy.symm,hy⟩)) hxy.1.ne hxy.1
  let R (v : Fin 67) := (H \ P).filter (Bare G v)
  have hR2 (v : Fin 67) (hv : v ∈ P) : (R v).card = 2 := by
    have he : R v = H.filter (Bare G v) := by
      ext x
      constructor
      · intro hx
        exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩
      · intro hx
        obtain ⟨hxH,hvx⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxH,fun hxP => hInd v hv x hxP hvx⟩,hvx⟩
    obtain ⟨_,hv8,hv10⟩ := mem_filter.mp hv
    obtain ⟨h1,h2⟩ := bare_row_cut (G := G) (H := H) v
    rw [he]
    change bareContacts G H v = 2
    omega
  have hSep : (P : Set (Fin 67)).PairwiseDisjoint R := by
    intro x hx y hy hne
    apply Finset.disjoint_left.mpr
    intro w hwx hwy
    obtain ⟨K,hI,hKeep,hOthers⟩ := hWitness x hx
    obtain ⟨hw, hxw⟩ := mem_filter.mp hwx
    have hwK := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hxw⟩,(mem_sdiff.mp hw).1⟩)
    have hyK := hOthers (mem_erase.mpr ⟨hne.symm,hy⟩)
    have hyw := (mem_filter.mp hwy).2
    exact hI hyK hwK hyw.1.ne hyw.1
  have hCap := card_le_card (show P.biUnion R ⊆ H \ P from fun w hw => by
    obtain ⟨v,_,hwv⟩ := mem_biUnion.mp hw
    exact (mem_filter.mp hwv).1)
  rw [card_biUnion hSep, card_sdiff_of_subset hPH,hH,hP5,
    show (∑ v ∈ P, (R v).card) = ∑ _v ∈ P, (2 : ℕ) from sum_congr rfl hR2,
    sum_const, smul_eq_mul, hP5] at hCap
  omega

#print axioms rank_twelve_eight_ten_count_ge_six_of_nonempty
end Erdos151.Order67
