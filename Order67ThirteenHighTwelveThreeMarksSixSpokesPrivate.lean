import Order67ThirteenHighTwelveThreeMarksSixSpokesEndpoint
import Order67ThirteenHighTwelvePhysicalMaskRules

/-! Five private lows at each mark and a capacity bound on the remaining spokes. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ManyHigh (bareRow)
open ElevenHighThirteen (lows spokes)
open RankTwelveCrossing (flipBare)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

theorem three_marks_six_spokes_five_private (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (ha : G.indepNum = 12) (h : Conclusion G H) (hCap : ∀ z ∈ H, bareDegree G z ≤ 9)
    (hSix : ∀ z ∈ H, spokes G H z ≠ 8 → spokes G H z ≤ 6)
    {u : Fin 67} (hu : u ∈ H) (h8 : spokes G H u = 8)
    (hm : (H.filter (fun z => spokes G H z = 8)).card = 3) :
    5 ≤ (highBarePrivateFiber G H u).card := by
  obtain ⟨e⟩ := LocalEndpoint.exists_endpoint (H := H) (TwelveHighUpper.bare_row_independent (G := G) u)
  obtain ⟨hn,hw,hk,hr,hl,_⟩ := three_marks_six_spokes_mark_endpoint ctx hH ha h hCap hSix hu h8 e hm
  have hout : u ∉ e.J := TwelveHighUpper.omitted_of_positive_low_contacts e.independent (by
    change 0 < e.retainedLow u
    omega)
  obtain ⟨_,hDef,_⟩ := unmarked_six_spoke_budget ctx hH h hCap hSix e hu hout
  let L := e.J \ H
  have hPart := card_sdiff_add_card_inter e.J H
  change L.card + e.width = e.J.card at hPart
  have hL : L.card = 5 := by omega
  have hAll : L.filter (Bare G u) = L := eq_of_subset_of_card_le (filter_subset _ _) (by
    change L.card ≤ e.retainedLow u
    omega)
  have hB (l : Fin 67) (hl : l ∈ L) : Bare G u l := (mem_filter.mp (hAll.symm ▸ hl)).2
  have hOne (l : Fin 67) (hl : l ∈ L) : 1 ≤ bareContacts G H l :=
    card_pos.mpr ⟨u,mem_filter.mpr ⟨hu,flipBare (hB l hl)⟩⟩
  have hBal := e.exact_balance ctx hH
  change _ + (∑ l ∈ L, bareContacts G H l) + _ + e.lowExcess + _ + e.deficit =
    5*e.J.card+26+e.markCount at hBal
  have hEff := e.floor_le ctx
  have hf : e.floor = 74 := by simp [Endpoint.floor,hn]
  have heq : (∑ _l ∈ L, (1 : ℕ)) = ∑ l ∈ L, bareContacts G H l := by
    have hsum := sum_le_sum hOne
    rw [sum_const,smul_eq_mul,mul_one] at hsum ⊢
    omega
  have hSingle := (sum_eq_sum_iff_of_le hOne).mp heq
  apply hL.ge.trans
  apply card_le_card
  intro l hlL
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hlL).2⟩,hB l hlL,?_⟩
  intro y hy hyb
  by_contra hne
  have hPair : ({y,u} : Finset (Fin 67)) ⊆ H.filter (Bare G l) :=
    insert_subset (mem_filter.mpr ⟨hy,flipBare hyb⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨hu,flipBare (hB l hlL)⟩))
  have hTwo : 2 ≤ bareContacts G H l := by simpa [bareContacts,hne] using card_le_card hPair
  have he := hSingle l hlL
  omega

noncomputable def sharedMarkLows (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) (u : Fin 67) :=
  ((lows H).filter (Bare G u)) \ highBarePrivateFiber G H u

theorem shared_mark_lows_card {u : Fin 67} (h8 : spokes G H u = 8)
    (hFive : 5 ≤ (highBarePrivateFiber G H u).card) : (sharedMarkLows G H u).card ≤ 3 := by
  have hSub : highBarePrivateFiber G H u ⊆ (lows H).filter (Bare G u) :=
    fun _ hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.1⟩
  change ((lows H).filter (Bare G u)).card = 8 at h8
  rw [sharedMarkLows,card_sdiff_of_subset hSub,h8]
  omega

theorem selected_pure_shared_capacity (h : Conclusion G H) (e : Endpoint G H I) {u : Fin 67}
    (hu : u ∈ H) (h8 : spokes G H u = 8) {P : Finset (Fin 67)} (hP : P ⊆ e.J ∩ H)
    (hOff : u ∉ P) (hPure : ∀ y ∈ P, ∀ l ∉ H, G.Adj y l → Bare G y l) :
    let D := sharedMarkLows G H u \ e.J
    P.card + (if u ∈ e.J then D.card else 0) ≤ 2*D.card + e.lowExcess := by
  intro D
  let S := e.J ∩ H
  have hL (l : Fin 67) (hl : l ∈ D) : l ∈ lows H :=
    (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp hl).1).1).1
  have huL (l : Fin 67) (hl : l ∈ D) : Bare G l u :=
    flipBare (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp hl).1).1).2
  have hFind (y : Fin 67) (hy : y ∈ P) : 1 ≤ bareContacts G D y := by
    have hyH := (mem_inter.mp (hP hy)).2
    obtain ⟨l,hl,hul,hyAdj⟩ := (h.1 u hu h8).2 y hyH
    have hyb := hPure y hy l (mem_sdiff.mp hl).2 hyAdj
    have hn : l ∉ highBarePrivateFiber G H u := fun hp =>
      hOff ((mem_filter.mp hp).2.2 y hyH hyb ▸ hy)
    have hout : l ∉ e.J := fun hin => e.independent (mem_inter.mp (hP hy)).1 hin hyAdj.ne hyAdj
    exact card_pos.mpr ⟨l,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨hl,hul⟩,hn⟩,hout⟩,hyb⟩⟩
  have hDemand := sum_le_sum hFind
  rw [sum_const,smul_eq_mul,mul_one,sum_bareContacts_comm] at hDemand
  have hPair (l : Fin 67) (hl : l ∈ D) :
      bareContacts G P l + (if u ∈ e.J then 1 else 0) ≤ bareContacts G S l := by
    split
    · rename_i huJ
      have hs := card_le_card (filter_subset_filter (Bare G l) (insert_subset (mem_inter.mpr ⟨huJ,hu⟩) hP))
      rw [filter_insert,if_pos (huL l hl),card_insert_of_notMem (fun hh => hOff (mem_filter.mp hh).1)] at hs
      exact hs
    · exact (Nat.add_zero _).le.trans (card_le_card (filter_subset_filter _ hP))
  have hEx := RankTwelveMask.common_support_low_excess e (Subset.rfl : S ⊆ e.J ∩ H)
  have hSum (l : Fin 67) (hl : l ∈ D) :
      bareContacts G S l ≤ 2 + ((RankElevenLowIncidence.highMask G H l ∩ S).card - 2) := by
    rw [RankTwelveMask.support_mask_card (inter_subset_right : S ⊆ H)]
    change bareContacts G S l ≤ 2 + (bareContacts G S l - 2)
    omega
  have hUpper := sum_le_sum hSum
  rw [sum_add_distrib,sum_const,smul_eq_mul] at hUpper
  have hExtra := sum_le_sum_of_subset_of_nonneg (f := fun l =>
    (RankElevenLowIncidence.highMask G H l ∩ S).card-2) (show D ⊆ lows H from fun l hl => hL l hl)
    (fun _ _ _ => Nat.zero_le _)
  have hLower := sum_le_sum hPair
  rw [sum_add_distrib,sum_const,smul_eq_mul] at hLower
  split <;> rename_i hCase
  · simp only [hCase,if_true,mul_one] at hLower
    omega
  · simp only [hCase,if_false,mul_zero] at hLower
    omega

#print axioms three_marks_six_spokes_five_private
#print axioms shared_mark_lows_card
#print axioms selected_pure_shared_capacity
end Erdos151.Order67.AfterIsolation
