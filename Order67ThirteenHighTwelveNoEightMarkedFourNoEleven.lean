import Order67ThirteenHighTwelveNoEightMarkedFourElevenNoP
import Order67ThirteenHighTwelveNoEightMarkedFourElevenOmitted

/-! No retained local eleven exists over the marked four-high profile. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (spokeDeficit markedShortage bareRow bare_row_cut)

open Classical in
theorem rank_twelve_marked_four_no_retained_local_eleven
    {G : SimpleGraph (Fin 67)} {H T I : Finset (Fin 67)} {a : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hTH : T ⊆ H) (hT4 : T.card = 4) (haT : a ∈ T) (haI : a ∉ I)
    (hTypes : ∀ z ∈ T, z ≠ a → spokes G H z ≤ 5)
    (hRows : ∀ p ∈ T, spokes G H p = 5 → 1 ≤ bareContacts G (H \ T) p)
    (hCross : ∀ z ∈ H \ T, bareContacts G T z = 2)
    (hGrade : ∀ z ∈ H \ T, bareDegree G z ≤ 9)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hI11 : I.card = 11)
    (hWidth : (I ∩ H).card ≤ 6) (hRet : 5 ≤ bareContacts G (I \ H) a) : False := by
  let S := I ∩ H
  let U := H \ T
  let O := U \ I
  have haH := hTH haT
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  have hBudget := c.marked_budget hI (mem_sdiff.mpr ⟨ haH, haI ⟩)
  change effective G I + bareContacts G (I \ H) a + spokeDeficit G H I +
    markedShortage G H I a ≤ 5 * I.card + 2 * H.card + S.card at hBudget
  have hDef : spokeDeficit G H I = S.card + ∑ z ∈ S, (7 - spokes G H z) := by
    unfold spokeDeficit
    change (∑ z ∈ S, (8 - spokes G H z)) = _
    calc
      _ = ∑ z ∈ S, (1 + (7 - spokes G H z)) := by
        apply sum_congr rfl
        intro z hz
        have hs := hSpokes z (mem_inter.mp hz).2
        omega
      _ = _ := by rw [sum_add_distrib]; simp
  rw [hDef, hI11, hH] at hBudget
  have hDelta : (∑ z ∈ S, (7 - spokes G H z)) ≤ 2 := by omega
  have hSelected : I ∩ T = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hpI := (mem_inter.mp hp).1
    have hpT := (mem_inter.mp hp).2
    have hpa : p ≠ a := by intro he; subst p; exact haI hpI
    have hpCap := hTypes p hpT hpa
    have hpS : p ∈ S := mem_inter.mpr ⟨ hpI, hTH hpT ⟩
    have hpTerm := single_le_sum (s := S) (f := fun z => 7 - spokes G H z)
      (fun _ _ => Nat.zero_le _) hpS
    have hp5 : spokes G H p = 5 := by omega
    have hOther : ∀ z ∈ T, z ≠ p → z ≠ a → spokes G H z ≤ 6 := by
      intro z hz hzp hza
      have hc := hTypes z hz hza
      omega
    exact (rank_twelve_marked_four_local_eleven_no_five_anchor c hH hAlpha hSpokes
      hTH haT hpT haI hp5 hOther hCross (hRows p hpT hp5) hI hLocal hI11 hRet) hpI
  have hCost : ∀ z ∈ I ∩ U, bareContacts G U z ≤ 7 - spokes G H z := by
    intro z hz
    have hzU := (mem_inter.mp hz).2
    have hzH := (mem_sdiff.mp hzU).1
    have hPart := bareContacts_partition (G := G) (I := H) (H := T) z
    rw [inter_eq_right.mpr hTH] at hPart
    change bareContacts G U z + bareContacts G T z = bareContacts G H z at hPart
    have hCrossZ := hCross z hzU
    have hCut := (bare_row_cut (G := G) (H := H) z).1
    have hHigh : bareContacts G H z = (bareRow G z ∩ H).card := by
      unfold bareContacts bareRow
      congr 1
      ext w
      simp only [mem_filter, mem_inter, mem_univ, true_and]
      tauto
    have hg := hGrade z hzU
    have hs := hSpokes z hzH
    omega
  have hO := rank_twelve_marked_four_local_eleven_omitted_at_most_one c hH hAlpha hSpokes
    hTH haT haI hI hLocal hI11 hRet hSelected hCost
  change O.card ≤ 1 at hO
  have hU9 : U.card = 9 := by
    change (H \ T).card = 9
    rw [card_sdiff_of_subset hTH, hH, hT4]
  have hPart := card_sdiff_add_card_inter U I
  change O.card + (U ∩ I).card = U.card at hPart
  have hSub : U ∩ I ⊆ S := by
    intro z hz
    exact mem_inter.mpr ⟨ (mem_inter.mp hz).2, (mem_sdiff.mp (mem_inter.mp hz).1).1 ⟩
  have hSel := card_le_card hSub
  change S.card ≤ 6 at hWidth
  omega

#print axioms rank_twelve_marked_four_no_retained_local_eleven
end Erdos151.Order67
