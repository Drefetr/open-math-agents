import Order67ThirteenHighTwelveSevenElevenColumns

/-! A seven-spoke degree-eleven hub would force a large family of high terminal centers. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)
open ThirteenHighThirteen (bareContacts_union_disjoint)

open Classical in
theorem rank_twelve_seven_eleven_terminal_family
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hvH : v ∈ H) (hv11 : bareDegree G v = 11) (hv7 : spokes G H v = 7) :
    let P := eightTenHighs G H
    let Q := H.filter (fun x => bareDegree G x = 11 ∧ spokes G H x = 7)
    let U := P ∪ Q
    10 ≤ U.card ∧ 3 ≤ Q.card ∧
      ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ J.card = 12 ∧ (J ∩ H).card = 6 ∧ J ∩ H ⊆ U := by
  intro P Q U
  have hPH : P ⊆ H := filter_subset _ _
  have hQH : Q ⊆ H := filter_subset _ _
  have hUH : U ⊆ H := union_subset hPH hQH
  have hvQ : v ∈ Q := mem_filter.mpr ⟨hvH,hv11,hv7⟩
  have hvU : v ∈ U := mem_union_right _ hvQ
  have hQClosed (q : Fin 67) (hq : q ∈ Q) : H.filter (Bare G q) ⊆ U := by
    obtain ⟨hqH,hq11,hq7⟩ := mem_filter.mp hq
    obtain ⟨K,_,hK12,hK6,hKeep,_,_,hDef,hRaw,_⟩ :=
      rank_twelve_seven_eleven_terminal ctx hH hAlpha hqH hq11 hq7
    obtain ⟨hKU,_,_⟩ := rank_twelve_seven_eleven_terminal_types ctx hH hAlpha hK12 hK6 hDef hRaw
    intro x hx
    obtain ⟨hxH,hqx⟩ := mem_filter.mp hx
    exact hKU (mem_inter.mpr ⟨hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hqx⟩,hxH⟩),hxH⟩)
  obtain ⟨J,hJ,hJ12,hJ6,hKeep,hRet,hTotal,hDef,hRaw,_⟩ :=
    rank_twelve_seven_eleven_terminal ctx hH hAlpha hvH hv11 hv7
  obtain ⟨hJU,hJP,hJQ⟩ := rank_twelve_seven_eleven_terminal_types ctx hH hAlpha hJ12 hJ6 hDef hRaw
  have hCols := rank_twelve_seven_eleven_terminal_columns ctx hH hAlpha hvH hv11 hv7
    hJ hJ12 hJ6 hKeep hTotal hDef hRaw
  let S := J ∩ H
  let X := S ∩ P
  let Y := S ∩ Q
  let W := H \ U
  change S ⊆ U at hJU
  change X.card = 4 at hJP
  change Y.card = 2 at hJQ
  have hvJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) v)
  have hvY : v ∉ Y := fun h => hvJ (mem_inter.mp (mem_inter.mp h).1).1
  have h3Q : 3 ≤ Q.card := by
    have h := card_le_card (insert_subset hvQ (show Y ⊆ Q from inter_subset_right))
    rw [card_insert_of_notMem hvY,hJQ] at h
    exact h
  have hDisj : Disjoint X Y := disjoint_left.mpr fun x hx hy => by
    have h10 := (mem_filter.mp (mem_inter.mp hx).2).2.2
    have h11 := (mem_filter.mp (mem_inter.mp hy).2).2.1
    omega
  have hJoin : X ∪ Y = S := by
    change (S ∩ P) ∪ (S ∩ Q) = S
    rw [← inter_union_distrib_left, inter_eq_left.mpr hJU]
  have hXH (x : Fin 67) (hx : x ∈ X) : bareContacts G H x = 2 := by
    obtain ⟨_,hc,hb⟩ := mem_filter.mp (mem_inter.mp hx).2
    obtain ⟨h,h'⟩ := bare_row_cut (G := G) (H := H) x
    omega
  have hXSum : (∑ x ∈ X, bareContacts G H x) = 8 := by
    rw [show (∑ x ∈ X, bareContacts G H x) = ∑ _x ∈ X, (2 : ℕ) from sum_congr rfl hXH, sum_const, smul_eq_mul,hJP]
  have hWCols (w : Fin 67) (hw : w ∈ W) : bareContacts G X w = 2 := by
    obtain ⟨hwH,hwU⟩ := mem_sdiff.mp hw
    have hwJ : w ∉ J := fun hin => hwU (hJU (mem_inter.mpr ⟨hin,hwH⟩))
    have hwv : w ≠ v := fun e => hwU (e.symm ▸ hvU)
    have hl := hCols w (mem_erase.mpr ⟨hwv,mem_sdiff.mpr ⟨hwH,hwJ⟩⟩)
    have he : bareContacts G Y w = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨hqY,hwq⟩ := mem_filter.mp hq
      exact hwU (hQClosed q (mem_inter.mp hqY).2 (mem_filter.mpr ⟨hwH,flipBare hwq⟩))
    have hh := bareContacts_union_disjoint (G := G) hDisj w
    rw [hJoin,he,add_zero] at hh
    change bareContacts G S w = 2 at hl
    omega
  have hV4 : 4 ≤ bareContacts G S v := by
    have hPart := bareContacts_partition (G := G) (I := J) (H := H) v
    change bareContacts G (J \ H) v + bareContacts G S v = bareContacts G J v at hPart
    omega
  have hV2 : 2 ≤ bareContacts G X v := by
    have h := bareContacts_union_disjoint (G := G) hDisj v
    rw [hJoin] at h
    have hYle : bareContacts G Y v ≤ Y.card := card_le_card (filter_subset _ _)
    omega
  have hSumW : (∑ w ∈ W, bareContacts G X w) = 2 * W.card := by
    rw [show (∑ w ∈ W, bareContacts G X w) = ∑ _w ∈ W, (2 : ℕ) from sum_congr rfl hWCols, sum_const, smul_eq_mul, Nat.mul_comm]
  have hvW : v ∉ W := fun h => (mem_sdiff.mp h).2 hvU
  have hSub : insert v W ⊆ H := insert_subset hvH sdiff_subset
  have hRoom := sum_le_sum_of_subset_of_nonneg (f := bareContacts G X) hSub (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert hvW,hSumW,sum_bareContacts_comm H X,hXSum] at hRoom
  have hCard : W.card = 13 - U.card := by change (H \ U).card = _; rw [card_sdiff_of_subset hUH,hH]
  exact ⟨by omega,h3Q,J,hJ,hJ12,hJ6,hJU⟩

#print axioms rank_twelve_seven_eleven_terminal_family
end Erdos151.Order67
