import Order67ThirteenHighTwelveNoEightNoTenOneLowerRow

/-! In the single-lower-grade case, all grade-nine highs are A or see the lower high as (9,6). -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_no_eight_no_ten_one_lower_types
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v ≤ 9)
    (haH : a ∈ H) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7)
    (huH : u ∈ H) (hu8 : bareDegree G u ≤ 8)
    (hOnly : ∀ v ∈ H, v ≠ u → bareDegree G v = 9) :
    ∀ v ∈ H, v ≠ u → spokes G H v = 7 ∨ (spokes G H v = 6 ∧ Bare G u v) := by
  let A := H.filter (fun v => bareDegree G v = 9 ∧ spokes G H v = 7)
  let T := H.filter (fun v => bareDegree G v = 9 ∧ spokes G H v = 6 ∧ Bare G u v)
  let R := H \ insert u (A ∪ T)
  have hRInfo (v : Fin 67) (hv : v ∈ R) : v ∈ H ∧ v ≠ u ∧ v ∉ A ∧ v ∉ T := by
    simpa [R] using hv
  have hNotA (v : Fin 67) (hv : v ∈ R) (w : Fin 67) (hw : w ∈ A) : ¬ Bare G v w := by
    intro hvw
    obtain ⟨hvH, _, hvA, hvT⟩ := hRInfo v hv
    obtain ⟨hwH, hw9, hw7⟩ := mem_filter.mp hw
    obtain ⟨J, _, _, _, _, hKeep, _, _, hNine, hNT, _, _⟩ :=
      rank_twelve_no_eight_no_ten_one_lower_a_terminal ctx hH hAlpha hSp hB hwH hw9 hw7 huH hu8
    have hvJ := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, flipBare hvw⟩, hvH⟩)
    have hvS : v ∈ J ∩ H := mem_inter.mpr ⟨hvJ, hvH⟩
    have hv7 : spokes G H v ≠ 7 := fun h => hvA (mem_filter.mpr ⟨hvH, hNine v hvS, h⟩)
    exact hvT (mem_filter.mpr ⟨hvH, hNine v hvS, hNT v hvS hv7⟩)
  obtain ⟨J, _, _, _, _, _, _, _, hNine, hNT, hN2, hCols⟩ :=
    rank_twelve_no_eight_no_ten_one_lower_a_terminal ctx hH hAlpha hSp hB haH ha9 ha7 huH hu8
  let S := J ∩ H
  let N := S.filter (fun v => spokes G H v ≠ 7)
  have huJ : u ∉ J := fun huJ => by have := hNine u (mem_inter.mpr ⟨huJ, huH⟩); omega
  have haA : a ∈ A := mem_filter.mpr ⟨haH, ha9, ha7⟩
  have hNTsub : N ⊆ T := by
    intro v hv
    obtain ⟨hvS, hv7⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨(mem_inter.mp hvS).2, hNine v hvS, hNT v hvS hv7⟩
  have hN2 : N.card ≤ 2 := hN2
  have hRJ (r : Fin 67) (hr : r ∈ R) : r ∉ J := by
    obtain ⟨hrH, _, hrA, hrT⟩ := hRInfo r hr
    intro hrJ
    have hrS : r ∈ S := mem_inter.mpr ⟨hrJ, hrH⟩
    by_cases h : spokes G H r = 7
    · exact hrA (mem_filter.mpr ⟨hrH, hNine r hrS, h⟩)
    · exact hrT (hNTsub (mem_filter.mpr ⟨hrS, h⟩))
  have hRFilter (r : Fin 67) (hr : r ∈ R) : S.filter (Bare G r) = N := by
    obtain ⟨hrH, hru, hrA, _⟩ := hRInfo r hr
    have hra : r ≠ a := fun h => hrA (h ▸ haA)
    have h2 := hCols r (mem_sdiff.mpr ⟨hrH, hRJ r hr⟩) hra hru
    change bareContacts G S r = 2 at h2
    have hSub : S.filter (Bare G r) ⊆ N := by
      intro v hv
      obtain ⟨hvS, hrv⟩ := mem_filter.mp hv
      refine mem_filter.mpr ⟨hvS, ?_⟩
      intro h7
      exact hNotA r hr v (mem_filter.mpr ⟨(mem_inter.mp hvS).2, hNine v hvS, h7⟩) hrv
    exact eq_of_subset_of_card_le hSub (by change N.card ≤ bareContacts G S r; omega)
  have hNotT (r : Fin 67) (hr : r ∈ R) (w : Fin 67) (hw : w ∈ T)
      (hrw : Bare G r w) : w ∈ N := by
    obtain ⟨hrH, hru, _, _⟩ := hRInfo r hr
    obtain ⟨hwH, hw9, hw6, huw⟩ := mem_filter.mp hw
    have hwu : w ≠ u := huw.1.ne.symm
    have hwa : w ≠ a := by intro he; rw [he] at hw6; omega
    have hwJ : w ∈ J := by
      by_contra hn
      have h2 := hCols w (mem_sdiff.mpr ⟨hwH, hn⟩) hwa hwu
      let Q := S.filter (Bare G w)
      have hQ2 : Q.card = 2 := h2
      have hrQ : r ∉ Q := fun h => hRJ r hr (mem_inter.mp (mem_filter.mp h).1).1
      have huQ : u ∉ insert r Q := by
        intro h
        exact (mem_insert.mp h).elim hru.symm (fun h => huJ (mem_inter.mp (mem_filter.mp h).1).1)
      have hSub : insert u (insert r Q) ⊆ H.filter (Bare G w) := by
        intro x hx
        rcases mem_insert.mp hx with he | hx
        · subst x
          exact mem_filter.mpr ⟨huH, flipBare huw⟩
        rcases mem_insert.mp hx with he | hx
        · subst x
          exact mem_filter.mpr ⟨hrH, flipBare hrw⟩
        · exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hx).1).2, (mem_filter.mp hx).2⟩
      have hC := card_le_card hSub
      rw [card_insert_of_notMem huQ, card_insert_of_notMem hrQ, hQ2] at hC
      change 4 ≤ bareContacts G H w at hC
      have h := bare_row_cut (G := G) (H := H) w
      omega
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨hwJ, hwH⟩, by omega⟩
  intro r hrH hru
  by_contra! h
  have hr9 := hOnly r hrH hru
  have hrA : r ∉ A := fun hm => h.1 (mem_filter.mp hm).2.2
  have hrT : r ∉ T := fun hm =>
    (h.2 (mem_filter.mp hm).2.2.1) (mem_filter.mp hm).2.2.2
  have hr : r ∈ R := by simp [R, hrH, hru, hrA, hrT]
  have hrN := hRFilter r hr
  have hRN2 : N.card = 2 := by
    rw [← hrN]
    exact hCols r (mem_sdiff.mpr ⟨hrH, hRJ r hr⟩) (fun h => hrA (h ▸ haA)) hru
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < N.card by omega)
  have huw := (mem_filter.mp (hNTsub hw)).2.2.2
  have hwF : w ∈ S.filter (Bare G r) := hrN.symm ▸ hw
  have hrw := (mem_filter.mp hwF).2
  have hSub : H.filter (Bare G r) ⊆ N := by
    intro v hv
    obtain ⟨hvH, hrv⟩ := mem_filter.mp hv
    have hvu : v ≠ u := fun he => huw.2 ⟨r, he ▸ hrv.1, hrw.1⟩
    have hvA : v ∉ A := fun ha => hNotA r hr v ha hrv
    by_cases hvT : v ∈ T
    · exact hNotT r hr v hvT hrv
    · have hvR : v ∈ R := by simp [R, hvH, hvu, hvA, hvT]
      have hwF : w ∈ S.filter (Bare G v) := (hRFilter v hvR).symm ▸ hw
      have hvw := (mem_filter.mp hwF).2
      exact (hrv.2 ⟨w, hrw.1.symm, hvw.1.symm⟩).elim
  have hCap := card_le_card hSub
  change bareContacts G H r ≤ N.card at hCap
  have hDeg := bare_row_cut (G := G) (H := H) r
  have hSpR := hSp r hrH
  omega

#print axioms rank_twelve_no_eight_no_ten_one_lower_types
end Erdos151.Order67
