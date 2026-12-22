import Order67ThirteenHighTwelveNoEightAllNineElevenATypes
import Order67ThirteenHighTwelveElevenAWeightedLows
import Order67ThirteenHighThirteenQEmpty

/-! The two six-spoke highs are nonadjacent bare and have at least five common bare lows. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow bare_row_cut)
open ThirteenHighThirteen (bareContacts_union_disjoint)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_no_eight_all_nine_eleven_a_low_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v = 9)
    (hpH : p ∈ H) (hqH : q ∈ H) (hpq : p ≠ q) (hp6 : spokes G H p = 6) (hq6 : spokes G H q = 6)
    (hA11 : (H.filter (fun v => spokes G H v = 7)).card = 11)
    (hDPair : H \ H.filter (fun v => spokes G H v = 7) = {p, q}) :
    ¬ Bare G p q ∧
    5 ≤ (((lows H).filter (Bare G p)) ∩ ((lows H).filter (Bare G q))).card ∧
    ∀ l ∈ lows H, Bare G p l ∨ Bare G q l → 4 ≤ bareContacts G H l := by
  let A := H.filter (fun v => spokes G H v = 7)
  let D := H \ A
  let L := lows H
  change A.card = 11 at hA11
  change D = {p, q} at hDPair
  have hAH : A ⊆ H := filter_subset _ _
  have hDH : D ⊆ H := sdiff_subset
  have hAD : Disjoint A D := disjoint_left.mpr fun v ha hd => (mem_sdiff.mp hd).2 ha
  have hUnion : A ∪ D = H := union_sdiff_of_subset hAH
  have hL54 : L.card = 54 := by simp [L, lows, card_sdiff_of_subset (subset_univ H), hH]
  have hD2 : D.card = 2 := by rw [hDPair, card_pair hpq]
  have hL5 (l : Fin 67) (hl : l ∈ L) : bareContacts G H l ≤ 5 :=
    (card_le_card (filter_subset_filter _ (subset_univ H))).trans (ctx.lowGrade l (mem_sdiff.mp hl).2)
  have hD6 (v : Fin 67) (hv : v ∈ D) : spokes G H v = 6 := by
    rw [hDPair] at hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with e | e <;> simp [e, hp6, hq6]
  have hD3 (v : Fin 67) (hv : v ∈ D) : bareContacts G H v = 3 := by
    have h := (bare_row_cut (G := G) (H := H) v).1
    rw [(bare_row_cut (G := G) (H := H) v).2, hB v (hDH hv), hD6 v hv] at h
    omega
  have hDInc : (∑ l ∈ L, bareContacts G D l) = 12 := by
    rw [sum_bareContacts_comm L D]
    change (∑ v ∈ D, spokes G H v) = 12
    rw [show (∑ v ∈ D, spokes G H v) = ∑ _v ∈ D, (6 : ℕ) from sum_congr rfl hD6, sum_const, smul_eq_mul, hD2]
  have hInc : (∑ l ∈ L, bareContacts G H l) = 89 := by
    rw [sum_bareContacts_comm L H]
    change (∑ v ∈ H, spokes G H v) = 89
    have he := sum_sdiff (f := spokes G H) hAH
    have h1 : (∑ v ∈ A, spokes G H v) = 77 := by
      rw [show (∑ v ∈ A, spokes G H v) = ∑ _v ∈ A, (7 : ℕ) from
        sum_congr rfl (fun v hv => (mem_filter.mp hv).2), sum_const, smul_eq_mul, hA11]
    have h2 : (∑ v ∈ D, spokes G H v) = 12 := by rwa [sum_bareContacts_comm L D] at hDInc
    change (∑ v ∈ D, spokes G H v) + _ = _ at he
    omega
  have hRows (a : Fin 67) (ha : a ∈ A) : ∃ R : Finset (Fin 67), R ⊆ L.filter (Bare G a) ∧ R.card = 5 ∧
      (∑ l ∈ R, (bareContacts G H l - 1)) + bareContacts G D a ≤ 2 := by
    obtain ⟨haH, ha7⟩ := mem_filter.mp ha
    obtain ⟨J, R, hKeep, hRSub, hR5, hCost⟩ := rank_twelve_no_eight_a_retained_cost ctx hH hAlpha hSp haH (hB a haH) ha7
    let S := D.filter (Bare G a)
    have hSub : S ⊆ J ∩ H := by
      intro v hv
      obtain ⟨hvD, hav⟩ := mem_filter.mp hv
      exact mem_inter.mpr ⟨hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hav⟩, hDH hvD⟩), hDH hvD⟩
    have hSum : (∑ v ∈ S, (7 - spokes G H v)) = bareContacts G D a := by
      have he : (∑ v ∈ S, (7 - spokes G H v)) = ∑ _v ∈ S, (1 : ℕ) := sum_congr rfl fun v hv => by
        rw [hD6 v (mem_filter.mp hv).1]
      rw [he, sum_const, smul_eq_mul, mul_one]
      rfl
    have hUp := sum_le_sum_of_subset_of_nonneg hSub (fun v _ _ => Nat.zero_le (7 - spokes G H v))
    rw [hSum] at hUp
    exact ⟨R, hRSub, hR5, by omega⟩
  let R := fun a => if ha : a ∈ A then Classical.choose (hRows a ha) else ∅
  have hSpec (a : Fin 67) (ha : a ∈ A) : R a ⊆ L.filter (Bare G a) ∧ (R a).card = 5 ∧
      (∑ l ∈ R a, (bareContacts G H l - 1)) + bareContacts G D a ≤ 2 := by
    simpa only [R, dif_pos ha] using Classical.choose_spec (hRows a ha)
  have hRet : (∑ a ∈ A, (R a).card) = 55 := by
    rw [show (∑ a ∈ A, (R a).card) = ∑ _a ∈ A, (5 : ℕ) from
      sum_congr rfl (fun a ha => (hSpec a ha).2.1), sum_const, smul_eq_mul, hA11]
  have hCost := sum_le_sum (s := A) (f := fun a => (∑ l ∈ R a, (bareContacts G H l - 1)) + bareContacts G D a)
    (g := fun _ => (2 : ℕ)) (fun a ha => (hSpec a ha).2.2)
  rw [sum_add_distrib, sum_const, smul_eq_mul, hA11, sum_bareContacts_comm A D] at hCost
  have hCross (v : Fin 67) (hv : v ∈ D) : bareContacts G A v + bareContacts G D v = 3 := by
    have h := bareContacts_union_disjoint (G := G) hAD v
    rw [hUnion, hD3 v hv] at h
    exact h.symm
  have hSmallD (v : Fin 67) (hv : v ∈ D) : bareContacts G D v ≤ 1 := by
    have hs : D.filter (Bare G v) ⊆ D.erase v := fun x hx =>
      mem_erase.mpr ⟨(mem_filter.mp hx).2.1.ne.symm, (mem_filter.mp hx).1⟩
    have h := card_le_card hs
    rw [card_erase_of_mem hv, hD2] at h
    exact h
  have hWeighted := eleven_a_weighted_low_pool R hAH hDH hAD hL54 hL5 (fun a ha => (hSpec a ha).1) hInc hDInc hRet
  have hNo : ¬ Bare G p q := by
    intro hBare
    have ht (l : Fin 67) (_ : l ∈ L) : bareContacts G D l ≤ 1 := by
      by_cases hlp : Bare G l p
      · have hnq : ¬ Bare G l q := fun h => hBare.2 ⟨l, hlp.1, h.1⟩
        unfold bareContacts
        rw [hDPair, filter_insert, if_pos hlp, filter_singleton, if_neg hnq]
        simp
      · unfold bareContacts
        rw [hDPair, filter_insert, if_neg hlp]
        exact (card_filter_le _ _).trans (card_singleton _).le
    have hCross4 : 4 ≤ ∑ v ∈ D, bareContacts G A v := by
      have hh := sum_le_sum (s := D) (f := fun _ => (2 : ℕ)) (g := bareContacts G A) (fun v hv => by
        have h := hCross v hv
        have hc := hSmallD v hv
        omega)
      rwa [sum_const, smul_eq_mul, hD2] at hh
    exact hWeighted.1 ht (by omega)
  have hDZero (v : Fin 67) (hv : v ∈ D) : bareContacts G D v = 0 := by
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro x hx h
    rw [hDPair] at hv hx
    simp only [mem_insert, mem_singleton] at hv hx
    rcases hv with hv | hv <;> rcases hx with hx | hx
    · exact h.1.ne (hv.trans hx.symm)
    · exact hNo (hv ▸ hx ▸ h)
    · exact hNo (flipBare (hv ▸ hx ▸ h))
    · exact h.1.ne (hv.trans hx.symm)
  have hCross6 : (∑ v ∈ D, bareContacts G A v) = 6 := by
    rw [show (∑ v ∈ D, bareContacts G A v) = ∑ _v ∈ D, (3 : ℕ) from sum_congr rfl (by
      intro v hv
      have h := hCross v hv
      rw [hDZero v hv, add_zero] at h
      exact h), sum_const, smul_eq_mul, hD2]
  obtain ⟨hPool, hDeg⟩ := hWeighted.2 (by omega)
  have hpD : p ∈ D := hDPair.symm ▸ mem_insert_self _ _
  have hqD : q ∈ D := hDPair.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have hPos (l : Fin 67) (hl : Bare G p l ∨ Bare G q l) : 0 < bareContacts G D l := by
    apply card_pos.mpr
    exact hl.elim (fun h => ⟨p, mem_filter.mpr ⟨hpD, flipBare h⟩⟩)
      (fun h => ⟨q, mem_filter.mpr ⟨hqD, flipBare h⟩⟩)
  refine ⟨hNo, ?_, fun l hl h => hDeg l hl (hPos l h)⟩
  let Lp := L.filter (Bare G p)
  let Lq := L.filter (Bare G q)
  have hSub : Lp ∪ Lq ⊆ L.filter (fun l => 0 < bareContacts G D l) := by
    intro l hl
    rcases mem_union.mp hl with hl | hl
    · exact mem_filter.mpr ⟨(mem_filter.mp hl).1, hPos l (Or.inl (mem_filter.mp hl).2)⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp hl).1, hPos l (Or.inr (mem_filter.mp hl).2)⟩
  have hCard := card_union_add_card_inter Lp Lq
  have hSmall := (card_le_card hSub).trans hPool
  change Lp.card = 6 at hp6
  change Lq.card = 6 at hq6
  change 5 ≤ (Lp ∩ Lq).card
  omega

#print axioms rank_twelve_no_eight_all_nine_eleven_a_low_profile
end Erdos151.Order67
