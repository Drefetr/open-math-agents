import Order67ThirteenHighTwelveNoEightAllNineElevenALows
import Order67ThirteenHighTwelveNoEightNineSixSuccessorChain

/-! The shared six-spoke low pool contradicts every local successor at either of its two highs. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open RankTwelveCrossing (flipBare sum_outside_contacts)

open Classical in
theorem rank_twelve_no_eight_all_nine_eleven_a_with_six_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v = 9)
    (hpH : p ∈ H) (hp6 : spokes G H p = 6)
    (hA11 : (H.filter (fun v => spokes G H v = 7)).card = 11) : False := by
  obtain ⟨q, hqH, hpq, hq6, hDPair⟩ :=
    rank_twelve_no_eight_all_nine_eleven_a_types ctx hH hAlpha hSp hB hpH hp6 hA11
  obtain ⟨_, hCommon, hDegLow⟩ :=
    rank_twelve_no_eight_all_nine_eleven_a_low_profile ctx hH hAlpha hSp hB hpH hqH hpq hp6 hq6 hA11 hDPair
  let A := H.filter (fun v => spokes G H v = 7)
  let D := H \ A
  let Lp := (lows H).filter (Bare G p)
  let Lq := (lows H).filter (Bare G q)
  change A.card = 11 at hA11
  change D = {p, q} at hDPair
  change 5 ≤ (Lp ∩ Lq).card at hCommon
  have hLp6 : Lp.card = 6 := hp6
  have hDiff : (Lp \ Lq).card ≤ 1 := by have hc := card_sdiff_add_card_inter Lp Lq; omega
  have hOther (I : Finset (Fin 67)) : bareContacts G (I \ H) p ≤ bareContacts G (I \ H) q + 1 := by
    let R := (I \ H).filter (Bare G p)
    have hs : R \ Lq ⊆ Lp \ Lq := by
      intro l hl
      obtain ⟨hlR, hn⟩ := mem_sdiff.mp hl
      obtain ⟨hl, hpl⟩ := mem_filter.mp hlR
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hl).2⟩, hpl⟩, hn⟩
    have h1 := (card_le_card hs).trans hDiff
    have hc := card_sdiff_add_card_inter R Lq
    have hu : R ∩ Lq ⊆ (I \ H).filter (Bare G q) := fun l hl =>
      mem_filter.mpr ⟨(mem_filter.mp (mem_inter.mp hl).1).1, (mem_filter.mp (mem_inter.mp hl).2).2⟩
    have hq := card_le_card hu
    change (R ∩ Lq).card ≤ bareContacts G (I \ H) q at hq
    change R.card ≤ bareContacts G (I \ H) q + 1
    omega
  have hCut (v : Fin 67) (hv : v ∈ H) : bareContacts G H v + spokes G H v = 9 := by
    have h := (bare_row_cut (G := G) (H := H) v).1
    rwa [(bare_row_cut (G := G) (H := H) v).2, hB v hv] at h
  have hPHigh : bareContacts G H p = 3 := by have h := hCut p hpH; omega
  have hQHigh : bareContacts G H q = 3 := by have h := hCut q hqH; omega
  have hX3 : (bareRow G p ∩ H).card = 3 := (bare_row_cut (G := G) (H := H) p).2.trans hPHigh
  have hSumRow : (∑ v ∈ bareRow G p ∩ H, bareDegree G v) ≤ 28 := by
    rw [show (∑ v ∈ bareRow G p ∩ H, bareDegree G v) = ∑ _v ∈ bareRow G p ∩ H, (9 : ℕ) from
      sum_congr rfl (fun v hv => hB v (mem_inter.mp hv).2), sum_const, smul_eq_mul, hX3]
    decide
  have hRawCap (I : Finset (Fin 67)) : (∑ v ∈ I, bareDegree G v) ≤ 5 * (I \ H).card + 9 * (I ∩ H).card :=
    independent_bare_sum_high_low_cap ctx.lowGrade (I := I) (r := 9) (fun v hv => (hB v (mem_inter.mp hv).2).le)
  have hContact (I : Finset (Fin 67)) : bareContacts G (I \ H) q ≤ bareContacts G I q :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  rcases rank_twelve_no_eight_nine_six_successor_with_both_chains ctx hH hAlpha hSp hpH (hB p hpH) hp6 hSumRow with
    ⟨I, hI, hLocal, hI10, hWidth, hRet, hTotal, _⟩ |
    ⟨J, hJ, hLocal, hJ11, hWidth, hRet, hTotal, _⟩
  · have hpI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) p)
    have hOthers := hOther I
    have hqI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) q)
    have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten ctx.fourFree ctx.no14 hI hLocal hI10
    have hBoth := effective_sum_add_two_excess_le_bare_sum hI hpI hqI hpq
    change effective G I + (bareContacts G I p - 2) + (bareContacts G I q - 2) ≤ _ at hBoth
    have hqCont := hContact I
    have hCap := hRawCap I
    have hCard := (card_sdiff_add_card_inter I H).trans hI10
    omega
  · have hpJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) p)
    have hOthers := hOther J
    have hqJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) q)
    have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven ctx.fourFree ctx.no14 hJ hLocal hJ11
    have hBoth := effective_sum_add_two_excess_le_bare_sum hJ hpJ hqJ hpq
    change effective G J + (bareContacts G J p - 2) + (bareContacts G J q - 2) ≤ _ at hBoth
    have hqCont := hContact J
    have hCap := hRawCap J
    have hCard := (card_sdiff_add_card_inter J H).trans hJ11
    let S := J ∩ H
    have hJ7 : (J ∩ H).card = 7 := by omega
    have hS7 : S.card = 7 := hJ7
    have hSA : S ⊆ A := by
      intro v hv
      obtain ⟨hvJ, hvH⟩ := mem_inter.mp hv
      by_contra h
      have hd : v ∈ ({p, q} : Finset _) := hDPair ▸ mem_sdiff.mpr ⟨hvH, h⟩
      simp only [mem_insert, mem_singleton] at hd
      exact hd.elim (fun e => hpJ (e ▸ hvJ)) (fun e => hqJ (e ▸ hvJ))
    have hA2 (v : Fin 67) (hv : v ∈ A) : bareContacts G H v = 2 := by
      have h := hCut v (mem_filter.mp hv).1
      have h7 := (mem_filter.mp hv).2
      omega
    have hASum : (∑ v ∈ A, bareContacts G H v) = 22 := by
      rw [show (∑ v ∈ A, bareContacts G H v) = ∑ _v ∈ A, (2 : ℕ) from sum_congr rfl hA2,
        sum_const, smul_eq_mul, hA11]
    have hSumH : (∑ v ∈ H, bareContacts G H v) = 28 := by
      have h := sum_sdiff (f := bareContacts G H) (filter_subset _ _ : A ⊆ H)
      change (∑ v ∈ D, bareContacts G H v) + _ = _ at h
      rw [hDPair, sum_insert (by simp [hpq]), sum_singleton, hASum, hPHigh, hQHigh] at h
      omega
    have hSumS : (∑ v ∈ S, bareContacts G H v) = 14 := by
      rw [show (∑ v ∈ S, bareContacts G H v) = ∑ _v ∈ S, (2 : ℕ) from
        sum_congr rfl (fun v hv => hA2 v (hSA hv)), sum_const, smul_eq_mul, hS7]
    have hSO : (∑ v ∈ H \ S, bareContacts G S v) = 14 := by
      rw [sum_outside_contacts (hJ.mono (coe_subset.mpr inter_subset_left) : G.IsIndepSet S), hSumS]
    have hO : (∑ v ∈ H \ S, bareContacts G H v) = 14 := by
      have hh := sum_sdiff (f := bareContacts G H) (inter_subset_right : S ⊆ H)
      change (∑ v ∈ H \ S, bareContacts G H v) + (∑ v ∈ S, bareContacts G H v) = _ at hh
      omega
    have hMono (v : Fin 67) (_ : v ∈ H \ S) : bareContacts G S v ≤ bareContacts G H v :=
      card_le_card (filter_subset_filter _ inter_subset_right)
    have hFull := (sum_eq_sum_iff_of_le hMono).mp (hSO.trans hO.symm)
    have hqHigh := hFull q (mem_sdiff.mpr ⟨hqH, fun h => hqJ (mem_inter.mp h).1⟩)
    rw [hQHigh] at hqHigh
    have hqFull := bareContacts_partition (G := G) (I := J) (H := H) q
    change bareContacts G (J \ H) q + bareContacts G S q = _ at hqFull
    obtain ⟨l, hl⟩ := card_pos.mp (show 0 < ((J \ H).filter (Bare G p)).card from by
      change 0 < bareContacts G (J \ H) p
      omega)
    obtain ⟨hlL, hpl⟩ := mem_filter.mp hl
    obtain ⟨hlJ, hlH⟩ := mem_sdiff.mp hlL
    have hl4 := hDegLow l (mem_sdiff.mpr ⟨mem_univ _, hlH⟩) (Or.inl hpl)
    obtain ⟨v, hvA, hlv⟩ : ∃ v ∈ A, Bare G l v := by
      by_contra! h
      have hs : H.filter (Bare G l) ⊆ D := by
        intro v hv
        obtain ⟨hvH, hlv⟩ := mem_filter.mp hv
        exact mem_sdiff.mpr ⟨hvH, fun hvA => h v hvA hlv⟩
      have he := card_le_card hs
      rw [hDPair, card_pair hpq] at he
      change bareContacts G H l ≤ 2 at he
      omega
    obtain ⟨hvH, hv7⟩ := mem_filter.mp hvA
    have hvJ : v ∉ J := fun h => hJ hlJ h hlv.1.ne hlv.1
    have hvHigh := hFull v (mem_sdiff.mpr ⟨hvH, fun h => hvJ (mem_inter.mp h).1⟩)
    rw [hA2 v hvA] at hvHigh
    have hvLow : 0 < bareContacts G (J \ H) v := card_pos.mpr ⟨l, mem_filter.mpr ⟨hlL, flipBare hlv⟩⟩
    have hvFull := bareContacts_partition (G := G) (I := J) (H := H) v
    change bareContacts G (J \ H) v + bareContacts G S v = _ at hvFull
    have hvp : v ≠ p := fun e => by rw [e] at hv7; omega
    have hvq : v ≠ q := fun e => by rw [e] at hv7; omega
    have hThree := sum_le_sum_of_subset_of_nonneg (s := ({p, q, v} : Finset (Fin 67))) (t := univ \ J)
      (f := fun x => bareContacts G J x - 2) (by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact mem_sdiff.mpr ⟨mem_univ _, by assumption⟩)
      (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert (by simp [hpq, hvp.symm]), sum_insert (by simp [hvq.symm]), sum_singleton] at hThree
    have hRaw := bareDegree_sum_eq_effective_add_excess hJ
    change (∑ v ∈ J, bareDegree G v) = effective G J + _ at hRaw
    omega

#print axioms rank_twelve_no_eight_all_nine_eleven_a_with_six_impossible
end Erdos151.Order67
