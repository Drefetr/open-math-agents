import Order67ThirteenHighTwelveNoEightAllNineSixAHighs
import Order67ThirteenHighTwelveNoEightNineSixSuccessorChain

/-! A grade-nine, six-spoke ten successor retains five lows unique among the six three-neighbour highs. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_no_eight_all_nine_six_a_d_ten_rows
    {G : SimpleGraph (Fin 67)} {H A D I : Finset (Fin 67)} {d e w : Fin 67}
    (ctx : ManyHigh.Context G H)
    (hB : ∀ v ∈ H, bareDegree G v = 9)
    (hdD : d ∈ D) (heD : e ∈ D) (hed : e ≠ d) (hD6 : D.card = 6) (hDH : D ⊆ H)
    (hd6 : spokes G H d = 6) (hTwin : H.filter (Bare G e) = H.filter (Bare G d))
    (hwH : w ∈ H) (hDw : ∀ q ∈ D, Bare G q w)
    (hPart : H.erase w = A ∪ D) (hA2 : ∀ v ∈ A, bareContacts G D v = 2)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 5) (hRet : 5 ≤ bareContacts G (I \ H) d)
    (hTotal : 8 ≤ bareContacts G I d) (hChain : EnlargementChain (bareRow G d) I 1) :
    ∀ l ∈ (I \ H).filter (Bare G d), ∀ q ∈ D, Bare G q l → q = d := by
  let S := I ∩ H
  let X := bareRow G d ∩ H
  let U := univ \ I
  let E := fun v => bareContacts G I v - 2
  have hCard := (card_sdiff_add_card_inter I H).trans hI10
  change (I \ H).card + S.card = 10 at hCard
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + ∑ v ∈ U, E v at hRaw
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten ctx.fourFree ctx.no14 hI hLocal hI10
  have hCap := independent_bare_sum_high_low_cap ctx.lowGrade (I := I) (r := 9)
    (fun v hv => (hB v (mem_inter.mp hv).2).le)
  change (∑ v ∈ I, bareDegree G v) ≤ 5 * (I \ H).card + 9 * S.card at hCap
  have hdI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) d)
  have hdU : d ∈ U := mem_sdiff.mpr ⟨mem_univ _, hdI⟩
  have hdE : 6 ≤ E d := by dsimp [E]; omega
  have hLowE := single_le_sum (s := U) (f := E) (fun _ _ => Nat.zero_le _) hdU
  change S.card ≤ 5 at hWidth
  have hS5 : S.card = 5 := by omega
  have hX3 : X.card = 3 := by
    have h := (bare_row_cut (G := G) (H := H) d).1
    change X.card + spokes G H d = bareDegree G d at h
    have h9 := hB d (hDH hdD)
    omega
  have hKeep : X ⊆ I := (enlargement_chain_of_full_high_gain (H := H) hChain
    (by change S.card = X.card + 2 * 1; omega)).1
  have hwX : w ∈ X := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hDw d hdD⟩, hwH⟩
  have hwI := hKeep hwX
  have hwS : w ∈ S := mem_inter.mpr ⟨hwI, hwH⟩
  have hDI (q : Fin 67) (hq : q ∈ D) : q ∉ I := fun hqI => hI hqI hwI (hDw q hq).1.ne (hDw q hq).1
  have hAllE : (∑ v ∈ U, E v) ≤ 7 := by omega
  have heU : e ∈ U := mem_sdiff.mpr ⟨mem_univ _, hDI e heD⟩
  have hFull (q : Fin 67) (hq : H.filter (Bare G q) = H.filter (Bare G d)) : 3 ≤ bareContacts G S q := by
    have hs : X ⊆ S.filter (Bare G q) := by
      intro v hv
      obtain ⟨hvX, hvH⟩ := mem_inter.mp hv
      have hvD : v ∈ H.filter (Bare G d) := mem_filter.mpr ⟨hvH, (mem_filter.mp hvX).2⟩
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨hKeep hv, hvH⟩, (mem_filter.mp (hq.symm ▸ hvD)).2⟩
    have hc := card_le_card hs
    change X.card ≤ bareContacts G S q at hc
    omega
  have hdHigh := hFull d rfl
  have heHigh := hFull e hTwin
  have hMono (q : Fin 67) : bareContacts G S q ≤ bareContacts G I q :=
    card_le_card (filter_subset_filter _ (inter_subset_left : S ⊆ I))
  have heE : 1 ≤ E e := by have hm := hMono e; dsimp [E]; omega
  have hdUe : d ∈ U.erase e := mem_erase.mpr ⟨hed.symm, hdU⟩
  have hSplit₁ := sum_erase_add U E heU
  have hSplit₂ := sum_erase_add (U.erase e) E hdUe
  have hRest : (∑ q ∈ (U.erase e).erase d, E q) = 0 := by omega
  have he3 : bareContacts G I e = 3 := by
    have h := hMono e
    have hh : E e = 1 := by omega
    dsimp [E] at hh
    omega
  have hTotal₂ (q : Fin 67) (hq : q ∈ D) (hqd : q ≠ d) (hqe : q ≠ e) : bareContacts G I q ≤ 2 := by
    have hu : q ∈ (U.erase e).erase d := mem_erase.mpr ⟨hqd, mem_erase.mpr ⟨hqe, mem_sdiff.mpr ⟨mem_univ _, hDI q hq⟩⟩⟩
    have hqE := single_le_sum (s := (U.erase e).erase d) (f := E) (fun _ _ => Nat.zero_le _) hu
    rw [hRest] at hqE
    change bareContacts G I q - 2 ≤ 0 at hqE
    omega
  have hSSub : S.erase w ⊆ A := by
    intro q hq
    obtain ⟨hqw, hqS⟩ := mem_erase.mp hq
    obtain ⟨hqI, hqH⟩ := mem_inter.mp hqS
    have he : q ∈ A ∪ D := hPart ▸ mem_erase.mpr ⟨hqw, hqH⟩
    exact (mem_union.mp he).resolve_right (fun hd => hDI q hd hqI)
  have hwD6 : bareContacts G D w = 6 := by
    have he : D.filter (Bare G w) = D := filter_eq_self.mpr (fun q hq => flipBare (hDw q hq))
    change (D.filter (Bare G w)).card = 6
    rw [he, hD6]
  have hCross : (∑ q ∈ D, bareContacts G S q) = 14 := by
    rw [sum_bareContacts_comm D S]
    have h := sum_erase_add S (bareContacts G D) hwS
    have he : (∑ v ∈ S.erase w, bareContacts G D v) = 8 := by
      rw [show (∑ v ∈ S.erase w, bareContacts G D v) = ∑ _v ∈ S.erase w, (2 : ℕ) from
        sum_congr rfl (fun v hv => hA2 v (hSSub hv)), sum_const, smul_eq_mul, card_erase_of_mem hwS, hS5]
    omega
  have hCapd : bareContacts G S d ≤ 3 := by
    have he := (bare_row_cut (G := G) (H := H) d).1
    rw [(bare_row_cut (G := G) (H := H) d).2, hB d (hDH hdD)] at he
    have hc : bareContacts G S d ≤ bareContacts G H d := card_le_card (filter_subset_filter _ inter_subset_right)
    omega
  have hCape : bareContacts G S e ≤ 3 := (hMono e).trans he3.le
  have hdDe : d ∈ D.erase e := mem_erase.mpr ⟨hed.symm, hdD⟩
  let W := (D.erase e).erase d
  have hW4 : W.card = 4 := by
    change ((D.erase e).erase d).card = 4
    rw [card_erase_of_mem hdDe, card_erase_of_mem heD, hD6]
  have hSplitD₁ := sum_erase_add D (bareContacts G S) heD
  have hSplitD₂ := sum_erase_add (D.erase e) (bareContacts G S) hdDe
  change (∑ q ∈ W, bareContacts G S q) + bareContacts G S d = _ at hSplitD₂
  have hW2 (q : Fin 67) (hq : q ∈ W) : bareContacts G S q ≤ 2 := by
    obtain ⟨hqd, hq'⟩ := mem_erase.mp hq
    obtain ⟨hqe, hqD⟩ := mem_erase.mp hq'
    exact (hMono q).trans (hTotal₂ q hqD hqd hqe)
  have hWEq : (∑ q ∈ W, bareContacts G S q) = ∑ _q ∈ W, (2 : ℕ) := by
    have hUp := sum_le_sum hW2
    rw [sum_const, smul_eq_mul, hW4] at hUp ⊢
    omega
  intro l hl q hq hql
  by_contra hqd
  have hlI := (mem_sdiff.mp (mem_filter.mp hl).1).1
  have hlH := (mem_sdiff.mp (mem_filter.mp hl).1).2
  have hBetter : bareContacts G S q + 1 ≤ bareContacts G I q := by
    have hlNot : l ∉ S.filter (Bare G q) := fun h => hlH (mem_inter.mp (mem_filter.mp h).1).2
    have hs : insert l (S.filter (Bare G q)) ⊆ I.filter (Bare G q) :=
      insert_subset (mem_filter.mpr ⟨hlI, hql⟩) (filter_subset_filter _ inter_subset_left)
    have h := card_le_card hs
    rw [card_insert_of_notMem hlNot] at h
    exact h
  by_cases hqe : q = e
  · subst q; omega
  · have hqW : q ∈ W := mem_erase.mpr ⟨hqd, mem_erase.mpr ⟨hqe, hq⟩⟩
    have h2 := (sum_eq_sum_iff_of_le hW2).mp hWEq q hqW
    have hMax := hTotal₂ q hq hqd hqe
    omega

#print axioms rank_twelve_no_eight_all_nine_six_a_d_ten_rows
end Erdos151.Order67
