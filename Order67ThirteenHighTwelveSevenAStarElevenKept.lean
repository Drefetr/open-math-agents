import Order67ThirteenHighTwelveNoEightAllNineSixADRetained
import Order67ThirteenHighTwelveNoEightAllNineSevenAStar

/-! At a local eleven retaining the hub, the five omitted marks exhaust the excess budget. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_seven_a_star_eleven_kept
    {G : SimpleGraph (Fin 67)} {H J M : Finset (Fin 67)} {w d e : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v = 9)
    (hwH : w ∈ H) (hw4 : spokes G H w = 4) (hM5 : M.card = 5)
    (hMW : H.filter (Bare G w) = M)
    (hReg : ∀ v ∈ H.erase w, bareContacts G (H.erase w) v = 2)
    (hdM : d ∈ M) (heM : e ∈ M) (hed : e ≠ d)
    (hTwin : H.filter (Bare G e) = H.filter (Bare G d))
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ11 : J.card = 11) (hwJ : w ∈ J)
    (hRet : 4 ≤ bareContacts G (J \ H) d) (hTotal : 7 ≤ bareContacts G J d) :
    ∀ l ∈ (J \ H).filter (Bare G d), ∀ q ∈ M, Bare G q l → q = d := by
  let X := J ∩ H
  let Y := X.erase w
  let L := J \ H
  let P := H.erase w
  let Ex (q : Fin 67) := bareContacts G J q - 2
  have hXW : w ∈ X := mem_inter.mpr ⟨hwJ, hwH⟩
  have hYCard : Y.card + 1 = X.card := by
    change (X.erase w).card + 1 = X.card
    rw [card_erase_of_mem hXW]; exact Nat.sub_add_cancel (card_pos.mpr ⟨w, hXW⟩)
  have hYP : Y ⊆ P := fun v hv => mem_erase.mpr ⟨(mem_erase.mp hv).1, (mem_inter.mp (mem_of_mem_erase hv)).2⟩
  have hYJ : Y ⊆ J := (erase_subset _ _).trans inter_subset_left
  have hYI := hJ.mono (coe_subset.mpr hYJ)
  have hP12 : P.card = 12 := by change (H.erase w).card = 12; rw [card_erase_of_mem hwH, hH]
  have hCap := (rank_twelve_regular_high_support_cap hP12 hReg hYP hYI).1
  have hQH (q : Fin 67) (hq : q ∈ M) : q ∈ H := (mem_filter.mp (hMW.symm ▸ hq)).1
  have hQW (q : Fin 67) (hq : q ∈ M) : Bare G q w := flipBare (mem_filter.mp (hMW.symm ▸ hq)).2
  have hQP (q : Fin 67) (hq : q ∈ M) : q ∈ P := mem_erase.mpr ⟨(hQW q hq).1.ne, hQH q hq⟩
  have hOut : M ⊆ univ \ J := fun q hq => mem_sdiff.mpr ⟨mem_univ _, fun h =>
    hJ h hwJ (hQW q hq).1.ne (hQW q hq).1⟩
  have hFour : bareContacts G L d = 4 := by
    by_contra h
    have h5 : 5 ≤ bareContacts G (J \ H) d := by change 4 ≤ bareContacts G L d at hRet; change 5 ≤ bareContacts G L d; omega
    have hTwo := rank_twelve_eleven_retaining_five_deficit_le_two ctx hH hAlpha hSp (hQH d hdM) hJ hJ11 h5
    have hSingle := single_le_sum (s := X) (f := fun q => 7 - spokes G H q) (fun _ _ => Nat.zero_le _) hXW
    change (∑ q ∈ X, (7 - spokes G H q)) ≤ 2 at hTwo
    omega
  have hPart (q : Fin 67) : bareContacts G L q + bareContacts G X q = bareContacts G J q :=
    bareContacts_partition (G := G) (I := J) (H := H) q
  have hdX : 3 ≤ bareContacts G X d := by have h := hPart d; omega
  have heX : 3 ≤ bareContacts G X e := by
    have hEq : X.filter (Bare G e) = X.filter (Bare G d) := by
      ext v
      constructor <;> intro hv
      · obtain ⟨hvX, hev⟩ := mem_filter.mp hv
        have h : v ∈ H.filter (Bare G e) := mem_filter.mpr ⟨(mem_inter.mp hvX).2, hev⟩
        exact mem_filter.mpr ⟨hvX, (mem_filter.mp (hTwin ▸ h)).2⟩
      · obtain ⟨hvX, hdv⟩ := mem_filter.mp hv
        have h : v ∈ H.filter (Bare G d) := mem_filter.mpr ⟨(mem_inter.mp hvX).2, hdv⟩
        exact mem_filter.mpr ⟨hvX, (mem_filter.mp (hTwin.symm ▸ h)).2⟩
    change 3 ≤ (X.filter (Bare G e)).card
    rwa [hEq]
  have hExPair : 6 ≤ ∑ q ∈ univ \ J, Ex q := by
    have hs : ({d,e} : Finset _) ⊆ univ \ J := insert_subset (hOut hdM) (singleton_subset_iff.mpr (hOut heM))
    have h := sum_le_sum_of_subset_of_nonneg (f := Ex) hs (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert (by simp [hed.symm]), sum_singleton] at h
    have he := hPart e
    change (bareContacts G J d - 2) + (bareContacts G J e - 2) ≤ ∑ q ∈ univ \ J, Ex q at h
    omega
  have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven ctx.fourFree ctx.no14 hJ hLocal hJ11
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ q ∈ J, bareDegree G q) = effective G J + ∑ q ∈ univ \ J, Ex q at hRaw
  have hUpper := independent_bare_sum_high_low_cap ctx.lowGrade (I := J) (r := 9)
    (fun v hv => (hB v (mem_inter.mp hv).2).le)
  change (∑ q ∈ J, bareDegree G q) ≤ 5 * L.card + 9 * X.card at hUpper
  have hCard : L.card + X.card = 11 := (card_sdiff_add_card_inter J H).trans hJ11
  have hY6 : Y.card = 6 := by omega
  have hCols := (rank_twelve_regular_high_support_cap hP12 hReg hYP hYI).2 hY6
  have hHigh (q : Fin 67) (hq : q ∈ M) : 3 ≤ bareContacts G X q := by
    have h2 := hCols q (mem_sdiff.mpr ⟨hQP q hq, fun h => (mem_sdiff.mp (hOut hq)).2 (hYJ h)⟩)
    have hS : insert w (Y.filter (Bare G q)) ⊆ X.filter (Bare G q) := insert_subset
      (mem_filter.mpr ⟨hXW, hQW q hq⟩) (filter_subset_filter _ (erase_subset _ _))
    have h := card_le_card hS
    rw [card_insert_of_notMem (fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl)] at h
    change bareContacts G Y q + 1 ≤ bareContacts G X q at h
    omega
  have hEach : ∀ q ∈ M, 1 + bareContacts G L q ≤ Ex q := fun q hq => by
    have h := hPart q
    have hh := hHigh q hq
    dsimp [Ex]
    omega
  have hSum := (sum_le_sum hEach).trans
    (sum_le_sum_of_subset_of_nonneg (f := Ex) hOut (fun _ _ _ => Nat.zero_le _))
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, hM5] at hSum
  have hTotalLow : (∑ q ∈ M, bareContacts G L q) ≤ 4 := by omega
  intro l hl q hq hql
  by_contra hqd
  have hPos : 0 < bareContacts G L q := card_pos.mpr ⟨l, mem_filter.mpr ⟨(mem_filter.mp hl).1, hql⟩⟩
  have hpair : ({q,d} : Finset _) ⊆ M := insert_subset hq (singleton_subset_iff.mpr hdM)
  have h := sum_le_sum_of_subset_of_nonneg (f := bareContacts G L) hpair (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simp [hqd]), sum_singleton] at h
  omega

#print axioms rank_twelve_seven_a_star_eleven_kept
end Erdos151.Order67
