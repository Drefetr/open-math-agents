import Order67ThirteenHighTwelveNoEightAllNineAtMostElevenA
import Order67ThirteenHighTwelveNoEightNoTenOneLowerRegular

/-! An A probe selects at most one non-A when there is no six-spoke high. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open RankTwelveCrossing (flipBare sum_outside_contacts)

open Classical in
theorem rank_twelve_no_eight_all_nine_a_probe_without_six
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v = 9)
    (hNoSix : ∀ v ∈ H, spokes G H v ≠ 6) (haH : a ∈ H) (ha7 : spokes G H a = 7) :
    let A := H.filter (fun v => spokes G H v = 7)
    ∃ S : Finset (Fin 67), S ⊆ H ∧ G.IsIndepSet S ∧ S.card = 6 ∧ a ∉ S ∧ H.filter (Bare G a) ⊆ S ∧
      (S \ A).card ≤ 1 ∧ (∀ v ∈ S \ A, spokes G H v = 5) ∧
      ((S \ A).Nonempty → ∀ v ∈ H \ S, bareContacts G S v = 2) := by
  intro A
  obtain ⟨J, hJ, hLocal, hJ11, hJ6, hKeep, hRet, hTotal⟩ :=
    rank_twelve_no_eight_nine_seven_six_high_terminal ctx hH hAlpha hSp haH (hB a haH) ha7
  let S := J ∩ H
  let N := S \ A
  have hDef := rank_twelve_eleven_retaining_five_deficit_le_two ctx hH hAlpha hSp haH hJ hJ11 hRet
  change (∑ v ∈ S, (7 - spokes G H v)) ≤ 2 at hDef
  have hInd : G.IsIndepSet S := hJ.mono (coe_subset.mpr inter_subset_left)
  have hSSub : S ⊆ H := inter_subset_right
  have haJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) a)
  have hARow : H.filter (Bare G a) ⊆ S := fun v hv =>
    mem_inter.mpr ⟨hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩,
      (mem_filter.mp hv).1⟩), (mem_filter.mp hv).1⟩
  have hN5 (v : Fin 67) (hv : v ∈ N) : spokes G H v ≤ 5 := by
    obtain ⟨hvS, hvA⟩ := mem_sdiff.mp hv
    have hvH := hSSub hvS
    have hn7 : spokes G H v ≠ 7 := fun he => hvA (mem_filter.mpr ⟨hvH, he⟩)
    have hn6 := hNoSix v hvH
    have h7 := hSp v hvH
    omega
  have hLower : 2 * N.card ≤ ∑ v ∈ N, (7 - spokes G H v) := by
    simpa [Nat.mul_comm] using sum_le_sum (s := N) (f := fun _ => (2 : ℕ))
      (g := fun v => 7 - spokes G H v) (fun v hv => by have h := hN5 v hv; omega)
  have hUpper := sum_le_sum_of_subset_of_nonneg (f := fun v => 7 - spokes G H v)
    (sdiff_subset : N ⊆ S) (fun _ _ _ => Nat.zero_le _)
  change (∑ v ∈ N, (7 - spokes G H v)) ≤ _ at hUpper
  have hN1 : N.card ≤ 1 := by omega
  have hNExact (v : Fin 67) (hv : v ∈ N) : spokes G H v = 5 := by
    have h5 := hN5 v hv
    have h := single_le_sum (s := S) (f := fun v => 7 - spokes G H v) (fun _ _ => Nat.zero_le _)
      (mem_sdiff.mp hv).1
    omega
  refine ⟨S, hSSub, hInd, hJ6, fun h => haJ (mem_inter.mp h).1, hARow, hN1, hNExact, ?_⟩
  intro hN
  obtain ⟨p, hp⟩ := hN
  obtain ⟨hpS, hpA⟩ := mem_sdiff.mp hp
  have hNS : N = {p} := eq_of_subset_of_card_le (singleton_subset_iff.mpr hp) (by simpa using hN1) |>.symm
  have hDeg (v : Fin 67) (hv : v ∈ H) : bareContacts G H v + spokes G H v = 9 := by
    have h := (bare_row_cut (G := G) (H := H) v).1
    rwa [(bare_row_cut (G := G) (H := H) v).2, hB v hv] at h
  have hSelected (v : Fin 67) (hv : v ∈ S) : bareContacts G H v = 2 + if v = p then 2 else 0 := by
    have hc := hDeg v (hSSub hv)
    by_cases he : v = p
    · subst v
      have hs := hNExact p hp
      simp
      omega
    · have hvA : v ∈ A := by
        by_contra h
        exact he (mem_singleton.mp (hNS ▸ (mem_sdiff.mpr ⟨hv, h⟩ : v ∈ N)))
      have h7 := (mem_filter.mp hvA).2
      simp [he]
      omega
  have hTot : (∑ v ∈ H \ S, bareContacts G S v) = 14 := by
    rw [sum_outside_contacts hInd, sum_congr rfl hSelected, sum_add_distrib, sum_const, smul_eq_mul,
      sum_ite_eq', if_pos hpS]
    change S.card = 6 at hJ6
    omega
  have hOmit (v : Fin 67) (hv : v ∈ H \ S) : bareContacts G S v ≤ 2 := by
    obtain ⟨hvH, hvS⟩ := mem_sdiff.mp hv
    by_cases he : v = a
    · subst v
      have h := hDeg a haH
      have hcap : (H.filter (Bare G a)).card ≤ 2 := by
        change bareContacts G H a ≤ 2
        omega
      exact (card_le_card (filter_subset_filter _ hSSub)).trans hcap
    · have hvJ : v ∉ J := fun h => hvS (mem_inter.mpr ⟨h, hvH⟩)
      have hc := rank_twelve_no_eight_a_terminal_pure_highs_no_extra_excess ctx hH hAlpha haH hJ hLocal
        hJ11 hJ6 hRet hTotal (fun v hv => (hB v (mem_inter.mp hv).2).le) hvJ he
      exact (card_le_card (filter_subset_filter _ (inter_subset_left : S ⊆ J))).trans hc
  have hO7 : (H \ S).card = 7 := by rw [card_sdiff_of_subset hSSub, hH]; rw [show S.card = 6 from hJ6]
  have hCap : ∑ v ∈ H \ S, bareContacts G S v = ∑ _v ∈ H \ S, (2 : ℕ) := by
    rw [hTot, sum_const, smul_eq_mul, hO7]
  exact (sum_eq_sum_iff_of_le hOmit).mp hCap

#print axioms rank_twelve_no_eight_all_nine_a_probe_without_six
end Erdos151.Order67
