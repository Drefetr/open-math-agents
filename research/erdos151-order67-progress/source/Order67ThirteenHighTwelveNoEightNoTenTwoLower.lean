import Order67ThirteenHighTwelveNoEightNoTenTwoLowerExterior
import Order67ThirteenHighTwelveNoEightNoTenALowOwnership
import Order67ThirteenHighTwelveNoEightMarkedElevenExclusive

/-! The two-lower-grade profile uses more exclusive lows than the ambient budget allows. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (exclusiveLows)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_no_eight_no_ten_two_lower_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v ≤ 9)
    (haH : a ∈ H) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7)
    (hD2 : (H.filter (fun v => bareDegree G v ≤ 8)).card = 2) : False := by
  let D := H.filter (fun v => bareDegree G v ≤ 8)
  let A := H.filter (fun v => bareDegree G v = 9 ∧ spokes G H v = 7)
  change D.card = 2 at hD2
  obtain ⟨p, q, hpH, hqH, hpq, hp9, hp6, hq9, hq6, hPair, hA⟩ :=
    rank_twelve_no_eight_no_ten_two_lower_exterior ctx hH hAlpha hSp hB haH ha9 ha7 hD2
  change A = H \ insert p (insert q D) at hA
  have hDH : D ⊆ H := filter_subset _ _
  have hAH : A ⊆ H := filter_subset _ _
  have hpD : p ∉ D := fun h => by have := (mem_filter.mp h).2; omega
  have hqD : q ∉ D := fun h => by have := (mem_filter.mp h).2; omega
  have hpA : p ∉ A := fun h => by have := (mem_filter.mp h).2.2; omega
  have hqA : q ∉ A := fun h => by have := (mem_filter.mp h).2.2; omega
  have hA9 : A.card = 9 := by
    rw [hA, card_sdiff_of_subset (insert_subset hpH (insert_subset hqH hDH)), hH,
      card_insert_of_notMem (by simp [hpq, hpD]), card_insert_of_notMem hqD, hD2]
  have hC6 (x : Fin 67) (hx : x ∈ D) : spokes G H x ≤ 6 := by
    have hx8 := (mem_filter.mp hx).2
    have hSub : ({p, q} : Finset _) ⊆ H.filter (Bare G x) := by
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact mem_filter.mpr ⟨hpH, (hPair x hx).1⟩
      · cases mem_singleton.mp hv
        exact mem_filter.mpr ⟨hqH, (hPair x hx).2⟩
    have hc := card_le_card hSub
    rw [card_insert_of_notMem (by simp [hpq]), card_singleton] at hc
    change 2 ≤ bareContacts G H x at hc
    have h := bare_row_cut (G := G) (H := H) x
    omega
  have hTData (v : Fin 67) (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv6 : spokes G H v = 6)
      (hvD : ∀ x ∈ D, Bare G x v) :
      3 ≤ (exclusiveLows G H v).card ∧ 11 ≤ ∑ x ∈ D, spokes G H x := by
    have hSub : D ⊆ (bareRow G v ∩ H).filter (fun x => bareDegree G x ≤ 8) := by
      intro x hx
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, flipBare (hvD x hx)⟩, hDH hx⟩,
        (mem_filter.mp hx).2⟩
    obtain ⟨I, hI, hLocal, hI11, hWidth, hKeep, hRet, _⟩ :=
      rank_twelve_no_eight_no_ten_nine_six_two_lower_successor ctx hH hAlpha hSp hB hvH hv9 hv6
        (hD2.symm.le.trans (card_le_card hSub))
    have hDI : D ⊆ I ∩ H := fun x hx =>
      mem_inter.mpr ⟨hKeep (mem_filter.mp (hSub hx)).1, hDH hx⟩
    have hDef := rank_twelve_eleven_retaining_four_deficit_le_three ctx hH hAlpha hSp hvH hI hI11 hRet
    have hDSum := sum_le_sum_of_subset_of_nonneg (f := fun x => 7 - spokes G H x) hDI
      (fun _ _ _ => Nat.zero_le _)
    have hDLower : 2 ≤ ∑ x ∈ D, (7 - spokes G H x) := by
      simpa [hD2] using (sum_le_sum (s := D) (f := fun _ => (1 : ℕ))
        (g := fun x => 7 - spokes G H x) (fun x hx => by have := hC6 x hx; omega))
    have hDPartition : (∑ x ∈ D, spokes G H x) + (∑ x ∈ D, (7 - spokes G H x)) = 14 := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ _x ∈ D, (7 : ℕ) := sum_congr rfl (by
          intro x hx
          have := hC6 x hx
          omega)
        _ = _ := by simp [hD2]
    exact ⟨rank_twelve_no_eight_exclusive_of_eleven_retaining_four 2 ctx hH hvH hSp
      hI hLocal hI11 hWidth hRet (by omega), by omega⟩
  obtain ⟨hpEx, hDCount⟩ := hTData p hpH hp9 hp6 (fun x hx => (hPair x hx).1)
  have hqEx := (hTData q hqH hq9 hq6 (fun x hx => (hPair x hx).2)).1
  let E := insert p (insert q A)
  have hE : E ⊆ H := insert_subset hpH (insert_subset hqH hAH)
  have hExSum : 51 ≤ ∑ v ∈ E, (exclusiveLows G H v).card := by
    have hSum : 45 ≤ ∑ v ∈ A, (exclusiveLows G H v).card := by
      simpa [hA9] using (sum_le_sum (s := A) (f := fun _ => (5 : ℕ))
        (g := fun v => (exclusiveLows G H v).card) (fun v hv => by
          obtain ⟨hvH, hv9, hv7⟩ := mem_filter.mp hv
          exact rank_twelve_no_eight_no_ten_a_five_exclusive_of_two_lower ctx hH hAlpha hSp hB
            hvH hv9 hv7 hD2.ge))
    dsimp only [E]
    rw [sum_insert (by simp [hpq, hpA]), sum_insert hqA]
    omega
  have hSpA : (∑ v ∈ A, spokes G H v) = 63 := by
    have he : (∑ v ∈ A, spokes G H v) = ∑ _v ∈ A, (7 : ℕ) :=
      sum_congr rfl fun v hv => (mem_filter.mp hv).2.2
    rw [he, sum_const, smul_eq_mul, hA9]
  have hC : insert p (insert q D) ⊆ H := insert_subset hpH (insert_subset hqH hDH)
  have hSpSplit := sum_sdiff (f := spokes G H) hC
  rw [← hA, sum_insert (by simp [hpq, hpD]), sum_insert hqD, hp6, hq6] at hSpSplit
  have cap := thirteen_high_exclusive_incidence_cap ctx hH hE
  omega

#print axioms rank_twelve_no_eight_no_ten_two_lower_impossible
end Erdos151.Order67
