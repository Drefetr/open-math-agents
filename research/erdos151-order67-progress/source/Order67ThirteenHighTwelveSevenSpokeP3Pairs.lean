import Order67ThirteenHighTwelveSevenSpokeP3Frame
import Order67ThirteenHighTwelveEightTenIsolatePairs

/-! Every P3+4I isolate terminal selects at least two of the other isolates;
selected isolates have disjoint exterior pairs and omitted ones have equal pairs. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)
open Erdos151.Order67

open Classical in
theorem seven_ten_p3_isolate_terminal_pair_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) {k : ℕ}
    (F : SevenTenP3Frame G H k) (p : {d : Fin k // d ≠ F.pathComponent}) :
    ∃ J : Finset (Fin 67),
      G.IsIndepSet J ∧
      (J ∩ eightTenHighs G H).card = 4 ∧
      F.isolates p ∉ J ∧
      2 ≤ (J ∩ univ.map F.isolates).card ∧
      (∀ q : {d : Fin k // d ≠ F.pathComponent}, q.val ≠ p.val → F.isolates q ∈ J →
        Disjoint ((H \ eightTenHighs G H).filter (Bare G (F.isolates p)))
          ((H \ eightTenHighs G H).filter (Bare G (F.isolates q)))) ∧
      (∀ q : {d : Fin k // d ≠ F.pathComponent}, q.val ≠ p.val → F.isolates q ∉ J →
        (H \ eightTenHighs G H).filter (Bare G (F.isolates p)) =
          (H \ eightTenHighs G H).filter (Bare G (F.isolates q))) ∧
      (J ∩ H) \ eightTenHighs G H = (H \ eightTenHighs G H).filter (Bare G (F.isolates p)) ∧
      (∀ w ∈ H \ J, bareContacts G (J ∩ H) w = 2) := by
  let P := eightTenHighs G H
  let E := univ.map F.path
  let I := univ.map F.isolates
  have hpP : F.isolates p ∈ P := F.isolates_subset (mem_map.mpr ⟨p,mem_univ _,rfl⟩)
  have hpIso : bareContacts G P (F.isolates p) = 0 := F.isolates_zero p
  obtain ⟨J,hJ,hJ12,hJ6,hPCount,hRow,hRet,hDef,hGrade,hSp,hEx,hOff⟩ :=
    rank_twelve_eight_ten_isolate_terminal ctx hH hAlpha hpP hpIso
  have hColumns : ∀ w ∈ H \ J, bareContacts G (J ∩ H) w = 2 :=
    rank_twelve_eight_ten_isolate_columns hH hpP hpIso hJ hJ6 hRow hRet hGrade hSp hOff
  have hpNotJ : F.isolates p ∉ J :=
    omitted_of_positive_low_contacts hJ (by rw [hRet]; decide)
  have hEcard : E.card = 3 := by simp [E]
  have hPathCount : (J ∩ E).card ≤ 2 := by
    by_contra hgt
    have hle := card_le_card (show J ∩ E ⊆ E from inter_subset_right)
    rw [hEcard] at hle
    have hEqCard : (J ∩ E).card = 3 := by omega
    have hEq : J ∩ E = E := eq_of_subset_of_card_le inter_subset_right (by omega)
    have h0E : F.path 0 ∈ E := mem_map.mpr ⟨0,mem_univ _,rfl⟩
    have h1E : F.path 1 ∈ E := mem_map.mpr ⟨1,mem_univ _,rfl⟩
    have h0J : F.path 0 ∈ J := (mem_inter.mp (hEq.symm ▸ h0E)).1
    have h1J : F.path 1 ∈ J := (mem_inter.mp (hEq.symm ▸ h1E)).1
    have hBare := (F.path_adjacency 0 1 (by decide)).mpr (by decide : (1:Fin 3).val = 0+1)
    exact hJ h0J h1J (by
      intro he
      exact (by decide : (0:Fin 3) ≠ 1) (F.path.injective he)) hBare.1
  have hPParts : J ∩ P = (J ∩ E) ∪ (J ∩ I) := by
    change J ∩ (eightTenHighs G H) = _
    rw [F.exhaustive]
    ext x
    simp [E,I]
    tauto
  have hEI : Disjoint (J ∩ E) (J ∩ I) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.disjoint_left.mp F.disjoint (mem_inter.mp hx).2 (mem_inter.mp hy).2)
  have hIsoAtLeast : 2 ≤ (J ∩ I).card := by
    have hCount : (J ∩ P).card = 4 := by simpa [P] using hPCount
    rw [hPParts,card_union_of_disjoint hEI] at hCount
    omega
  refine ⟨J,hJ,by simpa [P] using hPCount,hpNotJ,hIsoAtLeast,?_,?_,hRow,hColumns⟩
  · intro q hq hqJ
    have hqP : F.isolates q ∈ P := F.isolates_subset (mem_map.mpr ⟨q,mem_univ _,rfl⟩)
    have hqIso : bareContacts G P (F.isolates q) = 0 := F.isolates_zero q
    exact (rank_twelve_eight_ten_isolate_pairs hpP hqP hpIso hqIso hJ hRow hColumns).1 hqJ
  · intro q hq hqNotJ
    have hqP : F.isolates q ∈ P := F.isolates_subset (mem_map.mpr ⟨q,mem_univ _,rfl⟩)
    have hqIso : bareContacts G P (F.isolates q) = 0 := F.isolates_zero q
    exact (rank_twelve_eight_ten_isolate_pairs hpP hqP hpIso hqIso hJ hRow hColumns).2 hqNotJ

end Erdos151.Order67.RankTwelveCrossing
