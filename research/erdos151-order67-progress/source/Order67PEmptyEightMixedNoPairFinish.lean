import Order67PEmptyEightMixedOneNoPair
import Order67PEmptyEightMixedDouble
import Order67PEmptyEightMixedSingle
import Order67ThirteenHighThirteenPSevenSupport

/-! Excluding both single-isolate profiles with no internal pair. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_eight_one_isolate_no_pair_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8)
    (hZ1 : ((H.filter fun y => spokes G H y = 8).filter
      (fun y => bareContacts G H y = 0)).card = 1)
    (hNoPair : ∀ x ∈ H, spokes G H x = 8 → ∀ y ∈ H, spokes G H y = 8 → ¬ Bare G x y) : False := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  let f (x : Fin 67) := bareContacts G U x
  let N := X.filter fun x => f x = 0
  let S := X.filter fun x => f x = 1
  let D := X.filter fun x => f x = 2
  let e (x y : Fin 67) := 2 - f y - (if Bare G x y then 1 else 0)
  let δ (x : Fin 67) := 7 - spokes G H x
  have hX (x : Fin 67) (hx : x ∈ X) : x ∈ H ∧ spokes G H x ≠ 8 := by
    obtain ⟨hxH,hxU⟩ := mem_sdiff.mp hx
    exact ⟨hxH,fun h => hxU (mem_filter.mpr ⟨hxH,h⟩)⟩
  have hDouble (x : Fin 67) (hx : x ∈ D) :
      1 ≤ δ x ∧ δ x + ∑ y ∈ X \ {x}, e x y ≤ 2 := by
    obtain ⟨hxX,hx2⟩ := mem_filter.mp hx
    obtain ⟨hxH,hx8⟩ := hX x hxX
    obtain ⟨_,_,hc,he⟩ := noP_eight_one_isolate_double_shortage
      hG hNo14 hH hLow hSpokes hAlpha hP hCount hZ1 hxH hx8 hx2
    exact ⟨by dsimp [δ]; omega,he⟩
  have hSingle (x : Fin 67) (hx : x ∈ S) :
      δ x + ∑ y ∈ X \ {x}, e x y ≤ 1 := by
    obtain ⟨hxX,hx1⟩ := mem_filter.mp hx
    obtain ⟨hxH,hx8⟩ := hX x hxX
    exact noP_eight_one_isolate_single_shortage
      hG hNo14 hH hLow hSpokes hAlpha hP hCount hZ1 hNoPair hxH hx8 hx1
  have hCaps (x : Fin 67) (hx : x ∈ S) :
      bareDegree G x ≤ 10 ∧ (spokes G H x = 7 → bareDegree G x ≤ 9) := by
    obtain ⟨hxX,hx1⟩ := mem_filter.mp hx
    obtain ⟨hxH,hx8⟩ := hX x hxX
    obtain ⟨u,hu⟩ := card_pos.mp (by change 0 < f x; omega : 0 < bareContacts G U x)
    obtain ⟨huU,hxu⟩ := mem_filter.mp hu
    obtain ⟨huH,hu8⟩ := mem_filter.mp huU
    obtain ⟨hMax,hSeven⟩ := noP_eight_mixed_grade_caps
      hG hNo14 hH hLow hSpokes hAlpha hP hCount huH hu8 hxH hx8 hxu.1.symm
    exact ⟨hMax x hxH,fun h => hSeven x hxH h.ge⟩
  have hProfiles := noP_eight_one_isolate_no_pair_leaf_profiles
    hG hNo14 hH hLow hSpokes hAlpha hP hCount hZ1 hNoPair
  change (N.card = 1 ∧ S.card = 1 ∧ D.card = 3) ∨
      (N.card = 0 ∧ S.card = 3 ∧ D.card = 2) at hProfiles
  have hSX : S ⊆ X := filter_subset _ _
  have hDX : D ⊆ X := filter_subset _ _
  have hRev {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm,fun ⟨z,hzb,hza⟩ => h.2 ⟨z,hza,hzb⟩⟩
  have hIn (x y : Fin 67) (hy : y ∈ X) (hne : y ≠ x) : y ∈ X \ {x} :=
    mem_sdiff.mpr ⟨hy,fun h => hne (mem_singleton.mp h)⟩
  rcases hProfiles with ⟨hN,hS,hD⟩ | ⟨hN,hS,hD⟩
  · obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < N.card)
    obtain ⟨s,hs⟩ := card_pos.mp (by omega : 0 < S.card)
    have hz0 := (mem_filter.mp hz).2
    have hs1 := (mem_filter.mp hs).2
    have hzX := (mem_filter.mp hz).1
    have hsX := hSX hs
    have hzs : z ≠ s := by intro h; rw [h] at hz0; omega
    have hzCost (x : Fin 67) : 1 ≤ e x z := by
      dsimp [e]
      split <;> omega
    have hS7 : spokes G H s = 7 := by
      have hSum := hSingle s hs
      have ht := single_le_sum (f := e s) (fun _ _ => Nat.zero_le _) (hIn s z hzX hzs)
      have hDef := hzCost s
      have hSp := hSpokes s (hX s hsX).1
      have hNot := (hX s hsX).2
      dsimp [δ] at hSum
      omega
    have hCross : D ⊆ H.filter (Bare G s) := by
      intro d hd
      have hd2 := (mem_filter.mp hd).2
      have hdX := hDX hd
      have hzd : z ≠ d := by intro h; rw [h] at hz0; omega
      have hsd : s ≠ d := by intro h; rw [h] at hs1; omega
      have hBoth := add_le_sum (s := X \ {d}) (f := e d)
        (fun _ _ => Nat.zero_le _) (hIn d z hzX hzd) (hIn d s hsX hsd) hzs
      have hzD := hzCost d
      obtain ⟨hDef,hSum⟩ := hDouble d hd
      have hb : Bare G d s := by
        by_contra! h
        have he : e d s = 1 := by simp [e,hs1,h]
        omega
      exact mem_filter.mpr ⟨(hX d hdX).1,hRev hb⟩
    have hLe := card_le_card hCross
    change D.card ≤ bareContacts G H s at hLe
    have hCap := (hCaps s hs).2 hS7
    have hCut := bareContacts_H_eq_degree_sub_spokes (G := G) (H := H) s
    omega
  · have hCrossD (d : Fin 67) (hd : d ∈ D) : 2 ≤ bareContacts G S d := by
      have hd2 := (mem_filter.mp hd).2
      have hSub : S ⊆ X \ {d} := by
        intro y hy
        have hy1 := (mem_filter.mp hy).2
        exact hIn d y (hSX hy) (by intro he; rw [he] at hy1; omega)
      have hSmall := sum_le_sum_of_subset_of_nonneg hSub (f := e d)
        (fun _ _ _ => Nat.zero_le _)
      obtain ⟨hδ,hBudget⟩ := hDouble d hd
      have hPoint (y : Fin 67) (hy : y ∈ S) :
          1 ≤ e d y + (if Bare G d y then (1 : ℕ) else 0) := by
        have hy1 := (mem_filter.mp hy).2
        by_cases h : Bare G d y <;> simp [e,hy1,h]
      have hSum := sum_le_sum hPoint
      rw [sum_const,smul_eq_mul,mul_one,sum_add_distrib,← sum_filter,
        sum_const,smul_eq_mul,mul_one] at hSum
      change S.card ≤ (∑ y ∈ S, e d y) + bareContacts G S d at hSum
      omega
    have hCrossS (x : Fin 67) (hx : x ∈ S) : bareContacts G D x ≤ 1 := by
      have hx1 := (mem_filter.mp hx).2
      obtain ⟨hxH,hx8⟩ := hX x (hSX hx)
      obtain ⟨hMax,hSeven⟩ := hCaps x hx
      have hBudget := hSingle x hx
      have hSp := hSpokes x hxH
      have hC : spokes G H x = 6 ∨ spokes G H x = 7 := by
        dsimp [δ] at hBudget
        omega
      let A := U.filter (Bare G x)
      let B := D.filter (Bare G x)
      have hA : A.card = 1 := hx1
      have hAB : Disjoint A B := disjoint_left.mpr fun z hz hz' =>
        (mem_sdiff.mp (hDX (mem_filter.mp hz').1)).2 (mem_filter.mp hz).1
      have hABsub : A ∪ B ⊆ H.filter (Bare G x) := by
        intro y hy
        rcases mem_union.mp hy with hy | hy
        · obtain ⟨hyU,hxy⟩ := mem_filter.mp hy
          exact mem_filter.mpr ⟨(mem_filter.mp hyU).1,hxy⟩
        · obtain ⟨hyD,hxy⟩ := mem_filter.mp hy
          exact mem_filter.mpr ⟨(hX y (hDX hyD)).1,hxy⟩
      have hCut := bareContacts_H_eq_degree_sub_spokes (G := G) (H := H) x
      change B.card ≤ 1
      rcases hC with h6 | h7
      · let C := S.erase x
        have hC2 : C.card = 2 := by
          change (S.erase x).card = 2
          rw [card_erase_of_mem hx,hS]
        have hCsub : C ⊆ H.filter (Bare G x) := by
          intro y hy
          obtain ⟨hne,hyS⟩ := mem_erase.mp hy
          have hy1 := (mem_filter.mp hyS).2
          have hyX := hSX hyS
          have hOne := single_le_sum (f := e x) (fun _ _ => Nat.zero_le _) (hIn x y hyX hne)
          have hxy : Bare G x y := by
            by_contra! h
            have he : e x y = 1 := by simp [e,hy1,h]
            dsimp [δ] at hBudget
            omega
          exact mem_filter.mpr ⟨(hX y hyX).1,hxy⟩
        have hDis : Disjoint (A ∪ B) C := disjoint_left.mpr fun z hz hzC => by
          have hzS := (mem_erase.mp hzC).2
          rcases mem_union.mp hz with hzA | hzB
          · exact (mem_sdiff.mp (hSX hzS)).2 (mem_filter.mp hzA).1
          · have hz1 := (mem_filter.mp hzS).2
            have hz2 := (mem_filter.mp (mem_filter.mp hzB).1).2
            omega
        have hLe := card_le_card (union_subset hABsub hCsub)
        rw [card_union_of_disjoint hDis,card_union_of_disjoint hAB] at hLe
        change A.card + B.card + C.card ≤ bareContacts G H x at hLe
        omega
      · have hLe := card_le_card hABsub
        rw [card_union_of_disjoint hAB] at hLe
        change A.card + B.card ≤ bareContacts G H x at hLe
        have := hSeven h7
        omega
    have hDsum := sum_le_sum hCrossD
    rw [sum_const,smul_eq_mul,hD,Nat.mul_comm, sum_bareContacts_comm] at hDsum
    have hSsum := sum_le_sum hCrossS
    rw [sum_const,smul_eq_mul,mul_one,hS] at hSsum
    omega

#print axioms noP_eight_one_isolate_no_pair_impossible

end Erdos151.Order67.ThirteenHighThirteen
