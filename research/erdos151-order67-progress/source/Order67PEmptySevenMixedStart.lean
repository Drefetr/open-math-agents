import Order67PEmptySevenMixedInactive
import Order67PEmptySevenIsolatedFinish
import Order67BarePacking

/-! A mixed ordinary edge forces a mixed bare edge. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)
open Erdos151.Order67

open Classical in
theorem noP_seven_ordinary_mixed_forces_bare_mixed
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 7)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ H) (hv8 : spokes G H v ≠ 8) (huv : G.Adj u v) :
    ∃ x ∈ H.filter (fun y => spokes G H y = 8),
      ∃ y ∈ H \ H.filter (fun y => spokes G H y = 8), Bare G x y := by
  by_contra hNoEx
  let U := H.filter (fun y => spokes G H y = 8)
  let X := H \ U
  have hUcard : U.card = 7 := hCount
  have hXsub : X ⊆ H := sdiff_subset
  have hXcard : X.card = 6 := by
    have h := card_sdiff_of_subset (filter_subset _ _ : U ⊆ H)
    rw [hH,hUcard] at h
    exact h
  have hNoBare : ∀ x ∈ U, ∀ y ∈ X, ¬ Bare G x y := by
    intro x hx y hy hxy
    exact hNoEx ⟨x,hx,y,hy,hxy⟩
  have hMiss (x : Fin 67) (hx : x ∈ (lows H).filter (Bare G u)) : ¬ G.Adj v x := by
    have hux := (mem_filter.mp hx).2
    intro hvx
    exact hux.2 ⟨v,huv.symm,hvx⟩
  obtain ⟨J,hJ,hLocal,hvJ,huJ,h12,hWidth,hr,hSlack⟩ :=
    noP_seven_or_eight_missed_high_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount.ge (by omega)
      hu hu8 hv hMiss
  let S := J ∩ H
  let A := J ∩ X
  let Y := X \ J
  let k := (J ∩ U).card
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  let E := bareRemainingExcess G H J u
  let D := ∑ y ∈ (H \ J).erase u,
    (2 - bareContacts G S y - (if y ∈ U then 1 else 0))
  change δ + E + D + U.card + 2 ≤ 2 * k at hSlack
  rw [hUcard] at hSlack
  have hS : S.card = 7 := by omega
  have hSU : S ∩ U = J ∩ U := by
    ext z
    simp only [S,U,mem_inter,mem_filter]
    tauto
  have hPartS := card_sdiff_add_card_inter S U
  rw [hSU] at hPartS
  have hSA : S \ U = A := by
    ext z
    simp only [S,A,X,mem_inter,mem_sdiff]
    tauto
  rw [hSA] at hPartS
  have hAcard : A.card + k = 7 := by change A.card + k = S.card at hPartS; omega
  have hPartX := card_sdiff_add_card_inter X J
  rw [inter_comm X J] at hPartX
  have hYcard : Y.card + A.card = 6 := by
    change Y.card + A.card = X.card at hPartX
    rw [hXcard] at hPartX
    exact hPartX
  have hYsub : Y ⊆ (H \ J).erase u := by
    intro y hy
    obtain ⟨hyX,hyJ⟩ := mem_sdiff.mp hy
    apply mem_erase.mpr
    refine ⟨?_,mem_sdiff.mpr ⟨hXsub hyX,hyJ⟩⟩
    intro heq
    subst y
    exact (mem_sdiff.mp hyX).2 (mem_filter.mpr ⟨hu,hu8⟩)
  have hContacts (y : Fin 67) (hy : y ∈ Y) :
      bareContacts G S y = bareContacts G A y := by
    have hyX := (mem_sdiff.mp hy).1
    have hyU : y ∉ U := (mem_sdiff.mp hyX).2
    change (S.filter (Bare G y)).card = (A.filter (Bare G y)).card
    congr 1
    ext z
    simp only [mem_filter]
    constructor
    · rintro ⟨hzS,hzy⟩
      have hzH := (mem_inter.mp hzS).2
      by_cases hzU : z ∈ U
      · have hRev : Bare G z y := ⟨hzy.1.symm,by
          rintro ⟨w,hwz,hwy⟩
          exact hzy.2 ⟨w,hwy,hwz⟩⟩
        exact False.elim (hNoBare z hzU y hyX hRev)
      · exact ⟨mem_inter.mpr ⟨(mem_inter.mp hzS).1,mem_sdiff.mpr ⟨hzH,hzU⟩⟩,hzy⟩
    · rintro ⟨hzA,hzy⟩
      exact ⟨mem_inter.mpr ⟨(mem_inter.mp hzA).1,hXsub (mem_inter.mp hzA).2⟩,hzy⟩
  have hShortY :
      (∑ y ∈ Y, (2 - bareContacts G S y)) ≤ 2 * k - 9 := by
    have hSub := sum_le_sum_of_subset_of_nonneg hYsub
      (f := fun y => 2 - bareContacts G S y - (if y ∈ U then 1 else 0))
      (fun _ _ _ => Nat.zero_le _)
    have hD : D ≤ 2 * k - 9 := by omega
    have hEq (y : Fin 67) (hy : y ∈ Y) :
        2 - bareContacts G S y =
          2 - bareContacts G S y - (if y ∈ U then 1 else 0) := by
      have hyU : y ∉ U := (mem_sdiff.mp (mem_sdiff.mp hy).1).2
      simp [hyU]
    have hSumEq := sum_congr rfl hEq
    calc
      _ = ∑ y ∈ Y, (2 - bareContacts G S y - (if y ∈ U then 1 else 0)) := hSumEq
      _ ≤ D := hSub
      _ ≤ 2 * k - 9 := hD
  have hShortCross : 2 * Y.card ≤
      (∑ y ∈ Y, bareContacts G S y) + (∑ y ∈ Y, (2 - bareContacts G S y)) := by
    have hEach (y : Fin 67) (hy : y ∈ Y) :
        2 ≤ bareContacts G S y + (2 - bareContacts G S y) := by omega
    have h := sum_le_sum hEach
    rw [sum_const,smul_eq_mul,sum_add_distrib,Nat.mul_comm Y.card 2] at h
    exact h
  have hCrossEq : (∑ x ∈ A, bareContacts G Y x) =
      ∑ y ∈ Y, bareContacts G A y := sum_bareContacts_comm A Y
  have hContactSum : (∑ y ∈ Y, bareContacts G S y) =
      ∑ y ∈ Y, bareContacts G A y := by
    apply sum_congr rfl
    intro y hy
    exact hContacts y hy
  have hYsubH : Y ⊆ H := fun y hy => hXsub ((mem_sdiff.mp hy).1)
  have hIntoA : (∑ y ∈ Y, bareContacts G A y) ≤
      ∑ x ∈ A, bareContacts G H x := by
    rw [← hCrossEq]
    apply sum_le_sum
    intro x hx
    exact card_le_card (filter_subset_filter (Bare G x) hYsubH)
  have hSplit (x : Fin 67) :
      bareDegree G x = spokes G H x + bareContacts G H x := by
    have h := bareContacts_partition (G := G) (I := (univ : Finset (Fin 67)))
      (H := H) x
    rw [univ_inter] at h
    change bareContacts G (univ : Finset (Fin 67)) x =
      bareContacts G (univ \ H) x + bareContacts G H x
    exact h.symm
  have hAContacts : (∑ x ∈ A, bareContacts G H x) ≤
      ∑ x ∈ A, (bareDegree G x - spokes G H x) := by
    apply sum_le_sum
    intro x hx
    rw [hSplit x]
    omega
  have hBound (i : ℕ) (hi : i = 2 ∨ i = 3) :
      (∑ x ∈ A, (bareDegree G x - spokes G H x)) ≤
        A.card * i + (if i = 2 then 2 * δ else δ) := by
    have hEach (x : Fin 67) (hx : x ∈ A) :
        bareDegree G x - spokes G H x ≤
          i + (if i = 2 then 2 * (7 - spokes G H x) else 7 - spokes G H x) := by
      have hxX := (mem_inter.mp hx).2
      obtain ⟨hxH,hxU⟩ := mem_sdiff.mp hxX
      have hxNot8 : spokes G H x ≠ 8 := fun he => hxU (mem_filter.mpr ⟨hxH,he⟩)
      have h11 := (noP_grade_caps_of_eight_spoke_count_ge_seven
        hG hNo14 hH hLow hSpokes hAlpha hP hCount.ge).1 x hxH
      have hn11 := noP_seven_or_eight_bare_grade_ne_eleven
        hG hNo14 hH hLow hSpokes hAlpha hP hCount.ge (by omega) hxH
      have hs := hSpokes x hxH
      rcases hi with rfl | rfl
      · simp only [if_true]
        by_cases hx7 : spokes G H x = 7
        · have hn10 : bareDegree G x ≠ 10 := fun hh =>
            noP_seven_mixed_grade_ten_seven_impossible hG hNo14 hH hLow hSpokes
              hAlpha hP hCount hu hu8 hv hv8 huv hxH hx7 hh
          omega
        · omega
      · simp only [show (3 : ℕ) ≠ 2 by decide,if_false]
        omega
    have hh := sum_le_sum hEach
    have hAS : A ⊆ S := fun x hx =>
      mem_inter.mpr ⟨(mem_inter.mp hx).1,hXsub (mem_inter.mp hx).2⟩
    have hd := sum_le_sum_of_subset_of_nonneg hAS
      (f := fun x => 7 - spokes G H x) (fun _ _ _ => Nat.zero_le _)
    change _ ≤ δ at hd
    rcases hi with rfl | rfl
    · simp only [if_true] at hh ⊢
      rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at hh
      omega
    · simp only [show (3 : ℕ) ≠ 2 by decide,if_false] at hh ⊢
      rw [sum_add_distrib,sum_const,smul_eq_mul] at hh
      omega
  have hvA : v ∈ A := mem_inter.mpr ⟨hvJ,mem_sdiff.mpr ⟨hv,
    fun he => hv8 (mem_filter.mp he).2⟩⟩
  have hApos := card_pos.mpr ⟨v,hvA⟩
  have hCases : k = 5 ∨ k = 6 := by omega
  have hCross := hShortCross
  rw [hContactSum] at hCross
  have hUpper := hIntoA.trans hAContacts
  rcases hCases with hk | hk
  · have hh := hUpper.trans (hBound 2 (Or.inl rfl))
    have hA2 : A.card = 2 := by omega
    rw [hA2,if_pos rfl] at hh
    omega
  · have hh := hUpper.trans (hBound 3 (Or.inr rfl))
    have hA1 : A.card = 1 := by omega
    rw [hA1,if_neg (show (3 : ℕ) ≠ 2 by decide)] at hh
    omega

#print axioms noP_seven_ordinary_mixed_forces_bare_mixed

open Classical in
theorem noP_seven_forced_bare_mixed
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 7) :
    let U := H.filter fun y => spokes G H y = 8
    ∃ x ∈ U, ∃ y ∈ H \ U, Bare G x y := by
  have hMixed : ∃ x ∈ H, spokes G H x = 8 ∧
      ∃ y ∈ H, spokes G H y ≠ 8 ∧ G.Adj x y := by
    by_contra hn
    exact noP_seven_no_mixed_impossible hG hNo14 hH hLow hSpokes hAlpha hP hCount
      (fun x hx hx8 y hy hy8 hxy => hn ⟨x,hx,hx8,y,hy,hy8,hxy⟩)
  obtain ⟨x,hx,hx8,y,hy,hy8,hxy⟩ := hMixed
  exact noP_seven_ordinary_mixed_forces_bare_mixed hG hNo14 hH hLow hSpokes hAlpha
    hP hCount hx hx8 hy hy8 hxy

#print axioms noP_seven_forced_bare_mixed

end Erdos151.Order67.ThirteenHighThirteen
