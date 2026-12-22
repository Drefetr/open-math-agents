import Order67PEmptySixIsolatedTwoCenters
import Order67PEmptySixIsolatedCrossing
import Order67PEmptySixIsolatedTwoCenterArithmetic

/-! Capped crossings when the marked terminal omits the first center. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_six_isolated_two_center_crossing
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {v w : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    (hIso : ∀ x ∈ H, spokes G H x = 8 → ∀ y ∈ H, ¬ G.Adj x y)
    (hvI : v ∉ I) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let L := H.filter (Bare G v)
    let s := (I ∩ X).card
    let δ := ∑ x ∈ I ∩ H, (7 - spokes G H x)
    let C := ∑ y ∈ X \ I, min (bareContacts G (I ∩ H) y) 2
    w ∈ X.erase v → X = insert v (insert w L) → w ∉ L →
    L.card = 5 → L ⊆ X → G.IsIndepSet L →
    (C ≤ 4 ∧ C ≤ 2 * s) ∨
      ∃ d ≤ 5, s = d + 1 ∧ C ≤ min 2 d + min (5 - d) (2 + 2 * δ) := by
  intro U X L s δ C hw hX hwL hL5 hLX hLInd
  let S := I ∩ H
  let T := I ∩ X
  let D := I ∩ L
  let O := L \ I
  have hXH : X ⊆ H := sdiff_subset
  have hvX : v ∈ X := by rw [hX]; simp
  have hvL : v ∉ L := fun h => (mem_filter.mp h).2.1.ne rfl
  have hvw : v ≠ w := (ne_of_mem_erase hw).symm
  have hwX : w ∈ X := mem_of_mem_erase hw
  have hNoMixed (a : Fin 67) (ha : a ∈ H) (ha8 : spokes G H a = 8)
      (b : Fin 67) (hb : b ∈ H) (_ : spokes G H b ≠ 8) : ¬ G.Adj a b :=
    hIso a ha ha8 b hb
  have hLeaves (a : Fin 67) (ha : a ∈ L) : S.filter (Bare G a) ⊆ ({w} : Finset _) := by
    intro x hx
    obtain ⟨hxS,hax⟩ := mem_filter.mp hx
    obtain ⟨hxI,hxH⟩ := mem_inter.mp hxS
    have hxU : x ∉ U := fun hh => hIso x hxH (mem_filter.mp hh).2 a (hXH (hLX ha)) hax.1.symm
    have hxX : x ∈ X := mem_sdiff.mpr ⟨hxH,hxU⟩
    rw [hX] at hxX
    rcases mem_insert.mp hxX with he | he
    · exact False.elim (hvI (he ▸ hxI))
    · rcases mem_insert.mp he with he | hxL
      · exact mem_singleton.mpr he
      · exact False.elim (hLInd ha hxL hax.1.ne hax.1)
  have hSInX (a : Fin 67) (ha : a ∈ X) : S.filter (Bare G a) ⊆ T := by
    intro x hx
    obtain ⟨hxS,hax⟩ := mem_filter.mp hx
    obtain ⟨hxI,hxH⟩ := mem_inter.mp hxS
    exact mem_inter.mpr ⟨hxI,mem_sdiff.mpr ⟨hxH,fun hh =>
      hIso x hxH (mem_filter.mp hh).2 a (hXH ha) hax.1.symm⟩⟩
  by_cases hwI : w ∈ I
  · right
    have hT : T = insert w D := by
      ext x
      simp only [T,D,hX,mem_inter,mem_insert]
      constructor
      · rintro ⟨hxI,he | he | hxL⟩
        · exact False.elim (hvI (he ▸ hxI))
        · exact Or.inl he
        · exact Or.inr ⟨hxI,hxL⟩
      · rintro (rfl | ⟨hxI,hxL⟩)
        · exact ⟨hwI,Or.inr (Or.inl rfl)⟩
        · exact ⟨hxI,Or.inr (Or.inr hxL)⟩
    have hY : X \ I = insert v O := by
      ext x
      simp only [hX,O,mem_sdiff,mem_insert]
      constructor
      · rintro ⟨he | he | hxL,hxI⟩
        · exact Or.inl he
        · exact False.elim (hxI (he.symm ▸ hwI))
        · exact Or.inr ⟨hxL,hxI⟩
      · rintro (rfl | ⟨hxL,hxI⟩)
        · exact ⟨Or.inl rfl,hvI⟩
        · exact ⟨Or.inr (Or.inr hxL),hxI⟩
    have hvD : S.filter (Bare G v) ⊆ D := fun x hx =>
      mem_inter.mpr ⟨(mem_inter.mp (mem_filter.mp hx).1).1,
        mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hx).1).2,(mem_filter.mp hx).2⟩⟩
    have hVCap : min (bareContacts G S v) 2 ≤ min 2 D.card :=
      le_min (min_le_right _ _) ((min_le_left _ _).trans (card_le_card hvD))
    have hOcap (a : Fin 67) (ha : a ∈ O) :
        min (bareContacts G S a) 2 ≤ bareContacts G ({w} : Finset _) a := by
      apply (min_le_left _ _).trans
      apply card_le_card
      intro x hx
      exact mem_filter.mpr ⟨hLeaves a (mem_sdiff.mp ha).1 hx,(mem_filter.mp hx).2⟩
    have hSum := sum_le_sum hOcap
    rw [sum_bareContacts_comm O {w},sum_singleton] at hSum
    have hOcard := card_sdiff_add_card_inter L I
    rw [inter_comm L I,hL5] at hOcard
    change O.card + D.card = 5 at hOcard
    have hOW : bareContacts G O w ≤ O.card := card_filter_le _ _
    have hWH := hXH hwX
    have hW7 : spokes G H w ≤ 7 := by
      have hw8 : spokes G H w ≠ 8 := fun he =>
        (mem_sdiff.mp hwX).2 (mem_filter.mpr ⟨hWH,he⟩)
      have := hSpokes w hWH
      omega
    have hWd : 7 - spokes G H w ≤ δ :=
      single_le_sum (s := S) (f := fun x => 7 - spokes G H x)
        (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨hwI,hWH⟩)
    have hContactW : bareContacts G H w ≤ 2 + 2 * δ := by
      obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) w
      have hw10 := noP_six_bare_grade_le_ten hG hNo14 hH hLow hSpokes hAlpha hP hCount hWH
      by_cases hw7 : spokes G H w = 7
      · have hn10 := noP_six_no_mixed_no_ten_seven hG hNo14 hH hLow hSpokes hAlpha hP hCount
          hNoMixed hWH hw7
        omega
      · omega
    have hwCap : bareContacts G O w ≤ bareContacts G H w :=
      card_le_card (filter_subset_filter _ (sdiff_subset.trans (hLX.trans hXH)))
    have hOmin : (∑ a ∈ O, min (bareContacts G S a) 2) ≤ min (5 - D.card) (2 + 2 * δ) :=
      le_min (hSum.trans (hOW.trans (by omega))) (hSum.trans (hwCap.trans hContactW))
    have hCeq : C = min (bareContacts G S v) 2 + ∑ a ∈ O, min (bareContacts G S a) 2 := by
      change (∑ a ∈ X \ I, min (bareContacts G S a) 2) = _
      rw [hY,sum_insert (fun h => hvL (mem_sdiff.mp h).1)]
    refine ⟨D.card,by omega,?_,?_⟩
    · change T.card = D.card + 1
      rw [hT,card_insert_of_notMem (fun hh => hwL (mem_inter.mp hh).2)]
    · rw [hCeq]
      exact Nat.add_le_add hVCap hOmin
  · left
    have hY : X \ I = insert v (insert w O) := by
      ext x
      simp only [hX,O,mem_sdiff,mem_insert]
      constructor
      · rintro ⟨he | he | hxL,hxI⟩
        · exact Or.inl he
        · exact Or.inr (Or.inl he)
        · exact Or.inr (Or.inr ⟨hxL,hxI⟩)
      · rintro (rfl | rfl | ⟨hxL,hxI⟩)
        · exact ⟨Or.inl rfl,hvI⟩
        · exact ⟨Or.inr (Or.inl rfl),hwI⟩
        · exact ⟨Or.inr (Or.inr hxL),hxI⟩
    have hZero (a : Fin 67) (ha : a ∈ O) : min (bareContacts G S a) 2 = 0 := by
      have hEq : S.filter (Bare G a) = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
        have h := mem_singleton.mp (hLeaves a (mem_sdiff.mp ha).1 hx)
        exact hwI (h ▸ (mem_inter.mp (mem_filter.mp hx).1).1)
      change min (S.filter (Bare G a)).card 2 = 0
      simp [hEq]
    have hCeq : C = min (bareContacts G S v) 2 + min (bareContacts G S w) 2 := by
      change (∑ a ∈ X \ I, min (bareContacts G S a) 2) = _
      have hwO : w ∉ O := fun hx => hwL (mem_sdiff.mp hx).1
      have hvO : v ∉ insert w O := fun hx => by
        rcases mem_insert.mp hx with he | he
        · exact hvw he
        · exact hvL (mem_sdiff.mp he).1
      rw [hY,sum_insert hvO,sum_insert hwO,sum_congr rfl hZero,sum_const_zero,add_zero]
    have hV := card_le_card (hSInX v hvX)
    have hW := card_le_card (hSInX w hwX)
    change bareContacts G S v ≤ s at hV
    change bareContacts G S w ≤ s at hW
    omega

#print axioms noP_six_isolated_two_center_crossing


open Classical in
theorem noP_six_isolated_two_center_near_selects_center
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u v : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    (hIso : ∀ x ∈ H, spokes G H x = 8 → ∀ y ∈ H, ¬ G.Adj x y)
    (hv : v ∈ H) (hv10 : bareDegree G v = 10) (hv5 : spokes G H v = 5)
    (hu : u ∈ H) (hu8 : spokes G H u = 8) (huJ : u ∉ J)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hn : 9 ≤ J.card)
    (ht : (J ∩ H).card + 16 ≤ 2 * J.card) (hr : 16 ≤ J.card + bareContacts G (J \ H) u) :
    v ∈ J := by
  by_contra hvJ
  obtain ⟨w,hw,hX,hwL,hL5,hLX,hLInd,_⟩ :=
    noP_six_isolated_two_centers hH hCount hSpokes hIso hv hv10 hv5
  have hCross := noP_six_isolated_two_center_crossing hG hNo14 hH hLow hSpokes hAlpha hP
    hCount hIso hvJ hw hX hwL hL5 hLX hLInd
  have hMark := noP_six_isolated_marked_crossing_core hG hNo14 hH hLow hSpokes hAlpha hP
    hCount hIso hJ hu hu8 huJ
  let U := H.filter fun x => spokes G H x = 8
  let X := H \ U
  let k := (J ∩ U).card
  let s := (J ∩ X).card
  let f := if J.card = 9 then 52 else if J.card = 10 then 63 else if J.card = 11 then 74
    else if J.card = 12 then 84 else 95
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  have hk : k ≤ 5 := by
    have hSub : J ∩ U ⊆ U.erase u := fun x hx =>
      mem_erase.mpr ⟨fun he => huJ (he ▸ (mem_inter.mp hx).1),(mem_inter.mp hx).2⟩
    have hh := card_le_card hSub
    rw [card_erase_of_mem (mem_filter.mpr ⟨hu,hu8⟩),show U.card = 6 from hCount] at hh
    exact hh
  have hEq : (J ∩ H).card = k + s := by
    have hPart := card_sdiff_add_card_inter (J ∩ H) U
    have hUH : U ⊆ H := filter_subset _ _
    have hXEq : (J ∩ H) \ U = J ∩ X := by ext x; simp [X,and_assoc]
    have hUEq : J ∩ H ∩ U = J ∩ U := by
      ext x
      simp only [mem_inter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hUH h.2⟩,h.2⟩⟩
    rw [hXEq,hUEq,Nat.add_comm] at hPart
    exact hPart.symm
  have hf : f ≤ effective G J := by
    have hCases : J.card = 9 ∨ J.card = 10 ∨ J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
    rcases hCases with h | h | h | h | h
    · simpa [f,h] using effective_floor_at_local_nine hG hNo14 hJ hLocal h
    · simpa [f,h] using effective_floor_at_local_ten hG hNo14 hJ hLocal h
    · simpa [f,h] using effective_floor_at_local_eleven hG hNo14 hJ hLocal h
    · simpa [f,h] using effective_floor_at_local_twelve hG hNo14 hJ hLocal h
    · simpa [f,h] using effective_floor_at_independent_thirteen hNo14 hJ h
  let δ := ∑ x ∈ J ∩ H, (7 - spokes G H x)
  let C := ∑ y ∈ X \ J, min (bareContacts G (J ∩ H) y) 2
  change effective G J + bareContacts G (J \ H) u + s + δ ≤ 5 * J.card + 3 * (J ∩ H).card + 2 + C at hMark
  rw [hEq] at hMark ht
  have hBudget : f + bareContacts G (J \ H) u + s + δ ≤ 5 * J.card + 3 * (k + s) + 2 + C := by omega
  exact six_isolated_two_center_near_omitted_false hn hTop hk ht hr rfl hBudget hCross

#print axioms noP_six_isolated_two_center_near_selects_center
end Erdos151.Order67.ThirteenHighThirteen
