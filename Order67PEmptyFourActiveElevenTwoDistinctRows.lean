import Order67PEmptyFourTenSevenFullGrade

/-! Two distinct selected-leaf parents force an impossible type-A high row. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_four_active_eleven_distinct_parent_rows_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {p q₁ q₂ a b r s z₁ z₂ : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    X = {p,q₁,q₂,a,b,r,s,z₁,z₂} → p ≠ a → r ≠ z₁ →
    bareContacts G U p = 2 →
    (∀ x ∈ ({p,q₁,q₂} : Finset (Fin 67)), ∃ y ∈ U, G.Adj x y) →
    bareDegree G a = 10 → spokes G H a = 7 → Bare G p r →
    (∀ x ∈ ({r,z₁,z₂} : Finset (Fin 67)), Bare G a x) →
    (∀ x ∈ ({s,z₁,z₂} : Finset (Fin 67)), Bare G b x) → False := by
  intro U X hX hpa hrz hp2 hAct ha10 ha7 hpr hA hB
  have hSymm {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
    ⟨h.1.symm,fun ⟨w,hw1,hw2⟩ => h.2 ⟨w,hw2,hw1⟩⟩
  have hXH (x : Fin 67) (hx : x ∈ X) : x ∈ H := (mem_sdiff.mp hx).1
  have haX : a ∈ X := by rw [hX]; simp
  have hrX : r ∈ X := by rw [hX]; simp
  have hzX : z₁ ∈ X := by rw [hX]; simp
  have hpX : p ∈ X := by rw [hX]; simp
  have haH := hXH a haX
  have hrH := hXH r hrX
  have hzH := hXH z₁ hzX
  have hpH := hXH p hpX
  obtain ⟨J,hJ,hn,ht,hUJ,hKeep,hd,_,hOff⟩ :=
    noP_four_ten_seven_offroot hG hNo14 hH hLow hSpokes hAlpha hP hCount haH ha7 ha10
  have hIn (x : Fin 67) (hx : x ∈ X) (hax : Bare G a x) : x ∈ J :=
    hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ x,hax⟩,hXH x hx⟩)
  have hrJ : r ∈ J := hIn r hrX (hA r (by simp))
  have hzJ : z₁ ∈ J := hIn z₁ hzX (hA z₁ (by simp))
  have hsub : insert r (U.filter (Bare G p)) ⊆ J.filter (Bare G p) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_filter.mpr ⟨hrJ,hpr⟩
    · exact mem_filter.mpr ⟨hUJ (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  have hR3 : 3 ≤ bareContacts G J p := by
    have hh := card_le_card hsub
    rw [card_insert_of_notMem (fun h => (mem_sdiff.mp hrX).2 (mem_filter.mp h).1)] at hh
    change bareContacts G U p = 2 at hp2
    change bareContacts G U p + 1 ≤ bareContacts G J p at hh
    omega
  have hB91 := (hOff p hpa).2 hR3
  have hFull := noP_four_ten_seven_full_grade hG hNo14 hH hLow hSpokes hAlpha hP hCount hn ht hUJ hd hB91
  have hr10 := hFull r (mem_inter.mpr ⟨hrJ,hrX⟩)
  have hz10 := hFull z₁ (mem_inter.mpr ⟨hzJ,hzX⟩)
  have hr7 : spokes G H r ≠ 7 := by
    intro h
    obtain ⟨y,hy,hay⟩ := hAct p (by simp)
    exact (noP_four_ten_seven_row_avoids_active_highs hG hNo14 hH hLow hSpokes hAlpha hP
      hCount hrH h hr10).2 p hpH (hSymm hpr) y hy hay
  have hDz : (7 - spokes G H r) + (7 - spokes G H z₁) ≤ 1 := by
    have hPair : ({r,z₁} : Finset (Fin 67)) ⊆ J ∩ H :=
      insert_subset (mem_inter.mpr ⟨hrJ,hrH⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hzJ,hzH⟩))
    have hh := sum_le_sum_of_subset_of_nonneg hPair (f := fun x => 7 - spokes G H x)
      (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert (by simp [hrz]),sum_singleton] at hh
    exact hh.trans hd
  have hz7 : spokes G H z₁ = 7 := by
    have hrS := hSpokes r hrH
    have hzS := hSpokes z₁ hzH
    have hr8 : spokes G H r ≠ 8 := fun h => (mem_sdiff.mp hrX).2 (mem_filter.mpr ⟨hrH,h⟩)
    have hz8 : spokes G H z₁ ≠ 8 := fun h => (mem_sdiff.mp hzX).2 (mem_filter.mpr ⟨hzH,h⟩)
    omega
  have hAvoid (x : Fin 67) (hx : x ∈ ({p,q₁,q₂} : Finset (Fin 67))) : ¬ Bare G z₁ x := by
    intro h
    obtain ⟨y,hy,hxy⟩ := hAct x hx
    have hxX : x ∈ X := by rw [hX]; simpa only [mem_insert,mem_singleton] using
      (show x = p ∨ x = q₁ ∨ x = q₂ ∨ x = a ∨ x = b ∨ x = r ∨ x = s ∨ x = z₁ ∨ x = z₂ from by
        simp only [mem_insert,mem_singleton] at hx; tauto)
    exact (noP_four_ten_seven_row_avoids_active_highs hG hNo14 hH hLow hSpokes hAlpha hP hCount
      hzH hz7 hz10).2 x (hXH x hxX) h y hy hxy
  have hTriangle {x y w : Fin 67} (hxy : Bare G x y) (hxw : Bare G x w) (hyw : Bare G y w) : False :=
    hxy.2 ⟨w,hxw.1.symm,hyw.1.symm⟩
  have hRow : H.filter (Bare G z₁) ⊆ ({a,b} : Finset (Fin 67)) := by
    intro x hx
    obtain ⟨hxH,hzx⟩ := mem_filter.mp hx
    have hxU : x ∉ U := fun h => hJ hzJ (hUJ h) hzx.1.ne hzx.1
    have hxX : x ∈ X := mem_sdiff.mpr ⟨hxH,hxU⟩
    rw [hX] at hxX
    simp only [mem_insert,mem_singleton] at hxX
    rcases hxX with he | he | he | he | he | he | he | he | he
    · exact (hAvoid p (by simp) (he ▸ hzx)).elim
    · exact (hAvoid q₁ (by simp) (he ▸ hzx)).elim
    · exact (hAvoid q₂ (by simp) (he ▸ hzx)).elim
    · simp [he]
    · simp [he]
    · exact (hTriangle (hA z₁ (by simp)) (hA r (by simp)) (he ▸ hzx)).elim
    · exact (hTriangle (hB z₁ (by simp)) (hB s (by simp)) (he ▸ hzx)).elim
    · exact (hzx.1.ne he.symm).elim
    · exact (hTriangle (hA z₁ (by simp)) (hA z₂ (by simp)) (he ▸ hzx)).elim
  have hh := (card_le_card hRow).trans (card_insert_le a {b})
  change bareContacts G H z₁ ≤ _ at hh
  rw [card_singleton] at hh
  obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) z₁
  omega

#print axioms noP_four_active_eleven_distinct_parent_rows_impossible
end Erdos151.Order67.ThirteenHighThirteen
