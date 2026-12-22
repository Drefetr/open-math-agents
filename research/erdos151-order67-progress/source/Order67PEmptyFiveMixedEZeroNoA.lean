import Order67PEmptyFiveMixedEZeroRows
import Order67PEmptyFiveTenSevenTerminal

/-! At most one inactive bare edge rules out type A at zero exceptional hubs. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_five_ezero_no_type_a
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {f : Fin 67 → Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 5) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let Q := U.image f
    let F := X \ Q
    Q ⊆ X → F.card = 3 → Set.InjOn f (↑U : Set (Fin 67)) →
    (∀ u ∈ U, bareDegree G u = 9 ∧ Bare G u (f u) ∧ H.filter (G.Adj u) = {f u}) →
    (∀ u ∈ U, ∃ C ⊆ F, C.card = 2 ∧ ∀ x ∈ C, ¬ G.Adj (f u) x) →
    (∀ x ∈ F, bareContacts G F x ≤ 1) →
    ∀ a ∈ H, bareDegree G a = 10 → spokes G H a = 7 → False := by
  intro U X Q F hQX hF3 hInj hLeaf hComp hFdeg
  have hSym {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
    ⟨h.1.symm,fun ⟨z,hz₁,hz₂⟩ => h.2 ⟨z,hz₂,hz₁⟩⟩
  have hU5 : U.card = 5 := hCount
  have hUCap (a : Fin 67) (ha : a ∈ X) : bareContacts G U a ≤ 1 := by
    by_cases haQ : a ∈ Q
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp haQ
      have hSub : U.filter (Bare G (f u)) ⊆ {u} := by
        intro x hx
        obtain ⟨hxU,hux⟩ := mem_filter.mp hx
        have h : f u ∈ H.filter (G.Adj x) :=
          mem_filter.mpr ⟨(mem_sdiff.mp ha).1,hux.1.symm⟩
        rw [(hLeaf x hxU).2.2] at h
        exact mem_singleton.mpr (hInj hxU hu (mem_singleton.mp h).symm)
      simpa [bareContacts] using card_le_card hSub
    · have hz : U.filter (Bare G a) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨hxU,hax⟩ := mem_filter.mp hx
        have he : a ∈ H.filter (G.Adj x) := mem_filter.mpr ⟨(mem_sdiff.mp ha).1,hax.1.symm⟩
        rw [(hLeaf x hxU).2.2] at he
        exact haQ (mem_image.mpr ⟨x,hxU,(mem_singleton.mp he).symm⟩)
      simp [bareContacts,hz]
  have hFBare (a : Fin 67) (ha : a ∈ X) : bareContacts G F a ≤ 1 := by
    by_cases haQ : a ∈ Q
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp haQ
      obtain ⟨C,hCF,hC2,hMiss⟩ := hComp u hu
      have hSub : F.filter (Bare G (f u)) ⊆ F \ C := by
        intro x hx
        obtain ⟨hxF,hax⟩ := mem_filter.mp hx
        exact mem_sdiff.mpr ⟨hxF,fun h => hMiss x h hax.1⟩
      have hh := card_le_card hSub
      rw [card_sdiff_of_subset hCF,hF3,hC2] at hh
      exact hh
    · exact hFdeg a (mem_sdiff.mpr ⟨ha,haQ⟩)
  intro a ha ha10 ha7
  have haX : a ∈ X := mem_sdiff.mpr ⟨ha,fun h => by have := (mem_filter.mp h).2; omega⟩
  obtain ⟨J,_,hJ,_,hJ12,hS7,hk,_,hRaw,hKeep,hBudget⟩ :=
    noP_five_ten_seven_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount ha ha7 ha10
  let S := J ∩ H
  let T := J ∩ X
  let V := J ∩ U
  let N := H.filter (Bare G a)
  have hN3 : N.card = 3 := by
    obtain ⟨he,he'⟩ := ManyHigh.bare_row_cut (G := G) (H := H) a
    rw [he'] at he
    change N.card + spokes G H a = bareDegree G a at he
    omega
  have hNS : N ⊆ S := by
    intro x hx
    obtain ⟨hxH,hax⟩ := mem_filter.mp hx
    exact mem_inter.mpr ⟨hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hax⟩,hxH⟩),hxH⟩
  have hSplit : S \ V = T := by ext x; simp [S,V,T,X,U]; tauto
  have hVS : V ⊆ S := inter_subset_inter Subset.rfl (filter_subset _ _)
  have hCard := card_sdiff_add_card_eq_card hVS
  rw [hSplit] at hCard
  rw [show S.card = 7 from hS7] at hCard
  have hOutside : (U \ J).card + V.card = 5 := by
    have hh := card_sdiff_add_card_inter U J
    rw [inter_comm U J,hU5] at hh
    exact hh
  have hQSel : (T ∩ Q).card ≤ (U \ J).card := by
    have hSub : T ∩ Q ⊆ (U \ J).image f := by
      intro x hx
      obtain ⟨hxT,hxQ⟩ := mem_inter.mp hx
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hxQ
      have hb := (hLeaf u hu).2.1.1
      exact mem_image.mpr ⟨u,mem_sdiff.mpr ⟨hu,fun h => hJ h (mem_inter.mp hxT).1 hb.ne hb⟩,rfl⟩
    exact (card_le_card hSub).trans card_image_le
  have hNFCap : (N ∩ F).card ≤ 1 := by
    have hEq : N ∩ F = F.filter (Bare G a) := by
      ext x
      have hFX : F ⊆ H := sdiff_subset.trans sdiff_subset
      simp only [N,mem_inter,mem_filter]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hFX h.1,h.2⟩,h.1⟩⟩
    rw [hEq]
    exact hFBare a haX
  have hNUCap : (N ∩ U).card ≤ 1 := by
    have hEq : N ∩ U = U.filter (Bare G a) := by ext x; simp [U,N]; tauto
    rw [hEq]
    exact hUCap a haX
  change V.card = 4 ∨ V.card = 5 at hk
  have hk5False (h5 : V.card = 5) : False := by
    have hNQ0 : (N ∩ Q).card = 0 := by
      have hSub : N ∩ Q ⊆ T ∩ Q := by
        intro x hx
        obtain ⟨hxN,hxQ⟩ := mem_inter.mp hx
        exact mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp (hNS hxN)).1,hQX hxQ⟩,hxQ⟩
      have hh := card_le_card hSub
      omega
    have hXN : N \ U = N ∩ X := by ext x; simp [N,X]; tauto
    have hFN : (N ∩ X) \ Q = N ∩ F := by ext x; simp [F,and_assoc]
    have hQN : (N ∩ X) ∩ Q = N ∩ Q := by
      ext x
      simp only [mem_inter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hQX h.2⟩,h.2⟩⟩
    have hPart := card_sdiff_add_card_inter N U
    have hPart' := card_sdiff_add_card_inter (N ∩ X) Q
    rw [hXN,hN3] at hPart
    rw [hFN,hQN,hNQ0] at hPart'
    omega
  have hk4 : V.card = 4 := hk.resolve_right (fun h => hk5False h)
  have hT3 : T.card = 3 := by omega
  have hNoInactiveA (p : Fin 67) (hpF : p ∈ F) (hp10 : bareDegree G p = 10)
      (hp7 : spokes G H p = 7) : False := by
    have hpH := (mem_sdiff.mp (mem_sdiff.mp hpF).1).1
    obtain ⟨K,_,hK,_,_,hKH,hk',_,_,hKeep',_⟩ :=
      noP_five_ten_seven_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount hpH hp7 hp10
    let D := H.filter (Bare G p)
    have hD3 : D.card = 3 := by
      obtain ⟨he,he'⟩ := ManyHigh.bare_row_cut (G := G) (H := H) p
      rw [he'] at he
      change D.card + spokes G H p = bareDegree G p at he
      omega
    have hDSub : D ⊆ K ∩ X := by
      intro x hx
      obtain ⟨hxH,hpx⟩ := mem_filter.mp hx
      refine mem_inter.mpr ⟨hKeep' (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hpx⟩,hxH⟩),
        mem_sdiff.mpr ⟨hxH,?_⟩⟩
      intro hxU
      have he : p ∈ H.filter (G.Adj x) := mem_filter.mpr ⟨hpH,hpx.1.symm⟩
      rw [(hLeaf x hxU).2.2] at he
      exact (mem_sdiff.mp hpF).2 (mem_image.mpr ⟨x,hxU,(mem_singleton.mp he).symm⟩)
    have hDF : (D ∩ F).card ≤ 1 := by
      have he : D ∩ F = F.filter (Bare G p) := by
        ext x
        have hFX : F ⊆ H := sdiff_subset.trans sdiff_subset
        simp only [D,mem_inter,mem_filter]
        exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hFX h.1,h.2⟩,h.1⟩⟩
      rw [he]
      exact hFdeg p hpF
    have hDQ : (D ∩ Q).card ≤ 1 := by
      have hSub : D ∩ Q ⊆ (U \ K).image f := by
        intro x hx
        obtain ⟨hxD,hxQ⟩ := mem_inter.mp hx
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hxQ
        have hb := (hLeaf u hu).2.1.1
        exact mem_image.mpr ⟨u,mem_sdiff.mpr ⟨hu,fun h => hK h (mem_inter.mp (hDSub hxD)).1 hb.ne hb⟩,rfl⟩
      have hLe := (card_le_card hSub).trans card_image_le
      have hPart := card_sdiff_add_card_inter U K
      rw [inter_comm U K,hU5] at hPart
      change (K ∩ U).card = 4 ∨ (K ∩ U).card = 5 at hk'
      rcases hk' with h | h <;> omega
    have hPart := card_sdiff_add_card_inter D Q
    have he : D \ Q = D ∩ F := by
      ext x
      simp only [F,mem_sdiff,mem_inter]
      exact ⟨fun h => ⟨h.1,(mem_inter.mp (hDSub h.1)).2,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
    rw [he,hD3] at hPart
    omega
  have hSelected7 (x : Fin 67) (hx : x ∈ T) : spokes G H x = 7 := by
    obtain ⟨hxJ,hxH,hxU⟩ := (mem_inter.mp hx).imp_right mem_sdiff.mp
    have hh := single_le_sum (s := S) (f := fun y => 7 - spokes G H y)
      (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨hxJ,hxH⟩)
    change (∑ x ∈ S, (7 - spokes G H x)) + bareRemainingExcess G H J a + _ + 8 ≤ 2 * V.card at hBudget
    have hn8 : spokes G H x ≠ 8 := fun h => hxU (mem_filter.mpr ⟨hxH,h⟩)
    have hs := hSpokes x hxH
    omega
  let A := T.filter fun x => bareDegree G x = 10
  have hAQ : A ⊆ T ∩ Q := by
    intro x hx
    obtain ⟨hxT,hx10⟩ := mem_filter.mp hx
    refine mem_inter.mpr ⟨hxT,?_⟩
    by_contra h
    exact hNoInactiveA x (mem_sdiff.mpr ⟨(mem_inter.mp hxT).2,h⟩) hx10 (hSelected7 x hxT)
  have hA1 := (card_le_card hAQ).trans hQSel
  have hLowSum : (∑ x ∈ J \ H, bareDegree G x) ≤ 25 := by
    have hC := card_sdiff_add_card_inter J H
    rw [hJ12,hS7] at hC
    have hh : (J \ H).card = 5 := by omega
    have hs := sum_le_sum (s := J \ H) (g := fun _ => 5)
      (fun x hx => hLow x (mem_sdiff.mp hx).2)
    simpa only [sum_const,smul_eq_mul,hh] using hs
  have hUSum : (∑ x ∈ V, bareDegree G x) = 36 := by
    calc
      _ = ∑ x ∈ V, 9 := sum_congr rfl (fun x hx => (hLeaf x (mem_inter.mp hx).2).1)
      _ = _ := by rw [sum_const,smul_eq_mul,hk4]
  have hSelectedCap (x : Fin 67) (hx : x ∈ T) : bareDegree G x ≤ 9 + if x ∈ A then 1 else 0 := by
    have hb := noP_five_bare_grade_le_ten hG hNo14 hH hLow hSpokes hAlpha hP hCount
      (mem_sdiff.mp (mem_inter.mp hx).2).1
    by_cases h : bareDegree G x = 10
    · rw [if_pos (mem_filter.mpr ⟨hx,h⟩ : x ∈ A),h]
    · rw [if_neg (fun he : x ∈ A => h (mem_filter.mp he).2)]
      omega
  have hXSum := sum_le_sum hSelectedCap
  have hAF : T.filter (fun x => x ∈ A) = A := by ext x; simp [A]
  rw [sum_add_distrib,sum_const,smul_eq_mul,hT3,←sum_filter,hAF,sum_const,smul_eq_mul,mul_one] at hXSum
  have hSum := sum_sdiff (f := bareDegree G) (inter_subset_left : J ∩ H ⊆ J)
  have he : J \ (J ∩ H) = J \ H := by ext x; simp
  have hSum' := sum_sdiff (f := bareDegree G) hVS
  rw [he] at hSum
  rw [hSplit,hUSum] at hSum'
  change (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = ∑ x ∈ J, bareDegree G x at hSum
  omega

#print axioms noP_five_ezero_no_type_a
end Erdos151.Order67.ThirteenHighThirteen
