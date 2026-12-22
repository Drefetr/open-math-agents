import Order67PEmptyFiveIsolatedNineSevenTerminal
import Order67PEmptyEightIsolatedBudget

/-! The exact selected-high profiles of the isolated five-hub (9,7) terminal. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw
  bare_row_card bare_row_independent omitted_of_positive_low_contacts)

open Classical in
theorem noP_five_isolated_nine_seven_profiles
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 5)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v)
    {u : Fin 67} (hu : u ∈ H) (hu7 : spokes G H u = 7) (hb : bareDegree G u = 9) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ u ∉ J ∧ bareRow G u ∩ H ⊆ J ∧
      (∀ y ∉ J, y ≠ u → bareContacts G J y ≤ 2) ∧
      (((J ∩ X).card = 4 ∧ ∀ x ∈ J ∩ X, bareDegree G x = 9 ∧ spokes G H x = 7) ∨
      ((J ∩ X).card = 3 ∧ ∃ w ∈ J ∩ X, bareDegree G w = 10 ∧ spokes G H w = 5 ∧
        (∀ x ∈ J ∩ X, x ≠ w → bareDegree G x = 9) ∧
        ∃ z ∈ J ∩ X, z ≠ w ∧ spokes G H z = 7)) := by
  intro U X
  obtain ⟨J,hJ,hLocal,huJ,hn,ht,hr,hKeep,hk,hDef,hLower⟩ :=
    noP_five_isolated_nine_seven_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso hu hu7 hb
  let K := J ∩ U
  let T := J ∩ X
  let S := J ∩ H
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  let B := ∑ x ∈ J, bareDegree G x
  have hNoMixed (x : Fin 67) (hx : x ∈ H) (hx8 : spokes G H x = 8)
      (y : Fin 67) (hy : y ∈ H) (_ : spokes G H y ≠ 8) : ¬ Bare G x y := fun h => hIso x hx hx8 y hy h.1
  have hKSub : K ⊆ S := inter_subset_inter Subset.rfl (filter_subset _ _)
  have hST : S \ K = T := by ext x; simp [S,K,T,X,and_assoc]; tauto
  have hTcard := card_sdiff_add_card_inter S U
  have hSU : S ∩ U = K := by
    ext x
    simp only [S,K,mem_inter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(mem_filter.mp h.2).1⟩,h.2⟩⟩
  have hSdiff : S \ U = T := by ext x; simp [S,T,X,and_assoc]
  rw [hSU,hSdiff,show S.card = 8 from ht] at hTcard
  have hK8 (x : Fin 67) (hx : x ∈ K) : bareDegree G x = 8 := by
    obtain ⟨hxH,hx8⟩ := mem_filter.mp (mem_inter.mp hx).2
    have h0 : bareContacts G H x = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact hIso x hxH hx8 y (mem_filter.mp hy).1 (mem_filter.mp hy).2.1
    obtain ⟨hc,he⟩ := bare_row_cut (G := G) (H := H) x
    omega
  have hKsum : ∑ x ∈ K, bareDegree G x = 8 * K.card := by
    rw [sum_congr rfl hK8,sum_const,smul_eq_mul,Nat.mul_comm]
  have hL4 : (J \ H).card = 4 := by have hh := card_sdiff_add_card_inter J H; omega
  have hL := sum_le_sum (s := J \ H) fun x hx => hLow x (mem_sdiff.mp hx).2
  rw [sum_const,smul_eq_mul,hL4] at hL
  have hHigh := sum_sdiff (f := bareDegree G) hKSub
  rw [hST,hKsum] at hHigh
  have hSum := sum_sdiff (f := bareDegree G) (show S ⊆ J from inter_subset_left)
  change (∑ x ∈ J \ (J ∩ H), bareDegree G x) + (∑ x ∈ S, bareDegree G x) = B at hSum
  rw [sdiff_inter_self_left] at hSum
  have hUpper (x : Fin 67) (hx : x ∈ T) : bareDegree G x ≤ 10 :=
    noP_five_bare_grade_le_ten hG hNo14 hH hLow hSpokes hAlpha hP hCount
      (mem_sdiff.mp (mem_inter.mp hx).2).1
  have hDefEach (x : Fin 67) (hx : x ∈ T) : bareDegree G x = 10 → 2 ≤ 7 - spokes G H x := by
    obtain ⟨hxH,hxU⟩ := mem_sdiff.mp (mem_inter.mp hx).2
    have hs := hSpokes x hxH
    have hn8 : spokes G H x ≠ 8 := fun h => hxU (mem_filter.mpr ⟨hxH,h⟩)
    intro h10
    have hn7 : spokes G H x ≠ 7 := fun h =>
      noP_five_no_mixed_no_ten_seven hG hNo14 hH hLow hSpokes hAlpha hP hCount hNoMixed hxH h h10
    have hn6 : spokes G H x ≠ 6 := fun h =>
      noP_five_isolated_no_ten_six hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso hxH h h10
    omega
  change δ + 12 ≤ 3 * K.card at hDef
  change K.card = 4 ∨ K.card = 5 at hk
  have hRaw := noP_five_isolated_double_raw_budget (I := J) hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso
  change 2 * B + 2 * K.card ≤ 10 * J.card + 8 * S.card + δ at hRaw
  have hS8 : S.card = 8 := ht
  have hB88 : B = 88 := by
    change 88 ≤ B at hLower
    rcases hk with h | h <;> omega
  have hRootHigh : 2 ≤ bareContacts G (J ∩ H) u := by
    have h2 : (bareRow G u ∩ H).card = 2 := by
      have hh := (bare_row_cut (G := G) (H := H) u).1
      omega
    have hSub : bareRow G u ∩ H ⊆ (J ∩ H).filter (Bare G u) := by
      intro x hx
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨hKeep hx,(mem_inter.mp hx).2⟩,
        (mem_filter.mp (mem_inter.mp hx).1).2⟩
    exact h2.symm.le.trans (card_le_card hSub)
  have hNoEx : ∀ y ∉ J, y ≠ u → bareContacts G J y ≤ 2 := by
    intro y hy hyu
    let e (x : Fin 67) := bareContacts G J x - 2
    let O : Finset (Fin 67) := univ \ J
    have hId := bareDegree_sum_eq_effective_add_excess hJ
    change B = effective G J + ∑ x ∈ O, e x at hId
    have hCut := sum_erase_add O e (show u ∈ O from mem_sdiff.mpr ⟨mem_univ _,huJ⟩)
    change (∑ x ∈ O.erase u, e x) + (bareContacts G J u - 2) = _ at hCut
    have hEach := single_le_sum (s := O.erase u) (f := e) (fun _ _ => Nat.zero_le _)
      (mem_erase.mpr ⟨hyu,mem_sdiff.mpr ⟨mem_univ _,hy⟩⟩)
    change bareContacts G J y - 2 ≤ _ at hEach
    have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal hn
    have hc := bareContacts_partition (G := G) (I := J) (H := H) u
    omega
  refine ⟨J,hJ,huJ,hKeep,hNoEx,?_⟩
  have hTS : T ⊆ S := inter_subset_inter Subset.rfl sdiff_subset
  have hTδ := sum_le_sum_of_subset_of_nonneg hTS (fun _ _ _ => Nat.zero_le _)
    (f := fun x => 7 - spokes G H x)
  change (∑ x ∈ T, (7 - spokes G H x)) ≤ δ at hTδ
  rcases hk with h4 | h5
  · have hT4 : T.card = 4 := by omega
    have hδ0 : δ = 0 := by omega
    have hEach (x : Fin 67) (hx : x ∈ T) : bareDegree G x ≤ 9 := by
      have hh := single_le_sum (s := S) (f := fun y => 7 - spokes G H y)
        (fun _ _ => Nat.zero_le _) (hTS hx)
      change 7 - spokes G H x ≤ δ at hh
      by_contra! hn
      have h10 := hUpper x hx
      have h2 := hDefEach x hx (by omega)
      omega
    have hEq : (∑ x ∈ T, bareDegree G x) = ∑ _x ∈ T, 9 := by
      have hh := sum_le_sum hEach
      rw [sum_const,smul_eq_mul,hT4] at hh ⊢
      omega
    have hExact := (sum_eq_sum_iff_of_le hEach).mp hEq
    refine Or.inl ⟨hT4,?_⟩
    intro x hx
    obtain ⟨hxH,hxU⟩ := mem_sdiff.mp (mem_inter.mp hx).2
    have hSp := hSpokes x hxH
    have hx8 : spokes G H x ≠ 8 := fun h => hxU (mem_filter.mpr ⟨hxH,h⟩)
    have hh := single_le_sum (s := S) (f := fun y => 7 - spokes G H y)
      (fun _ _ => Nat.zero_le _) (hTS hx)
    change 7 - spokes G H x ≤ δ at hh
    exact ⟨hExact x hx,by omega⟩
  · have hT3 : T.card = 3 := by omega
    have hδ3 : δ ≤ 3 := by omega
    have hTsum : 28 ≤ ∑ x ∈ T, bareDegree G x := by omega
    have hExists : ∃ w ∈ T, bareDegree G w = 10 := by
      by_contra! h
      have hCap (x : Fin 67) (hx : x ∈ T) : bareDegree G x ≤ 9 := by
        have h10 := hUpper x hx
        have hn10 := h x hx
        omega
      have hh := sum_le_sum hCap
      rw [sum_const,smul_eq_mul,hT3] at hh
      omega
    obtain ⟨w,hw,hw10⟩ := hExists
    have hwDef := hDefEach w hw hw10
    have hOthers (x : Fin 67) (hx : x ∈ T) (hxw : x ≠ w) : bareDegree G x ≤ 9 := by
      by_contra! hn
      have hx10 := hUpper x hx
      have hxDef := hDefEach x hx (by omega)
      have hSub : ({x,w} : Finset (Fin 67)) ⊆ T := insert_subset hx (singleton_subset_iff.mpr hw)
      have hh := sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => Nat.zero_le _) (f := fun z => 7 - spokes G H z)
      rw [sum_insert (by simp [hxw]),sum_singleton] at hh
      omega
    have hw5 : spokes G H w = 5 := by
      have hSub : H.filter (Bare G w) ⊆ X \ T := by
        intro x hx
        obtain ⟨hxH,hwx⟩ := mem_filter.mp hx
        have hxU : x ∉ U := fun he => hIso x hxH (mem_filter.mp he).2 w
          (mem_sdiff.mp (mem_inter.mp hw).2).1 hwx.1.symm
        exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hxH,hxU⟩,fun he =>
          hJ (mem_inter.mp hw).1 (mem_inter.mp he).1 hwx.1.ne hwx.1⟩
      have hX8 : X.card = 8 := by
        change (H \ U).card = 8
        rw [card_sdiff_of_subset (filter_subset _ _),hH,show U.card = 5 from hCount]
      have hc := card_le_card hSub
      rw [card_sdiff_of_subset (show T ⊆ X from inter_subset_right),hX8,hT3] at hc
      change bareContacts G H w ≤ 8 - 3 at hc
      obtain ⟨hCut,hEq⟩ := bare_row_cut (G := G) (H := H) w
      omega
    let Y := T.erase w
    have hY2 : Y.card = 2 := by
      change (T.erase w).card = 2
      rw [card_erase_of_mem hw,hT3]
    have hOther9 (x : Fin 67) (hx : x ∈ Y) : bareDegree G x = 9 := by
      have hEach (z : Fin 67) (hz : z ∈ Y) : bareDegree G z ≤ 9 :=
        hOthers z (mem_of_mem_erase hz) (ne_of_mem_erase hz)
      have hh := sum_le_sum hEach
      rw [sum_const,smul_eq_mul,hY2] at hh
      have hi := sum_erase_add T (bareDegree G) hw
      change (∑ z ∈ Y, bareDegree G z) + bareDegree G w = _ at hi
      have hEq : (∑ z ∈ Y, bareDegree G z) = ∑ _z ∈ Y, 9 := by
        rw [sum_const,smul_eq_mul,hY2]
        omega
      exact (sum_eq_sum_iff_of_le hEach).mp hEq x hx
    have hOther7 : ∃ z ∈ Y, spokes G H z = 7 := by
      by_contra! hn
      have hEach (z : Fin 67) (hz : z ∈ Y) : 1 ≤ 7 - spokes G H z := by
        obtain ⟨hzH,hzU⟩ := mem_sdiff.mp (mem_inter.mp (mem_of_mem_erase hz)).2
        have hs := hSpokes z hzH
        have h8 : spokes G H z ≠ 8 := fun h => hzU (mem_filter.mpr ⟨hzH,h⟩)
        have h7 := hn z hz
        omega
      have hh := sum_le_sum hEach
      rw [sum_const,smul_eq_mul,mul_one,hY2] at hh
      have hi := sum_erase_add T (fun z => 7 - spokes G H z) hw
      change (∑ z ∈ Y, (7 - spokes G H z)) + (7 - spokes G H w) = _ at hi
      omega
    obtain ⟨z,hz,hz7⟩ := hOther7
    exact Or.inr ⟨hT3,w,hw,hw10,hw5,fun x hx hxw => hOther9 x (mem_erase.mpr ⟨hxw,hx⟩),
      z,mem_of_mem_erase hz,ne_of_mem_erase hz,hz7⟩

#print axioms noP_five_isolated_nine_seven_profiles
end Erdos151.Order67.ThirteenHighThirteen
