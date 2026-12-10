import Order67PEmptyTenTwoLeaves
import Order67PEmptyTenSelectedProfile
import Order67PEmptyNoMixedIsolation

/-! Close the ten-hub branch when it admits a mixed edge. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_ten_eight_spoke_mixed_edge_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hTotal : (H.filter (fun y => spokes G H y = 8)).card = 10)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ H) (hv8 : spokes G H v ≠ 8) (huv : G.Adj u v) : False := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  let leaf (y : Fin 67) := U.filter (Bare G y)
  let L := U.filter fun x => ∃ y ∈ X, Bare G x y
  let N := U \ L
  have hRev {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm, fun ⟨z,hzb,hza⟩ => h.2 ⟨z,hza,hzb⟩⟩
  have hSole {x y : Fin 67} (hx : x ∈ U) (hy : y ∈ H) (hxy : Bare G x y)
      {z : Fin 67} (hz : z ∈ H) (hxz : G.Adj x z) : z = y :=
    noP_bare_high_neighbor_is_sole_ordinary_high_neighbor hG hNo14 hH hLow hSpokes hAlpha hP
      (mem_filter.mp hx).1 (mem_filter.mp hx).2 hy hxy z hz hxz
  have hUsub : U ⊆ H := filter_subset _ _
  have hX3 : X.card = 3 := by
    change (H \ U).card = 3
    rw [card_sdiff_of_subset hUsub,hH,show U.card = 10 from hTotal]
  have hTwo (y : Fin 67) (hy : y ∈ X) : (leaf y).card = 2 :=
    noP_ten_mixed_edge_two_leaves_each hG hNo14 hH hLow hSpokes hAlpha hP hTotal
      hu hu8 hv hv8 huv y hy
  have hDisj : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → Disjoint (leaf i) (leaf j) := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨hxU,hix⟩ := mem_filter.mp hxi
    have hjx := (mem_filter.mp hxj).2
    exact hij.symm (hSole hxU (mem_sdiff.mp hi).1 (hRev hix) (mem_sdiff.mp hj).1 hjx.1.symm)
  have hLeaf (y : Fin 67) (hy : y ∈ X) : leaf y ⊆ L := by
    intro x hx
    obtain ⟨hxU,hyx⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hxU,y,hy,hRev hyx⟩
  have hUnion : L = X.biUnion leaf := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxU,y,hy,hxy⟩ := mem_filter.mp hx
      exact mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨hxU,hRev hxy⟩⟩
    · intro hx
      obtain ⟨y,hy,hx⟩ := mem_biUnion.mp hx
      exact hLeaf y hy hx
  have hL6 : L.card = 6 := by rw [hUnion,card_biUnion hDisj,sum_congr rfl hTwo]; simp [hX3]
  have hLsub : L ⊆ U := filter_subset _ _
  have hN4 : N.card = 4 := by
    change (U \ L).card = 4
    rw [card_sdiff_of_subset hLsub,show U.card = 10 from hTotal,hL6]
  have hvX : v ∈ X := mem_sdiff.mpr ⟨hv,fun h => hv8 (mem_filter.mp h).2⟩
  obtain ⟨w,hw⟩ := card_pos.mp (by rw [hTwo v hvX]; decide : 0 < (leaf v).card)
  obtain ⟨hwU,hvw⟩ := mem_filter.mp hw
  have hV2 : (U.filter (fun x => Bare G x v)).card = 2 := by
    have he : U.filter (fun x => Bare G x v) = leaf v := Finset.ext fun x => by
      constructor
      · intro hx
        obtain ⟨hxU,hxv⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hxU,hRev hxv⟩
      · intro hx
        obtain ⟨hxU,hvx⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hxU,hRev hvx⟩
    rw [he]
    exact hTwo v hvX
  have hMatch : ∀ x ∈ N, ∃ y ∈ N, Bare G x y :=
    (noP_ten_leaf_mass_and_matching hG hNo14 hH hLow hSpokes hAlpha hP hTotal
      (mem_filter.mp hwU).1 (mem_filter.mp hwU).2 hv hv8 (hRev hvw)).2 hL6 hV2
  obtain ⟨I,hMax⟩ := G.exists_isNIndepSet_indepNum
  have hI := hMax.isIndepSet
  have hI13 : I.card = 13 := hMax.card_eq.trans hAlpha
  let z := (I ∩ X).card
  let k := (I ∩ U).card
  let S := I ∩ H
  have hS : S.card = k + z := by
    have hp := card_sdiff_add_card_inter S U
    have h1 : S \ U = I ∩ X := by
      ext w
      constructor
      · intro hw
        obtain ⟨hwS,hwU⟩ := mem_sdiff.mp hw
        obtain ⟨hwI,hwH⟩ := mem_inter.mp hwS
        exact mem_inter.mpr ⟨hwI,mem_sdiff.mpr ⟨hwH,hwU⟩⟩
      · intro hw
        obtain ⟨hwI,hwX⟩ := mem_inter.mp hw
        obtain ⟨hwH,hwU⟩ := mem_sdiff.mp hwX
        exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hwI,hwH⟩,hwU⟩
    have h2 : S ∩ U = I ∩ U := by
      ext w
      constructor
      · intro hw
        obtain ⟨hwS,hwU⟩ := mem_inter.mp hw
        exact mem_inter.mpr ⟨(mem_inter.mp hwS).1,hwU⟩
      · intro hw
        obtain ⟨hwI,hwU⟩ := mem_inter.mp hw
        exact mem_inter.mpr ⟨mem_inter.mpr ⟨hwI,hUsub hwU⟩,hwU⟩
    rw [h1,h2] at hp
    change z + k = S.card at hp
    omega
  have hNsel : (I ∩ N).card ≤ 2 := by
    have hChoice (x : Fin 67) : ∃ y, x ∈ I ∩ N → y ∈ N \ I ∧ Bare G x y := by
      by_cases hx : x ∈ I ∩ N
      · obtain ⟨y,hy,hxy⟩ := hMatch x (mem_inter.mp hx).2
        exact ⟨y,fun _ => ⟨mem_sdiff.mpr ⟨hy,fun h => hI (mem_inter.mp hx).1 h hxy.1.ne hxy.1⟩,hxy⟩⟩
      · exact ⟨x,fun h => (hx h).elim⟩
    choose f hf using hChoice
    have hInj : Set.InjOn f (↑(I ∩ N) : Set (Fin 67)) := by
      intro x hx y hy e
      have hxU := (mem_sdiff.mp (mem_inter.mp hx).2).1
      have hyU := (mem_sdiff.mp (mem_inter.mp hy).2).1
      have hfU := (mem_sdiff.mp (mem_sdiff.mp (hf x hx).1).1).1
      have hfy : Bare G (f x) y := e.symm ▸ hRev (hf y hy).2
      exact (hSole hfU (hUsub hxU) (hRev (hf x hx).2) (hUsub hyU) hfy.1).symm
    have hLe := card_le_card_of_injOn f (fun x hx => (hf x hx).1) hInj
    have hPart := card_sdiff_add_card_inter N I
    rw [inter_comm N I] at hPart
    omega
  have hLsel : (I ∩ L).card + 2 * z ≤ 6 := by
    let D := (I ∩ X).biUnion leaf
    have hD : D ⊆ L \ I := by
      intro w hw
      obtain ⟨x,hx,hwL⟩ := mem_biUnion.mp hw
      have hEdge := (mem_filter.mp hwL).2.1
      exact mem_sdiff.mpr ⟨hLeaf x (mem_inter.mp hx).2 hwL,
        fun h => hI (mem_inter.mp hx).1 h hEdge.ne hEdge⟩
    have hDcard : D.card = 2 * z := by
      change ((I ∩ X).biUnion leaf).card = 2 * (I ∩ X).card
      rw [card_biUnion (fun i hi j hj hij => hDisj i (mem_inter.mp hi).2 j (mem_inter.mp hj).2 hij),
        sum_congr rfl (fun x hx => hTwo x (mem_inter.mp hx).2)]
      simp [Nat.mul_comm]
    have hLe := card_le_card hD
    have hp := card_sdiff_add_card_inter L I
    rw [inter_comm L I] at hp
    omega
  have hK : k = (I ∩ N).card + (I ∩ L).card := by
    have hDiff : (I ∩ U) \ (I ∩ L) = I ∩ N := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxIU,hxIL⟩ := mem_sdiff.mp hx
        obtain ⟨hxI,hxU⟩ := mem_inter.mp hxIU
        exact mem_inter.mpr ⟨hxI,mem_sdiff.mpr ⟨hxU,fun h => hxIL (mem_inter.mpr ⟨hxI,h⟩)⟩⟩
      · intro hx
        obtain ⟨hxI,hxN⟩ := mem_inter.mp hx
        obtain ⟨hxU,hxL⟩ := mem_sdiff.mp hxN
        exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hxI,hxU⟩,fun h => hxL (mem_inter.mp h).2⟩
    have hp := card_sdiff_add_card_eq_card
      (show I ∩ L ⊆ I ∩ U from fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).1,hLsub (mem_inter.mp hx).2⟩)
    rw [hDiff] at hp
    exact hp.symm
  have hBudget := noP_maximum_low_excess_budget hG hNo14 hH hLow hSpokes hAlpha hP hI hI13
  change 4 + U.card + _ + _ ≤ 2 * k at hBudget
  have hU10 : U.card = 10 := hTotal
  have hk7 : 7 ≤ k := by omega
  have hk8 : k = 8 := by
    by_contra hne
    have hk : k = 7 := by omega
    have hIAll : ∀ x ∈ S, x ∈ U := by
      have hSize : S.card = 7 := by omega
      have hSub : I ∩ U ⊆ S := fun x hx =>
        mem_inter.mpr ⟨(mem_inter.mp hx).1,hUsub (mem_inter.mp hx).2⟩
      have hEq : I ∩ U = S := eq_of_subset_of_card_le hSub (by change S.card ≤ k; omega)
      intro x hx
      exact (mem_inter.mp (hEq.symm ▸ hx)).2
    have hRaw := independent_bare_sum_high_low_cap hLow (I := I) (r := 9)
      (fun x hx => noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP
        (mem_inter.mp hx).2 (mem_filter.mp (hIAll x hx)).2)
    have hFloor := maximum_raw_sum_ge_ninety_five_add_low_excess (H := H) hNo14 hI hI13
    have hPart := card_sdiff_add_card_inter I H
    change (I \ H).card + S.card = I.card at hPart
    change _ ≤ 5 * (I \ H).card + 9 * S.card at hRaw
    omega
  have hAll : ∀ x ∈ S, x ∈ U := by
    have hSub : I ∩ U ⊆ S := fun x hx =>
      mem_inter.mpr ⟨(mem_inter.mp hx).1,hUsub (mem_inter.mp hx).2⟩
    have hEq : I ∩ U = S := eq_of_subset_of_card_le hSub (by change S.card ≤ k; omega)
    intro x hx
    exact (mem_inter.mp (hEq.symm ▸ hx)).2
  have hRaw := independent_bare_sum_high_low_cap hLow (I := I) (r := 9)
    (fun x hx => noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP
      (mem_inter.mp hx).2 (mem_filter.mp (hAll x hx)).2)
  have hp := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hp
  change _ ≤ 5 * (I \ H).card + 9 * S.card at hRaw
  have hMate (x : Fin 67) (hx : x ∈ I ∩ U) : 0 < bareContacts G H x := by
    have hxU := (mem_inter.mp hx).2
    by_cases hxL : x ∈ L
    · obtain ⟨_,y,hy,hxy⟩ := mem_filter.mp hxL
      exact card_pos.mpr ⟨y,mem_filter.mpr ⟨(mem_sdiff.mp hy).1,hxy⟩⟩
    · obtain ⟨y,hy,hxy⟩ := hMatch x (mem_sdiff.mpr ⟨hxU,hxL⟩)
      exact card_pos.mpr ⟨y,mem_filter.mpr ⟨hUsub (mem_sdiff.mp hy).1,hxy⟩⟩
  exact noP_ten_eight_spoke_eight_selected_profile_false hG hNo14 hH hLow hSpokes hAlpha hP
    hI hI13 hTotal hk8 hMate (by omega)

#print axioms noP_ten_eight_spoke_mixed_edge_impossible

open Classical in
theorem noP_ten_eight_spoke_highs_isolated
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hTotal : (H.filter (fun y => spokes G H y = 8)).card = 10) :
    ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v := by
  apply noP_eight_spoke_isolated_of_no_mixed_edges hG hNo14 hH hLow hSpokes hAlpha hP
    (by omega) (by omega)
  intro u hu hu8 v hv hv8 huv
  exact noP_ten_eight_spoke_mixed_edge_impossible hG hNo14 hH hLow hSpokes hAlpha hP
    hTotal hu hu8 hv hv8 huv

#print axioms noP_ten_eight_spoke_highs_isolated

end Erdos151.Order67.ThirteenHighThirteen
