import Order67ThirteenHighTwelveElevenOneLowPrivate
import Order67DominatingEightPrivate
import Order67AtMostFiveHighCommon

/-! Private-holder obstruction for a rank-twelve eleven-zero hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open AtMostFiveHigh (swap_two fiber_card_le_two)

open Classical in
/-- Removing one possible exception from every private fiber leaves at most two
holders per anchor if the remainder of each fiber is a clique. -/
theorem private_holders_le_two_per_anchor_plus_exceptions
    {G : SimpleGraph (Fin 67)} {A : Finset (Fin 67)} {W : Finset (Fin 67)}
    (hK4 : G.CliqueFree 4)
    (hPair : ∀ a ∈ A, ∀ x y, OrdinaryPrivateAt G A a x → OrdinaryPrivateAt G A a y →
      x ∉ W → y ∉ W → x ≠ y → G.Adj x y) :
    ((univ \ A).filter fun x => (A.filter (G.Adj x)).card = 1).card ≤ 2 * A.card + W.card := by
  let F := (univ \ A).filter fun x => (A.filter (G.Adj x)).card = 1
  let R := OrdinaryPrivateAt G A
  let F' := F \ W
  let slot (a : Fin 67) := F'.bipartiteAbove R a
  have hOne (x : Fin 67) (hx : x ∈ F') : (A.bipartiteBelow R x).card = 1 := by
    have hxF : x ∈ F := (mem_sdiff.mp hx).1
    have hxout := (mem_sdiff.mp (mem_filter.mp hxF).1).2
    obtain ⟨a, ha⟩ := card_eq_one.mp (mem_filter.mp hxF).2
    apply card_eq_one.mpr
    refine ⟨a, ?_⟩
    ext v
    simp only [mem_bipartiteBelow, mem_singleton]
    constructor
    · intro ⟨hv, _, hAdj, _⟩
      have hm : v ∈ A.filter (G.Adj x) := mem_filter.mpr ⟨hv, hAdj⟩
      rw [ha] at hm
      exact mem_singleton.mp hm
    · intro hv
      subst v
      have ha' : a ∈ A.filter (G.Adj x) := by rw [ha]; simp
      refine ⟨(mem_filter.mp ha').1, hxout, (mem_filter.mp ha').2, ?_⟩
      intro y hy hne hAdj
      have hm : y ∈ A.filter (G.Adj x) := mem_filter.mpr ⟨hy, hAdj⟩
      rw [ha] at hm
      exact hne (mem_singleton.mp hm)
  have hCount : (∑ a ∈ A, (slot a).card) = F'.card := by
    change (∑ a ∈ A, (F'.bipartiteAbove R a).card) = F'.card
    rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow,
      sum_congr rfl hOne, sum_const, smul_eq_mul, mul_one]
  have hCap (a : Fin 67) (ha : a ∈ A) : (slot a).card ≤ 2 := by
    have hClique : G.IsClique (slot a : Set (Fin 67)) := by
      intro x hx y hy hxy
      have hx' := (mem_bipartiteAbove R).mp hx
      have hy' := (mem_bipartiteAbove R).mp hy
      exact hPair a ha x y hx'.2 hy'.2 (mem_sdiff.mp hx'.1).2 (mem_sdiff.mp hy'.1).2 hxy
    by_contra! h
    obtain ⟨T, hT, hc⟩ := exists_subset_card_eq (show 3 ≤ (slot a).card by omega)
    have hTriangle : G.IsNClique 3 T := ⟨fun x hx y hy hne => hClique (hT hx) (hT hy) hne, hc⟩
    exact hK4 _ (hTriangle.insert (a := a) (fun x hx => ((mem_bipartiteAbove R).mp (hT hx)).2.2.1.symm))
  have hSum := sum_le_sum (s := A) hCap
  rw [hCount, sum_const, smul_eq_mul] at hSum
  have hPart := card_sdiff_add_card_inter F W
  have hInter : (F ∩ W).card ≤ W.card := card_le_card inter_subset_right
  change F'.card + (F ∩ W).card = F.card at hPart
  change F.card ≤ 2 * A.card + W.card
  omega

open Classical in
/-- A rank-twelve high cannot have bare grade eleven and one low spoke. -/
theorem rank_twelve_no_grade_eleven_one_spoke
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu1 : spokes G H u = 1) : False := by
  obtain ⟨v, hvH, huv, hv8, hv7⟩ :=
    rank_twelve_eleven_one_has_eight_seven_neighbor c hH hAlpha hSpokes huH hu11 hu1
  let B := ManyHigh.bareRow G u
  let W := (H \ B).erase u
  let A := univ.filter (Bare G v)
  let C := A \ H
  have hA8 : A.card = 8 := hv8
  have hA : G.IsIndepSet A := bareNeighbors_independent G univ v
  have hvA : v ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hvu : Bare G v u := ⟨huv.1.symm, fun ⟨z, hvz, huz⟩ => huv.2 ⟨z, huz, hvz⟩⟩
  have huA : u ∈ A := mem_filter.mpr ⟨mem_univ _, hvu⟩
  have hAH : A ∩ H = {u} := by
    have hCut := (ManyHigh.bare_row_cut (G := G) (H := H) v).1
    change (A ∩ H).card + spokes G H v = bareDegree G v at hCut
    have hCard : (A ∩ H).card = 1 := by omega
    exact (card_eq_one.mp hCard).choose_spec.trans (by
      have hm : u ∈ A ∩ H := mem_inter.mpr ⟨huA, huH⟩
      rw [(card_eq_one.mp hCard).choose_spec] at hm
      simpa using congrArg (fun x => ({x} : Finset (Fin 67))) (mem_singleton.mp hm).symm)
  have hC7 : C.card = 7 := by
    have hc := card_sdiff_add_card_inter A H
    change C.card + (A ∩ H).card = A.card at hc
    rw [hAH, card_singleton, hA8] at hc
    omega
  have hW2 : W.card = 2 := by
    have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
    have hWidth : (B ∩ H).card = 10 := by
      have hc := (ManyHigh.bare_row_cut (G := G) (H := H) u).1
      change (B ∩ H).card + spokes G H u = bareDegree G u at hc
      omega
    have hOutside : (H \ B).card = 3 := by
      have hc := card_sdiff_add_card_inter H B
      rw [inter_comm H B, hWidth, hH] at hc
      omega
    change ((H \ B).erase u).card = 2
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨huH, huB⟩), hOutside]
  have hLowRet (J : Finset (Fin 67)) (a : Fin 67) (hKeep : A.erase a ⊆ J) :
      6 ≤ bareContacts G (J \ H) v := by
    have hs : C.erase a ⊆ (J \ H).filter (Bare G v) := by
      intro x hx
      have hxC := mem_of_mem_erase hx
      have hxA := (mem_sdiff.mp hxC).1
      have hxH := (mem_sdiff.mp hxC).2
      have hxJ := hKeep (mem_erase.mpr ⟨ne_of_mem_erase hx, hxA⟩)
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ, hxH⟩, (mem_filter.mp hxA).2⟩
    have hc := card_le_card hs
    have he := pred_card_le_card_erase (s := C) (a := a)
    change (C.erase a).card ≤ bareContacts G (J \ H) v at hc
    omega
  have hLowRetAll (J : Finset (Fin 67)) (hKeep : C ⊆ J) :
      7 ≤ bareContacts G (J \ H) v := by
    have hs : C ⊆ (J \ H).filter (Bare G v) := by
      intro x hx
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hKeep hx, (mem_sdiff.mp hx).2⟩,
        (mem_filter.mp (mem_sdiff.mp hx).1).2⟩
    have hc := card_le_card hs
    change C.card ≤ bareContacts G (J \ H) v at hc
    omega
  have hTotalAll (J : Finset (Fin 67)) (hKeep : A ⊆ J) :
      8 ≤ bareContacts G J v := by
    have hs : A ⊆ J.filter (Bare G v) := by
      intro x hx
      exact mem_filter.mpr ⟨hKeep hx, (mem_filter.mp hx).2⟩
    have hc := card_le_card hs
    change A.card ≤ bareContacts G J v at hc
    omega
  have hDom : ∀ x ∉ A, ∃ a ∈ A, G.Adj x a := by
    by_contra! hMiss
    obtain ⟨x, hx, hNo⟩ := hMiss
    let J := insert x A
    have hJ : G.IsIndepSet J := indep_insert_of_misses hA hNo
    have hJ9 : J.card = 9 := by simp [J, hx, hA8]
    have hWidth : (J ∩ H).card ≤ 2 := by
      have hs : J ∩ H ⊆ insert x (A ∩ H) := by
        intro z hz
        obtain ⟨hzJ, hzH⟩ := mem_inter.mp hz
        rcases mem_insert.mp hzJ with rfl | hzA
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_inter.mpr ⟨hzA, hzH⟩)
      have hc := card_le_card hs
      have hi := card_insert_le x (A ∩ H)
      rw [hAH] at hc hi
      simp only [card_singleton] at hi
      omega
    have hKeep : A ⊆ J := subset_insert x A
    have hRet := hLowRetAll J (fun z hz => hKeep (mem_sdiff.mp hz |>.1))
    exact rank_twelve_eleven_one_leaf_no_nine_width_two_retaining_seven c hH hAlpha hSpokes
      huH hu11 hu1 hvH huv hv8 hv7 hJ hJ9 hWidth hRet (Or.inl (hTotalAll J hKeep))
  have hPair (a : Fin 67) (ha : a ∈ A) (x y : Fin 67)
      (hx : OrdinaryPrivateAt G A a x) (hy : OrdinaryPrivateAt G A a y)
      (hxW : x ∉ W) (hyW : y ∉ W) (hxy : x ≠ y) : G.Adj x y := by
    by_contra hMiss
    let J := insert x (insert y (A.erase a))
    obtain ⟨hJ, hSize⟩ := swap_two hA ha hx hy hxy hMiss
    have hJ9 : J.card = 9 := by change J.card = A.card + 1 at hSize; omega
    have hKeep : A.erase a ⊆ J := fun z hz => mem_insert_of_mem (mem_insert_of_mem hz)
    by_cases hau : a = u
    · subst a
      have hWidth : (J ∩ H).card ≤ 2 := by
        have hs : J ∩ H ⊆ {x, y} := by
          intro z hz
          obtain ⟨hzJ, hzH⟩ := mem_inter.mp hz
          rcases mem_insert.mp hzJ with rfl | hzJ
          · simp
          rcases mem_insert.mp hzJ with rfl | hzJ
          · simp
          · have hzAH : z ∈ A ∩ H := mem_inter.mpr ⟨mem_of_mem_erase hzJ, hzH⟩
            rw [hAH] at hzAH
            exact (ne_of_mem_erase hzJ (mem_singleton.mp hzAH)).elim
        have hc := card_le_card hs
        have hp := card_insert_le x ({y} : Finset (Fin 67))
        simp only [card_singleton] at hp
        omega
      have hKeepC : C ⊆ J := by
        intro z hz
        have hzu : z ≠ u := fun e => (mem_sdiff.mp hz).2 (e ▸ huH)
        exact hKeep (mem_erase.mpr ⟨hzu, (mem_sdiff.mp hz).1⟩)
      have hGrade : ∀ z ∈ J ∩ H, bareDegree G z ≤ 9 := by
        intro z hz
        obtain ⟨hzJ, hzH⟩ := mem_inter.mp hz
        rcases mem_insert.mp hzJ with rfl | hzJ
        · exact rank_twelve_eleven_one_ordinary_high_neighbor_grade_le_nine c hH hAlpha hSpokes
            huH hu11 hu1 hzH hx.2.1.symm
        rcases mem_insert.mp hzJ with rfl | hzJ
        · exact rank_twelve_eleven_one_ordinary_high_neighbor_grade_le_nine c hH hAlpha hSpokes
            huH hu11 hu1 hzH hy.2.1.symm
        · have hzAH : z ∈ A ∩ H := mem_inter.mpr ⟨mem_of_mem_erase hzJ, hzH⟩
          rw [hAH] at hzAH
          exact (ne_of_mem_erase hzJ (mem_singleton.mp hzAH)).elim
      exact rank_twelve_eleven_one_leaf_no_nine_width_two_retaining_seven c hH hAlpha hSpokes
        huH hu11 hu1 hvH huv hv8 hv7 hJ hJ9 hWidth (hLowRetAll J hKeepC) (Or.inr hGrade)
    · have hxL : x ∉ H := by
        intro hxH
        have hxu : x ≠ u := fun e => hx.1 (e ▸ huA)
        have hxB : x ∈ B := by
          by_contra hn
          exact hxW (mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨hxH, hn⟩⟩)
        have hEdge := (mem_filter.mp hxB).2.1
        exact hx.2.2 u huA (Ne.symm hau) hEdge.symm
      have hyL : y ∉ H := by
        intro hyH
        have hyu : y ≠ u := fun e => hy.1 (e ▸ huA)
        have hyB : y ∈ B := by
          by_contra hn
          exact hyW (mem_erase.mpr ⟨hyu, mem_sdiff.mpr ⟨hyH, hn⟩⟩)
        have hEdge := (mem_filter.mp hyB).2.1
        exact hy.2.2 u huA (Ne.symm hau) hEdge.symm
      have hSub : J ∩ H ⊆ {u} := by
        intro z hz
        obtain ⟨hzJ, hzH⟩ := mem_inter.mp hz
        rcases mem_insert.mp hzJ with rfl | hzJ
        · exact (hxL hzH).elim
        rcases mem_insert.mp hzJ with rfl | hzJ
        · exact (hyL hzH).elim
        · have hzAH : z ∈ A ∩ H := mem_inter.mpr ⟨mem_of_mem_erase hzJ, hzH⟩
          simpa [hAH] using hzAH
      have hCard := card_le_card hSub
      have hOne : (J ∩ H).card ≤ 1 := by simpa using hCard
      have huJ : u ∈ J := hKeep (mem_erase.mpr ⟨Ne.symm hau, huA⟩)
      exact rank_twelve_eleven_one_no_nine_width_one_retaining_six_with_hub c hH hAlpha hSpokes
        huH hu11 hu1 hvH huv hJ hJ9 hOne huJ (hLowRet J a hKeep)
  have hUpper := private_holders_le_two_per_anchor_plus_exceptions c.fourFree (W := W) hPair
  have hDegree (z : Fin 67) : G.degree z ≤ 13 := by
    simpa using c.no14 (G.neighborFinset z)
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G c.fourFree z)
  have hCenter : ∀ a ∈ A, G.Adj v a := fun a ha => (mem_filter.mp ha).2.1
  have hLower := dominating_eight_private_holders hA8 hA hvA hDom hCenter (fun a _ => hDegree a)
  omega

#print axioms rank_twelve_no_grade_eleven_one_spoke
#print axioms private_holders_le_two_per_anchor_plus_exceptions
end Erdos151.Order67