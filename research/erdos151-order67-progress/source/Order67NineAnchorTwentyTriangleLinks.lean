import Order67NineAnchorLinkCaps
import Order67TenAnchorSizeTwoCost
import Order67TenAnchorTightLinks
import Order67TenAnchorTriangleLinks

/-! Three size-four anchors cannot supply two ordinary contacts to the isolated triangle. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem nine_anchor_twenty_triangle_profile_absurd {G : SimpleGraph (Fin 67)}
    {I T U : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hR : T ∪ U = residue (G := G) I) (hDis : Disjoint T U)
    (hOrder : (residue (G := G) I).card = 20) (hU : G.IsNClique 3 U)
    (hNoCross : ∀ x ∈ T, ∀ y ∈ U, ¬ G.Adj x y)
    (hQ : (∑ a ∈ I, (ordinaryUnique (G := G) I (residue (G := G) I) a).card) = 0)
    (hProfile : ∀ a ∈ I,
      let p := (privateGroup (G := G) I a).card
      let c := crossContacts (G := G) I (residue (G := G) I) a
      (p = 2 ∧ c = 3) ∨ (p = 3 ∧ c = 12) ∨ (p = 4 ∧ c = 17))
    (hFour : (I.filter fun a => (privateGroup (G := G) I a).card = 4).card = 3) : False := by
  let R := residue (G := G) I
  let A := I.filter fun a => (privateGroup (G := G) I a).card = 4
  let link (a : Fin 67) := U.filter (G.Adj a)
  have hUR : U ⊆ R := by
    change U ⊆ residue (G := G) I
    rw [← hR]
    exact subset_union_right
  have hQ0 (a : Fin 67) (ha : a ∈ I) : (ordinaryUnique (G := G) I R a).card = 0 := by
    have h := single_le_sum
      (f := fun b => (ordinaryUnique (G := G) I R b).card) (fun _ _ => Nat.zero_le _) ha
    change (∑ a ∈ I, (ordinaryUnique (G := G) I R a).card) = 0 at hQ
    omega
  have hNeighbors {a x : Fin 67} (ha : a ∈ I) (hx : x ∈ U) (hax : G.Adj a x) : a ∈ A := by
    let P := privateGroup (G := G) I a
    let W := tenAnchorUntouched G I P
    let S := T ∩ W
    have hWSub : W ⊆ R := fun _ hy => (mem_tenAnchorUntouched.mp hy).1
    have hST : S ⊆ T := inter_subset_left
    have hSW : S ⊆ W := inter_subset_right
    have hxW : x ∈ W := ten_anchor_size_three_link_subset_untouched (I := I) a
      (mem_filter.mpr ⟨hUR hx, hax⟩)
    have hInd (J : Finset (Fin 67)) (hJS : J ⊆ S) (hJ : G.IsIndepSet J) :
        P.card + J.card + 1 ≤ 5 := by
      have hxJ : x ∉ J := fun hm => (Finset.disjoint_left.mp hDis (hST (hJS hm)) hx)
      have hJx : G.IsIndepSet (insert x J : Finset (Fin 67)) := by
        rw [coe_insert]
        exact hJ.insert (fun y hy _ =>
          ⟨fun h => hNoCross y (hST (hJS hy)) x hx h.symm, hNoCross y (hST (hJS hy)) x hx⟩)
      have h := local_anchor_untouched_independent_budget hNo14 hI ha (P := P) Subset.rfl
        (insert_subset hxW (hJS.trans hSW)) hJx
      rw [card_insert_of_notMem hxJ] at h
      omega
    have hWCard : W.card ≤ S.card + 3 := by
      have hSub : W ⊆ S ∪ U := by
        intro y hyW
        have hy := hWSub hyW
        change y ∈ residue (G := G) I at hy
        rw [← hR] at hy
        rcases mem_union.mp hy with hyT | hyU
        · exact mem_union_left _ (mem_inter.mpr ⟨hyT, hyW⟩)
        · exact mem_union_right _ hyU
      exact (card_le_card hSub).trans ((card_union_le _ _).trans_eq (by rw [hU.2]))
    have hSpend := ten_anchor_untouched_add_cross (G := G) (I := I) a
    change R.card ≤ W.card + crossContacts (G := G) I R a at hSpend
    change R.card = 20 at hOrder
    rcases hProfile a ha with h | h | h
    · change P.card = 2 ∧ crossContacts (G := G) I R a = 3 at h
      have hCap := card_le_eight_of_independent_two hG (T := S) (fun J hJ hJI => by
        have hj := hInd J hJ hJI
        omega)
      omega
    · change P.card = 3 ∧ crossContacts (G := G) I R a = 12 at h
      have hCap := card_le_three_of_independent_one hG (T := S) (fun J hJ hJI => by
        have hj := hInd J hJ hJI
        omega)
      omega
    · exact mem_filter.mpr ⟨ha, h.1⟩
  have hWidth (a : Fin 67) (ha : a ∈ A) : (link a).card ≤ 2 := by
    obtain ⟨haI, haP⟩ := mem_filter.mp ha
    have hL := (nine_anchor_conditioned_link_cap hG hNo14 hI hLocal hSize haI).2.2
    change (tenAnchorLink (G := G) I a).card ≤ (ordinaryUnique (G := G) I R a).card +
      nineAnchorRemainderCap ((privateGroup (G := G) I a).card + (ordinaryUnique (G := G) I R a).card) at hL
    have hLink : link a ⊆ tenAnchorLink (G := G) I a := fun _ hx =>
      mem_filter.mpr ⟨hUR (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
    exact (card_le_card hLink).trans (by simpa [haP, hQ0 a haI, nineAnchorRemainderCap] using hL)
  have hCover (x : Fin 67) (hx : x ∈ U) : 2 ≤ (A.filter fun a => x ∈ link a).card := by
    let N := ordinaryNeighbors (G := G) I x
    have hEq : (A.filter fun a => x ∈ link a) = N := by
      ext a
      constructor
      · intro h
        exact mem_ordinaryNeighbors.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,
          (mem_filter.mp (mem_filter.mp h).2).2.symm⟩
      · intro h
        obtain ⟨ha, hxa⟩ := mem_ordinaryNeighbors.mp h
        exact mem_filter.mpr ⟨hNeighbors ha hx hxa.symm, mem_filter.mpr ⟨hx, hxa.symm⟩⟩
    obtain ⟨b, hb, hxb⟩ := hLocal.1 x (mem_residue.mp (hUR hx)).1
    have hPos : 0 < N.card := card_pos.mpr ⟨b, mem_ordinaryNeighbors.mpr ⟨hb, hxb⟩⟩
    have hNot : N.card ≠ 1 := by
      intro h
      obtain ⟨a, ha⟩ := card_eq_one.mp h
      have haN : a ∈ N := by rw [ha]; simp
      have haI := (mem_ordinaryNeighbors.mp haN).1
      have hxA : x ∈ ordinaryUnique (G := G) I R a := mem_filter.mpr ⟨hUR hx, ha⟩
      have := card_pos.mpr ⟨x, hxA⟩
      have := hQ0 a haI
      omega
    rw [hEq]
    omega
  have hDuplicate (a : Fin 67) (ha : a ∈ A) (haL : (link a).card = 2) :
      ∃ b ∈ A.erase a, link b = link a := by
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < (link a).card by omega)
    obtain ⟨hxU, hax⟩ := mem_filter.mp hx
    obtain ⟨hyU, hay⟩ := mem_filter.mp hy
    have hxySet : ({x, y} : Finset (Fin 67)).card = 2 := by simp [hxy]
    obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (U \ {x, y}).card by
      rw [card_sdiff_of_subset (insert_subset hxU (singleton_subset_iff.mpr hyU)), hU.2, hxySet]
      decide)
    obtain ⟨hwU, hwm⟩ := mem_sdiff.mp hw
    have hwx : w ≠ x := fun eq => hwm (by simp [eq])
    have hwy : w ≠ y := fun eq => hwm (by simp [eq])
    obtain ⟨haI, haP⟩ := mem_filter.mp ha
    have hxW := ten_anchor_size_three_link_subset_untouched (G := G) (I := I) a
      (mem_filter.mpr ⟨hUR hxU, hax⟩)
    have hyW := ten_anchor_size_three_link_subset_untouched (G := G) (I := I) a
      (mem_filter.mpr ⟨hUR hyU, hay⟩)
    have hPair := local_anchor_near_saturated_untouched_pair hNo14 hI haI (by omega) hxW hyW hxy
    obtain ⟨b, hb, hxb, hyb⟩ := hPair.resolve_left
      (fun h => h.2 ⟨w, hU.1 hwU hxU hwx, hU.1 hwU hyU hwy⟩)
    have hbA := hNeighbors (mem_of_mem_erase hb) hxU hxb.symm
    refine ⟨b, mem_erase.mpr ⟨(mem_erase.mp hb).1, hbA⟩, ?_⟩
    have haEq : ({x, y} : Finset (Fin 67)) = link a :=
      eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy)) (by omega)
    have hbEq : ({x, y} : Finset (Fin 67)) = link b := by
      apply eq_of_subset_of_card_le
      · exact insert_subset (mem_filter.mpr ⟨hxU, hxb.symm⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨hyU, hyb.symm⟩))
      · exact (hWidth b hbA).trans_eq hxySet.symm
    exact hbEq.symm.trans haEq
  have h := duplicate_triangle_links_need_four A U link hU.2 (fun _ _ => filter_subset _ _)
    hCover hWidth hDuplicate
  change A.card = 3 at hFour
  omega

end Erdos151.Order67
