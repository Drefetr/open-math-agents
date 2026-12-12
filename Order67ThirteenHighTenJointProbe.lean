import Order67ThirteenHighTenJointBounds
import Order67ThirteenHighTenJointExtras

/-! Genuine bare and mixed probes for the rank-ten joint screen. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph
open AtMostFiveHigh (ordinaryContacts)
open ManyHigh (bareRow)
open TwelveHighUpper (bare_row_card)
open scoped Classical

noncomputable def eligibleHighExtras (G : SimpleGraph (Fin 67)) (H J : Finset (Fin 67)) (x : Fin 67) :
    Finset (Fin 67) := (J ∩ H).filter (fun y => ¬ Bare G x y ∧
      ∀ z ∈ H, Bare G x z → ¬ Bare G y z)

theorem actual_mixed_probe
    {G : SimpleGraph (Fin 67)} {H K : Finset (Fin 67)} {x : Fin 67}
    (ctx : ManyHigh.Context G H) (hAlpha : G.indepNum = 10)
    (hK : G.IsIndepSet K) (hExtra : ∀ y ∈ K, G.Adj x y ∧ ¬ Bare G x y)
    (hStart : 7 ≤ bareDegree G x + K.card) :
    ∃ (J : Finset (Fin 67)) (u : ℕ), G.IsIndepSet J ∧ OrdinaryLocal G J ∧
      OrdinaryEnlargementChain G (bareRow G x ∪ K) J u ∧ x ∉ J ∧
      (J.card = 9 ∨ J.card = 10) ∧ J.card = bareDegree G x + K.card + u ∧
      bareDegree G x ≤ bareContacts G J x + u ∧ bareDegree G x + K.card ≤ ordinaryContacts G J x + u ∧
      let t := bareContacts G (J ∩ H) x
      let F := (K ∩ J) ∩ H
      bareContacts G H x ≤ t + u ∧ F ⊆ eligibleHighExtras G H J x ∧ F.card ≤ K.card ∧
      (J ∩ H).card ≤ t + 2 * u + F.card ∧
      bareDegree G x + K.card ≤ ordinaryContacts G (J \ H) x + u + t + F.card ∧
      (∀ y ∈ F, ¬ PureAt G y ∧ bareDegree G y + 2 ≤ G.degree y) := by
  let A := bareRow G x
  let I := A ∪ K
  obtain ⟨hI,hDis⟩ := independent_bare_row_with_extras hK hExtra
  have hSizeStart : I.card = bareDegree G x + K.card := by
    change (A ∪ K).card = _
    rw [card_union_of_disjoint hDis,show A.card = bareDegree G x from bare_row_card x]
  obtain ⟨J,u,hJ,hLocal,hOrd⟩ := exists_ordinary_local_after_adjacency_enlargements hI
  obtain ⟨hSize,hLoss,_⟩ := enlargement_chain_bounds hOrd.toEnlargementChain
  change J.card = I.card + u at hSize
  rw [hSizeStart] at hSize
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  have hLost (L : Finset (Fin 67)) (hL : L ⊆ I) : L.card ≤ (L ∩ J).card + u := by
    have hb := (card_le_card (sdiff_subset_sdiff_left J hL)).trans hLoss
    have hc := card_sdiff_add_card_inter L J
    omega
  have hAdj (y : Fin 67) (hy : y ∈ I) : G.Adj x y := by
    rcases mem_union.mp hy with hyA | hyK
    · exact (mem_filter.mp hyA).2.1
    · exact (hExtra y hyK).1
  have hOrdKeep : (I ∩ J).card ≤ ordinaryContacts G J x := card_le_card fun y hy =>
    mem_filter.mpr ⟨(mem_inter.mp hy).2,hAdj y (mem_inter.mp hy).1⟩
  have hOldKeep := hLost I Subset.rfl
  rw [hSizeStart] at hOldKeep
  have hOrdRow : bareDegree G x + K.card ≤ ordinaryContacts G J x + u := by omega
  have hxJ : x ∉ J := by
    intro hxJ
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ordinaryContacts G J x by omega)
    obtain ⟨hyJ,hxy⟩ := mem_filter.mp hy
    exact hJ hxJ hyJ hxy.ne hxy
  have hr : ordinaryContacts G J x - 2 ≤ ordinaryExcess G J :=
    single_le_sum (s := univ \ J) (f := fun y => ordinaryContacts G J y - 2) (fun _ _ => Nat.zero_le _)
      (mem_sdiff.mpr ⟨mem_univ _,hxJ⟩)
  have hD : ∀ y ∈ J, G.degree y ≤ 13 := fun y _ => degree_le_thirteen_of_no_safe_fourteen ctx.fourFree
    (fun ⟨L,hL,hSafe⟩ => (by omega : ¬ L.card ≤ 13) (ctx.no14 L hSafe)) y
  have hAllowance := ordinary_cost_bound (H := H) ctx.fourFree hJ hLocal hD
  have hN : 9 ≤ J.card := JointArithmetic.local_order hStart (by omega : 2 * (bareDegree G x + K.card) ≤ J.card + ordinaryContacts G J x)
    (by omega : ordinaryContacts G J x ≤ ordinaryExcess G J + 2) (by omega : 134 + ordinaryExcess G J ≤ 17 * J.card)
  let S := J ∩ H
  let F := (K ∩ J) ∩ H
  let t := bareContacts G S x
  have hRetBare : (A ∩ J).card = bareContacts G J x := by
    apply congrArg card
    ext y
    simp [A,bareRow,and_comm]
  have hRetHigh : (A ∩ H ∩ J).card = t := by
    apply congrArg card
    ext y
    simp only [A,S,bareRow,mem_inter,mem_filter,mem_univ,true_and]
    tauto
  have hRetLow : ((I ∩ J) \ H).card ≤ ordinaryContacts G (J \ H) x := card_le_card fun y hy => by
    obtain ⟨hyIJ,hyH⟩ := mem_sdiff.mp hy
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hyIJ).2,hyH⟩,hAdj y (mem_inter.mp hyIJ).1⟩
  have hRetOldHigh : (I ∩ H ∩ J).card ≤ t + F.card := by
    have hCover : I ∩ H ∩ J = (A ∩ H ∩ J) ∪ F := by
      ext y
      simp only [I,F,mem_inter,mem_union]
      tauto
    rw [hCover]
    exact (card_union_le _ _).trans (by rw [hRetHigh])
  have hPart := card_sdiff_add_card_inter (I ∩ J) H
  have hSwap : I ∩ J ∩ H = I ∩ H ∩ J := by ext y; simp only [mem_inter]; tauto
  rw [hSwap] at hPart
  have hWidth := enlargement_chain_high_count (H := H) hOrd.toEnlargementChain
  change S.card + ((I ∩ H) \ J).card ≤ (I ∩ H).card + 2 * u at hWidth
  have hHighPart := card_sdiff_add_card_inter (I ∩ H) J
  have hB := hLost A subset_union_left
  rw [show A.card = bareDegree G x from bare_row_card x,hRetBare] at hB
  have hHB := hLost (A ∩ H) (inter_subset_left.trans subset_union_left)
  rw [(ManyHigh.bare_row_cut (G := G) (H := H) x).2,hRetHigh] at hHB
  refine ⟨J,u,hJ,hLocal,hOrd,hxJ,by omega,hSize,hB,hOrdRow,hHB,?_,?_,?_,?_,?_⟩
  · intro y hy
    obtain ⟨hyKJ,hyH⟩ := mem_inter.mp hy
    obtain ⟨hyK,hyJ⟩ := mem_inter.mp hyKJ
    obtain ⟨hxy,hyNot⟩ := hExtra y hyK
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨hyJ,hyH⟩,hyNot,no_common_bare_neighbor_of_extra hxy⟩
  · exact card_le_card (inter_subset_left.trans inter_subset_left)
  · change S.card ≤ t + 2 * u + F.card
    omega
  · change bareDegree G x + K.card ≤ ordinaryContacts G (J \ H) x + u + t + F.card
    omega
  · intro y hy
    obtain ⟨hxy,hyN⟩ := hExtra y (mem_inter.mp (mem_inter.mp hy).1).1
    exact nonbare_neighbor_impure_degree hxy hyN

#print axioms actual_mixed_probe

theorem actual_bare_probe
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}
    (ctx : ManyHigh.Context G H) (hAlpha : G.indepNum = 10) (hGrade : 7 ≤ bareDegree G x) :
    ∃ (J : Finset (Fin 67)) (u : ℕ), G.IsIndepSet J ∧ OrdinaryLocal G J ∧
      OrdinaryEnlargementChain G (bareRow G x) J u ∧ x ∉ J ∧
      (J.card = 9 ∨ J.card = 10) ∧ J.card = bareDegree G x + u ∧
      bareDegree G x ≤ bareContacts G J x + u ∧
      bareContacts G H x ≤ bareContacts G (J ∩ H) x + u ∧
      (J ∩ H).card ≤ bareContacts G (J ∩ H) x + 2 * u ∧
      bareDegree G x ≤ bareContacts G (J \ H) x + u + bareContacts G (J ∩ H) x := by
  obtain ⟨J,u,hJ,hLoc,hChain,hxJ,hOrder,hSize,hBare,_,hCross,_,_,hWidth,_,_⟩ :=
    actual_mixed_probe (K := ∅) ctx hAlpha (by simp) (by simp) (by simpa using hGrade)
  simp only [union_empty] at hChain
  simp only [card_empty,add_zero] at hSize
  simp only [empty_inter,card_empty,add_zero] at hWidth
  have hContact := bareContacts_partition (G := G) (I := J) (H := H) x
  exact ⟨J,u,hJ,hLoc,hChain,hxJ,hOrder,hSize,hBare,hCross,hWidth,by omega⟩

theorem excluded_grade_of_no_bare_window
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y) (hx : x ∈ H) {b : ℕ} (hb : 7 ≤ b)
    (hReject : ∀ (J : Finset (Fin 67)) (u f : ℕ), G.IsIndepSet J → OrdinaryLocal G J → x ∉ J →
      J.card = b + u → ((J.card = 9 ∧ f = 7) ∨ (J.card = 10 ∧ f = 13)) →
      bareContacts G H x ≤ bareContacts G (J ∩ H) x + u →
      (J ∩ H).card ≤ bareContacts G (J ∩ H) x + 2 * u →
      f + (b - u) ≤ gradeBonus G H J + 2 → False) : bareDegree G x ≠ b := by
  intro hbx
  obtain ⟨J,u,hJ,hLoc,_,hxJ,hOrder,hSize,hBare,hCross,hWidth,_⟩ :=
    actual_bare_probe ctx hAlpha (hbx.symm ▸ hb)
  have hF := local_nine_or_ten_floors ctx hJ hLoc
  have hRoot : x ∈ H \ J := mem_sdiff.mpr ⟨hx,hxJ⟩
  have hRet : b - u ≤ bareContacts G J x := by omega
  rcases hOrder with h9 | h10
  · exact hReject J u 7 hJ hLoc hxJ (hbx ▸ hSize) (Or.inl ⟨h9,rfl⟩) hCross hWidth
      (simple_root_bounds ctx hH hAlpha hHigh hJ hLoc hRoot (hF.1 h9) hRet (Nat.zero_le _)).1
  · exact hReject J u 13 hJ hLoc hxJ (hbx ▸ hSize) (Or.inr ⟨h10,rfl⟩) hCross hWidth
      (simple_root_bounds ctx hH hAlpha hHigh hJ hLoc hRoot (hF.2 h10) hRet (Nat.zero_le _)).1

#print axioms actual_bare_probe
#print axioms excluded_grade_of_no_bare_window
end Erdos151.Order67.RankTenJoint
