import Order67AtMostFiveHighCommon
import Order67PrivateGroups

/-! The ordinary private budget improves after a private-pair swap to a maximum nine. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh
noncomputable section
variable {G : SimpleGraph (Fin 67)}

open Classical in
private theorem nine_no_independent_private_triple (hAlpha : G.indepNum = 9)
    {A : Finset (Fin 67)} (hA : G.IsIndepSet A) (hA8 : A.card = 8)
    {a : Fin 67} (ha : a ∈ A) {T : Finset (Fin 67)} (hT3 : T.card = 3)
    (hPriv : ∀ x ∈ T, OrdinaryPrivateAt G A a x) : ¬ G.IsIndepSet T := by
  intro hT
  let I := A.erase a ∪ T
  have hI : G.IsIndepSet I := by
    intro x hx y hy hxy hEdge
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hA (mem_of_mem_erase hx) (mem_of_mem_erase hy) hxy hEdge
    · exact (hPriv y hy).2.2 x (mem_of_mem_erase hx) (ne_of_mem_erase hx) hEdge.symm
    · exact (hPriv x hx).2.2 y (mem_of_mem_erase hy) (ne_of_mem_erase hy) hEdge
    · exact hT hx hy hxy hEdge
  have hDis : Disjoint (A.erase a) T :=
    disjoint_left.mpr fun x hx hxT => (hPriv x hxT).1 (mem_of_mem_erase hx)
  have hI10 : I.card = 10 := by
    change (A.erase a ∪ T).card = 10
    rw [card_union_of_disjoint hDis, card_erase_of_mem ha, hA8, hT3]
  have hCap := hI.card_le_indepNum
  omega

open Classical in
private theorem old_private_of_new_private {A : Finset (Fin 67)} {a x y z : Fin 67}
    (hDom : ∀ v ∉ A, ∃ w ∈ A, G.Adj v w) (hx : OrdinaryPrivateAt G A a x)
    (hy : OrdinaryPrivateAt G A a y) (hxy : x ≠ y)
    (hz : OrdinaryPrivateAt G (insert x (insert y (A.erase a))) x z) :
    OrdinaryPrivateAt G A a z := by
  let J := insert x (insert y (A.erase a))
  have hMiss (w : Fin 67) (hwA : w ∈ A) (hwa : w ≠ a) : ¬ G.Adj z w := by
    have hwJ : w ∈ J := mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hwa, hwA⟩))
    have hwx : w ≠ x := by
      intro h
      subst w
      exact hx.1 hwA
    exact hz.2.2 w hwJ hwx
  have hza : z ≠ a := by
    intro h
    subst z
    exact hz.2.2 y (mem_insert_of_mem (mem_insert_self _ _)) hxy.symm hy.2.1.symm
  have hzA : z ∉ A := fun h => hz.1
    (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hza, h⟩)))
  obtain ⟨w, hwA, hzw⟩ := hDom z hzA
  have hwa : w = a := by
    by_contra hne
    exact hMiss w hwA hne hzw
  exact ⟨hzA, hwa ▸ hzw, hMiss⟩

open Classical in
private theorem nine_replacement_slot_le_one (hG : G.CliqueFree 4)
    (hAlpha : G.indepNum = 9) {A : Finset (Fin 67)}
    (hA : G.IsIndepSet A) (hA8 : A.card = 8)
    (hDom : ∀ v ∉ A, ∃ w ∈ A, G.Adj v w)
    {a x y : Fin 67} (ha : a ∈ A) (hx : OrdinaryPrivateAt G A a x)
    (hy : OrdinaryPrivateAt G A a y) (hxy : x ≠ y) :
    let J := insert x (insert y (A.erase a))
    (fiber G J (univ \ J) x).card ≤ 1 := by
  dsimp only
  let J := insert x (insert y (A.erase a))
  apply card_le_one.mpr
  intro z hz w hw
  by_contra hzw
  have hzNew : OrdinaryPrivateAt G J x z := fiber_private hz (mem_sdiff.mp (mem_filter.mp hz).1).2
  have hwNew : OrdinaryPrivateAt G J x w := fiber_private hw (mem_sdiff.mp (mem_filter.mp hw).1).2
  have hzOld := old_private_of_new_private hDom hx hy hxy hzNew
  have hwOld := old_private_of_new_private hDom hx hy hxy hwNew
  have hyJ : y ∈ J := mem_insert_of_mem (mem_insert_self _ _)
  have hzy : z ≠ y := fun h => hzNew.1 (h.symm ▸ hyJ)
  have hwy : w ≠ y := fun h => hwNew.1 (h.symm ▸ hyJ)
  have hzwMiss : ¬ G.Adj z w := fun hEdge =>
    four_clique_absurd hG hzOld.2.1.symm hwOld.2.1.symm hEdge hx.2.1 hzNew.2.1.symm hwNew.2.1.symm
  have hzyMiss := hzNew.2.2 y hyJ hxy.symm
  have hwyMiss := hwNew.2.2 y hyJ hxy.symm
  let T : Finset (Fin 67) := {z, w, y}
  have hT3 : T.card = 3 := by simp [T, hzw, hzy, hwy]
  have hyInd : G.IsIndepSet ({y} : Finset (Fin 67)) := by
    intro p hp q hq hne
    exact (hne ((mem_singleton.mp hp).trans (mem_singleton.mp hq).symm)).elim
  have hInner : G.IsIndepSet (insert w {y} : Finset (Fin 67)) :=
    indep_insert_of_misses hyInd (fun v hv => (mem_singleton.mp hv).symm ▸ hwyMiss)
  have hT : G.IsIndepSet T := indep_insert_of_misses hInner (by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact hzwMiss
    · rw [mem_singleton.mp hv]
      exact hzyMiss)
  apply nine_no_independent_private_triple hAlpha hA hA8 ha hT3 _ hT
  intro v hv
  rcases mem_insert.mp hv with rfl | hv
  · exact hzOld
  rcases mem_insert.mp hv with rfl | hv
  · exact hwOld
  rw [mem_singleton.mp hv]
  exact hy

open Classical in
theorem nine_private_count_after_pair_swap_le_sixteen (hG : G.CliqueFree 4)
    (hAlpha : G.indepNum = 9) {A : Finset (Fin 67)}
    (hA : G.IsIndepSet A) (hA8 : A.card = 8)
    (hDom : ∀ v ∉ A, ∃ w ∈ A, G.Adj v w)
    {a x y : Fin 67} (ha : a ∈ A) (hx : OrdinaryPrivateAt G A a x)
    (hy : OrdinaryPrivateAt G A a y) (hxy : x ≠ y) (hMiss : ¬ G.Adj x y) :
    let J := insert x (insert y (A.erase a))
    ((univ \ J).filter (fun v => (J.filter (G.Adj v)).card = 1)).card ≤ 16 := by
  dsimp only
  let J := insert x (insert y (A.erase a))
  let P : Finset (Fin 67) := {x, y}
  let F := fiber G J (univ \ J)
  change (oneContact G J (univ \ J)).card ≤ 16
  rw [← sum_fiber_sizes]
  obtain ⟨hJ, hSize⟩ := swap_two hA ha hx hy hxy hMiss
  change J.card = A.card + 1 at hSize
  have hJ9 : J.card = 9 := by omega
  have hLocal := ordinary_local_of_maximum_independent hJ (hJ9.trans hAlpha.symm)
  have hP : P ⊆ J := insert_subset (mem_insert_self _ _)
    (singleton_subset_iff.mpr (mem_insert_of_mem (mem_insert_self _ _)))
  have hP2 : P.card = 2 := by simp [P, hxy]
  have hRem : (J \ P).card = 7 := by rw [card_sdiff_of_subset hP, hP2, hJ9]
  have hxCap : (F x).card ≤ 1 := nine_replacement_slot_le_one hG hAlpha hA hA8 hDom ha hx hy hxy
  have hyCap : (F y).card ≤ 1 := by
    have h := nine_replacement_slot_le_one hG hAlpha hA hA8 hDom ha hy hx hxy.symm
    dsimp only at h
    simpa only [F, J, insert_comm] using h
  have hPCount : (∑ v ∈ P, (F v).card) ≤ 2 := by
    change (∑ v ∈ insert x {y}, (F v).card) ≤ 2
    rw [sum_insert (show x ∉ ({y} : Finset (Fin 67)) by simpa using hxy), sum_singleton]
    omega
  have hOther (v : Fin 67) (hv : v ∈ J \ P) : (F v).card ≤ 2 := by
    apply fiber_card_le_two hG
    intro p hp q hq hpq
    exact hLocal.2 v (mem_sdiff.mp hv).1 p q
      (fiber_private hp (mem_sdiff.mp (mem_filter.mp hp).1).2)
      (fiber_private hq (mem_sdiff.mp (mem_filter.mp hq).1).2) hpq
  have hOtherCount := sum_le_sum (s := J \ P) hOther
  simp only [sum_const, smul_eq_mul, hRem] at hOtherCount
  have hTotal := sum_sdiff (f := fun v => (F v).card) hP
  change (∑ v ∈ J, (F v).card) ≤ 16
  omega

#print axioms nine_private_count_after_pair_swap_le_sixteen

end
end Erdos151.Order67.ElevenHighThirteen
