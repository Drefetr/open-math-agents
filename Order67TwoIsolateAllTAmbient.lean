import Order67TwoIsolateAllTGraph
import Order67TwoIsolateAllTTerminalBridge

/-! From the ambient graph and its two-swap terminals to the all-`T` contradiction. -/

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- The all-`T` profile is impossible when each of its grade-ten centers has
an independent two-swap terminal of the given selection counts and effective
floor. Retention, the raw degree cap, the off-center contact bound, and directed
overlap follow from the ambient bare edges and the actual enlargement chains. -/
theorem six_mark_two_isolate_all_t_ambient_contradiction {n : Nat}
    (G : SimpleGraph (Fin n)) (J V T : Finset (Fin n)) (row : Fin n → Finset (Fin n))
    (hJ : J.card = 2) (hV : V.card = 4) (hT : T.card = 8)
    (hJV : Disjoint J V) (hJT : Disjoint J T) (hTV : Disjoint T V)
    (hIsolated : ∀ j ∈ J, ((V ∪ T).filter (Bare G j)).card = 0)
    (hLeafDegree : ∀ v ∈ V, ((V ∪ T).filter (Bare G v)).card = 1)
    (hTDegree : ∀ x ∈ T, ((V ∪ T).filter (Bare G x)).card = 3)
    (hGradeJ : ∀ j ∈ J, bareDegree G j = 8) (hGradeV : ∀ v ∈ V, bareDegree G v = 9)
    (hGradeT : ∀ x ∈ T, bareDegree G x = 10)
    (hLow : ∀ l ∉ J ∪ (V ∪ T), bareDegree G l ≤ 5)
    (hLowGood : ∀ x ∈ J ∪ V, ∀ l ∉ J ∪ (V ∪ T), G.Adj x l → Bare G x l)
    (hInd : ∀ x ∈ T, G.IsIndepSet (row x))
    (hChain : ∀ x ∈ T,
      OrdinaryEnlargementChain G (univ.filter (Bare G x)) (row x) 2)
    (hRowJ : ∀ x ∈ T, (row x ∩ J).card = 1)
    (hRowV : ∀ x ∈ T, (row x ∩ V).card = 3)
    (hRowT : ∀ x ∈ T, (row x ∩ T).card = 3)
    (hFloor : ∀ x ∈ T, 84 ≤ ∑ y ∈ univ \ row x, min (bareContacts G (row x) y) 2) :
    False := by
  let H := J ∪ (V ∪ T)
  let old := fun x => univ.filter (Bare G x)
  let B : SimpleGraph (Fin n) := {
    Adj := Bare G
    symm.symm := by
      rintro _ _ ⟨h, hNoCommon⟩
      exact ⟨h.symm, fun ⟨w, hw₁, hw₂⟩ => hNoCommon ⟨w, hw₂, hw₁⟩⟩
    loopless.irrefl := fun _ h => G.irrefl h.1 }
  have hTH : T ⊆ H := fun _ hx => mem_union_right _ (mem_union_right _ hx)
  have hOld (x : Fin n) (_ : x ∈ T) (y : Fin n) (hy : y ∈ old x) : Bare G x y :=
    (mem_filter.mp hy).2
  have hOldCard (x : Fin n) (hx : x ∈ T) : (old x).card = 10 := hGradeT x hx
  have hJVT : Disjoint J (V ∪ T) := disjoint_union_right.mpr ⟨hJV, hJT⟩
  have hOldHigh (x : Fin n) (hx : x ∈ T) : (old x ∩ H).card = 3 := by
    have hOldEq : old x ∩ H = (V ∪ T).filter (Bare G x) := by
      ext y
      simp only [old, H, mem_inter, mem_union, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hxy, hyJ | hyVT⟩
        · have hEmpty := card_eq_zero.mp (hIsolated y hyJ)
          have hxMem : x ∈ (V ∪ T).filter (Bare G y) :=
            mem_filter.mpr ⟨mem_union_right _ hx, (show B.Adj x y from hxy).symm⟩
          simp [hEmpty] at hxMem
        · exact ⟨hyVT, hxy⟩
      · exact fun ⟨hyVT, hxy⟩ => ⟨hxy, Or.inr hyVT⟩
    rw [hOldEq, hTDegree x hx]
  have hRowHigh (x : Fin n) (hx : x ∈ T) : (row x ∩ H).card = 7 := by
    rw [show H = J ∪ (V ∪ T) from rfl, inter_union_distrib_left,
      card_union_of_disjoint (hJVT.mono inter_subset_right inter_subset_right),
      inter_union_distrib_left,
      card_union_of_disjoint (hTV.symm.mono inter_subset_right inter_subset_right),
      hRowJ x hx, hRowV x hx, hRowT x hx]
  have hGain (x : Fin n) (hx : x ∈ T) : (row x ∩ H).card = (old x ∩ H).card + 4 := by
    rw [hRowHigh x hx, hOldHigh x hx]
  have hCenter (x : Fin n) (hx : x ∈ T) : 8 ≤ bareContacts G (row x) x := by
    exact all_t_chain_center_contacts (hChain x hx) (by rw [hOldCard x hx]) (hOld x hx)
  have hOut (x : Fin n) (hx : x ∈ T) : x ∉ row x := by
    intro hxIn
    have hEmpty : (row x).filter (Bare G x) = ∅ := by
      apply filter_eq_empty_iff.mpr
      exact fun y hy hxy => hInd x hx hxIn hy hxy.1.ne hxy.1
    have hCount := hCenter x hx
    change 8 ≤ ((row x).filter (Bare G x)).card at hCount
    simp [hEmpty] at hCount
  have hRaw (x : Fin n) (hx : x ∈ T) : (∑ y ∈ row x, bareDegree G y) ≤ 90 := by
    have hRowSize := (enlargement_chain_bounds (hChain x hx).toEnlargementChain).1
    rw [hOldCard x hx] at hRowSize
    have hLowCount := card_inter_add_card_sdiff (row x) H
    rw [hRowHigh x hx, hRowSize] at hLowCount
    have hHighSum : (∑ y ∈ row x ∩ H, bareDegree G y) = 65 := by
      rw [show H = J ∪ (V ∪ T) from rfl, inter_union_distrib_left,
        sum_union (hJVT.mono inter_subset_right inter_subset_right), inter_union_distrib_left,
        sum_union (hTV.symm.mono inter_subset_right inter_subset_right)]
      have hS (S : Finset (Fin n)) (grade : Nat) (hGrade : ∀ y ∈ S, bareDegree G y = grade) :
          (∑ y ∈ row x ∩ S, bareDegree G y) = (row x ∩ S).card * grade := by
        rw [sum_congr rfl (fun _ hy => hGrade _ (mem_inter.mp hy).2)]
        simp
      rw [hS J 8 hGradeJ, hS V 9 hGradeV, hS T 10 hGradeT, hRowJ x hx, hRowV x hx, hRowT x hx]
      decide
    have hLowSum : (∑ y ∈ row x \ H, bareDegree G y) ≤ 5 * (row x \ H).card := by
      simpa [Nat.mul_comm] using (sum_le_sum (fun y hy => hLow y (mem_sdiff.mp hy).2) :
        (∑ y ∈ row x \ H, bareDegree G y) ≤ ∑ _ ∈ row x \ H, 5)
    have hSplit := sum_sdiff (f := bareDegree G) (show row x ∩ H ⊆ row x from inter_subset_left)
    rw [sdiff_inter_self_left, hHighSum] at hSplit
    omega
  have hRetain (x : Fin n) (hx : x ∈ T) (y : Fin n) (hy : y ∈ V ∪ T) (hxy : B.Adj x y) :
      y ∈ row x := by
    have hFull : (row x ∩ H).card = (old x ∩ H).card + 2 * 2 := hGain x hx
    have hKeep := (enlargement_chain_of_full_high_gain (hChain x hx).toEnlargementChain hFull).1
    exact hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hxy⟩, mem_union_right _ hy⟩)
  obtain ⟨hOverlap, hContact⟩ := two_isolate_all_t_terminal_projection H J V T row old hTH
    hInd hOut hFloor hCenter hRaw hChain hGain hOld hLowGood
  exact six_mark_two_isolate_all_t_graph_contradiction B J V T row hJ hV hT hJV hTV
    hLeafDegree hTDegree (fun x hx _ hu _ hv hne huv => hInd x hx hu hv hne huv.1)
    hRetain hRowJ hRowV hRowT hOverlap hContact

end Erdos151.Order67
